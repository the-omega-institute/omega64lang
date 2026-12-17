use std::collections::BTreeMap;

pub const SOURCE_LIMIT: usize = 524_288;
pub const VALUE_LIMIT: usize = 128;
pub const CALL_LIMIT: usize = 128;

pub const PRIMITIVES: [(&str, usize, usize); 28] = [
    ("plus", 2, 1),
    ("minus", 2, 1),
    ("times", 2, 1),
    ("div", 2, 1),
    ("rem", 2, 1),
    ("shl", 2, 1),
    ("shr", 2, 1),
    ("meet", 2, 1),
    ("or", 2, 1),
    ("xor", 2, 1),
    ("eq", 2, 1),
    ("lt", 2, 1),
    ("buf", 0, 1),
    ("len", 1, 1),
    ("get", 2, 1),
    ("put", 3, 0),
    ("push", 2, 0),
    ("cat", 2, 0),
    ("cut", 2, 0),
    ("slice", 3, 1),
    ("same", 2, 1),
    ("num", 2, 0),
    ("drop", 1, 0),
    ("fail", 1, 0),
    ("save", 2, 0),
    ("eval", 4, 1),
    ("valid", 4, 1),
    ("mode", 0, 1),
];

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
pub enum Kind {
    Push(u64),
    Get(usize),
    Set(usize),
    Call(usize),
    Op(usize),
    Text { start: usize, end: usize },
    If(usize),
    Else(usize),
    End(Option<usize>),
    Loop,
    Break(usize),
    Return,
    Finish,
}

pub struct Instruction {
    pub pos: usize,
    pub kind: Kind,
}

pub struct Function {
    pub pos: usize,
    pub args: usize,
    pub slots: usize,
    pub code: Vec<Instruction>,
}

#[derive(Clone, Copy)]
struct Token<'a> {
    pos: usize,
    word: &'a str,
}

struct Lexer<'a> {
    bytes: &'a [u8],
    pos: usize,
}

fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

fn at(pos: usize, reason: &str) -> String {
    format!("source byte {pos}: {reason}")
}

impl<'a> Lexer<'a> {
    fn next(&mut self) -> Result<Option<Token<'a>>> {
        while let Some(&byte) = self.bytes.get(self.pos) {
            match byte {
                b'#' => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                byte if space(byte) => self.pos += 1,
                _ => break,
            }
        }
        let pos = self.pos;
        let Some(&first) = self.bytes.get(pos) else {
            return Ok(None);
        };
        if first == b'\x60' {
            self.pos += 1;
            loop {
                match self.bytes.get(self.pos) {
                    Some(b'\x60') => break,
                    Some(32..=126) => self.pos += 1,
                    _ => return Err(at(self.pos, "unterminated or non-ASCII string")),
                }
            }
            self.pos += 1;
            if self.bytes.get(self.pos).is_some_and(|&byte| !space(byte)) {
                return Err(at(self.pos, "string must end at a token boundary"));
            }
        } else {
            while let Some(&byte) = self.bytes.get(self.pos) {
                if space(byte) {
                    break;
                }
                if !(33..=126).contains(&byte) || byte == b'\x60' {
                    return Err(at(self.pos, "invalid token byte"));
                }
                self.pos += 1;
            }
        }
        let word = std::str::from_utf8(&self.bytes[pos..self.pos])
            .map_err(|_| at(pos, "non-ASCII token"))?;
        Ok(Some(Token { pos, word }))
    }

    fn require(&mut self) -> Result<Token<'a>> {
        self.next()?
            .ok_or_else(|| at(self.pos, "unexpected end of source"))
    }
}

fn primitive(name: &str) -> Option<usize> {
    PRIMITIVES.iter().position(|entry| entry.0 == name)
}

fn name(token: Token<'_>) -> Result<&str> {
    let bytes = token.word.as_bytes();
    if bytes.first().is_some_and(u8::is_ascii_lowercase)
        && bytes[1..]
            .iter()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
        && !matches!(
            token.word,
            "fn" | "if" | "else" | "end" | "loop" | "break" | "return"
        )
        && primitive(token.word).is_none()
    {
        Ok(token.word)
    } else {
        Err(at(token.pos, "invalid or reserved identifier"))
    }
}

enum Block {
    If {
        start: usize,
        otherwise: Option<usize>,
    },
    Loop {
        start: usize,
        breaks: Vec<usize>,
    },
}

pub fn parse(bytes: &[u8]) -> Result<Vec<Function>> {
    if bytes.len() > SOURCE_LIMIT {
        return Err("source exceeds 524288 bytes".into());
    }
    std::str::from_utf8(bytes).map_err(|error| at(error.valid_up_to(), "invalid UTF-8"))?;
    let mut lexer = Lexer { bytes, pos: 0 };
    let mut functions = Vec::<Function>::new();
    let mut prior = BTreeMap::new();
    let mut heights = Vec::<usize>::new();
    let mut last_name = "";
    while let Some(header) = lexer.next()? {
        if header.word != "fn" || functions.len() == 1024 {
            return Err(at(header.pos, "expected fn within function limit"));
        }
        let function_token = lexer.require()?;
        let function_name = name(function_token)?;
        if prior.contains_key(function_name) {
            return Err(at(function_token.pos, "duplicate function name"));
        }
        let mut vars = BTreeMap::new();
        let args = loop {
            let token = lexer.require()?;
            if token.word == "|" {
                break vars.len();
            }
            add_var(&mut vars, token)?;
        };
        loop {
            let token = lexer.require()?;
            if token.word == ":" {
                break;
            }
            add_var(&mut vars, token)?;
        }
        let code = body(&mut lexer, &vars, &prior, &functions)?;
        let mut height = 1;
        for instruction in &code {
            if let Kind::Call(callee) = instruction.kind {
                height = height.max(1 + heights[callee]);
                if height > CALL_LIMIT {
                    return Err(at(instruction.pos, "call depth exceeds 128"));
                }
            }
        }
        prior.insert(function_name, functions.len());
        heights.push(height);
        functions.push(Function {
            pos: header.pos,
            args,
            slots: vars.len(),
            code,
        });
        last_name = function_name;
    }
    if last_name != "main" || functions.last().is_none_or(|main| main.args != 0) {
        return Err("last function must be main with zero arguments".into());
    }
    Ok(functions)
}

fn add_var<'a>(vars: &mut BTreeMap<&'a str, usize>, token: Token<'a>) -> Result<()> {
    if vars.len() == 64 || vars.insert(name(token)?, vars.len()).is_some() {
        return Err(at(token.pos, "duplicate variable or too many slots"));
    }
    Ok(())
}

fn require_depth(pos: usize, depth: usize, expected: usize) -> Result<()> {
    if depth == expected {
        Ok(())
    } else {
        Err(at(
            pos,
            &format!("expected stack depth {expected}, got {depth}"),
        ))
    }
}

fn body(
    lexer: &mut Lexer<'_>,
    vars: &BTreeMap<&str, usize>,
    prior: &BTreeMap<&str, usize>,
    functions: &[Function],
) -> Result<Vec<Instruction>> {
    let mut code = Vec::<Instruction>::new();
    let mut blocks = Vec::<Block>::new();
    let mut depth = 0usize;
    loop {
        let Token { pos, word } = lexer.require()?;
        let pc = code.len();
        let (kind, take, give) = match word {
            ";" => {
                if !blocks.is_empty() {
                    return Err(at(pos, "unclosed control block"));
                }
                require_depth(pos, depth, 1)?;
                code.push(Instruction {
                    pos,
                    kind: Kind::Finish,
                });
                return Ok(code);
            }
            "if" => {
                require_depth(pos, depth, 1)?;
                blocks.push(Block::If {
                    start: pc,
                    otherwise: None,
                });
                (Kind::If(0), 1, 0)
            }
            "else" => {
                require_depth(pos, depth, 0)?;
                let Some(Block::If {
                    start,
                    otherwise: branch @ None,
                }) = blocks.last_mut()
                else {
                    return Err(at(pos, "else without unmatched if"));
                };
                code[*start].kind = Kind::If(pc + 1);
                *branch = Some(pc);
                (Kind::Else(0), 0, 0)
            }
            "loop" => {
                require_depth(pos, depth, 0)?;
                blocks.push(Block::Loop {
                    start: pc,
                    breaks: Vec::new(),
                });
                (Kind::Loop, 0, 0)
            }
            "break" => {
                require_depth(pos, depth, 0)?;
                let Some(breaks) = blocks.iter_mut().rev().find_map(|block| match block {
                    Block::Loop { breaks, .. } => Some(breaks),
                    Block::If { .. } => None,
                }) else {
                    return Err(at(pos, "break outside a loop"));
                };
                breaks.push(pc);
                (Kind::Break(0), 0, 0)
            }
            "end" => {
                require_depth(pos, depth, 0)?;
                let back = match blocks.pop() {
                    Some(Block::If {
                        otherwise: Some(branch),
                        ..
                    }) => {
                        code[branch].kind = Kind::Else(pc + 1);
                        None
                    }
                    Some(Block::If {
                        start,
                        otherwise: None,
                    }) => {
                        code[start].kind = Kind::If(pc + 1);
                        None
                    }
                    Some(Block::Loop { start, breaks }) => {
                        for branch in breaks {
                            code[branch].kind = Kind::Break(pc + 1);
                        }
                        Some(start)
                    }
                    None => return Err(at(pos, "end without a block")),
                };
                (Kind::End(back), 0, 0)
            }
            "return" => {
                require_depth(pos, depth, 1)?;
                (Kind::Return, 1, 0)
            }
            _ if word.starts_with('\x60') => (
                Kind::Text {
                    start: pos + 1,
                    end: pos + word.len() - 1,
                },
                0,
                1,
            ),
            _ if word.bytes().all(|b| b.is_ascii_digit()) => (
                Kind::Push(word.parse().map_err(|_| at(pos, "literal exceeds u64"))?),
                0,
                1,
            ),
            _ => {
                if let Some(target) = word.strip_prefix('>') {
                    (
                        Kind::Set(
                            *vars
                                .get(target)
                                .ok_or_else(|| at(pos, "unknown assignment slot"))?,
                        ),
                        1,
                        0,
                    )
                } else if let Some(&slot) = vars.get(word) {
                    (Kind::Get(slot), 0, 1)
                } else if let Some(op) = primitive(word) {
                    let (_, take, give) = PRIMITIVES[op];
                    (Kind::Op(op), take, give)
                } else if let Some(&callee) = prior.get(word) {
                    (Kind::Call(callee), functions[callee].args, 1)
                } else {
                    return Err(at(pos, &format!("unknown word {word:?}")));
                }
            }
        };
        depth = depth
            .checked_sub(take)
            .ok_or_else(|| at(pos, "stack underflow"))?
            + give;
        if depth > VALUE_LIMIT || blocks.len() > 64 {
            return Err(at(pos, "stack depth or control nesting limit exceeded"));
        }
        code.push(Instruction { pos, kind });
    }
}

pub fn render(program: &[Function], bytes: &[u8], limit: usize) -> Result<(Vec<u8>, Vec<u8>)> {
    use std::fmt::Write as _;

    let mut rust = String::from("use omega_host::H;\n");
    let mut nodes = String::new();
    for (id, function) in program.iter().enumerate() {
        let Function {
            pos,
            args,
            slots,
            code,
        } = function;
        writeln!(nodes, "{pos} fn {id} {args} {slots}").unwrap();
        writeln!(rust, "fn f{id}(h:&mut H){{\nlet mut r=[0u64;{slots}];").unwrap();
        for slot in (0..*args).rev() {
            writeln!(rust, "r[{slot}]=h.take();").unwrap();
        }
        for &Instruction { pos, kind } in code {
            write!(nodes, "{pos} ").unwrap();
            match kind {
                Kind::Push(word) => {
                    writeln!(nodes, "push {word}").unwrap();
                    writeln!(rust, "h.p({word});").unwrap();
                }
                Kind::Get(slot) => {
                    writeln!(nodes, "get {slot}").unwrap();
                    writeln!(rust, "h.p(r[{slot}]);").unwrap();
                }
                Kind::Set(slot) => {
                    writeln!(nodes, "set {slot}").unwrap();
                    writeln!(rust, "r[{slot}]=h.take();").unwrap();
                }
                Kind::Call(callee) => {
                    writeln!(nodes, "call {callee}").unwrap();
                    writeln!(rust, "f{callee}(h);").unwrap();
                }
                Kind::Op(op) => {
                    writeln!(nodes, "op {op}").unwrap();
                    writeln!(rust, "h.op({op});").unwrap();
                }
                Kind::Text { start, end } => {
                    writeln!(nodes, "text {}", end - start).unwrap();
                    rust.push_str("h.text(&[");
                    for byte in &bytes[start..end] {
                        write!(rust, "{byte},").unwrap();
                    }
                    rust.push_str("]);\n");
                }
                Kind::If(_) => fixed(&mut nodes, &mut rust, "if", "if h.take()!=0{"),
                Kind::Else(_) => fixed(&mut nodes, &mut rust, "else", "}else{"),
                Kind::End(_) => fixed(&mut nodes, &mut rust, "end", "}"),
                Kind::Loop => fixed(&mut nodes, &mut rust, "loop", "loop{h.tick();"),
                Kind::Break(_) => fixed(&mut nodes, &mut rust, "break", "break;"),
                Kind::Return => fixed(&mut nodes, &mut rust, "return", "return;"),
                Kind::Finish => fixed(&mut nodes, &mut rust, ";", "}"),
            }
            if rust.len() > limit || nodes.len() > limit {
                return Err("canonical output exceeds artifact size limit".into());
            }
        }
    }
    writeln!(
        rust,
        "fn main(){{omega_host::run(f{});}}",
        program.len() - 1
    )
    .unwrap();
    if rust.len() > limit {
        return Err("canonical Rust exceeds artifact size limit".into());
    }
    Ok((rust.into_bytes(), nodes.into_bytes()))
}

fn fixed(nodes: &mut String, rust: &mut String, node: &str, line: &str) {
    nodes.push_str(node);
    nodes.push('\n');
    rust.push_str(line);
    rust.push('\n');
}
