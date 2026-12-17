use omega64lang_core::audit_rules::{identifier_byte, space, stack_after, stack_matches};
use omega64lang_core::control::{close_reach, BlockKind, Reach};
use std::collections::BTreeMap;

pub const SOURCE_LIMIT: usize = 524_288;
pub const VALUE_LIMIT: usize = 128;
pub const CALL_LIMIT: usize = 128;
pub const USER_FUNCTIONS: &str = "// o64 user functions\n";
pub const REQUIRE_ROW: usize = PRIMITIVES.len();
pub const SHOW_ROW: usize = REQUIRE_ROW + 1;

pub const PRIMITIVES: [(&str, usize, usize); 28] = [
    (omega64lang_core::audit_rules::WORD_RULES[0].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[1].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[2].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[3].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[4].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[5].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[6].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[7].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[8].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[9].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[10].0, 2, 1),
    (omega64lang_core::audit_rules::WORD_RULES[11].0, 2, 1),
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

// verus-boundary 3f29246ffccc89bf2891582c09c962858e981a08e1e684d00c2a37413953e7d5 将从零计数的源码字节位置和失败原因编码为诊断文本。
fn at(pos: usize, reason: &str) -> String {
    format!("source byte {pos}: {reason}")
}

impl<'a> Lexer<'a> {
    // verus-boundary f3393e93c4052bf400c76e74e2089be03ed1f14cfe859db65ba47ba577821af6 从原始源码读取带字节偏移的词，跳过空白和行注释。反引号接受可打印 ASCII，@ 还接受 TAB、LF、CR。匹配的首个分隔符关闭字面量，其后必须为空白或 EOF。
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
        if matches!(first, b'\x60' | b'@') {
            self.pos += 1;
            loop {
                match self.bytes.get(self.pos) {
                    Some(&byte) if byte == first => break,
                    Some(&byte) if matches!(byte, 32..=126) || (first == b'@' && space(byte)) => {
                        self.pos += 1;
                    }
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

    // verus-boundary 0bda8d244643f079fe0dda11035cff5b807e6e05e303d43f59a36c1a6a0d0a4c 在协议需要一个词的位置读取下一词，把 EOF 转为带当前字节偏移的语法错误。
    fn require(&mut self) -> Result<Token<'a>> {
        self.next()?
            .ok_or_else(|| at(self.pos, "unexpected end of source"))
    }
}

// verus-boundary 86f7d3052c8c80b95f8234671bc3c7914467f8f4d54a38d08f6c303cf03f7301 用 .o64 原语表把源词转换成 VM 原语编号，编号是固定表中的零基位置。
fn primitive(name: &str) -> Option<usize> {
    PRIMITIVES.iter().position(|entry| entry.0 == name)
}

// verus-boundary 201f5d24460f9b38032faf23de44a7bc5cd67acad87176f14ca9cd2b9ed6fde6 把源码词转换为借用的函数或变量名。Verus 规则校验首字节及后续字节，Rust 按固定控制词和原语表检查保留名。
fn name(token: Token<'_>) -> Result<&str> {
    let bytes = token.word.as_bytes();
    if bytes
        .first()
        .is_some_and(|&byte| identifier_byte(byte, true))
        && bytes[1..].iter().all(|&byte| identifier_byte(byte, false))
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

// verus-boundary e57e8a6c5635ef35c7346b4159f719230fcd4b21c11dd8640b41b6d392f38f89 将不超过 512 KiB 的 UTF-8 源码解码为有序函数图。保留原始字节偏移，按声明顺序分配槽位并验证函数、槽位和调用深度上限，要求末函数 main 无参数。
pub fn parse(bytes: &[u8]) -> Result<Vec<Function>> {
    parse_profile(bytes, false)
}

// verus-boundary b185db83d3fef500b39ab1816102946cb779eacf75c1ec05d542ea7a1ae78d0c 选择机器前缀的解析入口。
pub fn parse_machine(bytes: &[u8]) -> Result<Vec<Function>> {
    parse_profile(bytes, true)
}

// verus-boundary e9049562f49ca2feeef65ad1fc1058cc2af593a1c078917bb0fb995e2958f1b3 将原始词流解码为有序函数图，检查选择的入口、函数槽和调用深度。
fn parse_profile(bytes: &[u8], machine: bool) -> Result<Vec<Function>> {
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
        if machine && matches!(function_name, "require_row" | "show_row") {
            return Err(at(function_token.pos, "reserved machine row effect"));
        }
        if prior.contains_key(function_name) {
            return Err(at(function_token.pos, "duplicate function name"));
        }
        let mut vars = BTreeMap::new();
        let args = loop {
            let token = lexer.require()?;
            if token.word == "|" {
                break vars.len();
            }
            add_var(&mut vars, token, machine)?;
        };
        loop {
            let token = lexer.require()?;
            if token.word == ":" {
                break;
            }
            add_var(&mut vars, token, machine)?;
        }
        let code = body(&mut lexer, &vars, &prior, &functions, machine)?;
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
    let (entry, argc) = if machine { ("m_row", 5) } else { ("main", 0) };
    if last_name != entry || functions.last().is_none_or(|main| main.args != argc) {
        return Err(if machine { "last machine function must be m_row with five arguments" } else { "last function must be main with zero arguments" }.into());
    }
    Ok(functions)
}

// verus-boundary 7ea826683c608e82f6939d41534deeaf8d8540fd02d25d2d90fcec2351a396eb 把已校验的源码名字转换为当前函数的零基槽号，按出现顺序登记，拒绝重名和第 65 个槽位。
fn add_var<'a>(vars: &mut BTreeMap<&'a str, usize>, token: Token<'a>, machine: bool) -> Result<()> {
    if machine && matches!(token.word, "require_row" | "show_row") {
        return Err(at(token.pos, "reserved machine row effect"));
    }
    if vars.len() == 64 || vars.insert(name(token)?, vars.len()).is_some() {
        return Err(at(token.pos, "duplicate variable or too many slots"));
    }
    Ok(())
}

// verus-boundary 481669329a85b9dd2ec9105122e3a0f5c4800a0881f4c69cd61571d763ce20c7 调用 Verus 栈深匹配规则，将失败转换成带源码位置和期望深度的诊断。
fn require_depth(pos: usize, depth: usize, expected: usize) -> Result<()> {
    if stack_matches(depth, expected) {
        Ok(())
    } else {
        Err(at(
            pos,
            &format!("expected stack depth {expected}, got {depth}"),
        ))
    }
}

// verus-boundary 58b5b3c0e260bc2d941c7597c1421c7037ca7fe474c7e79bcafbee075ba0c418 将词解码为带源码偏移的 VM 指令，十进制字交给已证扫描器。Rust 保留文本载荷范围及控制流，调用已证栈规则检查深度。
fn body(
    lexer: &mut Lexer<'_>,
    vars: &BTreeMap<&str, usize>,
    prior: &BTreeMap<&str, usize>,
    functions: &[Function],
    machine: bool,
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
            "require_row" if machine => (Kind::Op(REQUIRE_ROW), 2, 0),
            "show_row" if machine => (Kind::Op(SHOW_ROW), 4, 0),
            _ if word.starts_with(['\x60', '@']) => (
                Kind::Text {
                    start: pos + 1,
                    end: pos + word.len() - 1,
                },
                0,
                1,
            ),
            _ if word.bytes().all(|b| b.is_ascii_digit()) => (
                Kind::Push(omega64lang_core::number(word.as_bytes(), 10)
                    .ok_or_else(|| at(pos, "literal exceeds u64"))?),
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
        depth = stack_after(depth, take, give, VALUE_LIMIT).ok_or_else(|| {
            at(
                pos,
                if depth < take {
                    "stack underflow"
                } else {
                    "stack depth or control nesting limit exceeded"
                },
            )
        })?;
        if blocks.len() > 64 {
            return Err(at(pos, "stack depth or control nesting limit exceeded"));
        }
        code.push(Instruction { pos, kind });
    }
}

// verus-boundary c24ca0c0b2a1dc2c1ca023e612fae770b7dbe36eb28fc3c4941440869ec20be3 按 v2 编码完整节点表。根据结构化控制帧和已证闭块规则生成可达的用户 Rust，保留字面量载荷与参数顺序。
pub fn render(program: &[Function], bytes: &[u8], limit: usize) -> Result<(Vec<u8>, Vec<u8>)> {
    use std::fmt::Write as _;

    let mut rust = String::from(USER_FUNCTIONS);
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
        let mut live = true;
        let mut blocks = Vec::<Reach>::new();
        for &Instruction { pos, kind } in code {
            write!(nodes, "{pos} ").unwrap();
            match kind {
                Kind::Push(word) => {
                    writeln!(nodes, "push {word}").unwrap();
                    if live {
                        writeln!(rust, "h.p({word});").unwrap();
                    }
                }
                Kind::Get(slot) => {
                    writeln!(nodes, "get {slot}").unwrap();
                    if live {
                        writeln!(rust, "h.p(r[{slot}]);").unwrap();
                    }
                }
                Kind::Set(slot) => {
                    writeln!(nodes, "set {slot}").unwrap();
                    if live {
                        writeln!(rust, "r[{slot}]=h.take();").unwrap();
                    }
                }
                Kind::Call(callee) => {
                    writeln!(nodes, "call {callee}").unwrap();
                    if live {
                        writeln!(rust, "f{callee}(h);").unwrap();
                    }
                }
                Kind::Op(op) => {
                    writeln!(nodes, "op {op}").unwrap();
                    if live {
                        writeln!(rust, "h.op({op});").unwrap();
                    }
                }
                Kind::Text { start, end } => {
                    writeln!(nodes, "text {}", end - start).unwrap();
                    if live {
                        rust.push_str("h.text(&[");
                        for byte in &bytes[start..end] {
                            write!(rust, "{byte},").unwrap();
                        }
                        rust.push_str("]);\n");
                    }
                }
                Kind::If(_) | Kind::Loop => {
                    let (kind, token, line) = if matches!(kind, Kind::Loop) {
                        (BlockKind::Loop, "loop", "loop{h.tick();")
                    } else {
                        (BlockKind::If, "if", "if h.take()!=0{")
                    };
                    blocks.push(Reach { kind, entry: live, fallthrough: false });
                    fixed(&mut nodes, &mut rust, live, token, line);
                }
                Kind::Else(_) => {
                    let block = blocks.last_mut().ok_or_else(|| at(pos, "missing if frame"))?;
                    block.kind = BlockKind::Else;
                    block.fallthrough = live;
                    live = block.entry;
                    fixed(&mut nodes, &mut rust, live, "else", "}else{");
                }
                Kind::End(_) => {
                    let block = blocks.pop().ok_or_else(|| at(pos, "missing control frame"))?;
                    fixed(&mut nodes, &mut rust, block.entry, "end", "}");
                    live = close_reach(block, live);
                }
                Kind::Break(_) => {
                    if live {
                        let inner = blocks.iter_mut().rev().find(|block| block.kind == BlockKind::Loop)
                            .ok_or_else(|| at(pos, "missing loop frame"))?;
                        inner.fallthrough = true;
                    }
                    fixed(&mut nodes, &mut rust, live, "break", "break;");
                    live = false;
                }
                Kind::Return => {
                    fixed(&mut nodes, &mut rust, live, "return", "return;");
                    live = false;
                }
                Kind::Finish => fixed(&mut nodes, &mut rust, true, ";", "}"),
            }
            if rust.len() > limit || nodes.len() > limit {
                return Err("canonical output exceeds artifact size limit".into());
            }
        }
    }
    writeln!(rust, "fn main(){{run(f{});}}", program.len() - 1).unwrap();
    if rust.len() > limit {
        return Err("canonical Rust exceeds artifact size limit".into());
    }
    Ok((rust.into_bytes(), nodes.into_bytes()))
}

// verus-boundary 4ff43d7d70e031a7d309a1973dfee8928f4763b5f16be42bf15044251a63bb18 将固定指令总是写入节点表，按可达标记写入 Rust 文本。
fn fixed(nodes: &mut String, rust: &mut String, live: bool, node: &str, line: &str) {
    nodes.push_str(node);
    nodes.push('\n');
    if live {
        rust.push_str(line);
        rust.push('\n');
    }
}

// verus-boundary c6898103c8de44de0638e82572a280fe0973619b1b6211c09ba9ecfb81a53b26 使用已解析函数头的原始偏移取回函数名。
pub fn function_name<'a>(bytes: &'a [u8], function: &Function) -> Result<&'a str> {
    let mut lexer = Lexer { bytes, pos: function.pos };
    lexer.require()?;
    Ok(lexer.require()?.word)
}

/// The row wrapper is an @ literal in the machine renderer.
// verus-boundary 328498a4cc217ab539d5fc57cec2f0459d273df39156815375f0189ac329d55a 从 native.o64 的词流提取唯一的行包装字面量。
pub fn machine_row(bytes: &[u8]) -> Result<&[u8]> {
    let mut lexer = Lexer { bytes, pos: 0 };
    let mut wrapper = None;
    while let Some(token) = lexer.next()? {
        if let Some(text) = token.word.strip_prefix('@').and_then(|s| s.strip_suffix('@')) {
            let mut content = Lexer { bytes: text.as_bytes(), pos: 0 };
            if content.next()?.is_some_and(|t| t.word == "fn")
                && content.next()?.is_some_and(|t| t.word == "m_row")
                && wrapper.replace(text.as_bytes()).is_some()
            {
                return Err(at(token.pos, "duplicate m_row literal"));
            }
        }
    }
    wrapper.ok_or_else(|| "no m_row literal in native.o64".into())
}

/// Check the declarations used by native.o64's stack-to-scalar templates.
// verus-boundary ebd2bd6ac9a9f0cbf024863a5ace9a5eca3edbd48ef594b1711a97281d4cc10d 比较降级原语声明的名字、参数个数、结果个数及 Rust 表达式载荷。
pub fn native_rules(bytes: &[u8], expected: &[(&str, &str, &str, &str)]) -> Result<()> {
    let mut lexer = Lexer { bytes, pos: 0 };
    let mut tokens = Vec::new();
    while let Some(token) = lexer.next()? {
        tokens.push(token);
    }
    for &(name, take, give, expression) in expected {
        let mut found = false;
        for row in tokens.windows(8) {
            let [n, t, word, arity, results, expr, binding, drop] = row else {
                unreachable!("windows of length eight");
            };
            if n.word != "n" || t.word != "t"
                || word.word.strip_prefix('`').and_then(|s| s.strip_suffix('`')) != Some(name)
                || binding.word != "binding" || drop.word != "drop"
            {
                continue;
            }
            if found || arity.word != take || results.word != give
                || expr.word.strip_prefix('`').and_then(|s| s.strip_suffix('`')) != Some(expression)
            {
                return Err(at(word.pos, &format!("native template differs for {name}")));
            }
            found = true;
        }
        if !found {
            return Err(format!("native template missing for {name}"));
        }
    }
    Ok(())
}
