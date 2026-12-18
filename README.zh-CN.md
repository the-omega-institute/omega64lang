# Omega64lang

## 自举

在仓库根目录运行 `sh verify.sh --bootstrap /绝对路径/新目录`。使用固定工具链 Rust 1.100.1。
从交付目录调用 `C/compiler` 或 `B/compiler`，普通程序、`--ordered`、`--selectors`
的参数与下文相同。用 `C/compiler --self compiler.o64 新目录` 重新生成 Rust 与接线记录。

```text
12 份 .o64 -> compiler.o64 (S)
手写种子 A 解释 S -> B/program.rs -> rustc -> B/compiler
          移除 A -> B(S) -> C/program.rs -> rustc -> C/compiler
                          C(S) -> D/program.rs -> rustc -> D/compiler
S + 每代 .rs 和 .nodes -> 独立审计器 -> K5 分段核验 -> 逐字节检查
B 或 C + 业务程序 -> 行图 -> Rust 执行、原生见证、MM0 与 MM1 -> omega64mmX
```

| 模块 | 输入、职责与产物 |
| --- | --- |
| [predicates](bootstrap/predicates.o64) | 编译器和字运算共享的布尔判断与范围检查 |
| [machine](bootstrap/machine.o64) | 33 种字运算及其有效域，编译器和业务程序都从这里生成 |
| [runtime](bootstrap/runtime.o64) | 栈、缓冲区、计步、错误处理、输入和文件发布 |
| [native](bootstrap/native.o64) | 把数值函数的栈操作、分支和调用编译成 Rust 标量代码，生成业务行核算函数 |
| [target](bootstrap/target.o64) | 目标类型、Rust 标准库操作与 Linux 系统接口的映射 |
| [compile](bootstrap/compile.o64) | 自编译声明、作用域、栈和控制检查，按原始字节位置输出接线，按函数编号生成 Rust |
| [words](bootstrap/words.o64) | 两种语法共用的数值解析，先检查溢出再运算 |
| [self](bootstrap/self.o64) | 自编译词法、原语表与函数声明输出 |
| [front](bootstrap/front.o64) | 33 种业务操作、三槽引用与布局，每行保存原始参数、解析值、结果和来源 |
| [selectors](bootstrap/selectors.o64) | 同一行图的选择器证明与计算表 |
| [render](bootstrap/render.o64) | 生成普通程序 Rust、原生闭合见证、来源、MM0 与 MM1 |
| [ordered](bootstrap/ordered.o64) | 顺序规则和分段状态，调度四种入口 |

自编译模式使用单字栈语言，格式为 `fn 名 参数 | 局部变量 : 指令 ;`。局部变量初值为零。
名字是小写字母开头的 ASCII 小写字母、数字和下划线。用空白分词，词首井号开始行注释。
反引号内是可打印 ASCII 字节。成对的 @ 还允许多行空白。数字为无符号十进制。读变量直接写名字，赋值用 `>名字`。
函数只调用前面已定义的函数，消费各实参并返回一个字。最后一个函数为无参 main。
`if else end` 消费一个条件，`loop ... break ... end` 退出最内层循环，分支边界栈为空。
例子 ``fn main | data : buf >data data 42 num `answer` data save 0 ;``。
成功必须返回零并保存至少一个文件。无效句柄和不合法字节在运行时拒绝。

构建时把数值函数源码作为多行字节串放入 S，由 native 解析、检查和编译。
运行时与字运算都用这种方式生成。target 提供 Rust 语法、类型和单项操作映射。
编译器发布目录时通过 Linux libc 的 renameat2 调用使用 RENAME_NOREPLACE，
需要系统和文件系统支持。业务程序仅使用 Rust 标准库。
种子只解释第一代。每次自编译使用空 PATH。各代在独立目录只凭一个 program.rs
调用 rustc，Rust、接线和二进制均须逐字节一致。交付 B 和 C，D 用于核对。
`sh verify.sh` 把 C 安装到 `target/release/omega64lang-cli`，旧 Rust CLI 只参与测试。

上限为 512 KiB 源码、1024 个函数、每函数 64 个变量、64 层控制、128 层调用、
每函数 128 个栈字、每个自编译输出 16 MiB、5 亿次计步、200 万缓冲区和 3200 万单元。
自编译累计计费，普通模式释放截断部分。1 为源码，2 为规格，3 为空。自编译时 2 也为空。仅普通、选择器和有序模式预留 4、5 作为顺序写入的字节流，
供规格与证明使用，每个字节占用一个字节的空间。构建只在全部检查通过后发布。
种子和审计器各自实现词法与解释执行。独立重放用冻结内核的求值与闭合检查。
这条链没有第二种 Rust 工具链复编，也没有证明 rustc 本身。

用 `cargo build --locked --release --bin omega64-audit` 可独立构建审计器。
运行 `target/release/omega64-audit 交付目录/compiler.o64 交付目录/C` 复核源图与执行。
审计器独立解析源码，先核对全部节点与用户函数文本，再重放控制流、核对含运行时前缀的全部字节，向冻结 K5 提交闭合字运算。
分段接续、内存、分支、输入输出和 Rust 语义仍依赖外部检查或工具。
相同产物可能共有错误。业务语义由 omega64mmX 的独立预期与核验器另验。
[路线图](https://github.com/the-omega-institute/omega64lang/issues/21) 记录故障对照与实测。

## 业务翻译核对

使用同一审计器的 `--business 原始源码 独立目标 候选.rs 独立固定的参考程序.rs`。接收方先在候选之外核实参考文件的身份，取其主函数之前的字节作为已选定的运行时。审计器核对完整 Rust 文件、行号、操作号、实参、前行引用和类型布局，并用冻结规则复核逐行目标。四种除法再与已通过 Verus 的商余函数比对。
[机器原语审计](bootstrap/audit/machine.rs)独立解析谓词、机器过程和行包装，核对原语模板，重建并比较 Rust 前缀。解析器与重编码器属于受审查的 Rust。四种除法的证明覆盖全部 u64 参数下原语运算与生成分支的关系。
审计器也从[登记的 Verus 模块](crates/omega64lang-core/src/native_proof.rs)逐字节还原运行时。候选和参考程序被一起改错时，独立的模块仍能拒绝。模块在生成代码上插入规格和证明。打印语句只检查原文。审计器还核对证明中拒绝条件的计算和实际行断言前的计算。

33 个操作码的证明覆盖全部三个 u64 实参、[有效性](crates/omega64lang-core/src/native_laws.rs)、非法输入的原始零返回和有效输入的[冻结 K5 结果关系](crates/omega64lang-core/src/native_k5.rs)。K5 规格逐字摘自 0.1.0。对已解析的实参检查字面量元数，独立图检查保留原始引用标志和行号。实际行的断言在非法输入进入求值之前触发。冻结 K5 核验后，接收端用生成程序的元数、域检查和求值函数[复验原图与目标投影](crates/omega64lang-core/src/business_graph.rs)。证明覆盖复验成功与闭合图的双向等价，包括未使用槽的引用位。形状正确的图在失败时定位首个错误行。复验和入口字节核对共同提供逐行执行的前提。`emit_checked_row` 调用已验证的实际行函数，证明返回值与独立目标相等，并维持所有前行相等。[入口核对证明](crates/omega64lang-core/src/business_render.rs)从解析后的节点开始，证明比较成功时，整个主函数的实际字节逐行对应规范语句，包括十进制数值、引用标记和文件末尾。[输入检查](crates/omega64lang-core/src/business_input.rs)重新读取原始源码和目标字节。给定同一张助记符表，两次检查成功必然得到相同的节点和观测，能区分对第零行的引用和字面零。执行证明使用这组唯一的节点和观测。与冻结解析器的等价性以及全部合法输入都能通过尚待证明。文件选择、UTF-8 检查、表的选择、各检查之间的调用及注解提取依赖受审查的 Rust。输出、断言机制、rustc 和操作系统为外部假设。通用编译正确性仍需单独证明，详见[长期路线图](https://github.com/the-omega-institute/omega64lang/issues/27)。

## MM0 具体计算

## 按列证明

用 `omega64lang-cli INPUT genesis.mm0 NEW_DIR` 和[原生 64 位创世规格](https://github.com/the-omega-institute/omega64mm0/blob/3bcac26806520f308c066571bb79f2cefd9d4b52/spec/genesis.mm0)
编译只含 `pinch`、`coherence`、`transpose`、`count`、`zoom`、`eyes`、`dot`、`spin`、`quot`、`rem`、`crt`、`tick`、`plane`、`cell`、`shell`、`conj`、`no11`、`shadow`、`plus`、`times`、`minus`、`neg`、`meet`、`and`、`or`、`xor`、`shl`、`shr`、`div`、`mod`、`mulq` 的程序。普通入口和 `--selectors` 都走这条路径。
输出为 `program.rs`、`program.nodes`、`program.mm0`、`program.mm1`。
用 `mm0-rs compile -W -s NEW_DIR/program.mm1 NEW_DIR/program.mmb` 编制二进制证明。

每行依次生成 `_witness` 和 `_sound` 定理。例如 `row2op22ref3x0y1z0` 表示第 2 行加法，
引用掩码为 3，原始槽为 0、1、0，前两个槽引用前行。取负的名称保留原操作数，
计算列写成零减该数。算术行从最低位起，第一列进借位为零，后续各列接上一列的输出。
位运算行的两条定理用同一板式，按两个已解析操作数的位对选择 `meet`、`union` 或 `xor` 定义。
移位行的两条定理也使用同一 `meet` 板式，第一位保留旋转后的源位，第二位表示源位置是否在移位范围内。移位量小于 64，第三槽是字面零。
`plane` 的每列分别比较地址的低三位和高三位在掩码下的值，再以 `meet` 合取。`no11` 的两组相邻位分别以 1、2、3 和 4、5 为较高位编号，第一组包含跨三位边界的相邻位。
`pinch` 和 `coherence` 分别保留矩阵对角和非对角位置，`meet` 的第一位是源位，第二位是对应的掩码位。`transpose` 在输出位置 `(r,c)` 取源位置 `(c,r)` 的位，再与常数 1 合取。
`cell`、`conj` 和 `zoom` 的两条定理使用相同的 `xor` 板式。两个输入依次为
`x | (x << 3)` 和 `y << 3`、`x` 和 `x >> 3`、以及
`(x & 0xf000000000000000) | ((x & 0x003fffffffffffff) << 6)` 和 `0x8000000000000000 | y`。
`shadow` 的两条定理使用相同的 `meet` 板式，第一位是源位，第二位取自掩码 `0x0e38e38e38e38e38`。
`count` 和 `shell` 的列将 `w` 的最低位与 `w >> 1` 的置位数相加，
其中 `count` 的 `w` 是 `x`，`shell` 的 `w` 是 `x >> 3`。
`eyes` 的列用 30 减去 `(x | (x >> 1)) & 0x0555555555555555` 的置位数。
`quot` 和 `rem` 使用 `t = x - 1`，`div` 和 `mod` 使用 `t = x`。
商的列将 `2 * ((t / 2) / y)` 与 `2 * ((t / 2) % y) + t % 2 >= y` 的指示位相加。
余数的列从 `x` 中减去 `(t / y) * y`。两种约定都要求除数为正，正余数约定还要求 `x > 0`。
`times` 的两列输入分别为 `x` 乘以 `y` 原位的低 32 位和高 32 位所得的部分积，按模 `2^64` 相加。
`tick` 的列将 1 与从 `(y, x % y)` 开始的欧氏除法次数相加。初始除数须大于零，`program.nodes` 的余数序列包含末尾的零。
`crt` 的列从 `s = 40*x + 45*y + 36*z` 中减去 `(s / 60) * 60`。已解析的三个余数须满足 `x < 3`、`y < 4`、`z < 5`。
`dot`、`spin` 和 `mulq` 的列将 `x` 高两项与低两项的有符号贡献分别求和后相加。两组保留原分量位置，都使用原行的操作、右词和分量选择器。`dot` 的选择器是字面零，`spin` 和 `mulq` 的选择器小于 4。
定理名保留前行引用的原始序号。

编译器仅按长度排除明显错误的前缀。接收方须用独立选定的创世规格核对完整前缀和 MM0B，
并由原始图核对定理名、各处引用和所有列。把引用替换为同值字面量后，另一份题目也可能有合法证明。
[迁移议题](https://github.com/the-omega-institute/omega64lang/issues/56) 继续跟踪全图验证、自举审计和其余操作。

## 其他程序

用 `target/release/omega64lang-cli --selectors INPUT ../omega64mm0/spec/selectors.mm0 NEW_DIR`
从同一批节点生成 program.rs、接线、原生证书和选择器 MM0、MM1。用固定内核提交
[beb2596](https://github.com/the-omega-institute/omega64mm0/tree/beb259655fe3ecd7259184fc938723ee43d8bd7c)
的真值表。用 `rustc --edition=2021 NEW_DIR/program.rs -o NEW_DIR/native` 编译。
消费者用 mm0-rs compile -W -s 和独立的 Rust、C 检查器核对。每条声明沿用相同
的全 ok 前提。输出决定目标的比较方向。step 和 hit 的六通道判断由 MM0 借位表给出。
字面量为零时省去对应通道的加减，源程序引用仍按前行接线。此入口支持全部 33 种操作的具体转换。
掩码与移位距离可引用前行。MM0 同列核验结果位和进借位，Rust 另行重建并绑定每步。两份文本各限 16 MiB。
不支持的输入直接失败。完整原生闭合验收仍使用下面的原始路径。该提交仅供候选联调。

混合程序中，当加减法左端引用另一条加减法且右端为字面量时，编译器在 MM1 中分步证明进借位。
MM0 声明保持不变。混合依赖链仍需单独验证资源上限。

[English](README.md) · [示例](tests/example.o64) · [模板命令](.chrono-harness/USAGE.md)

用 `sh verify.sh` 构建。将[内核](https://github.com/the-omega-institute/omega64mm0)放在同级目录，运行

```sh
target/release/omega64lang-cli tests/example.o64 ../omega64mm0/spec/genesis.mm0 target/example
```

每行一条指令，助记符后跟三个操作数。支持十进制、0x 十六进制和从零编号的前行引用，例如 `$0`。井号开始注释。程序限制 512 KiB 和 4096 条指令。输出目录必须尚不存在，失败时不使用任何残留产物。

编译器一次解析所有节点。输入不可为空。空白、注释、前导零和同值十六进制字面量不影响原生证书。前行引用和同值字面量的接线不同。位宽与定义域按[内核的操作表](https://github.com/the-omega-institute/omega64mm0/blob/beb259655fe3ecd7259184fc938723ee43d8bd7c/spec/judgments.md#primitive-relations)解释，未用参数必须是字面零。越界、非法域或前向引用中止编译。先写同级临时目录，所有产物写完才重命名为请求的新目录。写入失败会尝试清理临时目录。

## 有序轨迹

用 `omega64lang-cli --ordered INPUT genesis.mm0 NEW_DIR` 编译有序规则。第一行是初态，随后每行两个十进制无符号整数，分别表示 K0 的打包增量与分母。按声明顺序逐条输出 hit，首个命中才输出 step 并从第一条重试。全轮都未命中才能停止。溢出、非法规则或用尽全包 4096 行仍无法证明停止都会报错。所有模式在写出前按实际字节合计，超过 48 MiB 拒绝整包。

每 128 次成功转移后另起一段，恰好在边界停机也要保留下一段的失败扫描。每段有 `partN.o64` 和同前缀的五份产物。段首使用字面初态，段内引用本段前行。索引 `trajectory` 每行依次给出零基段号、全局起始行、行数、全局起始步、成功步数、入态、出态与 continue 或 halt。输入 1152 配两条规则 `0 1024` 和 `0 1` 应走 129 步，段间状态为 1。

Verus 检查单次守卫的分支与剩余字节扣减。复验方须从自己的初态和有序规则重建各段源、目标与索引，逐一对照首次命中、失败前缀、边界和最后一轮。单段证明只检查段内给定程序。

## 读取节点

`program.nodes` 按输出顺序每行前十二列，依次为零基序号、从 1 开始的源行号、操作名、结果视图、引用位图、三个原始槽、三个已解析值、结果。只有 `tick` 还按步追加普通余数。以已解析的前两个操作数为初值，每步要求 b>0 且 r=a mod b，然后把 (a,b) 更新为 (b,r)。步数必须与结果相同，最后一个余数必须为零。例如 (55,34) 追加 `21 13 8 5 3 2 1 0`。整数用十进制无符号字，signed64 按补码解释。位图的最低三位依次标明三个槽，置位指向原始序号，未置位为字面量。例如 `transpose $0 0 0` 的位图为 1，第一个槽为 0。序号同步标识 Rust 变量、MM0 和 MM1 行以及原生证书的第 i 条记录。

## 布局和位序

字面量按所在槽解释。引用按生产节点的结果视图检查。下表说明已占用的槽，空槽仍须填写字面零。

| 视图 | 产生与使用 |
| --- | --- |
| matrix64 | pinch、coherence、transpose 对行列矩阵运算，位置为 8G+P。 |
| board64 | plane 和 no11 产生谓词，第 w 位为 1 表示地址 w 成立。count 对两类位板均可计数，meet 只交同类，两个字面量默认产生谓词。 |
| cell6 | cell 和 conj 产生地址 8(G XOR P)+G。shell 与 conj 的引用只接受这种地址。 |
| slots64、prime64 | zoom 与 shadow 输出槽字，供 zoom、eyes、shadow 的首槽使用。step 输出指数槽，供 step 和 hit 使用。 |
| signed64、bool1、word64 | dot、spin、mulq 输出补码分量。hit 输出布尔值。plus、times、minus 和 neg 把这两类或普通字按模字计算。其余数值槽引用普通字，仍须通过范围检查。 |

and、or、xor 的两个引用须同类，移位量引用须为普通字。位运算保留已有位板的布局，其他结果是普通字。用 `plane 63 42 0` 明确构造位置 42 的单点表 4398046511104。用 `cell 2 7 0` 得到地址 42，异或零后不能将其传给 count。

行列字 8G+P 从低到高的六个源位，按目标位置 [0,2,4,1,3,5] 重排为 Morton 字。反向位置为 [0,3,1,4,2,5]。用 and 取位、shl 或 shr 移动、or 合并。保持坐标时 56 变成 42，42 变成 38。直接重读同一个 42 仍为 42。对 cell 地址先取低三位 G，与高三位异或得到 P。[测试](crates/omega64lang-cli/src/main.rs) 对 64 个地址全部走源码入口。语言检查每一步的视图，不推断原始字面量代表的坐标。

§38.25 两条证明的位序由 plane 的掩码和目标决定。使用[科研输入](https://github.com/the-omega-institute/omega64mmX/blob/43c9d12b2af7cff258fe6f255b4e5e7f678b370e/tests/ch38.o64)时，59 行和 74 行必须是同一张单点表，72 行还有 21。

含有其他指令的程序仍生成 `program.o64p`，它是 K1 小端闭合证书，保留原始接线并给出输出变化掩码。将独立给出的源码和目标连同 program.mm0、program.o64p 送入内核的 --closed 入口。MM0、MM1 仍只给出带假设的转换。生成的 program.rs 使用 [machine](bootstrap/machine.o64) 编译出的运算，可用 Rust 2021 单文件编译，不需要内核库。每行输出操作、三个实参和结果，核对时按顺序对照节点表的第 3 和第 9 到 12 列。

## 执行核对

两边共享 K0、源图、Rust 工具链和机器整数语义。参考实现使用打包并行运算和展开的四元数公式。[Rust 测试对照](crates/omega64lang-core/src/execute.rs) 逐槽处理。生成程序使用并行保护位，按基向量的异或下标和方向计算四元数积，先拓宽有符号分量，最后再取模字。除数、溢出和未用实参也参与核对。编译成功只表明可以运行，结果仍需与独立目标逐行比较。

检查输出为每条指令列出有效和拒绝的调用次数，含重复边界。穷举六位平面掩码和值、三位坐标、六位地址、CRT 余数和各自越界一格。逐槽遍历 0 到 1023，并检查未命中和进位同时发生的情形。宽域使用固定位型、移位量 0 到 65、分量索引 0 到 4 和交叉输入。测试区分 i×j 和 j×i，也区分状态字相同的命中和未命中。Verus 在 Rust 对照和审计组件中覆盖数位、行号范围、引用解析、部分域约束、变化掩码、运行时中间位宽和部分结果界。两套运算的全域等价性仍靠差分提供有限证据。Verus 还检查矩阵、谓词与 cell 的部分引用前提以及位运算无法从标量凭空产生位板。语法解析、具体位置对应、引用视图转交与文件发布还依赖外部检查。
