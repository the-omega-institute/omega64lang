# Omega64lang

[English](README.md) · [示例](tests/example.o64) · [模板命令](.chrono-harness/USAGE.md)

用 `sh verify.sh` 构建。将[内核](https://github.com/the-omega-institute/omega64mm0)放在同级目录，运行

```sh
target/release/omega64lang-cli tests/example.o64 ../omega64mm0/spec/genesis.mm0 target/example
```

每行一条指令，助记符后跟三个操作数。支持十进制、0x 十六进制和从零编号的前行引用，例如 `$0`。井号开始注释。程序限制 512 KiB 和 4096 条指令。输出目录必须尚不存在，失败时不使用任何残留产物。

编译器一次解析所有节点。输入不可为空。空白、注释、前导零和同值十六进制字面量不影响原生证书。前行引用和同值字面量的接线不同。位宽与定义域按[内核的操作表](https://github.com/the-omega-institute/omega64mm0/blob/26b2a574c333c776a60af796955f7d7079e31cdb/spec/judgments.md#L80)解释，未用参数必须是字面零。越界、非法域或前向引用中止编译。先写同级临时目录，五份产物写完才重命名为请求的新目录。写入失败会尝试清理临时目录。

## 读取节点

`program.nodes` 按输出顺序每行十二列，依次为零基序号、从 1 开始的源行号、操作名、结果视图、引用位图、三个原始槽、三个已解析值、结果。整数用十进制无符号字，signed64 按补码解释。位图的最低三位依次标明三个槽，置位指向原始序号，未置位为字面量。例如 `transpose $0 0 0` 的位图为 1，第一个槽为 0。序号同步标识 Rust 变量、MM0 和 MM1 行以及原生证书的第 i 条记录。

cell6 是六位胞元地址，board64 的第 w 位表示地址 w 是否成立。地址 42 与单点表 4398046511104 不能混用。shell 和 conj 的引用必须来自 cell 或 conj。Morton 交织和高低块的对应关系由调用者显式给出，编译器不自动转换。§38.25 两条证明的位序由 plane 的掩码和目标决定。使用[科研输入](https://github.com/the-omega-institute/omega64mmX/blob/43c9d12b2af7cff258fe6f255b4e5e7f678b370e/tests/ch38.o64)时，59 行和 74 行必须是同一张单点表，72 行还有 21。

`program.o64p` 为 K1 小端闭合证书，保留原始接线并给出输出变化掩码。将独立给出的源码和目标连同 program.mm0、program.o64p 送入内核的 --closed 入口。MM0、MM1 仍只给出带假设的转换。编译器和生成的 Rust 仍调用同一固定求值库。Verus 覆盖数位、行号范围、引用解析、部分域约束和变化掩码。语法解析、具体位置对应、视图分类与文件发布还依赖外部检查。
