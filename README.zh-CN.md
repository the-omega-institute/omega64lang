# Omega64lang

[English](README.md) · [示例](tests/example.o64) · [模板命令](.chrono-harness/USAGE.md)

用 `sh verify.sh` 构建。将[内核](https://github.com/the-omega-institute/omega64mm0)放在同级目录，运行

```sh
target/release/omega64lang-cli tests/example.o64 ../omega64mm0/spec/genesis.mm0 target/example
```

每行一条指令，助记符后跟三个操作数。支持十进制、0x 十六进制和从零编号的前行引用，例如 `$0`。井号开始注释。程序限制 512 KiB 和 4096 条指令。输出目录必须尚不存在，失败时不使用任何残留产物。

编译器先用固定版本的内核求值。生成的 Rust 调用同一库并保留数据依赖。MM0、MM1 和原生证书记录解析后的输入与转换。Verus 检查数位累积和变化掩码。行解析与文件生成靠测试和[科研仓](https://github.com/the-omega-institute/omega64mmX)的独立目标对照。
