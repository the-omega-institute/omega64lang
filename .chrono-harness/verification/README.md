# 绿色模板首次设置登记

绿色模板新仓的维护者执行 `mise run harness-setup`。通用安装器由 Copier 生成。模板自己的任务调用同一次安装所选的 bootstrap，完成当前 origin 的仓库绑定，并处理宿主选用的检查保留策略。

| 路径 | 负责方与输入 | 使用方与操作 | 成本 |
| --- | --- | --- | --- |
| `template_setup.rs` | 绿色模板。此整 crate 包含生产判定、独立边界预期及投影器 | `check.sh` 证明及编译，投影供正常首次设置执行 | 未测 |
| `../setup.sh`、`setup_io.rs` | 绿色模板。启动器转交同一平台 Rust 程序；它读取 mise 设置、配置与实际工具文件，也接收 CI 的固定安装 Action 输出 | `harness-setup` 和 Harness setup 工作流执行 `prepare-template` 并处理可选的宿主保留脚本 | CI 增加一次已安装程序的摘要核对 |
| `../../.config/mise/conf.d/template-bootstrap.toml` | 绿色模板。从同一根投影，读取 mise 平台及安装器选择回执或固定配方 | mise 注册 `harness-setup` 并提供实际平台摘要 | 未测 |
| `../check-template-host.sh`、`host/{linux,darwin}/template-host`、`host_io.rs` | 绿色模板。启动器选择平台程序，Rust 读取首次设置后的链接、mise 工具请求和 PR 配置 | Harness setup 工作流在真实模板仓与派生仓核对当前 GitHub 宿主并读取提醒 | 未测 |
| `../ci/bootstrap.sh`、`host/{linux,darwin}/ci-bootstrap`、`ci_bootstrap.rs`、`ci_bootstrap_io.rs` | 绿色模板。Rust 读取平台配置、standalone profile、mise 已安装项及目标路径类型 | 工作流无参安装全部登记工具。本地 `--installed` 链接已选项，按实际链接结果调用生成器 | 两个平台程序随模板检出，各自运行时无需编译 |
| `../install-tools.sh`、`../installer/request.json`、`../installer/fetch.sh` | Copier 维护两个平台的下载地址、SHA-256 和 21 项工具清单。Distribution 发行提供 Rust 安装器 | `harness-setup` 下载并校验当前平台的安装器，安装工具后写入选版收据 | 每次运行下载一次安装器 |
| `../../.config/mise/conf.d/chrono-harness.toml` 与 `../../.config/mise/conf.d/selected-chrono-harness.toml` | 固定工具、摘要及 Copier 投影的动态覆盖 | mise 安装工具，`template-bootstrap.toml` 读取对应平台摘要 | 未测 |
| `check.sh`、`proof_driver.rs`、`proof_io.rs` | 绿色模板。启动器选择模板自带的平台程序，Rust 调度固定工具、证明根及三份跟踪的投影 | 专用验收仓的 Harness setup 作业在实际首次设置与宿主绑定检查成功后，执行整 crate 证明及逐字比较 | 未测 |
| `link-observer/Cargo.toml`、`Cargo.lock` 和 `src/main.rs` | 绿色模板。固定 Rust 构建输入并读取 Linux 的 Verus 登记和证明参数 | 专用验收仓用 `check.sh --observe-linux DIR` 启动观察器并生成报告 | 未测 |
| `link-observer/src/trace.rs`、`files.rs`、`process.rs`、`origin.rs` | 绿色模板。处理 strace、依赖文件、逐跳路径、子进程原件和编译器来源查询 | 观察器写出相同名称的 trace、依赖文件、stdout、stderr、退出状态及报告 | 未测 |
| `link-observer/src/policy.rs`、`tests.rs` | 绿色模板。生产代码与 Verus 共用转义字节解码和选择规则，Rust 测试模拟外部程序 | `template_setup.rs` 验证同源函数，Ubuntu 验收先运行 Rust 契约测试再采集 | 未测 |
| [专用仓验收工作流](https://github.com/chrono-harness/chrono-harness-green-dependency-acceptance/blob/dev/.github/workflows/check.yml) | 绿色模板专用验收仓。固定模板提交、GitHub origin 和默认分支 | 执行两平台首次设置，在 Ubuntu 上采集证明链接输入 | 未测 |

模板检出完成 `mise run harness-setup` 后，用 `sh .chrono-harness/verification/check.sh` 运行首次设置的证明和投影核对。证明根在编译时读入检出中的三份投影，投影器将这些字节与新生成的文件逐一比较。修改证明定义后给该命令加 `--write` 刷新三份投影。证明使用固定配方中的 Verus `0.2026.12.06.d8ac11a`、同发行 vstd 与 Rust `1.100.1`，参数为 `--no-cheating --no-external-by-default --compile --edition=2021`，证明根为 `template_setup.rs`。运行输出由 Verus 和比较命令直接提供。临时编译物由命令退出时清理。

专用验收仓的 Ubuntu 作业在同一次证明编译中请求链接依赖文件，并用镜像提供的 strace 记录进程执行和 Rust 编译器库的实际打开路径。`observation.json` 保存经检出核对的模板提交、工具链、目标、各文件的原路径、逐跳符号链接、摘要和长度。作业在 `chrono-setup-linux-link` 制品中保留原始 trace、依赖文件、命令、退出状态和 stdout／stderr 一天，供 #151 核对 Linux 输入。报告的 `observer.version` 与 `observer.executable` 记录正在运行的 Rust 观察器。旧报告的 `python` 字段记录其解释器。观测失败会使该步骤失败，并保留已有输出。维护者可直接运行无参数的 `check.sh` 核对投影。

工作流使用安装 Action 的可执行文件和配方路径运行 `sh .chrono-harness/setup.sh "$platform" "$BOOTSTRAP" "$BOOTSTRAP_PIN"`。本地任务只传入平台。脚本在执行前核对实际二进制的 SHA-256。

mise 提供平台、禁用工具的引号列表、安装路径与固定配置。动态回执由安装器按 Linux、macOS 顺序写入。平台合同为 Linux x64 和 macOS arm64。系统 SHA-256 工具报告文件摘要，`cmp` 比较含前缀及换行的完整值。执行期间 mise 位置的可执行文件需保持稳定，临时可执行文件位于本次私有目录。Rust 设置入口传递系统命令、mise、`prepare-template` 以及保留策略脚本的实际失败。成功后的宿主输出与失败时未绑定仓库，由运行真实入口的绿仓验收。

工作流在检出根运行 `sh .chrono-harness/check-template-host.sh "$GITHUB_REPOSITORY" "$HOST_BRANCH" "$CHRONO_PR"`。前两个参数来自当前 GitHub 事件，第三个是按工作流固定 Action 核对 SHA-256 后的程序路径。系统 `readlink -n` 返回链接的目标字节，命令替换使用后缀保留目标内的末尾换行。mise 的 `ls --current --json http:chrono-pr` 返回有效配置所请求的版本，包含已选但缺失的版本，关闭或未选装时返回空数组。jq 解码数组和宿主配置，并用同一种紧凑 JSON 编码比较仓库与分支。固定 Verus 在上述编译参数中加入 `--cfg template_host`，从同一证明根构建两个平台的宿主检查程序。Rust 比较实际链接、选装结果和宿主绑定字节。链接或宿主绑定不符时退出 1。成功时退出 0。读取选择、定位工具、解析 JSON 或读取提醒失败时，保留对应命令的诊断及退出值。派生仓的两个启动器使用随源码分发的平台可执行文件。模板维护者在专用验收仓对固定模板提交运行安装与证明。

分发登记将两个平台程序列为产品。生成设置入口和宿主检查的证明策略在 `template_setup.rs`。随证明根一起编译的 `setup_io.rs` 执行 mise 读取、固定程序的摘要判定及其后的准备、可选保留和清理。构建时以 `--cfg template_host` 选择这条实际运行路径，原参数和子进程行为通过两平台实测。

发布人先核对稳定 PR 最后一个提交的项目检查与来源制品。合并后核对该提交所在的 main 推送检查成功，再在落地提交上发布正式标签。专用仓输入标签解析出的完整提交，Linux 观测器从实际检出读取 HEAD 并核对请求；本地运行时直接读取当前检出。


CI 启动器随同模板交付，以便从尚未安装 mise 的干净宿主运行。它将原脚本路径和参数交给本机程序。Rust 保留固定 mise 的下载、SHA-256 校验、工具链接的声明顺序和错误退出。独立运行时只要已链接 `chrono-ci` 和 `chrono-harness`，本地 `--installed` 就会通过该链接生成工作流。Verus 的 `--cfg template_ci_bootstrap` 从同一证明根构建 Linux x86-64 和 macOS arm64 原生程序，验证平台、模式、工具名、已有目标保护、选装和生成条件。下载、命令退出及真实文件变化通过原启动器和两平台程序对照。


证明驱动随已有两平台 `template-host` 分发，从 `sh .chrono-harness/verification/check.sh` 进入。Verus 验证模式、首个操作、失败停止及后续操作顺序。无参模式先证明再比较，`--write` 按 setup、mise、宿主检查的顺序写入，`--observe-linux DIR` 在 Cargo test 和 build 成功后交给链接观察器。三个模式都使用同一私有目录并在退出时清理。Ubuntu 和 macOS 的原命令回放核对参数、工作目录、输出流、退出码、清理与中途失败留下的投影。
