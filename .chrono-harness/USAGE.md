# Project tool guide

Find components, repositories and examples in the [Chrono Harness project index](https://github.com/chrono-harness/chrono-harness-main).

Setup binds the repository and default branch from origin. Selected components: `cache`, `ci`, `diagnostics`, `distribution`, `harness`, `host-bootstrap`, `host-release`, `inputs`, `instructions`, `judge-ci`, `judge-cost`, `judge-filemap`, `judge-mixed`, `judge-projects`, `registration`, `judge-routes`, `judge-workflow`, `pr`, `test-git`, `worktree`, `verus`.

[Contribution guidelines](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)


On first checkout, run `mise trust` and `mise run harness-setup`. The default installation policy is `stable`. The [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) lists the fixed versions. Set individual commands to stable, preview or an exact tag in the Copier answer `tool_versions`. To override the selection once, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. You can also use `stable` or an exact `v` tag. Run setup without the override to restore your saved choices. CI uses the same settings via `sh .chrono-harness/install-tools.sh` on branches, tags and detached commits.



When setup needs GitHub release metadata, it uses the supplied CI credentials or your existing `gh` login for github.com. Check it with `gh auth status --hostname github.com`. Without credentials, public queries share GitHub's anonymous rate limit. Keep tokens out of template answers and version files.


Refresh the root guide with `mise run harness-setup`. In `.chrono-harness/rules.json`, select `all` with optional `exclude`, `only` with `include`, or `off` to disable inheritance.






Run `mise exec -- chrono-pr pr-reminders` to see local reminders and `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` to query GitHub.



To change language in a clean checkout, run the command below and select English or Simplified Chinese. Commit the generated files and answers together.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

<a id="rust-verus"></a>
<a id="保存各工具的版本选择"></a>
<a id="添加业务文件"></a>
<a id="依赖更新"></a>

[Template setup, file registration, Verus and dependency updates](TEMPLATE.md) · [简体中文](TEMPLATE.zh-CN.md)
