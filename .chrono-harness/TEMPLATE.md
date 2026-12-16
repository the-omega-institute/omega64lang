# Using the repository template

[简体中文](TEMPLATE.zh-CN.md)

Run `mise trust` and `mise run harness-setup` at the repository root. New repositories created from `main` install the exact stable releases recorded in `.chrono-harness/installer/request.json`. The template's `dev` branch uses previews. If you select a channel such as `stable`, setup resolves its newest public release. Setup verifies the SHA-256 of each download for your platform. Rust and Verus use the paired versions in the recipe. See `.chrono-harness/state/tool-selection/versions.toml` for the installed versions and digests. If a GitHub page cannot be read, setup reports the error and preserves the last successful selection.

The first setup uses Git, mise and system commands. It identifies the GitHub repository and default branch from origin, verifies `chrono-host-bootstrap` and runs `prepare-template`. If that tool is disabled, setup installs a verified temporary copy from the recipe and removes it afterwards.

<a id="language"></a>

## Project language

The GitHub template opens in English. Read the [Chinese guide](TEMPLATE.zh-CN.md) at any time. After the first setup, commit your host configuration. In a clean working tree, switch the generated working guide, inherited rules and GitHub forms with:

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml -d language=zh-CN
mise run harness-setup
```

Use `-d language=en` to switch back. Commit the generated files and answers together. Future updates read the saved language. Text you write for your project stays in the language you wrote it in.

<a id="tool-versions"></a>

## Save tool versions

To use preview versions by default, follow stable releases of `chrono-pr` and pin `chrono-diagnostics`, run:

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: \
  --answers-file .chrono-harness/template-answers.yml \
  -d tool_install_channels=preview \
  -d 'tool_versions={"chrono-pr":"stable","chrono-diagnostics":"v0.1.0"}'
mise run harness-setup
```

Commit the answers and generated files for other checkouts and CI. Each selected command accepts `stable`, `preview` or an exact release tag. A default of `pinned` uses the [fixed recipe](../.config/mise/conf.d/chrono-harness.toml). For a single install, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`, substituting `stable` or an exact tag as needed. All selected tools must have a matching release. Run setup without the override to restore the saved policy. See installed versions with `mise current`. To disable a tool, set e.g. `disable_tools = ["http:chrono-cache"]` in mise's `[settings]` and run setup again.

## Rules, pull requests and local reports

Select upstream rules by ID in `.chrono-harness/rules.json`. Read them and the host additions in [CLAUDE.md](../CLAUDE.md). Use `mise exec -- chrono-pr pr-reminders` for local reminders and `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` to query GitHub. The repository and default branch come from origin and the platform event or remote HEAD. Configure required checks and deadlines in `.chrono-harness/pr-policy.json`.

Create a GitHub issue to use the roadmap. The milestone workflow follows the default branch. Set a version in `.chrono-harness/release.json` to group issues by release.

If your project uses the runner to retain local reports, run the same Copier update with `-d local_check_retention=true`, run setup and commit the generated retention policy. To expire a successful full report, add e.g. `-d 'expire_local_check_slots=[".chrono-harness/state/collection/check.json"]'` with the registered report path. The default list is empty. Copy reports you need to keep to durable storage within the configured window.

<a id="project-files"></a>

## Register project files

[config.json](config.json) selects [FILEMAP.json](FILEMAP.json) in `registries.filemap`. Paths are relative to the repository root. Commit registrations alongside their files.

1. Add the path, owner, surface, cost and edges to `files`. Use `unmeasured` for unknown costs. A `test-execution` edge points to the test that covers the file.
2. Register the test's command, implementation language, owner and target project or script in [projects.json](projects.json). Put the operation IDs in the FILEMAP execution plan. For example, `test:rust-proof-policy-tests` runs the installed registration judge on the effective project and FILEMAP declarations.
3. For proved programs, list the proof root and its operation in `verification.roots`. Use the README registration as an example for documentation.

Run `mise exec -- chrono-harness check` from the repository root. GitHub checks the PR merge commit or the push event's before and after commits. Check reports name missing file registrations.

### Installation CI

The dedicated green-template acceptance repository verifies installation on Ubuntu and macOS. Existing hosts that adopted the template installation workflow can remove it and its required setup check from their PR policy and branch protection. [Installation acceptance](https://github.com/chrono-harness/chrono-harness-green-dependency-acceptance)

To see which tests two registered commits select:

```bash
set -o pipefail
jq -n --arg base "$(git rev-parse HEAD^1)" --arg candidate "$(git rev-parse HEAD)" \
  '{config: ".chrono-harness/config.json", base: $base, candidate: $candidate}' | \
  mise exec -- chrono-judge-filemap endpoint-tests
```

Read the `tests` list and resolve each `level: error` in `findings`. The [verification guide](verification/README.md) records the setup files and their consumers.

<a id="rust-verus"></a>

## Verify a Rust project with Verus

The template enables the Copier option `rust_contracts`. On changes to the project and source registries, the normal check calls the installed registration judge with `rust-contracts .chrono-harness/config.json` to check all registered production units. This includes Rust files used by mixed-language projects and scripts. You can inspect the effective file registry with `mise exec -- chrono-judge-registration filemap .chrono-harness/FILEMAP.json`.

1. Choose a result and boundary behavior in your product specification. Write those postconditions on the production function that makes the decision, in a `verus! { ... }` block or with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`. For a function that only performs external I/O or translates a protocol, document the concrete boundary directly above its declaration with `// verus-boundary <sha256> <reason>`. The diagnostic gives the token digest. Check the function's behavior again if the digest changes.
2. Declare a Verus action on the owning unit with `--no-cheating`, `--no-external-by-default`, the whole proof root and the compiler output contract. In FILEMAP give its production sources the `product` surface, the owning unit or runtime-input edge, and the corresponding `verification.roots`. Schedule every root in the unit's test plan.
3. Add an action on that unit with tool `chrono-judge-registration` and argv `["rust-contracts", ".chrono-harness/config.json", "UNIT"]`, substituting its real ID. Schedule this action in the owning test plan and connect each production source to the plan with a test-execution edge. Connect new registry fragments to the template's existing `test:rust-proof-policy-tests` plan so registry changes check the whole host.
4. Commit your candidate and run `mise exec -- chrono-harness check`. A missing contract reports the file, line and function. A missing proof operation names the unit and root. Read the Verus output and compiler source binding to verify the postcondition. Exercise real I/O behavior at its boundary.

The template maintainers verify the setup generator and its installed shell and mise projections on a fixed template revision in the dedicated two-platform acceptance job. [Template maintenance verification](verification/README.md)

<a id="dependency-updates"></a>

## Dependency updates

The template checks GitHub Actions daily against the repository's default branch. Enable **Allow auto-merge** on GitHub and require the PR checks for that branch to merge green Dependabot updates automatically.

After committing the first setup, supply a YAML data file with a `dependabot_updates` list using native v2 fields such as `package-ecosystem`, `directory` or `directories` and `schedule`. To check weekly, set `schedule.interval` to `weekly`. Apply the complete list with:

```sh
uvx --from copier==9.19.1 copier update --defaults --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --data-file updates.yml
```

Set `dependabot_auto_merge: false` to merge dependency PRs manually, or `dependabot_updates: []` to disable scheduled updates. Review the generated Dependabot configuration, auto-merge workflow and template answers together. GitHub manages security updates in repository settings.
