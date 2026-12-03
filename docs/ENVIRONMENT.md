# 环境与工具链

## Lean

| 工程 | 工具链 | 依赖 | 用途 |
| --- | --- | --- | --- |
| lean\lehmer | leanprover/lean4:v4.36.0 | Mathlib v4.36.0 | 主项目 |
| lean\platform-check\formal-conjectures-9097e2f... | leanprover/lean4:v4.33.1 | 上游 FormalConjectures @ 9097e2f90e66d2f6244209cb1c07f7120d17ec53 | 平台证明检查 |
| lean\formal-conjectures\formal-conjectures-main | leanprover/lean4:v4.33.1 | 同上（原样） | statement 来源 |

平台 step 证明必须用 **4.33.1 + 锁定 commit** 验证；4.36 上能过不算数。

## 网络与代理

- git 访问 github.com 需要代理 `http://127.0.0.1:7897`（用法：`git -c http.proxy=...`）。
- npm/pnpm 走 dev-sidecar（端口 31181，`--proxy/--https-proxy`）。
- 证书：`NODE_EXTRA_CA_CERTS` 指向 `~/.dsh/certs/dev-sidecar-root.pem`（已设为用户环境变量）。
- git 的 HOME 可覆盖为 `D:\MathResearch\.git-home`（里面有带代理的 .gitconfig）。

## Windows 注意

- 本机有 `rg`；批量搜索优先用 `rg` / `rg --files`。不要依赖 GNU `grep` 存在。
- `git config --get` 每次读取一个 key；第二个参数是值的正则过滤条件，并非第二个 key。
- 长命令用 `&&`/`;` 连接在部分 shell 下不可靠，尽量单条执行。

## Lean 实战注意

- `decide` 对 `Nat.primeCounting` 极慢：`primeCounting 500 = 95` 约 25 秒，`1000` 约 150 秒；
  需要 π 的证明不要给每个 case 单独 `decide`。
- 大数 `decide` 前要 `set_option maxRecDepth 100000 in`；大区间 `interval_cases` 配
  `set_option maxHeartbeats`。
- `Nat.maxPrimeFac` 的 `decide +kernel` 对 12 位数约 30 秒/个；13 个连用会超过 400 秒，
  改用 `maxPrimeFac_mul` / `maxPrimeFac_pow` / `Prime.maxPrimeFac_eq_self` 分解法。
  Erdős 382 的完整分解证书已编译通过，原始大数直接计算不再是该节点的本地阻塞。
- `catalan` 是 `@[irreducible]`，用 `catalan_eq_centralBinom_div` 重写后再 `decide`。
- lint 只允许 `maxHeartbeats`/`maxRecDepth`/`synthInstance.*` 且必须用 `... in` 形式；
  顶层 `set_option` 和 `exponentiation.threshold` 会被拒。

## 磁盘

- `lean\` 约 17GB（主要是 .lake 构建缓存），`.downloads\` 约 3.9GB 工具链压缩包（可删）。
- 清理原则：只删可重建缓存；文档、源码、凭据不动。
