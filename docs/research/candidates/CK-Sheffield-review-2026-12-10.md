# Corrádi–Kátai 与 Sheffield–Xi 两份材料复核

日期：2026-12-10。用途：记录对两份 pasted research notes 的独立核查。结论只覆盖本文件列出的源码版本与公开证据；不把形式检查、数学同行评审、论文优先权和平台验收混为一谈。

## 1. Corrádi–Kátai / Goldbach 项目

本地 checkout：`D:/MathResearch/repos/binary-goldbach-chowla`，HEAD 与 `origin/main` 同为 `80f12c9614700444488b114d789bd01a12a0d26b`。仓库固定 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；根目录有 `Results.lean` 和 `Audit.lean`。前者导入八个结果，后者对这些目标以及 `New.grh`、`riemannHypothesis` 执行 `#check` / `#print axioms`。

### 数学陈述与形式依赖

- 论文标题是 *A formal proof of the Corrádi–Kátai conjecture under the generalized Riemann hypothesis*。正文 §3、§6 明说全体目标结果的证明使用 GRH，数学阅读口径是 GRH 推出这些界。
- `New.grh` 是随附 GRH 工程内的 Lean 定理，而非新声明的 `axiom`。因此目标声明可以没有 GRH 参数，且 `#print axioms` 只列标准公理 `propext`、`Classical.choice`、`Quot.sound`。这不等于解析输入与 GRH 无关：目标证明确实调用了导入的 `New.grh`。
- 对一个“半平面内无 Dirichlet L 零点”的平台题，论文 §8 明说证明以 `intro _ δ hδ` 引入并忽略该假设，随后使用更强的 GRH 定理。因此 Lean 证明在逻辑上有效（无条件证明 Q 当然推出 P→Q），但它没有展示仅从任务明列的较弱零点假设推导 Q。
- `AllN` 的含义是对所有充分大的整数 N 给出渐近结论，包括奇偶目标；不是“每一个有限 N 都满足极限估计”。README 的总述应按渐近定义解读。

### 公开核验的准确边界

- README 链接的 MIT 页面记载了对 `lsernau/grh-lean` 提交 `72fead102f663d5c7a407964a13dc0cf9d977207` 的核验：Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，readable 与 compact 两版的 build、标准公理输出、模块 kernel replay 和独立检查器记录均列在页面。它也明确说这些是机器接受命题的证据，不是数学家已经阅读并认可论证；GRH 的数学审阅仍在进行。
- 当前 CK 仓库 vendored README 则给出 Lean 4.36.0、Mathlib `fc4f59e...`。我们没有完成这份当前 vendored tree 与 MIT 页面固定 commit 的逐文件哈希比对，也没有在本机重建 CK 全项目。因此不能把 MIT 页面直接表述为已经核验了当前 vendored checkout 的逐字相同源码。它核验的是特定旧版源码和固定工具链。
- 本机 `.lake/packages/mathlib` 没有可用源码/缓存；之前的本地 build 尝试未完成并已中止。D 盘可用空间有限，不应为这次源审阅盲目下载第二套 Mathlib。当前没有本地 CK 全库 build 或公理审计结果。
- 论文附录提到 `KcOmegaTargetMobiusPair`，但在当前本地 `Conjectures/Goldbach/*.lean` 中未找到这个声明名。它可能是挑战语句名、旧版名称或迁移遗漏；应先查精确源版本/statement mapping，再确认状态，不能按该名字声称本地已构建。

### 可借鉴的工程做法

`Results.lean` 把交付声明集中列出；`Audit.lean` 明确打印目标类型和公理；`lake-manifest.json` 与 `lean-toolchain` 锁定环境；论文说明数学命题、Lean 声明、外部贡献与证明依赖边界。这些做法值得我们的审计工作借鉴，但我们已采用不少相似机制；不需要仅为复制工程形式而另开大型项目。

## 2. Sheffield–Xi Conjecture 1

arXiv `2507.14473v1` §1.1 的猜想没有对 `r` 设下界：只要某个有限图实现 `(r,c)`，就猜测存在有限阿贝尔 Cayley 图也实现该对数。REUF2F 的 pinned source 是 `cmu-l3/reuF2F@230023d821dff5f58d18446ce6dab0b588205c9f`。原猜想已由下列在先公开结果推翻，不能作为新的开放候选。

### 在先论文与 Lean 反证

- Haobo Ma、Wenlin Zhang 的 *Refuting Sheffield and Xi's conjecture on abelian Cayley realizations* 已于 2026-11-29 公开；版本 2 DOI：<https://doi.org/10.5281/zenodo.24637600>，来源仓库 <https://github.com/mathesis-papers/sheffield-xi-2025-conjecture-1>。
- 该论文证明正二十面体图实现 `(5,5)`，而任意有限阿贝尔群均不能以对称五元素连接集实现 `c=5`。无界排除用零和三元组、循环轮换与取负对称性，不依赖群阶上界，也不要求连接集生成整个群。
- 在先 Lean 文件 `SheffieldXiConjectureOne.lean` 固定于 `the-omega-institute/trureturing@a2bcc4dad4c757df3fe82b6f2cf7c7c01cfc2ab4`，含完整 `result : ¬ claim`。此 SHA 的 GitHub Actions run `45052403887` 中 `current` job 的 Lean/Scribe affected check 通过。
- Mathesis 汇总的论文 statement 仍标为 `preparing` 且没有 receipt。因而准确口径是“公开 Lean 源码存在且其 GitHub CI 检查通过”；不是“Mathesis 已验收”。我们也没有本机重建这套完整 Lean 工程，亦未独立审计所有传递公理和全部命题桥接。

### 本地独立复核

- `D:/MathResearch/lean/lehmer/SheffieldA4.lean` 的 `SheffieldA4.isTriangleRegular` 用 `decide` 证明 12 点有限图的 `(5,5)` 性质；`SheffieldA4.isTriangleRegular_as_stated` 再用 Mathlib 的 `edgeFinset`/`ncard` 引理证明该具体图满足 pinned REUF2F 语句展开后的谓词体。两条声明均只依赖标准三公理。该文件没有导入 REUF2F 源模块，也没有形式化阿贝尔侧无界排除或完整反证。
- 连接集采用四点置换的 one-line 像列表 `[0,2,3,1]` 等，不是循环记号。Python 脚本独立重建 A4 Cayley 图，检查逆封闭、生成性、12 个顶点、30 条边、每点度数 5、每个邻域 5 条边，并逐边比较 JSON 与 Lean 列表；NetworkX 还确认该图与经典正二十面体图同构。没有新图发现主张。
- 阶 `≤200` 阿贝尔群枚举独立复跑得到 0 个 `(5,5)` 实例。它对全由 involutions 构成的类使用纸面结构排除，其余类才进入枚举；有限枚举无法替代所有有限阿贝尔群的证明。原随机抽样本轮未重跑，也不承担证明作用。
- 早期手稿中对 `|S∩A[2]|=1` 的分类证明存在符号错误。主报告现改为摘要在先论文的已发表证明；原始版本保存于 `work/sheffield-small-r/review-originals-20261210/`，只作历史记录。

### 当前处置

把 Sheffield–Xi 从“新题”清单移除，不重复认领或提交其已知反例。本地 finite witness 已桥接到 REUF2F 语句的展开谓词体。若以后审计在先 Lean 反证，应重点核对其 `Nat.card` 定义与 REUF2F `Fintype` 定义的语义对应、完整依赖与公理闭包，以及能否按固定版本独立复现 CI。继续扩充小群枚举的预期收益很低；优先回到 SNC 主线。

## 3. 本轮验证

- `lake env lean SheffieldA4.lean`：exit 0；`isTriangleRegular` 只依赖标准三公理。
- `python work/sheffield-small-r/abelian_no55.py`：完成阶 `≤200` 搜索，无 `(5,5)` 实例。
- `python work/sheffield-small-r/examples.py`：9 个 `(r,c)` 示例均匹配其命名参数，输入对称且不含单位元；输出固定写入脚本旁的 `examples.json`。
- `python -m py_compile ...`：`a4_check.py`、`abelian_no55.py`、`examples.py` 通过。
- `python work/sheffield-small-r/a4_check.py`：Cayley JSON 与 Lean 图边表一致，图统计与 A4 构造通过。
- `python work/sheffield-small-r/audit_ck.py`：7 项本地源码/论文口径断言全部通过；该脚本是源级核对，不替代 CK 项目 build。

### Finite-witness rebuild and statement bridge

We corrected an earlier scope note: `SheffieldA4.isTriangleRegular_as_stated` does
prove that this concrete graph satisfies the unfolded REUF2F predicate body,
using Mathlib's `edgeFinset`/`ncard` bridge lemmas. It does not import the pinned
REUF2F module, and it does not prove the abelian obstruction.

The copied witness source at
[`verification/sheffield-a4-2026-12-10/SheffieldA4.lean`](../../verification/sheffield-a4-2026-12-10/SheffieldA4.lean)
was rebuilt against Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
It exited 0 in 36.248 seconds; both declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. The runner, compiler log, and
machine-readable receipt are in the adjacent verification directory. The
source SHA-256 is `0270e1b26155de2370a6d74bd535da3418d6df09bdf4fa2b4c167cef8f5d34fa`.
This is not a rebuild of the external full refutation or a platform acceptance.

## Publication and maintenance refresh (2026-12-10)

- The upstream Lean source at `the-omega-institute/trureturing@a2bcc4dad4c757df3fe82b6f2cf7c7c01cfc2ab4` was retrieved through GitHub MCP. Its Git blob `22a9101db8c4afc7395bfeaa7995e87b42354670` matches the saved source byte-for-byte. This establishes source identity only; it is not a local full-project rebuild or a new transitive-axiom audit.
- Our fresh local Lean 4.36 / Mathlib `fc4f59e5…` build of the finite witness and REUF2F predicate-body bridge remains recorded in `docs/verification/sheffield-a4-2026-12-10/report.json`; both declarations compile with standard axioms only.
- The eight tracked Left to Solve PRs were re-read at 10:42–10:46 UTC. All remain open at unchanged heads with zero check runs/statuses; the exact-head snapshot is `docs/platform/pr-maintenance-2026-12-10-1042-1046.json`. The 10:53 UTC public profile still shows 1 verified proof / 8 points / 0 open roots / 0 reviews (`docs/platform/ego-profile-2026-12-10-1053.json`).
- The reviewed files were pushed through GitHub MCP to both `Atlas-did/oma-pending-proofs` and its public mirror `Atlas-did/open-math-pending-proofs`. The initial evidence batches succeeded; the publication-receipt paragraph was subsequently added to this note and pushed to both branches as a follow-up. The two remotes keep separate commit histories. No PR, platform claim, account setting or cookie was changed.
