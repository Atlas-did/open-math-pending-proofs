# notes、results、publish 使用说明

## notes\（按内容导航，文件数随研究更新）

按前缀分五类，找东西先看这张表。

### 研究笔记（md / txt）
- `RESEARCH-LOG.md` — 研究日志（按日期追加，包含平台扫描、证明、审计）
- `LEHMER-SUMMARY.md`、`LEHMER-RESEARCH-NEXT.md`、`LEHMER-LAST-PRIME.md` — Lehmer 线结论与下一步
- `kphi-family.md`、`omega-eight.md`、`REVIEW-KPHI.md` — KPhi 族、ω≥8、审稿记录
- `PLATFORM-STATUS.md`、`PLATFORM-LEAF-TRIAGE.md`、`PLATFORM-SCOUT-2026-12-02.md`、`PUBLICATION-2026-12-02.md` — 平台状态、叶子分诊、侦察、发布记录
- `positioning.md`、`lean-tips.md` — 定位与 Lean 技巧

### 问题 brief（`*-brief.txt`）
每个候选问题的精简说明：来源、目标、已知进展、卡点。例：`MO181683...` 已归档到
`repos/mo-181683-proof/notes/`；其余 brief 留在本目录按名字检索。

### 平台数据（`*.json`）
- `known-unsolved-*.json` — 平台未解步骤快照（全字段、数论、分页）
- `platform-*.json` — 平台提交/拒绝/元数据审计
- `desk-*.json` — desk 领取记录与租约
- `totient-*.json`、`recurrence-open-candidates.json`、`cand-*.json`、`opens-*.json` — 候选池快照
- `data\a234429-witness.json`、`data\a361930-witness.json` — 本轮证明用的见证素数表（新）

### 脚本（`*.py` / `.ps1` / `.sh`）
- 平台：`build-platform-shortlist.py`、`inspect_platform_submission.py`、`audit_named_open_prs.py`、`create_pr_branch.py`、`sync_fork_*.py`、`submit_mo181683_cli.py`、`verify_pr_remote_state.py`
- 缺陷证明：`generate-defect-certificates.py`、`prepare-defect-patch.py`、`assemble-defect-proof.py`、`check-defect.sh`
- 平面图探索：`explore-plane-*.py`
- 导出：`export-*.ps1`

### 子目录
- `references\` — 参考材料
- `checker-bin\` — 校验工具二进制
- `defect-patch-check\` — 缺陷补丁检查中间产物
- `__pycache__\` — Python 缓存（可删）

## results\（64 项）

- `lehmer_*.lean`、`kphi_*.lean`、`mersenne_wieferich.lean` — 定理文件的独立副本（自包含导出）
- `README-*.md` — 每份结果的说明（small-omega、five、four、three、extension、obstructions、residue-three、A212496、step-scan）
- `*.log` — 审计/编译日志（axioms、构筑、模块化审计）
- `defect-*.log/json`、`platform-*.json` — mo-181683 与平台判据
- `a212496_finite_range.lean`、`a253187_finite_range.lean` — 有限范围验证文件
- `mo-181683.R2.H1.patch` — 缺陷证明补丁

## publish\lehmer-small-omega

对外发布包：`README.md`、`RELEASE-NOTES.md`、`AUDIT.md`、`lakefile.toml`、`lean-toolchain`，
以及 Lehmer2..5、LehmerSmallOmega、OmegaSeven(+Audit)、KPhi、KPhiSmallOmega、Structure 共 14 个源文件。

## 约定

- 新增数据快照放 `notes\data\`；新增分析脚本放 `notes\`；新的验证日志放 `results\`。
- 大文件（`fc-platform-pinned.zip`）只作离线备份，不要重复解压。
- `.downloads\` 是 Lean 工具链压缩包，约 3.9GB，可删。
