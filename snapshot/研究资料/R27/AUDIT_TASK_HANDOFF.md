# A177356 · H1 第 27 轮：Python 精确核算与 Lean 4.33.1 公理审计交接任务书

本任务书用于独立执行并完成 `研究资料/R27/` 下 4 个新 Lean 4.33.1 模块的干净编译、55 条公开定理的公理依赖审计，以及 Python 精确整数核算脚本的运行与日志固化。

## 1. 目录与待审计文件清单

工作区根目录：`.`
本轮目录：`.\研究资料\R27`

待审计与核验的文件：
1. `研究资料/R27/H1PrefixCount.lean` — 主线 A：可延续前缀重数 `Mh`、生成函数窗口和等价、单调性与 §04 等价定理（**18 条公开 `theorem`，前序构建已确认 0 警告通过**）。
2. `研究资料/R27/H1MirrorCohort.lean` — R5 镜像破裂三歧、模 8 前驱限制、稀疏观测集 $\mathcal{K}_N$ 五剩余类归约与固定队列 $\mathcal{D}_{N,j}$ 基数严格缩减（**12 条公开 `theorem`，前序构建已确认 0 警告通过**）。
3. `研究资料/R27/H1Balance.lean` — 主线 B：$M_h = 2^q + [X^{2^h r}]P_{T,h}$ 精确闭式与中心符号平衡动力系统 $B(m)=(m+2)-2z(m)$（**16 条公开 `theorem`，刚完成最后一轮策略微调，待编译确认**）。
4. `研究资料/R27/H1ThirdLock.lean` — $1/3$ 轨道永久避开 $[0,1]$ 的奇偶—模 3 锁与第 233/235 层双前缀分裂对照（**9 条公开 `theorem`，刚完成 `run3_add` 分段优化，待编译确认**）。
5. `研究资料/R27/r27_diagnostics.py` — 精确大整数 Python 交叉验证脚本（输出 `r27_results.json`）。
6. `研究资料/R27/verify.py` — 一键静态卫生检查 + 从零干净编译（自动拓扑构建 `release_bundle/lean` 所需 30 个前置模块及本轮 4 个新模块）+ `#print axioms` 审计 + Python 精确核算，生成 `verification.log`。

## 2. 严格边界与审计红线（必须遵守）

1. **严禁修改 `release_bundle/` 目录下的任何文件**（保持已发布版本的 SHA-256 校验完整性）。
2. **工具链要求**：Lean `4.33.1`（仅限标准库 `Std`，无 Mathlib；本机路径为 `%USERPROFILE%\.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe`）与 Python `3.9+`。
3. **静态源码卫生红线**：所有 `研究资料/R27/H1*.lean` 中**严禁**出现 `sorry`、`admit`、`axiom`、`native_decide`，且源码内不得保留行首 `#check`、`#eval`、`#print` 调试指令。
4. **编译与公理审计红线**：
   - 在全新临时目录中按拓扑顺序从零编译全部依赖闭包（30 个前置模块 + 4 个 R27 模块），要求返回码为 `0`、**零编译警告（0 warnings）**、**零模块标准输出（0 stdout）**。
   - 对 4 个 R27 模块中的**全部公开 `theorem`**（当前共 55 条）集中执行 `#print axioms`，每条定理允许依赖的公理必须严格为 `{propext, Classical.choice, Quot.sound}` 的子集。

## 3. 执行步骤

### 第一步：一键运行完整编译、公理审计与 Python 核算

在工作区根目录 `.` 下执行：

```powershell
python 研究资料\R27\verify.py
```

（若先单独快速测试 Lean 编译与公理审计，可执行 `python 研究资料\R27\verify.py --lean-only`；若在修复细节时希望复用临时编译缓存加速迭代，可使用 `--cache-dir <临时目录>`，但**最终交付必须以不带缓存参数的干净从零运行 `python 研究资料\R27\verify.py` 输出为准**。）

### 第二步：可能需要的微调提示（仅在 `H1Balance.lean` 或 `H1ThirdLock.lean` 报局部策略错误时）

`H1MirrorCohort.lean` 与 `H1PrefixCount.lean` 已在 Lean 4.33.1 下零警告编译通过；`H1Balance.lean` 与 `H1ThirdLock.lean` 刚完成修复尚未跑完最后一轮编译。若其中个别行出现编译提示（例如 `unusedSimpArgs`、`No goals to be solved` 或 `omega`/`grind` 需先 `unfold`/`dsimp` 局部绑定），请**在不改变任何公开定理数学陈述与强度的前提下**仅修复对应局部证明策略，直至干净通过。

### 第三步：验收交付标准

1. `python 研究资料\R27\verify.py` 完整无缓存运行退出码为 `0`，末尾输出：
   `RESULT: PASS (4/4 clean R27 modules, 0 warnings, 55/55 axiom checks, ...)`（若微调过程中新增了私有辅助定理不影响计数；请勿删减公开定理）。
2. 生成并保留最新的 `研究资料/R27/verification.log` 与 `研究资料/R27/r27_results.json`。
3. 用 `git status`（或校验 `release_bundle/SHA256SUMS.txt`）确认 `release_bundle/` 未被修改，并向用户汇报编译耗时、55 条公开定理公理审计摘要及 Python 核算结果。
