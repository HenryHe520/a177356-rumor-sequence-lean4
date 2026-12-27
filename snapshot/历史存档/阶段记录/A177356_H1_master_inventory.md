# A177356 H1 研究成果总台账与 Lean 4 形式化资产清单

> **整理日期**：2026-12-16  
> **工作目录**：`.`  
> **总状态**：**H1（任意合法初值必归零）仍为开放问题，尚未被完全证明**。但项目已在四个核心数学方向产出系统性、可独立发表的原创定理与零 Mathlib 的 Lean 4.33.1 机器验证资产。

---

## 1. 证据分级标准与核心体量总览

为确保后续预印本撰写与外部审查的绝对严谨性，本文档与后续论文严格执行五级证据标签：

- **`[Lean 已验证]`**：已在 Lean 4.33.1（仅依赖 `Std`，零 Mathlib）中通过编译；除明确标注的 4 个最新在研模块外，全部通过干净目录重建与 `#print axioms` 审计，仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（或其子集），无 `sorry`、`admit`、`native_decide` 或自定义 `axiom`。
- **`[纸笔证明]`**：已完成完整数学证明（包括实数对数估计、Vitali 覆盖、渐近极限、Cantor 集构造、无平方因子分母 $p$-进分析等），但尚未全部形式化入 Lean。
- **`[有限实验]`**：由 Python 精确整数/`Fraction` 脚本在有限范围内验证的数值事实，不可表述为一般性定理。
- **`[文献已有]`**：来自既有公开论文、预印本或代码仓库的结论。
- **`[猜想/开放]`**：尚未证明的猜想或待攻克瓶颈。

### 1.1 Lean 4 代码库精确盘点（2026-12-16 实盘扫描）

| 指标 | 全库（49 模块） | 已完成 `verification_local` 审计（45 模块） | 最新在研未审计（4 模块） |
|---|---:|---:|---:|
| `.lean` 源文件数 | **49** | **45** | **4**（`H1Rounding`–`H1BinaryCost`） |
| 总代码行数 | **13,169** | **12,668** | **501** |
| 公开 `theorem` 数 | **375** | **351** | **24** |
| `private theorem` 数 | **171** | **167** | **4** |
| 已有编译 `.olean` | **49 / 49** | **45 / 45** | **4 / 4** |
| `sorry` / `admit` / `native_decide` / 自定义 `axiom` | **0** | **0** | **0** |
| 编译警告（`rebuild.log`） | — | **0** | 待全量重建确认 |
| 调试语句 `#check` | **6**（仅 `H1BinaryCost.lean` L138–L143） | **0** | **6** |

> **关键发现**：`verification_local/Audit.log` 已对前 45 个模块的全部 **351 条公开定理**完成公理审查（包括独立反例模块 `H1CoalesceCounterexample` 与 $b=3$ 旁支模块 `H1TripleLag`），零警告、零非标准公理。唯一尚未纳入审计且含调试 `#check` 的是最新 4 个文件：`H1Rounding.lean`、`H1Distinct.lean`、`H1Cutoff.lean`、`H1BinaryCost.lean`。

---

## 2. 全部 49 个 Lean 4 模块完整台账与分类

### 2.1 模块角色分类总览

1. **A 类 · 论文核心定理与终点模块（18 个）**：直接承载论文五大主定理（A–E）及核心等价归约的模块。
2. **B 类 · 基础干线与中间依赖模块（24 个）**：构建基础动力学、仿射词微积分、退出图、2-进树和早期复杂度下界（如 `H1Dyadic`、`H1Complexity`/`H1Slope`/`H1Entropy` 虽在最终强度上被 `H1SmallResidue`、`H1Half`/`H1Strict` 超越，但仍处于 `import` 依赖链中）。
3. **C 类 · 独立障碍与旁支叶模块（3 个）**：`H1CoalesceCounterexample`（$q=49$ 反例，独立根）、`H1TripleLag`（$b=3$ 旁支）、`H1Six`（窗口 6 次返回叶节点）。
4. **D 类 · 最新在研待收口模块（4 个）**：`H1Rounding`、`H1Distinct`、`H1Cutoff`、`H1BinaryCost`（已编译，待清 `#check` 与全量审计）。

### 2.2 全量 49 模块明细表（按逻辑依赖分层排列）

| # | 模块名 | 类别 | 行数 | 公开/私有定理 | 直接依赖 (`import`) | 审计状态 | 核心数学内容 |
|---:|---|---|---:|---:|---|---|---|
| 1 | `H1Core.lean` | B | 591 | 28 / 0 | `Std` | `verification_local` 通过 | 轨道定义 `run`、基本停机/汇合引理、奇偶层归约与边界配对 |
| 2 | `H1Window.lean` | B | 145 | 9 / 0 | `H1Core` | `verification_local` 通过 | 窄窗口动力学、`h1_iff_narrow` 等价归约 |
| 3 | `H1Return.lean` | B | 118 | 5 / 0 | `H1Window` | `verification_local` 通过 | 三步返回表征、`h1_iff_window_R` |
| 4 | `H1Block.lean` | B | 84 | 6 / 0 | `H1Return` | `verification_local` 通过 | 块间距与秩下降、`h1_iff_exit` |
| 5 | `H1Four.lean` | B | 234 | 11 / 0 | `H1Block` | `verification_local` 通过 | 4 步分支、仿射词公式 `wfollow_affine`、`ew_zero_dvd` |
| 6 | `H1Bits.lean` | B | 51 | 3 / 0 | `H1Four` | `verification_local` 通过 | 商位序列 `bits` 的单步与仿射恒等式 `run_affine` |
| 7 | `H1Dyadic.lean` | B | 595 | 24 / 0 | `H1Bits` | `verification_local` 通过 | 词权重 `Cw`/`Dw` 基本性质、首版二进匹配上界（已被 `H1SmallResidue` 加强） |
| 8 | `H1Sharp.lean` | A | 161 | 5 / 0 | `H1Dyadic` | `verification_local` 通过 | 二进构造与渐近逼近系数 2 的精确性证明 (`approach_two`, `stronger_bound_fails`) |
| 9 | `H1MatchBounds.lean` | B | 96 | 4 / 0 | `H1Sharp` | `verification_local` 通过 | 同轨道匹配长度上界 `sharp_match_bounds` |
| 10 | `H1SmallResidue.lean` | A | 553 | 8 / 1 | `H1MatchBounds` | `verification_local` 通过 | **Theorem A2**：无条件二进小余数二分 ($\le u+a+m+1$)、双尺度上界与统一重叠界 |
| 11 | `H1SecondDiff.lean` | A | 980 | 24 / 7 | `H1SmallResidue` | `verification_local` 通过 | **Theorem A1**：全延迟定量非周期界 `universal_lag_bound` ($L \le p + \lceil\log_2(u+L)\rceil$) 与 `ew_ne_zero_of_bits` |
| 12 | `H1TripleLag.lean` | C | 176 | 6 / 0 | `H1MatchBounds` | `verification_local` 通过 | 旁支：$b=3$ 推广同轨道匹配上界 `same_orbit_b3` ($L \le 2h+3$) |
| 13 | `H1CoalesceCounterexample.lean` | C | 147 | 7 / 0 | `Std` | `verification_local` 通过 | **Theorem E1**：$q=49, u=21$ 陪集 $\mathbb{Z}+32/49$ 永久非汇合周期轨道对 `non_coalescing_coset_49` |
| 14 | `H1ExitRecurrence.lean` | B | 402 | 4 / 5 | `H1SecondDiff` | `verification_local` 通过 | 退出递推、归零当且仅当最终无退出 `dies_iff_eventually_no_exit` |
| 15 | `H1ExitTransition.lean` | B | 719 | 6 / 28 | `H1ExitRecurrence` | `verification_local` 通过 | 相邻退出形态分类与闭式转移 `shape_closed_forms` |
| 16 | `H1InverseExit.lean` | B | 626 | 5 / 11 | `H1ExitTransition` | `verification_local` 通过 | 逆向退出判定 `one_check_iff_of_shape` |
| 17 | `H1ExitGraph.lean` | B | 465 | 5 / 8 | `H1InverseExit` | `verification_local` 通过 | 退出图有向边证书 `edge_iff_cert`（含缺 `hend` 反例检验） |
| 18 | `H1ExitSieve.lean` | B | 269 | 7 / 5 | `H1ExitGraph` | `verification_local` 通过 | 退出筛法、保留源点集合 `Kept` 与 `h1_iff_kept` |
| 19 | `H1ResiduePack.lean` | B | 581 | 8 / 13 | `H1ExitSieve` | `verification_local` 通过 | 块内余数编码与单射打包 `block_pack` |
| 20 | `H1FirstHit.lean` | B | 639 | 6 / 11 | `H1ResiduePack` | `verification_local` 通过 | 首次归零形式词刻画 `first_zero_iff_hit`、`h1_iff_meets` |
| 21 | `H1SmallHit.lean` | A | 538 | 7 / 5 | `H1FirstHit` | `verification_local` 通过 | **无限制形式词强制小余数定理** `raw_forces_small`、单位层模 16 同余 `unit_layer_mod16` |
| 22 | `H1Synthesis.lean` | A | 46 | 2 / 0 | `H1SmallHit` | `verification_local` 通过 | 总合归约 `h1_iff_keptWord_and_unit` (`AllDie ↔ KeptWord ∧ UnitDies`) |
| 23 | `H1UnitChain.lean` | A | 142 | 7 / 1 | `H1Synthesis` | `verification_local` 通过 | 无限单位链等价归约 `h1_iff_word_noChain` |
| 24 | `H1ReturnGap.lean` | B | 117 | 6 / 0 | `H1UnitChain` | `verification_local` 通过 | 单位返回网格间隔下界 `gap_size`、`chain_bound`（同时被 `H1Slope` 引用） |
| 25 | `H1ReturnTriple.lean` | B | 285 | 8 / 3 | `H1ReturnGap` | `verification_local` 通过 | 三元组行列式障碍 `no_three` / `no_five` / `no_six` |
| 26 | `H1Six.lean` | C | 169 | 5 / 1 | `H1ReturnTriple` | `verification_local` 通过 | 窗口内 6 次单位返回与链增长界 `chain_six` |
| 27 | `H1Fold.lean` | A | 301 | 19 / 2 | `H1UnitChain` | `verification_local` 通过 | 折叠正代表递推、镜像对、伪原始零点精确刻画与 `all_iff_recurrent_boundary` |
| 28 | `H1Missing.lean` | A | 264 | 10 / 4 | `Std` | `verification_local` 通过 | **Theorem D1（核心引理）**：二进制子集和平坦分布整除障碍 `flat_dvd` ($2^d \mid |A|$) |
| 29 | `H1WeightLoss.lean` | A | 212 | 7 / 9 | `H1Missing` | `verification_local` 通过 | 反向权重 $2^j(S-j)$ 缺失层级下界 `loss` ($128d \ge 43k - 512$) |
| 30 | `H1Branch.lean` | B | 165 | 9 / 4 | `H1WeightLoss` | `verification_local` 通过 | 2-进分支树频次恒等与截断上限下降 `cap_drop` |
| 31 | `H1Potential.lean` | B | 134 | 8 / 1 | `H1Branch` | `verification_local` 通过 | 截断鞅势函数 `pot_spend` 与支集代价界 `finite_bound` |
| 32 | `H1Quarter.lean` | A | 142 | 8 / 3 | `H1Potential` | `verification_local` 通过 | **Theorem D2**：1/4 幂次可达支集上界 `support_quarter` ($B\cdot D(S,h) \le 2\cdot 2^h$, $2^{25}B^4 \le h \le S$) |
| 33 | `H1Support.lean` | A | 121 | 6 / 2 | `H1Quarter`, `H1Fold` | `verification_local` 通过 | 折叠轨道在可达 2-进树内的归属与计数界 `allowed_bound`, `late_mem` |
| 34 | `H1LayerPack.lean` | A | 232 | 6 / 7 | `H1Support` | `verification_local` 通过 | **Theorem D3**：层票单射打包与长历史归约 `h1_iff_kept_long` (`AllDie ↔ KeptWord ∧ LongUnitDies`) |
| 35 | `H1Complexity.lean` | B | 318 | 12 / 4 | `H1SecondDiff` | `verification_local` 通过 | 分离词 `separating_word`、碰撞计数与首版复杂度界 |
| 36 | `H1Slope.lean` | B | 269 | 7 / 3 | `H1Complexity`, `H1ReturnGap` | `verification_local` 通过 | 斜率插值单射与双尺度计数 `scaled_count` |
| 37 | `H1Entropy.lean` | B | 205 | 5 / 5 | `H1Slope` | `verification_local` 通过 | 首版指数熵下界（约 $0.366$）与稀疏词归零准则（已被 `H1Half`/`H1Strict` 严格超越） |
| 38 | `H1Spacing.lean` | A | 212 | 7 / 2 | `H1Entropy` | `verification_local` 通过 | 精细带间距与例外集控制 `no_near`, `band`, `exceptional` |
| 39 | `H1Half.lean` | A | 261 | 4 / 8 | `H1Spacing` | `verification_local` 通过 | 半熵平方界 `square_bound` ($p(v)^2 \ge 2^v$) 与等价刻画 `dies_iff_square` |
| 40 | `H1Strict.lean` | A | 101 | 1 / 4 | `H1Half` | `verification_local` 通过 | **Theorem B1**：严格半熵定理 `strict_square` ($\forall v \ge 1, p(v)^2 > 2^v$) |
| 41 | `H1Universal.lean` | A | 198 | 6 / 5 | `H1Strict` | `verification_local` 通过 | **Theorem B2**：任意给定历史与任意二元词的单位轨道实现 `history_and_word` |
| 42 | `H1Excursion.lean` | B | 57 | 2 / 1 | `H1Universal` | `verification_local` 通过 | 活跃游程无形式零点性质 `clear_word`, `no_formal_hit` |
| 43 | `H1Grid.lean` | B | 211 | 8 / 0 | `H1Excursion` | `verification_local` 通过 | 局部重复匹配网格与分母界 `no_repeat`, `denominator_bound` |
| 44 | `H1Bands.lean` | B | 207 | 6 / 3 | `H1Grid` | `verification_local` 通过 | 既约分母分段带间距 `spacing`, `one_class`, `selected` |
| 45 | `H1Prices.lean` | A | 129 | 4 / 1 | `H1Bands` | `verification_local` 通过 | **Theorem C（有限整数核心）**：局部价格势上界 `local_bound` 与标记预测界 `mark_bound` |
| 46 | `H1Rounding.lean` | D | 157 | 8 / 1 | `H1Prices` | 已编译，待审计 | 重复因子强制精确舍入 `rounding`、边缘界 `edge_bound`、单位间隙 `unit_gap`、整除障碍 `no_multiple` |
| 47 | `H1Distinct.lean` | D | 95 | 3 / 1 | `H1Rounding` | 已编译，待审计 | 轨迹单射 `injective_E`、短段互异 `distinct_short`、奇部长度上界 `odd_part_bound` |
| 48 | `H1Cutoff.lean` | D | 105 | 5 / 1 | `H1Distinct` | 已编译，待审计 | 截断尺度选择 `match_cut`, `gap_of_repeat`, `gap_of_unit`, `selected_cut` |
| 49 | `H1BinaryCost.lean` | D | 144 | 8 / 1 | `H1Cutoff` | 已编译，**含 6 行 `#check`** | 纯整数二元代价测度与下界 `price_lower`（旨在去除局部频率定理对实数对数的依赖，尚未闭环） |

---

## 3. 模块依赖关系拓扑图

```mermaid
flowchart TD
    Core["H1Core (Std)"] --> Win["H1Window → H1Return → H1Block → H1Four → H1Bits"]
    Win --> Dya["H1Dyadic → H1Sharp → H1MatchBounds"]
    Dya --> TL["H1TripleLag (b=3 旁支)"]
    Dya --> SR["H1SmallResidue (Theorem A2)"]
    SR --> SD["H1SecondDiff (Theorem A1)"]

    C49["H1CoalesceCounterexample (Std, Theorem E1)"]

    SD --> Exit["H1ExitRecurrence → H1ExitTransition → H1InverseExit → H1ExitGraph → H1ExitSieve → H1ResiduePack → H1FirstHit"]
    Exit --> SH["H1SmallHit → H1Synthesis → H1UnitChain"]
    SH --> RG["H1ReturnGap"]
    RG --> RT["H1ReturnTriple → H1Six"]
    SH --> Fold["H1Fold (折叠与镜像)"]

    Miss["H1Missing (Std, flat_dvd)"] --> WL["H1WeightLoss → H1Branch → H1Potential → H1Quarter"]
    WL --> Supp["H1Support"]
    Fold --> Supp
    Supp --> LP["H1LayerPack (Theorem D3)"]

    SD --> Comp["H1Complexity"]
    Comp --> Slope["H1Slope"]
    RG --> Slope
    Slope --> Ent["H1Entropy → H1Spacing → H1Half → H1Strict (Theorem B1) → H1Universal (Theorem B2)"]
    Ent --> Loc["H1Excursion → H1Grid → H1Bands → H1Prices (Theorem C 核心)"]
    Loc --> New4["H1Rounding → H1Distinct → H1Cutoff → H1BinaryCost (在研待收口)"]
```

---

## 4. 四大数学支柱与精确 Lean 符号对照表

### 支柱一：全延迟定量非周期界与精确二进小余数二分（对应论文 Section 3 / Theorem A）

| 结论编号与内容 | 证据等级 | 精确 Lean 符号 / 文档出处 |
|---|---|---|
| 任意合法初值 $(u,x)$ 与任意滞后 $p \ge 1$，二阶差分初值 $\delta_0 = \mathrm{ew}(\mathrm{bits}\ u\ x\ p, u, x) \ne 0$ | `[Lean 已验证]` | `RumorH1.SecondDiff.ew_ne_zero_of_bits` (`H1SecondDiff.lean:L874`) |
| **定量 Dearden–Metzger 定理（全延迟普遍上界）**：若前 $L$ 步延迟 $p$ 商位一致且 $L > p$，则 $2^{L-p-1} \le u+L-1$，从而 $L \le p + \lceil \log_2(u+L)\rceil$ | `[Lean 已验证]` | `RumorH1.SecondDiff.second_diff_power_bound` (`L884`), `universal_lag_bound` (`L938`) |
| **无条件二进小余数二分**：若延迟 $2^a$ 在起点 $a$ 后连续匹配 $m$ 步，则 $2^m \min(X_a, u+a+2-X_a) \le u+a+m+1$（$u+a+m+2$ 永不达紧） | `[Lean 已验证]` | `RumorH1.SmallResidue.dyadic_small_residue_dichotomy` (`L207`), `dyadic_small_residue_min` (`L370`) |
| **二进延迟统一上界**：非对称双尺度 $L < h_0+h_1$、同轨道重叠 $L < h_0+2^a$ 与统一界 $L < h_0+\min(2^a, h_1)$ | `[Lean 已验证]` | `RumorH1.SmallResidue.dyadic_two_scale_upper` (`L391`), `same_orbit_dyadic_overlap` (`L449`), `same_orbit_dyadic_unified` (`L526`) |
| 二进匹配极限常数 $2$ 的尖锐性（任意常数 $<2$ 存在反例族） | `[Lean 已验证]` | `RumorH1.Sharp.approach_two`, `stronger_bound_fails` (`H1Sharp.lean`) |
| 推广 $b=3$ 同轨道匹配上界 $L \le 2h+3$ | `[Lean 已验证]` | `RumorH1.TripleLag.same_orbit_b3` (`H1TripleLag.lean:L158`) |

### 支柱二：严格半熵、任意词普遍性与局部不可预测性（对应论文 Sections 4–5 / Theorems B & C）

| 结论编号与内容 | 证据等级 | 精确 Lean 符号 / 文档出处 |
|---|---|---|
| **严格半熵定理**：对任意非归零轨道及任意 $v \ge 1$，子词复杂度严格满足 $p(v)^2 > 2^v$（故拓扑熵 $h(u,x) \ge 1/2$） | `[Lean 已验证]` | `RumorH1.Strict.strict_square` (`H1Strict.lean:L78`), `RumorH1.Half.square_bound` (`H1Half.lean:L238`) |
| 轨道归零的复杂度等价刻画（某 $v$ 上 $p(v)^2 \le 2^v$ 当且仅当轨道必归零） | `[Lean 已验证]` | `RumorH1.Half.dies_iff_square` (`H1Half.lean:L242`) |
| **给定历史后的任意词实现**：任意有限前缀历史 + 任意目标二进制词均可在某个单位轨道中被精确实现 | `[Lean 已验证]` | `RumorH1.Universal.history_and_word` (`H1Universal.lean:L175`) |
| 局部价格势界与有限状态预测标记上界（整数无对数核心） | `[Lean 已验证]` | `RumorH1.Prices.local_bound` (`L103`), `mark_bound` (`L117`)；最新加强组件 `H1Rounding.rounding` / `no_multiple`, `H1Cutoff.selected_cut`, `H1BinaryCost.price_lower` |
| **局部经验熵下界与有限状态不可预测性**：$\liminf_{N\to\infty} H_N(v)/v \ge 1/2$；任意固定 $s$-状态确定性预测器的渐近错误率 $\liminf e_N \ge H_2^{-1}(1/2) \approx 11.0028\%$；95% 偏置长窗口集合密度 $|B_N|/N = O((\log_2 N)^{-1/5})$ | `[Lean 核心 + 纸笔分析]` | 整数核心见 `H1Prices.lean`；对数估计、Vitali $3\times$ 覆盖与极限推理见 `H1_local_entropy.md` |

### 支柱三：2-进缺失层级密度界、折叠表征与等价归约（对应论文 Section 6 / Theorem D）

| 结论编号与内容 | 证据等级 | 精确 Lean 符号 / 文档出处 |
|---|---|---|
| **二进制子集和平坦性整除障碍**：若初始偏移集 $A$ 加二进子集和模 $2^k$ 完全均匀，且权重缺失 $d$ 个 2-进赋值层，则 $2^d \mid |A|$ | `[Lean 已验证]` | `RumorH1.Missing.flat_dvd` (`H1Missing.lean:L257`) |
| 反向权重 $2^j(S-j)$ 的线性缺失层级下界：$128d \ge 43k - 512$ | `[Lean 已验证]` | `RumorH1.WeightLoss.loss` (`H1WeightLoss.lean:L181`) |
| **2-进可达余数 $1/4$ 幂次密度界**：若 $2^{25} B^4 \le h \le S$，则终层 $S$ 长历史可达余数模 $2^h$ 至多 $2\cdot 2^h/B$ 个（即 $O(2^h h^{-1/4})$） | `[Lean 已验证]` | `RumorH1.Quarter.support_quarter` (`H1Quarter.lean:L121`), `RumorH1.Support.allowed_bound` (`H1Support.lean:L40`) |
| 纸笔优化指数 $43/171 > 1/4$ 及 $[N,2N)$ 内 Kept / 长历史单位层密度 $O(N/(\log N)^{1/4})$ | `[Lean 核心 + 纸笔推导]` | 推导见 `H1_density.md` |
| **无尺度限制形式词强制小余数定理**与单位层模 16 同余 ($S \bmod 16 \in \{11,15\}$) | `[Lean 已验证]` | `RumorH1.SmallHit.raw_forces_small` (`L216`), `unit_layer_mod16` (`L382`) |
| 折叠正代表递推、伪原始零点精确充要条件与边界无穷回归等价于 H1 | `[Lean 已验证]` | `RumorH1.Fold.false_primitive_iff` (`L238`), `all_iff_recurrent_boundary` (`L261`) |
| **H1 三大等价归约**：`AllDie ↔ KeptWord ∧ UnitDies`、`AllDie ↔ KeptWord ∧ LongUnitDies`、`AllDie ↔ Word ∧ NoUnitChain` | `[Lean 已验证]` | `H1Synthesis.h1_iff_keptWord_and_unit`, `H1LayerPack.h1_iff_kept_long`, `H1UnitChain.h1_iff_word_noChain` |

### 支柱四：算术/陪集障碍、Cantor 集排斥与数值诊断（对应论文 Sections 7–8 / Theorem E）

| 结论编号与内容 | 证据等级 | 出处 |
|---|---|---|
| **$q=49=7^2, u=21$ 永久非汇合周期对**：陪集 $\mathbb{Z}+32/49$ 内两条同差正轨道 ($w_{6n}=228+56n, w'_{6n}=571+154n$) 永不归零且永不汇合 | `[Lean 已验证]` | `RumorH1.Coalesce49.non_coalescing_coset_49` (`H1CoalesceCounterexample.lean:L116`) |
| **$q=27=3^3, u=13$ 精确非汇合周期对**：陪集 $\mathbb{Z}+26/27$ 内 $w_{6n}=53+18n, w'_{6n}=188+72n$（已修正 R10 的 `u=10` 勘误） | `[纸笔证明 + 10,000 步精确检验]` | `H1_round12_gemini.md`, `report_round12.md` |
| **无平方因子分母普遍非周期定理**：对任意周期二元词 $v/B$（$B\ge 3$ 奇，最大素因子幂 $p^e \parallel B$），$p^{e+1} \mid \mathrm{denom}(P_T)$，故无平方因子分母有理轨道永不最终非零周期 | `[纸笔证明]` | `H1_round10_gemini.md` |
| **$1/3$-轨道算术障碍**：$w_0=1, w_j=2w_{j-1}\bmod 3(u+j)$ 永不归零、永不周期，且满足所有纯词组合/偶数滞后定量上界，仅破坏 $z_0 \in \mathbb{Z}[1/2]$ | `[纸笔证明]` | `H1_round8_gemini.md` |
| **不可数非周期非汇合 Cantor 集 $\mathcal{K}_T$（$T=3k\ge 42, \dim_H \ge 1/3$）及新推论 $\mathcal{K}_T \cap \mathbb{Z} = \emptyset$**：任意 $\omega\in\{0,1\}^\mathbb{N}$ 对应整数差 $T/3$ 的非汇合对；又因所有 $\omega\in\mathcal{K}_T$ 的商词拓扑熵 $\le 1/3 < 1/2$，结合 `H1Strict.strict_square` 立得 $\mathcal{K}_T$ 不含任何整数轨道！ | `[纸笔证明 + Lean 严格半熵联合推论 + 210 步 Fraction 验算]` | `H1_round13_gemini.md`, `report_round14.md` + `H1Strict.strict_square` |
| **大规模有限扫描与慢汇合发现**：3 条长轨道共 19,273,083 个极大重复段零违例（Theorem A1 最小松弛 1）；2,389,943 个二进段零违例；$q=25, u=21$ 中 $r=19, 23$ 分别在 2,987,835 步与 4,937,197 步才汇合入 4-周期 `0110` | `[有限实验]` | `round14_experiments.py`, `report_round14.md` |

---

## 5. 文献全景与发表前优先权核查矩阵（截至 2026-12-16）

| 文献 / 项目 | 年份与平台 | 核心结果 | 与本项目的关系与差异化定位 |
|---|---|---|---|
| **Borwein–Loring** | 1990 (*Math. Comp.* / *AMM*) | 提出 $\sum a_i/2^{a_i}$ 表示与贪心余数序列（Erdős #261 经典基础） | 本题在固定 $x=u$ 时的形式词方程 $\mathrm{Raw}(n,n,h,0)$ 与 Erdős #261 存在直接代数对应 |
| **Vantieghem** | 1996 (*Fibonacci Quart.* 34(4)) | 研究类似运行模数除余序列 | 历史先驱背景引用 |
| **Dearden–Metzger** | 2010 (*JIS* 13, 10.1.6) | 正式提出 rumor sequence (A177356)，证明商位序列不最终周期（定性非周期性） | 本项目 **Theorem A1**（`H1SecondDiff`）是其**全延迟定量化加强**，**Theorem B1**（严格半熵 $p(v)>2^{v/2}$）将其提升至强指数复杂度与正熵 |
| **Dearden–Iiams–Metzger** | 2011 (*JIS* 14) & 2013 (*JIS* 16) | 推广 $b \ge 2$ 与数值/密度实验统计 | 背景与对比基线；本项目给出首个无条件 2-进可达密度幂次上界 $O(2^h h^{-1/4})$ |
| **Tengely–Ulas–Zygadło** | 2020 (*JNT*, arXiv:2008.01501) | Erdős–Graham #261 有限覆盖与计算结果 | 姊妹问题经典文献引用 |
| **Yi Yu (NYU)** | 2026-12 (Zenodo) | Erdős #261：几乎所有 $x\in[0,2]$ 有连续统多表示；$x=1$ 精确计数；用 $u_{K+1}=\|2u_K-(K+1)\|$ 证有理数“bubble 不可超过 $K\gg q\log q$ 连锁” | **极高度相关！** 必须引用并对比其有理轨道非连锁机制与本项目 `H1Fold` / $q=49, 27$ 陪集障碍及 $\mathcal{K}_T$ |
| **Ivan Reznikov** | 2026-12-14 (`hexagon:2612.01879`, Codex + Lean 4) | Erdős #261 单缺省表示的极限分布、阶乘矩与联合高斯极限 | **同期 AI+Lean4 姊妹研究标杆！** 侧重概率分布极限，与本项目面向一般初值 $(u,x)$ 的确定性半熵/2-进筛法互补 |
| **OpenAgentSwarms / linrock / formal-conjectures** | 2026 (GitHub) | Erdős #261 的 Lean 4 形式化（如 `CheckBorweinLoring.lean`）与公开猜想库 | 确认公开社区正活跃关注 #261，但尚无与本项目 A177356 49-模块体系重叠的公开代码 |
| **Edward Y. Chang** | 2026 (arXiv:2603.11066 / 2603.25753) | Collatz 2-进转移算子谱隙与“分布收敛 vs 逐点归零”障碍 | 概念类比参考：解释为何本项目已获 2-进零密度与熵下界却仍面临逐点 H1 鸿沟 |
| **Kenneth G. Monks** | 2025 (arXiv:2508.10153) | $\mathbb{F}_2[[q]]$ 上的 Collatz $q$-类比 | 可选背景参考（方法论层面） |

### ⚠️ 投稿前必须执行的人工优先权复核清单

在提交 Zenodo / Hexagon 之前，建议人工打开以下 3 个页面快速核对一遍（本环境沙盒无直连抓取全文能力）：
1. `https://lefttosolve.com/p/oeis-a177356/agent.txt` 与 `https://lefttosolve.com/p/oeis-a177356/R1.H1/agent.txt`（确认是否有第三方近期对 A177356 H1 发布了类似半熵或 2-进密度定理）；
2. `https://oeis.org/A177356`（核对最新 COMMENTS/LINKS 栏目，确保未遗漏 2024–2026 年新文献）；
3. `https://hexagonmath.org` 检索关键词 `A177356` / `rumor sequence` / `running modulus`（核对最新同类预印本）。

---

## 6. 历史勘误与科研自净记录（保留用于严谨追溯）

1. **R6 逆向可达集脚本缺陷（已于 R7 修正）**：`round6_backward.py` 允许中间余数取 $x=t$，误报 $(10,4)$ 深度为 9；`round7_backward.py` 修正为 $1 \le x < t$ 后，在 $t \le 128$ 全部 8,256 状态上与前向精确一致（0 偏差）。
2. **R10 `q=27, u=10` 非汇合对勘误（已于 R11 发现、R12 修正）**：$u=10$ 违反贪心阈值 $z'_0 = 5+17/27 > 5.5$，实测在第 22 步汇合；已正式撤回 `u=10`，修正为精确满足全部贪心不等式的 **`q=27, u=13`**（$w_0=53, w'_0=188$，经 10,000 步精确检验无误）。
3. **R11 `q=21` 与 `q=25` 截断假警报（已于 R12 & R14 解除）**：初期因最大步数过小误以为非汇合，放宽步数后证实 $q=21, u=10$ 于第 345,432 步汇合，$q=25, u=21$ 的 $r=19, 23$ 分别于第 2,987,835 步与第 4,937,197 步汇合，所有测试无平方因子 $q$ 及 $q\in\{9,25\}$ 均 100% 汇合。

---

## 7. 给计算/形式化 Agent 的“预印本发布前收口任务书”

> **执行原则**：严格单轨执行（每轮只做一项），不改动任何既有历史报告与 `verification_*` 旧日志。

### 任务 C1（可选但推荐 · 纯 Lean 清理与抉择）
- **必做清理**：移除 `H1BinaryCost.lean` 末尾第 138–143 行的 6 条 `#check` 调试命令。
- **二选一收口**（待作者确认）：
  - **方案 1（快速冻结，推荐首发 v1）**：将 `H1Rounding`–`H1BinaryCost` 作为已验证的辅助工具链纳入全库，论文 Section 5 以已完整闭环的 `H1Prices` + `H1_local_entropy.md` 为主定理，并将 `H1Rounding`/`H1Distinct`/`H1Cutoff`/`H1BinaryCost` 作为加强精确舍入与纯整数编码引理呈报。
  - **方案 2（冲刺全纯整数局部频率桥接）**：在 `H1BinaryCost.lean` 后补写 1 个终点模块（如 `H1LocalFreq.lean`），将 `H1Cutoff.selected_cut` 与 `H1BinaryCost.price_lower` 接通成一条端到端纯整数定理（仅当预计 1 轮即可干净闭环时采用）。

### 任务 C2（必做 · 全量 49 模块干净目录审计）
- 新建 `verification_release/` 目录，参考 `verification_local/rebuild.py`，执行：
  1. 零警告从零编译全部 49 个（或最终发布集）`.lean` 模块；
  2. 生成全量 `Audit.lean` 对全部公开定理（当前 375 条）运行 `#print axioms`，验证全部仅依赖 `[propext, Classical.choice, Quot.sound]` 或其子集；
  3. 静态扫描断言全库 `0` 个 `sorry`、`admit`、`native_decide`、自定义 `axiom`、`#check`、`#eval`。

### 任务 C3（必做 · GitHub + Zenodo 最小发布包整理）
- 新建独立子目录 `release_bundle/`（不移动原目录文件），生成可直接上传 GitHub 并归档 Zenodo DOI 的标准开源科研仓库结构：
  - `lean/`：最终发布集 `.lean` 源文件；
  - `verify/`：`rebuild.py`、`Audit.lean`、`Audit.log`、`rebuild.log`；
  - `experiments/`：精选复现脚本（`round7_backward.py`、`round12_experiments.py`、`round14_experiments.py` 及 `verification_local/check.py` 等）；
  - `README.md`（英文，含 Lean 4.33.1 一键复现命令与定理-文件索引）、`CITATION.cff`、`LICENSE`（推荐 MIT 或 CC-BY-4.0）、`SHA256SUMS.txt`。
