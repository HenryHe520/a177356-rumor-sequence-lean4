# A177356 · H1 第 27 轮　可延续前缀闭式、中心符号平衡与稀疏镜像归约

2026-12-20　|　[主线 A 源码](H1PrefixCount.lean)　[主线 B 源码](H1Balance.lean)　[镜像与队列](H1MirrorCohort.lean)　[$1/3$ 奇偶锁](H1ThirdLock.lean)　[精确核算](r27_diagnostics.py)　[审计交接单](AUDIT_TASK_HANDOFF.md)　[验证记录](verification.log)

**H1 仍开放。** 本轮按 12 月 20 日研究说明的两条主线（§04–§06）及外部 R5 归约（§03）推进，给出四组精确结构定理与诊断障碍，全部与发布版 [`release_bundle/lean`](../../release_bundle/lean/) 的 `AllDie`、`ObsWord`、`K`、`D` 直接对接；原 `release_bundle` 目录未作任何改动。

---

## 1　主线 A：保留重数的可延续前缀判据与闭式分解

沿用 §04 与 §06 主线 A，从 $(T,r)$（$1\le r\le T$）出发，对长度 $h$ 的二进制前缀 $w\in\{0,1\}^h$ 记扣除权重为 $\mathrm{weight}(T,w)=T\,C(w)+D(w)$，缩放余量为 $R_h(w)=2^h r-\mathrm{weight}(T,w)$。定义可延续前缀重数与二选一生成函数窗口和：

$$
M_h(T,r)=\#\bigl\{w\in\{0,1\}^h:\;0\le R_h(w)\le T+h+1\bigr\},\qquad
P_{T,h}(X)=\prod_{j=1}^{h}\left(1+X^{(T+j)2^{h-j}}\right).
$$

在 [`H1PrefixCount.lean`](H1PrefixCount.lean) 与 [`H1Balance.lean`](H1Balance.lean) 第 1 节中建立以下结论：

1. **窗口外吸收与单步增量律（`valid_parent`、`Mh_succ`、`Mh_step_bounds`）。** 一旦某个前缀的余量落入 $(-\infty,0)$ 或 $[T+h+2,\infty)$，其任何后续扩展均不可能重返合法窗口；反之，每个合法前缀在下一步恰有 1 个或 2 个合法子前缀（当且仅当 $2R_h(w)\in\{T+h+1,\,T+h+2\}$ 时分裂为 2 个）。因此 $1\le M_h(T,r)\le M_{h+1}(T,r)\le 2M_h(T,r)$。
2. **生成函数等价与整行总质量恒等式（`Mh_eq_polyWindow`、`total_window_mass`）。** 利用 $P_{T,h+1}(X)=P_{T,h}(X^2)(1+X^{T+h+1})$ 递归定义系数，证明
   $$
   M_h(T,r)=\sum_{a=0}^{T+h+1}[X^{2^h r-a}]\,P_{T,h}(X),\qquad
   \sum_{m=0}^{(T+2)2^h-1}\sum_{a=0}^{T+h+1}[X^{m-a}]\,P_{T,h}(X)=(T+h+2)\,2^h.
   $$
   离散网格上的精确平均值为 $1+\frac{h}{T+2}$（仅随 $h$ 线性增长），而单点重数可在多次回返处指数集中为 $2^q$，这从定量上解释了为何整行平均不能直接推出逐点下界 $M_h\ge 2$。
3. **逐点刚性与条件 W 的等价改写（`non_greedy_misses_window`、`two_le_Mh_iff_small`、`obsWord_iff_Mh`）。** 在首次访问 $\{0,1\}$ 之前，真实贪心词是唯一的可延续前缀（$M_h=1$，即使跨过 $z=2$ 的镜像归零亦然）；对所有 $1\le r\le T$ 与 $h\ge 1$，
   $$
   M_h(T,r)\ge 2 \quad\Longleftrightarrow\quad \exists\,1\le j\le h,\ \mathrm{run}(T,r,j)\in\{0,1\},
   $$
   从而预印本条件 **W**（`H1Observe.ObsWord`）严格等价于：对每个二幂 $N\ge 2$ 及 $r\in\mathcal{K}_N$，存在 $h\ge 1$ 使 $M_h(2N,r)\ge 2$。
4. **任意步数的精确闭式分解（`Mh_closed_form`）。** 将合法前缀拆为正余量（$1\le R_h\le T+h+1$）与零余量（$R_h=0$，即 $r/2^T$ 在长度 $\le h$ 内的有限二进埃及表示），结合 `H1Fold.positive_iff` 证明：对**所有** $1\le r\le T$ 和**所有** $h\ge 0$（含跨越镜像归零及真实路径归零之后），恒有
   $$
   \boxed{\quad M_h(T,r)=2^{\#\{1\le j\le h\,:\,\mathrm{top}(T,r,j)=1\}}+[X^{2^h r}]\,P_{T,h}(X).\quad}
   $$
   这一闭式统一解释了 §05 回归表 $(32,2)$ 的全部五行：第 46 层（$2^0+0=1$）、第 79 层（$2^1+0=2$）、第 234 层合流不去重（$2^1+0=2$）、第 235 层翻倍（$2^2+0=4$）、第 392 层归零（$2^2+2=6$）。
   同时它揭示了一个重要算术现象（已在 [`r27_diagnostics.py`](r27_diagnostics.py) 核实）：起点 $(207,1)$ 在第 219 层首次回到 1（$M_{12}=2$），随后在第 **230** 层遇到内部镜像归零 $z(230)=2$，此时翻转支路提前命中 $R=0$（$M_{23}=2^1+1=3$），给出 $2^{-207}$ 的一个仅 **23 步**的精确非贪心有限表示，而真实贪心轨道要走 **12,023 步**到第 12,230 层才归零。

---

## 2　主线 B：中心符号平衡动力系统 $B(m)=(m+2)-2z(m)$

在 [`H1Balance.lean`](H1Balance.lean) 第 2 节中引入中心化整数坐标

$$
B(m)=(m+2)-2z(m)\in\mathbb{Z}.
$$

该坐标将带变模取余的谣言递推改写为一个**无取余运算的贪心 $\pm 1$ 平衡系统**：

1. **奇偶锁与镜像反对称（`balAt_parity`、`balAt_mirror`）。** 恒有 $B(m)\equiv m\pmod 2$；镜像反射 $z\leftrightarrow(m+2)-z$ 精确对应符号取反 $B\leftrightarrow -B$。
2. **中心三歧判据与单步递推（`bal_center_trichotomy`、`bal_step`、`natAbs_bal_step`）。** 对任意存活正状态 $1\le z(m)\le m$：
   - $B(m)=+1 \iff z(m+1)=0$（**真实轨道归零**，仅发生在奇层 $m$ 到偶层 $m+1$）；
   - $B(m)=0 \iff z(m+1)=1$（**单位回返**，仅发生在偶层 $m$ 到奇层 $m+1$）；
   - $B(m)=-1 \iff b_{m+1}=1\land z(m+1)=2$（**镜像伙伴归零／内部 $z=2$ 接缝**）。

   在归零前（$B(m)\ne +1$），令 $\varepsilon_{m+1}=2b_{m+1}-1\in\{-1,+1\}$，则当 $B(m)\ge 2$ 时取 $\varepsilon_{m+1}=-1$，当 $B(m)\le 0$ 时取 $\varepsilon_{m+1}=+1$，且
   $$
   B(m+1)=2B(m)+\varepsilon_{m+1}(m+1),\qquad |B(m+1)|=\bigl|\,2|B(m)|-(m+1)\,\bigr|.
   $$
3. **普适 $\pm 1$ 指数和恒等式与 §06 主线 B 充要判据（`bal_eq_signedSum`、`unit_return_balance_iff`、`unit_zero_balance_iff`、`unit_first_zero_endpoints_pos`）。** 对任意起点 $(T,r)$ 与步数 $h$，
   $$
   B(T+h)=2^h B(T)+\sum_{j=1}^{h}(2b_{T+j}-1)(T+j)2^{h-j}.
   $$
   特别地，从单位起点 $(s,1)$（补入进入该层的商位 $b_s=1$）走 $h\ge 1$ 步至层 $t=s+h$：
   - **回到 1 的充要条件**为 $\sum_{j=s}^{t-1}(2b_j-1)\,j\,2^{t-1-j}=0$；
   - **在 $t$ 层首次归零的充要条件**为前一步仍为正且 $\sum_{j=s}^{t-1}(2b_j-1)\,j\,2^{t-1-j}=+1$；
   - 在无中途单位回返的直接归零段 $[s,t)$ 上，首尾满足 $B(s)=+s>0$、$B(t-1)=+1>0$ 且中途 $B(m)\ne 0$，因此符号翻转次数**必为偶数**（已在 2,498 个合格单位层上全部核实）。

**关于 §06 主线 B 外部参数对照的结论：**
- Yu 的有界复杂度气泡链排除与 Davis 的分支上界 $T/(3\log_2 T)$（与本项目第 24 轮证明的上极限常数 $1/3$ 一致）仅排除过于密集的回返；若假想无穷单位链满足 $s_{i+1}\ge 2s_i$，其到层 $T$ 为止的访问次数仅 $\le \log_2 T\ll T/(3\log_2 T)$，所有局部间距不等式均被满足，但各段 $[s_i,s_{i+1})$ 的独立符号翻转 $\varepsilon\mapsto -\varepsilon$ 仍生成 $2^{-s_0}$ 的连续统多种无穷表示。因此排除无穷链必须依赖跨段算术相容性或严格下降秩，而不能靠分支密度上界。

---

## 3　R5 检查点归约、稀疏观测集 $\mathcal{K}_N$ 与固定队列严格缩减

在 [`H1MirrorCohort.lean`](H1MirrorCohort.lean) 中将 §03 复查的 Left to Solve R5 归约接入项目的稀疏观测集 $\mathcal{K}_N$ 与固定队列 $\mathcal{D}_{N,j}$：

1. **首次镜像破裂三歧与固定队列基数下降（`first_mirror_break`、`cohort_card_drop_of_mirror_break`、`dyadic_cohort_drop_of_mirror_break`）。** 若队列 $\mathcal{D}_{N,j}$（层 $A=2^{j+1}N$）包含一对镜像状态 $\{z,\,A+2-z\}$（$2z<A+2$），且它们在后续某观测层 $j'>j$ 前打破镜像和，则两轨道要么在奇层 $(M,1)$ 合流，要么在偶层出现 $\{0,2\}$（其中 0 被吸收剔除），从而去重正队列的基数**严格减少至少 1**：
   $$
   |\mathcal{D}_{N,j'}|+1\le |\mathcal{D}_{N,j}|.
   $$
   数值扫描还发现两个存活状态在演化中会自发吸附到镜像流形 $z_1(t)+z_2(t)=t+2$（例如 $N=8192$ 在 $j=1$ 时为非镜像对 $\{2600,29218\}$，到 $j=2$ 自发锁入镜像对 $\{22520,43018\}$，破裂后于 $j=4$ 缩为单点 $\{160714\}$）。
2. **镜像归零前驱的模 8 定理与五剩余类稀疏 R5 等价（`mirror_zero_pred_mod8`、`allDie_iff_r5`、`allDie_iff_sparse_r5`、`allDie_iff_sparse_r5_five_mod16`）。**
   - 证明任何具有至少 3 步历史的镜像归零事件 $2z(M-1)=M+2$（偶层 $M$ 命中 2，后续等同奇层单位起点 $(M-1,1)$）必满足 $(M-1)\bmod 8\in\{5,7\}$，即 $(M-1)\bmod 16\in\{5,7,13,15\}$。
   - 这解释了为何把逐点条件 **W** 放宽为“镜像对至少一条破裂”（R5.H2）时，单位起点义务不能只保留 $\{11,15\}\pmod{16}$（如 $(75,1)$ 在第 392 层产生镜像前驱 $391\equiv 7\pmod{16}$）；但结合 `unit_layer_mod16` 与 `mirror_zero_pred_mod8` 后，仍可严格排除 $\{1,3,9\}\pmod{16}$ 三个奇剩余类，并将检查点收窄到无界二幂尺度上的稀疏集 $\mathcal{K}_N$：
     $$
     \mathrm{AllDie}\quad\Longleftrightarrow\quad \mathrm{OddUnitsFiveMod16}\;\land\;\mathrm{SparseMirrorBreakOn}(S).
     $$

---

## 4　诊断新障碍：$1/3$ 轨道上的奇偶—模 3 锁与 $(1,2)$ 整数间隙

在 [`H1ThirdLock.lean`](H1ThirdLock.lean) 中进一步深化预印本 §9.2 的 $1/3$ 轨道检验（令 $W_k=3z_k$）：

1. **永久避开 $[0,1]$ 与形式词全称障碍（`run3_ge_four_forever`、`one_third_ge_four_from_step_two`、`no_formal_word_in_unit_interval`）。** 对任意偶层 $u\ge 4$，有理轨道 $(u,1/3)$ 从第 2 步起恒满足 $W_k\ge 4$（即 $z_k\ge 4/3>1$，永不进入 $[0,1]$）；更强地，在任意偶观测层 $T=2N$ 处，对所有满足 $W\equiv 1\pmod 3$ 且 $W\ge 4$ 的状态，**不存在任何长度 $d\ge 1$ 的形式二进制词 $w\in\{0,1\}^d$（无论贪心与否）**使 $0\le 2^d(W/3)-(TC(w)+D(w))\le 1$。其根源是模 3 余数 $2^d\bmod 3\in\{1,2\}$ 与模 2 奇偶性精确锁死。
2. **为何 §04 的 $M_h\ge 2$ 判据能绕过该奇偶锁（`third_visits_below_two_and_splits`）。** 同一条轨道 $(18,4/3)$（即 $(16,1/3)$ 的第 2 步状态）虽然永远没有落入 $[0,1]$ 的形式词，却在第 215 步（第 233 层）访问 $W=5<6$（$z=5/3\in(1,2)$），并在第 217 步（第 235 层）确实分化出**两个互异的可延续前缀**（满足 $0\le R_h\le T+h+1$）。
   原因在于 $[0,2)\cap\frac{1}{Q}\mathbb{Z}$ 对任何奇分母 $Q$ 同时包含一奇一偶两个同余代表 $c$ 与 $c+Q$，消除了奇偶锁；而对整数轨道（$Q=1$），开区间 $(1,2)\cap\mathbb{Z}=\varnothing$ 使 $z<2$ 自动坍缩回 $z\in\{0,1\}$。这证明主线 A 采用窗口宽度 $T+h+2$（对应阈值 $z<2$）在算术上实质利用了整数间隙 $(1,2)\cap\mathbb{Z}=\varnothing$。
   *注：* 仅利用 $z<2$ 仍不足以单靠拓扑熵排除不分裂实轨道，因为实逃逸集 $\{x\in[2,T]:z_k(T,x)\ge 2\ (\forall k\ge 1)\}$ 回避的是相对宽度趋于 $2/(T+k)\to 0$ 的收缩区间，其 Hausdorff 维数可达 1（超过半熵门槛 $1/2$）。主线 A 后续证明必须同时利用起点 $r\in\mathcal{K}_N$ 的精确整数历史。

---

## 5　独立复核与当前边界

2026-12-20 在本目录运行 `python verify.py`（无缓存）。脚本按依赖拓扑在全新的临时目录中从零编译 34 个模块（30 个发布版前置模块与 4 个本轮模块）。四个 R27 模块 `H1MirrorCohort`、`H1PrefixCount`、`H1Balance`、`H1ThirdLock` 分别耗时 4.50s、2.47s、2.16s、2.79s，均为 **0 warnings、0 stdout**。对全部 **55 条公开 `theorem`** 集中执行 `#print axioms`：39 条使用 `propext`、`Classical.choice`、`Quot.sound` 三项，15 条使用 `propext`、`Quot.sound`，1 条仅使用 `propext`；没有任何一条依赖上述三项之外、或不在 `{propext, Classical.choice, Quot.sound}` 中的公理。完整验证（含 Python 核算）耗时 126.96s。

[`r27_diagnostics.py`](r27_diagnostics.py) 的精确整数断言全部通过：主线 A 核验 12,880 个起点各 128 步，共 1,648,640 次更新，并复核 $(207,1)$ 的 23 步非贪心有限表示与第 12,230 层贪心归零；主线 B 核验 2,498 个合格单位层及镜像归零前驱的模 16 分布；R5/$\mathcal{K}_N$ 检验到 $N=16384$，$(16,1/3)$ 的 $W_k\ge4$ 锁检验到 1,000,000 步。完整输出见[验证记录](verification.log)与[核算结果](r27_results.json)。

**H1 仍未解决。** 本轮建立的是可延续前缀的条件等价与精确分解、中心符号平衡恒等式、镜像队列归约及 $1/3$ 轨道的算术障碍；没有证明对所有 $r\in\mathcal{K}_N$ 均存在 $h\ge1$ 使 $M_h(2N,r)\ge2$，也没有排除无限单位回返链。`release_bundle/` 保持未改动。
