# A177356 · H1 第 24 轮｜单位返回的间隔与快速命中的数量

2026 年 12 月 16 日　·　Lean 4.33.1 / Std　·　沿用第 23 轮及汇总附录

**结论。H1 仍未证明。** 本轮完成了无限返回链的精确归约，证明了两段和六段返回的无条件间隔下界。另以整数行列式为基础，得到一个纸笔计数推论，对所有合法初值限制短时间命中的起始层数。所有结论均为项目内推导，未核查文献优先权。

设 $Z_T(y,0)=y$，$Z_T(y,i+1)=2Z_T(y,i)\bmod(T+i+1)$。H1 要求所有 $1\le y\le T$ 都有某一步为零。以下“返回”指从余数 1 出发，正步后再次到 1。除第 1 节的链外，允许中途已经返回过。

## 1　无限链及无后继状态｜Lean 已证

沿用第 23 轮的 $\mathrm{Raw}(T,y,h,r)$。它要求 $h\ge1$，$r\in\{0,1\}$，存在长 $h$ 的二进制字 $w$ 满足
$$
2^hy=T C(w)+D(w)+r,\qquad C(w)=\sum_{i=1}^h b_i2^{h-i},\quad D(w)=\sum_{i=1}^h i b_i2^{h-i}.
$$
$\mathrm{MinRaw}$ 在两种端值间一起取最短长度。由旧定理，它与真实轨道首次在正时间到达 $\{0,1\}$ 等价。记 $E(T)$ 表示 $T\ge16$ 且 $T\bmod16\in\{11,15\}$。

- $\mathrm{UnitWord}$ 要求每个 $E(T)$ 都有某个 $\mathrm{Raw}(T,1,h,r)$。
- 以 $\mathrm{MinRaw}(T,1,h,1)$ 定义边 $T\to T+h$。$\mathrm{NoChain}$ 表示不存在从满足 $E$ 的层出发的无限边链。
- $\mathrm{KeptWord}$ 沿用汇总附录，只对筛选留下的退出点在层 $2t$ 处要求有字。$\mathrm{HasSmallWord}$ 对所有 $T\ge16,\ 2\le y\le T$ 要求有字。

新增的等价式为
$$
\begin{aligned}
\mathrm{UnitDies}&\iff\mathrm{UnitWord}\land\mathrm{NoChain},\\
\mathrm{AllDie}&\iff\mathrm{KeptWord}\land\mathrm{UnitWord}\land\mathrm{NoChain},\\
\mathrm{AllDie}&\iff\mathrm{HasSmallWord}\land\mathrm{NoChain}.
\end{aligned}
$$
证明要点如下。前三步的余数为 $2,4,8$，故下一条返回边长至少 4。由模 16 定理，终点仍满足 $E$。无限链的第 $i$ 个点至少在 $T+4i$，原轨道在这些层均为 1，与零吸收矛盾。反过来，在 UnitWord 下，若某个单位状态永不归零，则首次到达存在且只能到 1，其后继也永不归零。在这些状态组成的子类型上递归选后继，得到无限链。最后一条等价式使用从 $(T,1)$ 到 $(T+1,2)$ 的一步和 HasSmallWord。

**逻辑边界。** 单独排除无限链仍允许轨道最后一次离开 1 后永远大于 1。UnitWord 负责排除这类无后继状态。未证明 KeptWord 能推出 UnitWord。

对应源码为 [H1UnitChain.lean](H1UnitChain.lean)，主定理为 unit_iff_word_noChain、h1_iff_kept_unit_noChain、h1_iff_word_noChain。

## 2　两段返回不能同时太短｜Lean 已证

设 $1\le T$，$Z_T(1,h)=Z_U(1,k)=1$，其中 $h,k\ge1$ 且 $T+h\le U$。令 $H=\max(h,k)$，则
$$
\boxed{(T+1)(U+1)<(U+k-T)\,2^H.}
$$
特别地，若 $U=T+h$，则 $(T+1)(T+h+1)<(h+k)2^{\max(h,k)}$。单段还有 $2^h\ge T+h+1$，因为最后一步必减去模数 $T+h$。

**证明。** 真实字满足 $C\le D\le hC$，且 $2^h=TC+D+1$ 迫使 $C>0$。补齐到同一分母得到整数 $a=2^{H-h}C$，满足
$$
(T+1)a<2^H\le(T+h+1)a.
$$
另一段同理得 $b$。区间不重叠给出 $b<a$，故 $b+1\le a$。于是
$$
(T+1)(b+1)\le(T+1)a<2^H\le(U+k+1)b.
$$
移项并利用 $(U+1)b<2^H$ 即得。全过程只用整数。代码还直接证明了任意无限链上逐对成立的形式。

对应源码为 [H1ReturnGap.lean](H1ReturnGap.lean)，主定理为 separated、consecutive、chain_bound。

## 3　六段返回的下界｜Lean 已证

若 $A_0=T<A_1<\dots<A_6$ 是同一轨道上余数为 1 的七个层数，且 $T\ge 2^{4096}$，设
$$
m=\lfloor\log_2 T\rfloor,\qquad a=\lfloor\log_2(64m-1)\rfloor=\lceil\log_2(32m)\rceil.
$$
则
$$
\boxed{\max_{0\le i<6}(A_{i+1}-A_i)>3m-3a.}
$$
这给出 $3\log_2 T-3\log_2\log_2 T-O(1)$ 的下界。**它约束六段中的最长一段。** 单段不能使用相同下界。例如 $T=2^h-h-1$ 且 $h\ge4$ 时，前 $h-1$ 步不取减法，第 $h$ 步在 $2^h-1$ 层回到 1。

### 3.1　为什么使用三个起点

选长度 $d$ 的共同商字前缀，编码为 $Q$。三个起点分别为 $T,T+p,T+p+r$，其中 $p,r\ge1$。三段返回长度均在 $[d,H]$ 内。记 $B=T+d$，$W=2^{H-d}$。由前缀仿射式，前 $d$ 步后的余数 $x,y,z$ 满足
$$
x=z+(p+r)Q,\qquad y=z+rQ.
$$
对余下的返回字统一补到同一分母，得到整数 $0\le a_0,a_1,a_2<W$ 及 $0\le e_i\le2W$，使得
$$
Ba_0+e_0=Wx,\quad (B+p)a_1+e_1=Wy,\quad (B+p+r)a_2+e_2=Wz.
$$
这里 $e_i$ 是尾字权重加端值后再按比例放大。长度 $\ell$ 的尾字有 $D+\ell+2\le2\cdot2^\ell$，故误差上界与各段实际尾长无关。

令 $\Delta=ra_0+pa_2-(p+r)a_1$。将三式按 $r,-(p+r),p$ 加权，右端抵消，得到
$$
(B+p)\Delta=pr(a_0-a_2)+(p+r)e_1-re_0-pe_2 .
$$
若 $2B+pr<prQ$，首尾两式给出 $B(a_0-a_2)\ge(p+r)W(Q-1)$，所以 $pr(a_0-a_2)>2(p+r)W$。于是 $\Delta$ 是正整数。另一方面，
$$
B+p\le(B+p)\Delta < [pr+2(p+r)] W .
$$
在右端不超过 $B+p$ 的区间内，这种三点配置不可能发生。这是新证明中主要的整数约束。

### 3.2　如何保证共同前缀

对 $N\le T\le N+L$ 记 $Q_T=C(\mathrm{bits}(T,1,d))$。前缀的权重界给出
$$
TQ_T\le2^d\le(T+d)(Q_T+1).
$$
若 $2^d(L+d)<N^2$，则每个 $Q_T$ 只能是 $\lfloor2^d/N\rfloor$ 或其前一个整数。固定字长下，编码相同就意味着前缀相同。

更准确地，取正整数 $N,m$ 及非负整数 $L,d,H,q$，满足
$$
\begin{aligned}
2^d(L+d)&<N^2,\\
(N+L+d)(q+1)&<2^d,\\
2(N+L+d)&<m^2 q,\\
(L^2+2L)2^{\max(0,H-d)}&\le N .
\end{aligned}
$$
则 $Q_T\ge q+1$。三点间距至少 $m$ 时，第 3.1 节的正性条件成立，而上界导致矛盾。因此任意五个间距至少 $m$ 的起点中，不可能全部有长度在 $[d,H]$ 的返回，因两种前缀必有一种重复至少三次。对于完全包含于窗口的互不重叠返回区间，第 2 节又说明长度小于 $d$ 的至多一段。两者合并给出至多五段。

若六段全部不超过 $H$，取 $N=T,L=6H$。单段下界保证各起点间距至少 $m$。令 $d=2m-a,\ H=3m-3a,\ q=2^{m-a-3}$，代入即得矛盾。Lean 已检查 $m\ge4096$ 时所有参数要求及取整，不要求另行假设前缀一致。阈值是便于统一证明的充分条件，没有最优性主张。

通用窗口可用于更小的数。例如 $N=2^{128},L=2082,d=244,H=347,m=128,q=2^{116}-2$ 满足上述四式，故从该层开始的六段返回中至少有一段长于 347。此例的参数由 Python 整数核对，未作为单独的 Lean 示例。

对应源码为 [H1ReturnTriple.lean](H1ReturnTriple.lean) 与 [H1Six.lean](H1Six.lean)。主要声明为 determinant、triple、two_codes、no_three、no_five、no_six、six_in_window、explicit_window、six_returns、chain_six。


## 4　短时间命中的起始层数｜纸笔推论，尚未完整形式化

这一步把第 3 节的方法推广到每个合法初值和两个端值。它也说明了为什么单纯寻找很短的字难以证明全局存在性。

**命题。** 固定 $0<\varepsilon<3$。对充分大的 $N$，给定正整数 $y,H$，若 $y2^H\le N^{3-\varepsilon}$，则
$$
\#\{T\in[N,2N)\cap\mathbb N:y\le T,\ \exists\,1\le h\le H,\ Z_T(y,h)\le1\}
=O_\varepsilon\!\left(N^{1-\varepsilon/3}(\log N)^3\right).
$$
常数可对 $y,H$ 统一选取。特别是固定 $y=1$ 时，到 $(3-\varepsilon)\log_2 N$ 步为止，能返回 1 或归零的起始层占比趋于零。对任意固定正初值 $y$，时间界应减去 $\log_2 y$。这里只统计层数，未限制后续是否归零。

**证明。** 对每个被计数的起点选首次正时间到达。记 $P=y2^d$。在长度为 $L$ 的层区间 $[B,B+L]$ 内，仅考虑合法且在 $[N,2N)$ 内的起点，可取 $N\le B\le2N$。以下用 $B$ 代替第 3.2 节窗口的左端点。

1. 初值改为 $y$ 后，前缀估计为 $TQ_T\le P\le(T+d)(Q_T+1)$。若 $P(L+d)<B^2$，则仍至多两种前缀。事实上 $F=\lfloor P/B\rfloor$ 时 $Q_T\le F$，而 $F(L+d)<B$。若 $Q_T+1<F$，则 $(B+L+d)(Q_T+1)<BF\le P$，矛盾。
2. 若首次到达长度 $h<d$，记其编码为 $c$、端值为 $s\in\{0,1\}$。因前一步余数为正，最后一次必减模数，故 $c$ 为正奇数。整数 $b=2^{d-h}c$ 满足
   $$
   \frac{P}{B+L+d+1}\le b\le\frac{P}{B+1}.
   $$
   区间宽度小于 1，至多有一个 $b$。提取其中的 2 因子唯一恢复 $h,c$，固定长度后也恢复了字。由 $2^hy=Tc+D+s$，每个端值至多对应一个 $T$。所以短于 $d$ 的命中起点总数至多 2。此处不要求各返回区间互不重叠。
3. 当 $d\le h\le H$ 时，同一前缀的三点仍满足第 3.1 节的两条余数差等式，因为三处的初值相同。尾字端值改成 0 只会减小误差上界。因此第 3.2 节的排除五点论证仍成立，条件是前两式里的 $2^d$ 换成 $P$，后两式不变。
4. 取初始长度 $L_0=\lfloor N^{\varepsilon/3}/1024\rfloor$。处理 $L\le L_0$ 且 $L\ge\max(65536,\lceil3\log_2N\rceil)$ 的窗口。若 $y>N^2/(4L)$，下面选择的非负 $d$ 会不存在。但在非空情形必有 $y<2N$，而 $L\le N/1024$，所以这一问题不会发生。取最大的非负整数 $d$ 使 $P\le N^2/(4L)$，则 $N^2/(8L)<P\le N^2/(4L)$ 且 $d\le2\log_2N\le L$。再取
   $$
   q=\lfloor N/(64L)\rfloor,\qquad m=\lceil32\sqrt L\rceil .
   $$
   于是 $P(L+d)\le N^2/2<B^2$，且 $B+L+d\le3N$，$q+1\le N/(32L)$，故 $(B+L+d)(q+1)<P$。又 $q\ge N/(128L)$，所以 $m^2q\ge8N>2(B+L+d)$。若 $d>H$，直接由第 2 步结束。否则
   $$
   (L^2+2L)2^{H-d}\le 3L^2\frac{y2^H}{P}
     <24L^3N^{1-\varepsilon}\le N\le B.
   $$
5. 删去至多两个短于 $d$ 的起点。取剩余最左端点，以它为左端覆盖连续 $m$ 个整数，再从未覆盖的最左端重复。若需要五个这样的区间，就出现五个间距至少 $m$ 的长命中起点，与第 3 步矛盾。故至多四个子区间，每个的长度至多 $33\sqrt L$。可向右略作扩充至整数长度，仍只统计原集合中的点。
6. 递归 $j$ 层后长度至多 $33^2L_0^{1/2^j}$。取 $j=\lceil\log_2\log_2 N\rceil$ 即低于停止阈值，整棵递归树有 $O((\log N)^2)$ 个节点。每个内部节点只另外计入至多 2 个起点，每个叶子朴素计数为 $O(\log N)$，故每个初始窗口有 $O((\log N)^3)$ 个起点。用 $O_\varepsilon(N^{1-\varepsilon/3})$ 个初始窗口覆盖 $[N,2N)$ 即得。

**直接推论。** 对任意一条轨道，统计其在 $[N,2N)$ 内访问余数 1 的次数。取 $y=1$，把相邻访问间隔分成不超过 $H=\lfloor(3-\varepsilon)\log_2N\rfloor$ 和大于 $H$ 两类。前者由上述命题控制，后者至多 $N/H$，另加最后一个点。因此一致地有
$$
\limsup_{N\to\infty}\frac{\log_2 N}{N}
\sup_{\text{合法轨道}}\#\{T\in[N,2N):\text{余数为 }1\}\ \le\ \frac13.
$$
先固定 $\varepsilon$ 取上极限，再令 $\varepsilon\downarrow0$。这个上界允许访问次数无限增长，不能推出 NoChain。

## 5　复编、实验与未决问题

- 在临时空目录按依赖关系编译 26 个模块，退出码为 0，零警告。审查全部 216 条公开 theorem，其中新增 4 个模块共 713 行、26 条公开 theorem。只出现 propext、Classical.choice、Quot.sound 的子集。源码无 sorry、admit、自设 axiom 或 native_decide。第 4 节的推广与渐近计数不计入形式化结果。
- 对 $1\le T\le1024$ 的 1,024 个单位起点逐步计算，每个上限 500,000 步，全部归零。共记录 2,838 次正时间返回，对每个起点的访问列表任取三项，核对 6,030 组两段不等式。相同后缀可能在不同初值中重复。$(157,1)$ 的访问层依次为 $157,171,431,1503,2943,6059,6619$。
- 对 $5\le m\le17$ 的全部 $2^m\le T<2^{m+1}$ 检查 $1\le h\le3m$，共 111 个 $(T,h)$ 使余数回到 1。另对显式窗口做 524 组参数核对，并逐步验证 $T=2^{4100}-4101$ 的首次返回长为 4,100。没有将参数核对算作六次真实返回的样本。
- 在解压后的工程目录运行下列命令。依赖 Lean 4.33.1 和 Python 标准库。脚本从源码生成临时编译件，日志写入 verification_R24。

~~~text
python verification_R24/rebuild.py
python round24_precheck.py
~~~

[重编日志](verification_R24/rebuild.log)　[公理清单](verification_R24/Audit.log)　[实验日志](verification_R24/precheck.log)　[实验代码](round24_precheck.py)

**仍缺两项证明。** 一是从任意合法的较大余数起点证明最终有某个到达 0 或 1 的字，二是排除间隔可以任意大的无限单位返回链。本轮下界限制返回过于频繁的轨道；若相邻层数每次都翻倍，这些间隔不等式完全允许它们存在，当然也没有证明这种层序列满足真实返回等式。下一项可检验的研究目标是研究长返回的**终点为何不能继续作为无限多条后续边的起点**。仅改进上述对数下界不会自动给出终止性。

