# H1LayerCost　真实层距的块代价

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X2eed6cf6aad6) · [源码文件](../../研究资料/R31/H1LayerCost.lean) · [原始审计输出](../核查/Lean日志/3af7f92bb402ee48_H1LayerCost.log)

本次归组为 R25–35。4 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `3af7f92bb402ee48`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1CarryBounds · 62d8b6](H1CarryBounds_62d8b60d.md)

**直接引用本版**　[H1MirrorCount · 1c57b1](H1MirrorCount_1c57b117.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R31/H1LayerCost.lean](../全库检索.html#X2eed6cf6aad6)

## 声明顺序与原签名


### L9　`RumorH1.LayerCost.factor`

[公开 theorem](../全库检索.html#X2eed6cf6aad6:9)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem factor {t x d g} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1)
    (hg : 2^(g+1) ≤ t+2) (hf : First t x d) :
    2^(g*(col t x d 0+1)+1) ≤ 2^d*(t+2-x)
```

### L64　`RumorH1.LayerCost.one_gap`

[公开 theorem](../全库检索.html#X2eed6cf6aad6:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem one_gap {s} (hc : Chain s) (i g : Nat) (hg : 2^(g+1) ≤ s i+2) :
    s i+1+g*(digit s i+1) ≤ s (i+1)
```

### L78　`RumorH1.LayerCost.block`

[公开 theorem](../全库检索.html#X2eed6cf6aad6:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem block {s} (hc : Chain s) (i g : Nat) (hg : 2^(g+1) ≤ s i+2) (n : Nat) :
    s i + n + g*(n+count (digit s) i n) ≤ s (i+n)
```

### L89　`RumorH1.LayerCost.rational_cost`

[公开 theorem](../全库检索.html#X2eed6cf6aad6:89)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rational_cost {s q L} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hl : 1+q ≤ 2^L) (ha : HasRatio (s 0) q) :
    ∃ N, ∀ i, N ≤ i → ∃ b, ∀ g, 2^(g+1) ≤ s i+2 → ∀ n,
    L*(s i+n)+g*((L+1)*n) ≤ L*s (i+n)+g*b
```
