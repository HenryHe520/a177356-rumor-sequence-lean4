# H1Prices　峰值、局部与标记代价

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X69963d506d44) · [压缩包](../../历史存档/归档包/H1_351_Lean.zip) · [原始审计输出](../核查/Lean日志/24a18f4f3a5e8423_H1Prices.log)

本次归组为 压缩包版本。4 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `24a18f4f3a5e8423`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Bands · 8d940f](H1Bands_8d940f82.md)

**直接引用本版**　[Audit · 0e6d0d](Audit_0e6d0d72.md)

**同名其他版本**　[H1Prices · 04b681](H1Prices_04b68179.md)

## 版本出处

- [历史存档/归档包/H1_351_Lean.zip!/H1Prices.lean](../全库检索.html#X69963d506d44)

## 声明顺序与原签名


### L5　`RumorH1.Prices.Peak`

[公开 def](../全库检索.html#X69963d506d44:5)　随模块编译

```lean
def Peak (U : Nat → Int) (N i : Nat) : Prop
```

### L8　`RumorH1.Prices.last`

[私有 theorem](../全库检索.html#X69963d506d44:8)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem last (U : Nat → Int) (A : Int) (h0 : A ≤ U 0) (N : Nat) :
    ∃ i, i ≤ N ∧ A ≤ U i ∧ ∀ j, i < j → j ≤ N → U j < A
```

### L22　`RumorH1.Prices.peak_bound`

[公开 theorem](../全库检索.html#X69963d506d44:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem peak_bound {U : Nat → Int} {N C : Nat} {B : Int}
    (hb : 0 < B) (hs : ∀ i, i < N → U i-B ≤ U (i+1))
    (hf : Fits (Peak U N) C) : U 0-U N ≤ C*B
```

### L65　`RumorH1.Prices.finite_bound`

[公开 theorem](../全库检索.html#X69963d506d44:65)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem finite_bound {t x N l H J D : Nat} {B : Int} {U : Nat → Int}
    (h : Scale t x N l H J D) (hD : 4 ≤ D)
    (hb : 0 < B) (hs : ∀ i, i < N → U i-B ≤ U (i+1))
    (dict : Nat → List (List Nat))
    (hc : ∀ d, 1 ≤ d → d ≤ l → ∀ i, i+d ≤ N → U (i+d) < U i → word t x i d ∈ dict d)
    (r : Nat) (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    U 0-U N ≤ ((budget N D dict r + (dict l).length + l : Nat) : Int)*B
```

### L103　`RumorH1.Prices.local_bound`

[公开 theorem](../全库检索.html#X69963d506d44:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem local_bound {t x a m l C : Nat} {U : Nat → Int} {B : Int}
    (hb : 0 < B) (hs : ∀ i, i < m → U i-B ≤ U (i+1))
    (dict : Nat → List (List Nat))
    (hc : ∀ d, 1 ≤ d → d ≤ l → ∀ i, i+d ≤ m → U (i+d) < U i →
      word t x (a+i) d ∈ dict d)
    (hf : Fits (fun i => i+l ≤ m ∧ ∀ d, 1 ≤ d → d ≤ l → word t x (a+i) d ∈ dict d) C) :
    U 0-U m ≤ ((C+l : Nat) : Int)*B
```

### L121　`RumorH1.Prices.mark_bound`

[公开 theorem](../全库检索.html#X69963d506d44:121)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mark_bound {t x N l H J D r : Nat}
    (h : Scale t x N l H J D) (hD : 4 ≤ D)
    (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r)
    (dict : Nat → List (List Nat)) (hzero : [] ∈ dict 0) :
    Fits (fun i => i < N ∧ ∀ d, 1 ≤ d → d ≤ l → word t x i d ∈ dict d)
      (budget N D dict r + (dict l).length)
```
