# H1CarryBounds　进位限制与稀疏情形的无理性

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xeef6686d7689) · [源码文件](../../研究资料/R31/H1CarryBounds.lean) · [原始审计输出](../核查/Lean日志/62d8b60d87bfc39f_H1CarryBounds.log)

本次归组为 R25–35。8 条公开定理，1 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `62d8b60d87bfc39f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SignedTail · b9bdcd](H1SignedTail_b9bdcd58.md)

**直接引用本版**　[H1LayerCost · 3af7f9](H1LayerCost_3af7f92b.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R31/H1CarryBounds.lean](../全库检索.html#Xeef6686d7689)

## 声明顺序与原签名


### L6　`RumorH1.CarryBounds.count`

[公开 def](../全库检索.html#Xeef6686d7689:6)　随模块编译

```lean
def count (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L10　`RumorH1.CarryBounds.HasRatio`

[公开 def](../全库检索.html#Xeef6686d7689:10)　随模块编译

```lean
def HasRatio (u q : Nat) : Prop
```

### L12　`RumorH1.CarryBounds.ratio_carry`

[公开 theorem](../全库检索.html#Xeef6686d7689:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ratio_carry {s q} (hr : Rows s) (hm : Often s) (hq : 1 ≤ q) :
    HasRatio (s 0) q ↔ ∃ N D, Carry (digit s) q D N
```

### L22　`RumorH1.CarryBounds.exp_bound`

[私有 theorem](../全库检索.html#Xeef6686d7689:22)　公理依赖为 propext, Quot.sound

```lean
private theorem exp_bound {q L : Nat} (hl : 1+q ≤ 2^L) (m : Nat) :
    1+q*m ≤ 2^(L*m)
```

### L35　`RumorH1.CarryBounds.exponential`

[公开 theorem](../全库检索.html#Xeef6686d7689:35)　公理依赖为 propext, Quot.sound

```lean
theorem exponential {c q D N L} (hc : Carry c q D N) (hl : 1+q ≤ 2^L)
    {i} (hi : N ≤ i) (n : Nat) :
    2^n * D (i+n) ≤ D i * 2^(L * count c i n)
```

### L52　`RumorH1.CarryBounds.density`

[公开 theorem](../全库检索.html#Xeef6686d7689:52)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem density {c q D N L} (hc : Carry c q D N) (hl : 1+q ≤ 2^L)
    {i b} (hi : N ≤ i) (hb : D i ≤ 2^b) (n : Nat) :
    n ≤ b + L * count c i n
```

### L66　`RumorH1.CarryBounds.zero_run`

[公开 theorem](../全库检索.html#Xeef6686d7689:66)　公理依赖为 propext, Quot.sound

```lean
theorem zero_run {c q D N} (hc : Carry c q D N)
    {i r} (hi : N ≤ i) (hz : ∀ k, k < r → c (i+k)=0) :
    D i = 2^r * D (i+r)
```

### L77　`RumorH1.CarryBounds.carry_bound`

[公开 theorem](../全库检索.html#Xeef6686d7689:77)　公理依赖为 propext, Quot.sound

```lean
theorem carry_bound {c q D N} (hc : Carry c q D N)
    {i M} (hi : N ≤ i) (hm : ∀ j, N ≤ j → j < i → c j ≤ M) :
    D i ≤ D N + q*M
```

### L89　`RumorH1.CarryBounds.gap_bound`

[公开 theorem](../全库检索.html#Xeef6686d7689:89)　公理依赖为 propext, Quot.sound

```lean
theorem gap_bound {c q D N} (hc : Carry c q D N)
    {i r M} (hi : N ≤ i) (hz : ∀ k, k < r → c (i+k)=0)
    (hm : ∀ j, N ≤ j → j < i → c j ≤ M) :
    2^r ≤ D N + q*M
```

### L101　`RumorH1.CarryBounds.Sparse`

[公开 def](../全库检索.html#Xeef6686d7689:101)　随模块编译

```lean
def Sparse (c : Nat → Nat) : Prop
```

### L104　`RumorH1.CarryBounds.sparse_irrational`

[公开 theorem](../全库检索.html#Xeef6686d7689:104)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem sparse_irrational {s} (hr : Rows s) (hm : Often s) (hs : Sparse (digit s)) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q
```

### L116　`RumorH1.CarryBounds.zeros`

[公开 def](../全库检索.html#Xeef6686d7689:116)　随模块编译

```lean
def zeros (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L120　`RumorH1.CarryBounds.zero_cost`

[公开 theorem](../全库检索.html#Xeef6686d7689:120)　公理依赖为 propext, Quot.sound

```lean
theorem zero_cost {c q D N} (hc : Carry c q D N) {i} (hi : N ≤ i) (n : Nat) :
    n + zeros c i n + 2*D (i+n) ≤ q * count c i n + 2*D i
```
