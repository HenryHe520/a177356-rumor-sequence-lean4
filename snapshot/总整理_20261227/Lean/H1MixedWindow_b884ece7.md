# H1MixedWindow　混合回返段的短窗口排除

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X19765c2cc950) · [源码文件](../../研究资料/R31/H1MixedWindow.lean) · [原始审计输出](../核查/Lean日志/b884ece73ce9293e_H1MixedWindow.log)

本次归组为 R25–35。7 条公开定理，4 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `b884ece73ce9293e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ReturnTriple · c60955](H1ReturnTriple_c60955bf.md)

**直接引用本版**　[H1Cells · e63e1e](H1Cells_e63e1e59.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R31/H1MixedWindow.lean](../全库检索.html#X19765c2cc950)

## 声明顺序与原签名


### L12　`RumorH1.MixedWindow.lower_three`

[私有 theorem](../全库检索.html#X19765c2cc950:12)　公理依赖为 propext, Quot.sound

```lean
private theorem lower_three {t h : Nat} (ht : 8 ≤ t) (hh : 2 ≤ h) :
    3*Cw (bits t 1 h) ≤ Dw (bits t 1 h)
```

### L26　`RumorH1.MixedWindow.grid`

[公开 theorem](../全库检索.html#X19765c2cc950:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem grid {T h H : Nat} (ht : 8 ≤ T) (hh : 2 ≤ h) (hle : h ≤ H)
    (hr : 1 ≤ run T 1 h ∧ run T 1 h ≤ 2) :
    ∃ a : Nat, 0 < a ∧ (T+3)*a < 2^H ∧ 2^H ≤ (T+h+2)*a
```

### L62　`RumorH1.MixedWindow.separated`

[公开 theorem](../全库检索.html#X19765c2cc950:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem separated {T U h k H : Nat} (ht : 8 ≤ T) (hh : 2 ≤ h) (hk : 2 ≤ k)
    (hu : T+h ≤ U+1) (hhH : h ≤ H) (hkH : k ≤ H)
    (hr : 1 ≤ run T 1 h ∧ run T 1 h ≤ 2) (hs : 1 ≤ run U 1 k ∧ run U 1 k ≤ 2) :
    (T+3)*(U+3) < (U+k-T)*2^H
```

### L83　`RumorH1.MixedWindow.suffix_grid`

[公开 theorem](../全库检索.html#X19765c2cc950:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem suffix_grid {B z l J : Nat} (hz : z ≤ B) (hl : l ≤ J)
    (hr : run B z l ≤ 2) :
    ∃ y e : Nat, y < 2^J ∧ e ≤ 2*2^J ∧ B*y + e = 2^J*z
```

### L109　`RumorH1.MixedWindow.pref_drop`

[私有 theorem](../全库检索.html#X19765c2cc950:109)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pref_drop {T k d : Nat} (ht : 1 ≤ T)
    (he : pref T d = pref (T+k) d) :
    run T 1 d = run (T+k) 1 d + k * pref T d
```

### L121　`RumorH1.MixedWindow.suffix_of_return`

[私有 theorem](../全库检索.html#X19765c2cc950:121)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem suffix_of_return {T d h H : Nat} (ht : 1 ≤ T)
    (hd : d ≤ h) (hh : h ≤ H) (he : run T 1 h ≤ 2) :
    ∃ y e : Nat, y < 2^(H-d) ∧ e ≤ 2*2^(H-d) ∧
      (T+d)*y + e = 2^(H-d)*run T 1 d
```

### L129　`RumorH1.MixedWindow.triple`

[公开 theorem](../全库检索.html#X19765c2cc950:129)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem triple {T p r d h i j H : Nat}
    (ht : 1 ≤ T) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (h0 : run T 1 h ≤ 2) (h1 : run (T+p) 1 i ≤ 2) (h2 : run (T+p+r) 1 j ≤ 2)
    (hh : d ≤ h ∧ h ≤ H) (hi : d ≤ i ∧ i ≤ H) (hj : d ≤ j ∧ j ≤ H)
    (he1 : pref T d = pref (T+p) d) (he2 : pref T d = pref (T+p+r) d)
    (hlo : 2*(T+d)+p*r < p*r*pref T d) :
    T+d+p < (p*r+2*(p+r))*2^(H-d)
```

### L151　`RumorH1.MixedWindow.LongHit`

[公开 def](../全库检索.html#X19765c2cc950:151)　随模块编译

```lean
def LongHit (N L d H T : Nat) : Prop
```

### L154　`RumorH1.MixedWindow.no_three`

[公开 theorem](../全库检索.html#X19765c2cc950:154)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_three {N L d H m q T U V : Nat} (w : Window N L d H m q)
    (ht : LongHit N L d H T) (hu : LongHit N L d H U) (hv : LongHit N L d H V)
    (htu : T+m ≤ U) (huv : U+m ≤ V)
    (h1 : pref T d = pref U d) (h2 : pref T d = pref V d) : False
```

### L193　`RumorH1.MixedWindow.five`

[私有 theorem](../全库检索.html#X19765c2cc950:193)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem five {A : Nat → Nat} {Q : Nat}
    (ha : ∀ i, i < 5 → A i ≤ Q ∧ Q ≤ A i+1)
    (hn : ∀ i j k, i < j → j < k → k < 5 → A i = A j → A i = A k → False) : False
```

### L213　`RumorH1.MixedWindow.no_five`

[公开 theorem](../全库检索.html#X19765c2cc950:213)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_five {N L d H m q : Nat} (w : Window N L d H m q) (A : Nat → Nat)
    (ha : ∀ i, i < 5 → LongHit N L d H (A i))
    (hs : ∀ i j, i < j → j < 5 → A i+m ≤ A j) : False
```

### L225　`RumorH1.MixedWindow.no_six`

[公开 theorem](../全库检索.html#X19765c2cc950:225)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_six {N L d H m q : Nat} (hN : 8 ≤ N) (w : Window N L d H m q) (A g : Nat → Nat)
    (ha : ∀ i, i < 6 → N ≤ A i ∧ A i + g i ≤ N+L ∧
      2 ≤ g i ∧ g i ≤ H ∧ 1 ≤ run (A i) 1 (g i) ∧ run (A i) 1 (g i) ≤ 2)
    (hs : ∀ i j, i < j → j < 6 → A i+m ≤ A j ∧ A i+g i ≤ A j+1) : False
```
