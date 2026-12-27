# H1ReturnTriple　相邻回返中的短段排除

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X1cfa7b30345b) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/6eb32aa2e12e3a6c_H1ReturnTriple.log)

本次归组为 压缩包版本。8 条公开定理，3 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `6eb32aa2e12e3a6c`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ReturnGap · c2d47d](H1ReturnGap_c2d47d61.md)

**直接引用本版**　[H1Six · 74b659](H1Six_74b65905.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ReturnTriple · c60955](H1ReturnTriple_c60955bf.md)

## 版本出处

- [历史存档/归档包/A177356_H1_density.zip!/H1ReturnTriple.lean](../全库检索.html#X6e0c37c56fb2)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ReturnTriple.lean](../全库检索.html#X3f5d68ab7623)
- [历史存档/归档包/H1_331_Lean.zip!/H1ReturnTriple.lean](../全库检索.html#X1cfa7b30345b)
- [历史存档/归档包/H1_351_Lean.zip!/H1ReturnTriple.lean](../全库检索.html#X38810f5a0a4d)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ReturnTriple.lean](../全库检索.html#Xc3c7ec69a768)

## 声明顺序与原签名


### L10　`RumorH1.ReturnTriple.suffix_grid`

[公开 theorem](../全库检索.html#X1cfa7b30345b:10)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem suffix_grid {B z l J : Nat} (hz : z ≤ B) (hl : l ≤ J)
    (hr : run B z l = 1) :
    ∃ y e : Nat, y < 2^J ∧ e ≤ 2*2^J ∧ B*y + e = 2^J*z
```

### L39　`RumorH1.ReturnTriple.determinant`

[公开 theorem](../全库检索.html#X1cfa7b30345b:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem determinant {T p r Q W x y z a b c u v w : Nat}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hW : 0 < W)
    (hs : x = z+(p+r)*Q) (hm : y = z+r*Q)
    (ha : a < W) (hu : u ≤ 2*W) (hv : v ≤ 2*W) (hw : w ≤ 2*W)
    (h0 : T*a + u = W*x) (h1 : (T+p)*b + v = W*y)
    (h2 : (T+p+r)*c + w = W*z)
    (hlo : 2*T+p*r < p*r*Q)
    (hhi : (p*r+2*(p+r))*W ≤ T+p) : False
```

### L78　`RumorH1.ReturnTriple.pref`

[公开 def](../全库检索.html#X1cfa7b30345b:78)　随模块编译

```lean
def pref (T d : Nat)
```

### L80　`RumorH1.ReturnTriple.pref_drop`

[私有 theorem](../全库检索.html#X1cfa7b30345b:80)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pref_drop {T k d : Nat} (ht : 1 ≤ T)
    (he : pref T d = pref (T+k) d) :
    run T 1 d = run (T+k) 1 d + k * pref T d
```

### L92　`RumorH1.ReturnTriple.suffix_of_return`

[私有 theorem](../全库检索.html#X1cfa7b30345b:92)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem suffix_of_return {T d h H : Nat} (ht : 1 ≤ T)
    (hd : d ≤ h) (hh : h ≤ H) (he : run T 1 h = 1) :
    ∃ y e : Nat, y < 2^(H-d) ∧ e ≤ 2*2^(H-d) ∧
      (T+d)*y + e = 2^(H-d)*run T 1 d
```

### L100　`RumorH1.ReturnTriple.triple`

[公开 theorem](../全库检索.html#X1cfa7b30345b:100)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem triple {T p r d h i j H : Nat}
    (ht : 1 ≤ T) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (h0 : run T 1 h = 1) (h1 : run (T+p) 1 i = 1) (h2 : run (T+p+r) 1 j = 1)
    (hh : d ≤ h ∧ h ≤ H) (hi : d ≤ i ∧ i ≤ H) (hj : d ≤ j ∧ j ≤ H)
    (he1 : pref T d = pref (T+p) d) (he2 : pref T d = pref (T+p+r) d)
    (hlo : 2*(T+d)+p*r < p*r*pref T d) :
    T+d+p < (p*r+2*(p+r))*2^(H-d)
```

### L122　`RumorH1.ReturnTriple.pref_bounds`

[公开 theorem](../全库检索.html#X1cfa7b30345b:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pref_bounds {T d : Nat} (ht : 1 ≤ T) :
    T * pref T d ≤ 2^d ∧ 2^d ≤ (T+d)*(pref T d+1)
```

### L134　`RumorH1.ReturnTriple.two_codes`

[公开 theorem](../全库检索.html#X1cfa7b30345b:134)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_codes {N L d T : Nat} (hn : 1 ≤ N) (ht : N ≤ T) (hu : T ≤ N+L)
    (hs : 2^d*(L+d) < N*N) :
    pref T d ≤ 2^d/N ∧ 2^d/N ≤ pref T d+1
```

### L157　`RumorH1.ReturnTriple.Window`

[公开 structure](../全库检索.html#X1cfa7b30345b:157)　随模块编译

```lean
structure Window (N L d H m q : Nat) : Prop
```

### L165　`RumorH1.ReturnTriple.LongHit`

[公开 def](../全库检索.html#X1cfa7b30345b:165)　随模块编译

```lean
def LongHit (N L d H T : Nat) : Prop
```

### L168　`RumorH1.ReturnTriple.no_three`

[公开 theorem](../全库检索.html#X1cfa7b30345b:168)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_three {N L d H m q T U V : Nat} (w : Window N L d H m q)
    (ht : LongHit N L d H T) (hu : LongHit N L d H U) (hv : LongHit N L d H V)
    (htu : T+m ≤ U) (huv : U+m ≤ V)
    (h1 : pref T d = pref U d) (h2 : pref T d = pref V d) : False
```

### L207　`RumorH1.ReturnTriple.five`

[私有 theorem](../全库检索.html#X1cfa7b30345b:207)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem five {A : Nat → Nat} {Q : Nat}
    (ha : ∀ i, i < 5 → A i ≤ Q ∧ Q ≤ A i+1)
    (hn : ∀ i j k, i < j → j < k → k < 5 → A i = A j → A i = A k → False) : False
```

### L227　`RumorH1.ReturnTriple.no_five`

[公开 theorem](../全库检索.html#X1cfa7b30345b:227)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_five {N L d H m q : Nat} (w : Window N L d H m q) (A : Nat → Nat)
    (ha : ∀ i, i < 5 → LongHit N L d H (A i))
    (hs : ∀ i j, i < j → j < 5 → A i+m ≤ A j) : False
```

### L239　`RumorH1.ReturnTriple.no_six`

[公开 theorem](../全库检索.html#X1cfa7b30345b:239)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_six {N L d H m q : Nat} (w : Window N L d H m q) (A g : Nat → Nat)
    (ha : ∀ i, i < 6 → N ≤ A i ∧ A i + g i ≤ N+L ∧
      1 ≤ g i ∧ g i ≤ H ∧ run (A i) 1 (g i) = 1)
    (hs : ∀ i j, i < j → j < 6 → A i+m ≤ A j ∧ A i+g i ≤ A j) : False
```
