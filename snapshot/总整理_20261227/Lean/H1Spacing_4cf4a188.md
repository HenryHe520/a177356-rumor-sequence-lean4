# H1Spacing　起点分离、分母分带和例外

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd150a08c5adb) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/4cf4a188ec83eea5_H1Spacing.log)

本次归组为 压缩包版本。7 条公开定理，2 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `4cf4a188ec83eea5`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Entropy · 042cb5](H1Entropy_042cb501.md)

**直接引用本版**　[H1Half · ee9f2f](H1Half_ee9f2fa9.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md)

**同名其他版本**　[H1Spacing · d034c8](H1Spacing_d034c8bb.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Spacing.lean](../全库检索.html#Xd150a08c5adb)
- [历史存档/归档包/H1_351_Lean.zip!/H1Spacing.lean](../全库检索.html#X0c107f67fa2d)

## 声明顺序与原签名


### L8　`RumorH1.Spacing.cross_bound`

[私有 theorem](../全库检索.html#Xd150a08c5adb:8)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem cross_bound {p q a b : Int} (ha : 0 < a ∧ a < p)
    (hb : 0 < b ∧ b < q) :
    -(p*q) < q*a-p*b ∧ q*a-p*b < p*q
```

### L22　`RumorH1.Spacing.recover`

[公开 theorem](../全库检索.html#Xd150a08c5adb:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem recover (h : Segment t x N L i j s) (g : Segment t x N L a b s)
    (hd : d < s) (hl : L+1 < s) (hq : (j-i)*(b-a) ≤ 2^d)
    (he : word t x i d = word t x a d) :
    word t x i (L+1) = word t x a (L+1)
```

### L54　`RumorH1.Spacing.Fits`

[公开 def](../全库检索.html#Xd150a08c5adb:54)　随模块编译

```lean
def Fits (P : Nat → Prop) (n : Nat) : Prop
```

### L58　`RumorH1.Spacing.fits_mono`

[公开 theorem](../全库检索.html#Xd150a08c5adb:58)　无公理依赖

```lean
theorem fits_mono {P R : Nat → Prop} {m n : Nat} (h : Fits P m)
    (hsub : ∀ i, R i → P i) (hm : m ≤ n) : Fits R n
```

### L64　`RumorH1.Spacing.fits_split`

[公开 theorem](../全库检索.html#Xd150a08c5adb:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem fits_split {P R T : Nat → Prop} {m n : Nat}
    (a1 : Fits P m) (a2 : Fits R n) (h : ∀ i, T i → P i ∨ R i) :
    Fits T (m+n)
```

### L86　`RumorH1.Spacing.fits_tag`

[公开 theorem](../全库检索.html#Xd150a08c5adb:86)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem fits_tag {P : Nat → Prop} {m n : Nat}
    (tag : Nat → Nat) (w : Nat → List Nat) (xs : List (List Nat))
    (hl : xs.length ≤ n)
    (ht : ∀ i, P i → tag i < m) (hw : ∀ i, P i → w i ∈ xs)
    (hi : ∀ i j, P i → P j → i < j → tag i = tag j → w i = w j → False) :
    Fits P (m*n)
```

### L117　`RumorH1.Spacing.Next`

[公开 def](../全库检索.html#Xd150a08c5adb:117)　随模块编译

```lean
def Next (t x N L i Q : Nat) : Prop
```

### L120　`RumorH1.Spacing.Good`

[公开 def](../全库检索.html#Xd150a08c5adb:120)　随模块编译

```lean
def Good (t x N L s i : Nat) : Prop
```

### L123　`RumorH1.Spacing.Near`

[公开 def](../全库检索.html#Xd150a08c5adb:123)　随模块编译

```lean
def Near (t x N L s Q i : Nat) : Prop
```

### L126　`RumorH1.Spacing.Data`

[公开 structure](../全库检索.html#Xd150a08c5adb:126)　随模块编译

```lean
structure Data (t x N L s : Nat) : Prop
```

### L133　`RumorH1.Spacing.no_near`

[公开 theorem](../全库检索.html#Xd150a08c5adb:133)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_near (h : Data t x N L s) {Q : Nat} (hq : Q ≤ s) :
    Fits (Near t x N L s Q) 0
```

### L142　`RumorH1.Spacing.to_segment`

[私有 theorem](../全库检索.html#Xd150a08c5adb:142)　公理依赖为 propext, Quot.sound

```lean
private theorem to_segment (h : Data t x N L s) (g : Good t x N L s i)
    (ho : i < j) (hj : j < N) (he : word t x i (L+1) = word t x j (L+1)) :
    Segment t x N L i j s
```

### L151　`RumorH1.Spacing.band`

[公开 theorem](../全库检索.html#Xd150a08c5adb:151)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem band (h : Data t x N L s) {P Q B C : Nat}
    (hp : 0 < P) (hn : N ≤ B*P) (hd : d < s) (hq : Q*Q ≤ 2^d)
    {xs : List (List Nat)} (hc : Cover t x d xs) (hl : xs.length ≤ C) :
    Fits (fun i => Near t x N L s Q i ∧ ¬ Next t x N L i P) (B*C)
```

### L174　`RumorH1.Spacing.exceptional`

[公开 theorem](../全库检索.html#Xd150a08c5adb:174)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exceptional {C : Nat} {xs : List (List Nat)} (hc : Cover t x (L+1) xs)
    (hl : xs.length ≤ C) :
    Fits (fun i => i < N ∧ ¬ Good t x N L s i) (s+s*C)
```
