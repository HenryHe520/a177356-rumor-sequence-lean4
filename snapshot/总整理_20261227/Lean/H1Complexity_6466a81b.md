# H1Complexity　商字字典与复杂度计数界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X0023ee61393f) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/6466a81be9f3e65f_H1Complexity.log)

本次归组为 压缩包版本。12 条公开定理，4 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `6466a81be9f3e65f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SecondDiff · 6a5c53](H1SecondDiff_6a5c533b.md)

**直接引用本版**　[H1Slope · 2dd81e](H1Slope_2dd81e15.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Complexity · 500d82](H1Complexity_500d821e.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Complexity.lean](../全库检索.html#X0023ee61393f)
- [历史存档/归档包/H1_351_Lean.zip!/H1Complexity.lean](../全库检索.html#Xcc6399c6500f)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Complexity.lean](../全库检索.html#Xddc7b6e79586)

## 声明顺序与原签名


### L7　`RumorH1.Complexity.word`

[公开 def](../全库检索.html#X0023ee61393f:7)　随模块编译

```lean
def word (t x i L : Nat)
```

### L8　`RumorH1.Complexity.dz`

[公开 def](../全库检索.html#X0023ee61393f:8)　随模块编译

```lean
def dz (t x i j : Nat) : Int
```

### L9　`RumorH1.Complexity.dt`

[公开 def](../全库检索.html#X0023ee61393f:9)　随模块编译

```lean
def dt (i j : Nat) : Int
```

### L11　`RumorH1.Complexity.affine`

[公开 theorem](../全库检索.html#X0023ee61393f:11)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem affine {t x : Nat} (hx : x ≤ t) (i L : Nat) :
    (run t x (i+L) : Int) + (Cw (word t x i L) : Int) * ((t : Int)+i) +
      (Dw (word t x i L) : Int) = ((2^L : Nat) : Int) * (run t x i : Int)
```

### L19　`RumorH1.Complexity.diff`

[公开 theorem](../全库检索.html#X0023ee61393f:19)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem diff {t x i j L : Nat} (hx : x ≤ t) (he : word t x i L = word t x j L) :
    dz t x (i+L) (j+L) =
      ((2^L : Nat) : Int) * dz t x i j - dt i j * (Cw (word t x i L) : Int)
```

### L28　`RumorH1.Complexity.product_bound`

[私有 theorem](../全库检索.html#X0023ee61393f:28)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem product_bound {a b c d : Int}
    (ha : -c ≤ a ∧ a ≤ c) (hb : -d ≤ b ∧ b ≤ d) :
    -(c*d) ≤ a*b ∧ a*b ≤ c*d
```

### L46　`RumorH1.Complexity.small_multiple`

[公开 theorem](../全库检索.html#X0023ee61393f:46)　公理依赖为 propext, Quot.sound

```lean
theorem small_multiple {m z w : Int} (hm : 0 < m) (he : m*z = w)
    (hw : -m < w ∧ w < m) : z = 0
```

### L59　`RumorH1.Complexity.collinear`

[公开 theorem](../全库检索.html#X0023ee61393f:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem collinear {t x i j l N L : Nat} (hx : x ≤ t)
    (hi : i ≤ N) (hj : j ≤ N) (hl : l ≤ N)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (h1 : word t x i L = word t x j L) (h2 : word t x i L = word t x l L) :
    dt i j * dz t x i l = dt i l * dz t x i j
```

### L86　`RumorH1.Complexity.Alone`

[公开 def](../全库检索.html#X0023ee61393f:86)　随模块编译

```lean
def Alone (t x N L i : Nat) : Prop
```

### L89　`RumorH1.Complexity.predicted`

[公开 def](../全库检索.html#X0023ee61393f:89)　随模块编译

```lean
def predicted (t x i j d : Nat) : Int
```

### L92　`RumorH1.Complexity.predicted_step`

[公开 theorem](../全库检索.html#X0023ee61393f:92)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem predicted_step (t x i j d : Nat) :
    predicted t x i j (d+1) =
      2*predicted t x i j d - dt i j * (Cw (word t x (i+d) 1) : Int)
```

### L104　`RumorH1.Complexity.suffix_one`

[私有 theorem](../全库检索.html#X0023ee61393f:104)　公理依赖为 propext, Quot.sound

```lean
private theorem suffix_one {t x a b L : Nat}
    (he : word t x a (L+1) = word t x b (L+1)) :
    word t x (a+1) L = word t x (b+1) L
```

### L113　`RumorH1.Complexity.propagate_step`

[私有 theorem](../全库检索.html#X0023ee61393f:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem propagate_step {t x i j a b c N L d : Nat} (hx : x ≤ t)
    (ha : a < N) (hb : b < N) (hc : c ≤ N) (hne : a ≠ b)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (hab : word t x a (L+1) = word t x b (L+1))
    (hac : word t x (a+1) L = word t x c L) (had : a = i+d)
    (hprev : dt i j * dz t x a b = dt a b * predicted t x i j d) :
    dt i j * dz t x (a+1) c = dt (a+1) c * predicted t x i j (d+1)
```

### L133　`RumorH1.Complexity.transport`

[公开 theorem](../全库检索.html#X0023ee61393f:133)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem transport {t x N L i j d : Nat} (hx : x ≤ t)
    (hj : j < N) (hi : i+d < N) (hsize : 2*(N*(t+N+L)) < 2^L)
    (hstart : word t x i L = word t x j L)
    (hm : ∀ a, i ≤ a → a < i+d → ¬ Alone t x N (L+1) a) :
    ∀ c, c ≤ N → word t x (i+d) L = word t x c L →
      dt i j * dz t x (i+d) c = dt (i+d) c * predicted t x i j d
```

### L158　`RumorH1.Complexity.predicted_ne`

[公开 theorem](../全库检索.html#X0023ee61393f:158)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem predicted_ne {t x i p : Nat} (hx : x ≤ t)
    (hp : 1 ≤ p) (hlive : 1 ≤ run t x i) :
    predicted t x i (i+p) p ≠ dz t x i (i+p)
```

### L181　`RumorH1.Complexity.separating_word`

[公开 theorem](../全库检索.html#X0023ee61393f:181)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem separating_word {t x i j N L : Nat} (hx : x ≤ t)
    (hpos : 1 ≤ run t x i) (hij : i < j) (hj : j < N)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (hw : word t x i (L+1) = word t x j (L+1)) :
    ∃ a, i < a ∧ a < j ∧ Alone t x N (L+1) a
```

### L207　`RumorH1.Complexity.list_collision`

[公开 theorem](../全库检索.html#X0023ee61393f:207)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem list_collision (xs : List (List Nat)) (f : Nat → List Nat)
    (hf : ∀ i ≤ xs.length, f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j
```

### L217　`RumorH1.Complexity.filter_total`

[私有 theorem](../全库检索.html#X0023ee61393f:217)　公理依赖为 propext, Quot.sound

```lean
private theorem filter_total (p : List Nat → Bool) (xs : List (List Nat)) :
    (xs.filter p).length + (xs.filter (fun a => !(p a))).length = xs.length
```

### L224　`RumorH1.Complexity.count_by_type`

[公开 theorem](../全库检索.html#X0023ee61393f:224)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem count_by_type {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L)
    (us rs : List (List Nat))
    (hu : ∀ i, i < N → Alone t x N (L+1) i → word t x i (L+1) ∈ us)
    (hr : ∀ i, i < N → ¬ Alone t x N (L+1) i → word t x i (L+1) ∈ rs) :
    N < (us.length+1)*(rs.length+1)
```

### L272　`RumorH1.Complexity.complexity_bound`

[公开 theorem](../全库检索.html#X0023ee61393f:272)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem complexity_bound {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L)
    (xs : List (List Nat)) (hcover : ∀ i, i < N → word t x i (L+1) ∈ xs) :
    4*N < (xs.length+2)^2
```

### L308　`RumorH1.Complexity.dictionary`

[公开 def](../全库检索.html#X0023ee61393f:308)　随模块编译

```lean
def dictionary (t x N l : Nat)
```

### L311　`RumorH1.Complexity.dictionary_bound`

[公开 theorem](../全库检索.html#X0023ee61393f:311)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dictionary_bound {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L) :
    4*N < ((dictionary t x N (L+1)).length+2)^2
```
