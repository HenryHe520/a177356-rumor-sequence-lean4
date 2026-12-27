# H1Slope　有理斜率、两尺度与缩放计数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X9085d3f21681) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/2dd81e15a8fbd215_H1Slope.log)

本次归组为 压缩包版本。7 条公开定理，3 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `2dd81e15a8fbd215`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Complexity · 6466a8](H1Complexity_6466a81b.md) · [H1ReturnGap · c2d47d](H1ReturnGap_c2d47d61.md)

**直接引用本版**　[H1Entropy · 042cb5](H1Entropy_042cb501.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Slope · 450d99](H1Slope_450d9946.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Slope.lean](../全库检索.html#X9085d3f21681)
- [历史存档/归档包/H1_351_Lean.zip!/H1Slope.lean](../全库检索.html#Xc85f69b91832)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Slope.lean](../全库检索.html#X1d8f563d9096)

## 声明顺序与原签名


### L6　`RumorH1.Slope.margins`

[私有 theorem](../全库检索.html#X9085d3f21681:6)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem margins {t x N L a : Nat} (hx : x ≤ t) (ha : a ≤ N)
    (hp : 1 ≤ run t x a) (hs : (t+N+L+1)^2 < 2^L) :
    t+N+L < Cw (word t x a L) ∧ Cw (word t x a L) + (t+N+L) < 2^L
```

### L36　`RumorH1.Slope.slope_between`

[公开 theorem](../全库检索.html#X9085d3f21681:36)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slope_between {t x N L a b : Nat} (hx : x ≤ t)
    (ha : a < b) (hb : b ≤ N) (hp : 1 ≤ run t x a)
    (hs : (t+N+L+1)^2 < 2^L) (he : word t x a L = word t x b L) :
    0 < dz t x a b ∧ dz t x a b < dt a b
```

### L62　`RumorH1.Slope.transfer_lt`

[私有 theorem](../全库检索.html#X9085d3f21681:62)　公理依赖为 propext, Quot.sound

```lean
private theorem transfer_lt {p u v y : Int} (hp : 0 < p)
    (h : 0 < v ∧ v < u) (he : p*v = u*y) : 0 < y ∧ y < p
```

### L72　`RumorH1.Slope.predicted_add`

[公开 theorem](../全库检索.html#X9085d3f21681:72)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem predicted_add (t x i j a d : Nat) :
    predicted t x i j (a+d) = ((2^d : Nat) : Int) * predicted t x i j a -
      dt i j * (Cw (word t x (i+a) d) : Int)
```

### L84　`RumorH1.Slope.Segment`

[公开 structure](../全库检索.html#X9085d3f21681:84)　随模块编译

```lean
structure Segment (t x N L i j n : Nat) : Prop
```

### L97　`RumorH1.Slope.interior`

[公开 theorem](../全库检索.html#X9085d3f21681:97)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem interior (h : Segment t x N L i j n) {k : Nat} (hk : k < n) :
    0 < predicted t x i j k ∧ predicted t x i j k < dt i j
```

### L119　`RumorH1.Slope.predict_inj`

[公开 theorem](../全库检索.html#X9085d3f21681:119)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem predict_inj (h : Segment t x N L i j n) {a b : Nat}
    (hab : a < b) (hb : b+L < n) :
    predicted t x i j a ≠ predicted t x i j b
```

### L151　`RumorH1.Slope.distinct_short`

[公开 theorem](../全库检索.html#X9085d3f21681:151)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem distinct_short (h : Segment t x N L i j n) {a b d : Nat}
    (hab : a < b) (hb : b+L < n) (hd : d ≤ L) (hg : j ≤ i+2^d) :
    word t x (i+a) d ≠ word t x (i+b) d
```

### L168　`RumorH1.Slope.codes`

[私有 def](../全库检索.html#X9085d3f21681:168)　随模块编译

```lean
private def codes (xs : List (List Nat)) (r : List Nat)
```

### L171　`RumorH1.Slope.code_count`

[私有 theorem](../全库检索.html#X9085d3f21681:171)　公理依赖为 propext

```lean
private theorem code_count (xs : List (List Nat)) (r : List Nat) :
    (codes xs r).length = r.length * xs.length
```

### L180　`RumorH1.Slope.two_scales`

[公开 theorem](../全库检索.html#X9085d3f21681:180)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_scales {d : Nat} (hx : x ≤ t)
    (hp : ∀ a, a < N → 1 ≤ run t x a)
    (hl : 2*(N*(t+N+L)) < 2^L) (hm : (t+N+L+1)^2 < 2^L)
    (hd : d ≤ L) (xs ys : List (List Nat))
    (hxs : ∀ a, a < N → word t x a (L+1) ∈ xs)
    (hys : ∀ a, a < N → word t x a d ∈ ys) :
    let s
```

### L251　`RumorH1.Slope.scaled_count`

[公开 theorem](../全库检索.html#X9085d3f21681:251)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem scaled_count {d : Nat} (hx : x ≤ t)
    (hp : ∀ a, a < N → 1 ≤ run t x a)
    (hl : 2*(N*(t+N+L)) < 2^L) (hm : (t+N+L+1)^2 < 2^L)
    (hd : d ≤ L) (xs ys : List (List Nat))
    (hxs : ∀ a, a < N → word t x a (L+1) ∈ xs)
    (hys : ∀ a, a < N → word t x a d ∈ ys)
    (hq : 2*xs.length ≤ 2^d) :
    N ≤ 2*((ys.length+L+2)*(xs.length+1))
```
