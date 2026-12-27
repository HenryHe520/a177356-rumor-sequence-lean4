# H1Half　平方阈值判别终止

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X30129b53de49) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/ee9f2fa9929a2b75_H1Half.log)

本次归组为 压缩包版本。4 条公开定理，8 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `ee9f2fa9929a2b75`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Spacing · 4cf4a1](H1Spacing_4cf4a188.md)

**直接引用本版**　[H1Strict · fcfab3](H1Strict_fcfab38a.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md)

**同名其他版本**　[H1Half · 6c39c1](H1Half_6c39c14c.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Half.lean](../全库检索.html#X30129b53de49)
- [历史存档/归档包/H1_351_Lean.zip!/H1Half.lean](../全库检索.html#X9b0497dff48a)

## 声明顺序与原签名


### L10　`RumorH1.Half.bands`

[私有 theorem](../全库检索.html#X30129b53de49:10)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem bands {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (h : Data t x (2^(v*n)) L s) (hs : 2^(v*m) ≤ s)
    (hd : 2*(v*n) < s) (hm : v+2 ≤ m) (r : Nat) (hr : m ≤ r) (hr' : r ≤ n) :
    ∃ c, Fits (Near t x (2^(v*n)) L s (2^(v*r))) c ∧
      c + 2^(v*n+v-r) ≤ 2^(v*n-2)
```

### L51　`RumorH1.Half.poly`

[私有 theorem](../全库检索.html#X30129b53de49:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem poly (b : Nat) (hb : 16 ≤ b) : 10*b*b+8 ≤ 2^b
```

### L63　`RumorH1.Half.sizes`

[私有 theorem](../全库检索.html#X30129b53de49:63)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem sizes (hv : v = 2*u+1) (hm : t+v+20 ≤ m)
    (hn : n = v*m+6*u+10) (he : L = 2*(v*n)+5) :
    m ≤ n ∧ t ≤ 2^(v*n) ∧ 2^(v*m) ≤ 2^(v*n) ∧ L+1 < 2^(v*m)
```

### L78　`RumorH1.Half.large`

[私有 theorem](../全库检索.html#X30129b53de49:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem large (h1 : t ≤ 2^(v*n)) (h2 : L+1 ≤ 2^(v*n))
    (he : L = 2*(v*n)+5) :
    let N
```

### L94　`RumorH1.Half.budget`

[私有 theorem](../全库检索.html#X30129b53de49:94)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem budget {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (hn : n = v*m+6*u+10)
    (he : L = 2*(v*n)+5) :
    Fits (fun i => i < 2^(v*n) ∧ ¬ Good t x (2^(v*n)) L (2^(v*m)) i)
      (2^(v*n-2))
```

### L122　`RumorH1.Half.dies_half`

[公开 theorem](../全库检索.html#X30129b53de49:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_half {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (hl : xs.length ≤ 2^u) (hv : v = 2*u+1) :
    Dies t x
```

### L164　`RumorH1.Half.gain`

[私有 theorem](../全库检索.html#X30129b53de49:164)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem gain (a k : Nat) :
    a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1)
```

### L178　`RumorH1.Half.shrink`

[私有 theorem](../全库检索.html#X30129b53de49:178)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem shrink {a v : Nat} (ha0 : 0 < a) (h : a < 2^v) :
    ∃ k u : Nat, a^k ≤ 2^u ∧ 2*u+1 ≤ v*(2*k)
```

### L203　`RumorH1.Half.blocks`

[私有 theorem](../全库检索.html#X30129b53de49:203)　公理依赖为 propext, Quot.sound

```lean
private theorem blocks {xs : List (List Nat)} (hc : Cover t x v xs) (k : Nat) :
    ∃ ys, Cover t x (v*k) ys ∧ ys.length = xs.length^k
```

### L226　`RumorH1.Half.dies_of_square`

[公开 theorem](../全库检索.html#X30129b53de49:226)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_of_square {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (h : xs.length^2 < 2^v) : Dies t x
```

### L238　`RumorH1.Half.square_bound`

[公开 theorem](../全库检索.html#X30129b53de49:238)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem square_bound {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) : 2^v ≤ xs.length^2
```

### L242　`RumorH1.Half.dies_iff_square`

[公开 theorem](../全库检索.html#X30129b53de49:242)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_iff_square (hx : x ≤ t) :
    Dies t x ↔ ∃ v xs, Cover t x v xs ∧ xs.length^2 < 2^v
```
