# H1Half　平方阈值判别终止

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X7a6c6314dc2b) · [源码文件](../../release_bundle/lean/H1Half.lean) · [原始审计输出](../核查/Lean日志/6c39c14c603c3989_H1Half.log)

本次归组为 发布。4 条公开定理，8 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `6c39c14c603c3989`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Spacing · d034c8](H1Spacing_d034c8bb.md)

**直接引用本版**　[H1Strict · cfd33a](H1Strict_cfd33a3a.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Half · ee9f2f](H1Half_ee9f2fa9.md)

## 版本出处

- [release_bundle/lean/H1Half.lean](../全库检索.html#X7a6c6314dc2b)

## 声明顺序与原签名


### L10　`RumorH1.Half.bands`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:10)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem bands {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (h : Data t x (2^(v*n)) L s) (hs : 2^(v*m) ≤ s)
    (hd : 2*(v*n) < s) (hm : v+2 ≤ m) (r : Nat) (hr : m ≤ r) (hr' : r ≤ n) :
    ∃ c, Fits (Near t x (2^(v*n)) L s (2^(v*r))) c ∧
      c + 2^(v*n+v-r) ≤ 2^(v*n-2)
```

### L51　`RumorH1.Half.poly`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem poly (b : Nat) (hb : 16 ≤ b) : 10*b*b+8 ≤ 2^b
```

### L63　`RumorH1.Half.sizes`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:63)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem sizes (hv : v = 2*u+1) (hm : t+v+20 ≤ m)
    (hn : n = v*m+6*u+10) (he : L = 2*(v*n)+5) :
    m ≤ n ∧ t ≤ 2^(v*n) ∧ 2^(v*m) ≤ 2^(v*n) ∧ L+1 < 2^(v*m)
```

### L78　`RumorH1.Half.large`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem large (h1 : t ≤ 2^(v*n)) (h2 : L+1 ≤ 2^(v*n))
    (he : L = 2*(v*n)+5) :
    let N
```

### L94　`RumorH1.Half.budget`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:94)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem budget {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (hn : n = v*m+6*u+10)
    (he : L = 2*(v*n)+5) :
    Fits (fun i => i < 2^(v*n) ∧ ¬ Good t x (2^(v*n)) L (2^(v*m)) i)
      (2^(v*n-2))
```

### L122　`RumorH1.Half.dies_half`

[公开 theorem](../全库检索.html#X7a6c6314dc2b:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_half {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (hl : xs.length ≤ 2^u) (hv : v = 2*u+1) :
    Dies t x
```

### L164　`RumorH1.Half.gain`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:164)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem gain (a k : Nat) :
    a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1)
```

### L178　`RumorH1.Half.shrink`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:178)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem shrink {a v : Nat} (ha0 : 0 < a) (h : a < 2^v) :
    ∃ k u : Nat, a^k ≤ 2^u ∧ 2*u+1 ≤ v*(2*k)
```

### L203　`RumorH1.Half.blocks`

[私有 theorem](../全库检索.html#X7a6c6314dc2b:203)　公理依赖为 propext, Quot.sound

```lean
private theorem blocks {xs : List (List Nat)} (hc : Cover t x v xs) (k : Nat) :
    ∃ ys, Cover t x (v*k) ys ∧ ys.length = xs.length^k
```

### L226　`RumorH1.Half.dies_of_square`

[公开 theorem](../全库检索.html#X7a6c6314dc2b:226)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_of_square {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (h : xs.length^2 < 2^v) : Dies t x
```

### L238　`RumorH1.Half.square_bound`

[公开 theorem](../全库检索.html#X7a6c6314dc2b:238)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem square_bound {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) : 2^v ≤ xs.length^2
```

### L242　`RumorH1.Half.dies_iff_square`

[公开 theorem](../全库检索.html#X7a6c6314dc2b:242)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_iff_square (hx : x ≤ t) :
    Dies t x ↔ ∃ v xs, Cover t x v xs ∧ xs.length^2 < 2^v
```
