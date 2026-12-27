# H1Entropy　低复杂度、稀疏性与归零判据

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xec4682021131) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/042cb501a2f49957_H1Entropy.log)

本次归组为 压缩包版本。5 条公开定理，5 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `042cb501a2f49957`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Slope · 2dd81e](H1Slope_2dd81e15.md)

**直接引用本版**　[H1Spacing · 4cf4a1](H1Spacing_4cf4a188.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Entropy · 3fbce0](H1Entropy_3fbce020.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Entropy.lean](../全库检索.html#Xec4682021131)
- [历史存档/归档包/H1_351_Lean.zip!/H1Entropy.lean](../全库检索.html#Xd354ab4b7ac1)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Entropy.lean](../全库检索.html#X33ab01f1aeec)

## 声明顺序与原签名


### L7　`RumorH1.Entropy.Cover`

[公开 def](../全库检索.html#Xec4682021131:7)　随模块编译

```lean
def Cover (t x v : Nat) (xs : List (List Nat)) : Prop
```

### L10　`RumorH1.Entropy.prod_len`

[私有 theorem](../全库检索.html#Xec4682021131:10)　公理依赖为 propext

```lean
private theorem prod_len (xs ys : List (List Nat)) :
    (xs.flatMap (fun w => ys.map (fun u => w ++ u))).length = xs.length * ys.length
```

### L16　`RumorH1.Entropy.amplify`

[公开 theorem](../全库检索.html#Xec4682021131:16)　公理依赖为 propext, Quot.sound

```lean
theorem amplify {t x u v : Nat} {xs : List (List Nat)}
    (hc : Cover t x v xs) (hs : xs.length ≤ 2^u) (m : Nat) :
    ∃ ys, Cover t x (v*m) ys ∧ ys.length ≤ 2^(u*m)
```

### L34　`RumorH1.Entropy.poly`

[私有 theorem](../全库检索.html#Xec4682021131:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem poly {m : Nat} (hm : 6 ≤ m) : (m+1)*(m+1) ≤ 2^m
```

### L46　`RumorH1.Entropy.setup`

[私有 theorem](../全库检索.html#Xec4682021131:46)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem setup {t u v m : Nat} (hu : 1 ≤ u) (hv : 2*u*(v+u) < v*v)
    (hm : t+v*v+6*u+20 ≤ m) :
    let L
```

### L81　`RumorH1.Entropy.contradiction_scale`

[私有 theorem](../全库检索.html#Xec4682021131:81)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem contradiction_scale {t x L d A D : Nat}
    (hx : x ≤ t) (hp : ∀ a, 1 ≤ run t x a)
    (hd : d ≤ L) (ha : A+1 ≤ d) (ht : t+L+1 ≤ 2^D)
    (hl : 2*(A+D+4)+4 ≤ L)
    (xs ys : List (List Nat)) (hxs : Cover t x (L+1) xs) (hys : Cover t x d ys)
    (hx' : xs.length ≤ 2^A) (hy' : ys.length ≤ 2^D) : False
```

### L122　`RumorH1.Entropy.dies_of_cover`

[公开 theorem](../全库检索.html#Xec4682021131:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_of_cover {t x u v : Nat} {xs : List (List Nat)}
    (hx : x ≤ t) (hu : 1 ≤ u) (hv : 2*u*(v+u) < v*v)
    (hc : Cover t x v xs) (hs : xs.length ≤ 2^u) : Dies t x
```

### L146　`RumorH1.Entropy.power_test`

[公开 theorem](../全库检索.html#Xec4682021131:146)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem power_test {t x u v k : Nat} {xs : List (List Nat)}
    (hx : x ≤ t) (hu : 1 ≤ u) (hv : 2*u*(v*k+u) < (v*k)*(v*k))
    (hc : Cover t x v xs) (hs : xs.length^k ≤ 2^u) : Dies t x
```

### L167　`RumorH1.Entropy.Sparse`

[公开 def](../全库检索.html#Xec4682021131:167)　随模块编译

```lean
def Sparse (t x : Nat) : Prop
```

### L171　`RumorH1.Entropy.zeros`

[私有 theorem](../全库检索.html#Xec4682021131:171)　公理依赖为 propext

```lean
private theorem zeros (T L : Nat) : bits T 0 L = List.replicate L 0
```

### L176　`RumorH1.Entropy.dies_iff_sparse`

[公开 theorem](../全库检索.html#Xec4682021131:176)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_iff_sparse {t x : Nat} (hx : x ≤ t) : Dies t x ↔ Sparse t x
```

### L198　`RumorH1.Entropy.H1_iff_sparse`

[公开 theorem](../全库检索.html#Xec4682021131:198)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem H1_iff_sparse :
    RumorH1.ExitSieve.AllDie ↔ ∀ t x : Nat, 1 ≤ x → x ≤ t → Sparse t x
```
