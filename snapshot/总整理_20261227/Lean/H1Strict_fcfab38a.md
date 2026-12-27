# H1Strict　非终止整数轨道的严格半熵不等式

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X2987d841d58a) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/fcfab38a013deda6_H1Strict.log)

本次归组为 压缩包版本。1 条公开定理，4 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `fcfab38a013deda6`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Half · ee9f2f](H1Half_ee9f2fa9.md)

**直接引用本版**　[H1Universal · 8a4ea0](H1Universal_8a4ea0c4.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md)

**同名其他版本**　[H1Strict · cfd33a](H1Strict_cfd33a3a.md)

## 版本出处

- [历史存档/归档包/H1_331_Lean.zip!/H1Strict.lean](../全库检索.html#X2987d841d58a)
- [历史存档/归档包/H1_351_Lean.zip!/H1Strict.lean](../全库检索.html#X48d4157b5769)

## 声明顺序与原签名


### L8　`RumorH1.Strict.concat`

[私有 theorem](../全库检索.html#X2987d841d58a:8)　公理依赖为 propext, Quot.sound

```lean
private theorem concat (t x a k l : Nat) :
    word t x a (k+l) = word t x a k ++ word t x (a+k) l
```

### L13　`RumorH1.Strict.pair_complete`

[私有 theorem](../全库检索.html#X2987d841d58a:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pair_complete {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (a b : Nat) :
    ∃ c, word t x c (v+v) = word t x a v ++ word t x b v
```

### L39　`RumorH1.Strict.bit_exists`

[私有 theorem](../全库检索.html#X2987d841d58a:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem bit_exists (hx : x ≤ t) (hn : ¬ Dies t x) (m b : Nat)
    (hb : b = 0 ∨ b = 1) : ∃ i, word t x (i+m) 1 = [b]
```

### L54　`RumorH1.Strict.all_words`

[私有 theorem](../全库检索.html#X2987d841d58a:54)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem all_words {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (w : List Nat)
    (hw : ∀ b ∈ w, b = 0 ∨ b = 1) (hl : w.length ≤ v) :
    ∃ a, word t x a w.length = w
```

### L78　`RumorH1.Strict.strict_square`

[公开 theorem](../全库检索.html#X2987d841d58a:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem strict_square {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hv : 1 ≤ v) (hc : Cover t x v xs) : 2^v < xs.length^2
```
