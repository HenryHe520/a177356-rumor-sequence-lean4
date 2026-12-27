# H1Strict　非终止整数轨道的严格半熵不等式

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xfedc019f8f4d) · [源码文件](../../release_bundle/lean/H1Strict.lean) · [原始审计输出](../核查/Lean日志/cfd33a3a7e1ac678_H1Strict.log)

本次归组为 发布。1 条公开定理，4 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `cfd33a3a7e1ac678`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Half · 6c39c1](H1Half_6c39c14c.md)

**直接引用本版**　[H1Universal · 9f1e1d](H1Universal_9f1e1dba.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Strict · fcfab3](H1Strict_fcfab38a.md)

## 版本出处

- [release_bundle/lean/H1Strict.lean](../全库检索.html#Xfedc019f8f4d)

## 声明顺序与原签名


### L8　`RumorH1.Strict.concat`

[私有 theorem](../全库检索.html#Xfedc019f8f4d:8)　公理依赖为 propext, Quot.sound

```lean
private theorem concat (t x a k l : Nat) :
    word t x a (k+l) = word t x a k ++ word t x (a+k) l
```

### L13　`RumorH1.Strict.pair_complete`

[私有 theorem](../全库检索.html#Xfedc019f8f4d:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pair_complete {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (a b : Nat) :
    ∃ c, word t x c (v+v) = word t x a v ++ word t x b v
```

### L39　`RumorH1.Strict.bit_exists`

[私有 theorem](../全库检索.html#Xfedc019f8f4d:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem bit_exists (hx : x ≤ t) (hn : ¬ Dies t x) (m b : Nat)
    (hb : b = 0 ∨ b = 1) : ∃ i, word t x (i+m) 1 = [b]
```

### L54　`RumorH1.Strict.all_words`

[私有 theorem](../全库检索.html#Xfedc019f8f4d:54)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem all_words {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (w : List Nat)
    (hw : ∀ b ∈ w, b = 0 ∨ b = 1) (hl : w.length ≤ v) :
    ∃ a, word t x a w.length = w
```

### L78　`RumorH1.Strict.strict_square`

[公开 theorem](../全库检索.html#Xfedc019f8f4d:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem strict_square {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hv : 1 ≤ v) (hc : Cover t x v xs) : 2^v < xs.length^2
```
