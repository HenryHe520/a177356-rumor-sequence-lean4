# H1BinaryCost　二进计数代价的总量与下界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X469fa8ead0d6) · [源码文件](../../release_bundle/lean/H1BinaryCost.lean) · [原始审计输出](../核查/Lean日志/0037d43f4af19a7f_H1BinaryCost.log)

本次归组为 发布。8 条公开定理，1 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `0037d43f4af19a7f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Cutoff · 6353bf](H1Cutoff_6353bf71.md)

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1BinaryCost.lean](../全库检索.html#X469fa8ead0d6)

## 声明顺序与原签名


### L5　`RumorH1.BinaryCost.pay`

[公开 def](../全库检索.html#X469fa8ead0d6:5)　随模块编译

```lean
def pay (b : Nat) : List Nat → Nat
```

### L9　`RumorH1.BinaryCost.mass`

[公开 def](../全库检索.html#X469fa8ead0d6:9)　随模块编译

```lean
def mass (b : Nat) : List Nat → Nat
```

### L13　`RumorH1.BinaryCost.price`

[公开 theorem](../全库检索.html#X469fa8ead0d6:13)　公理依赖为 propext, Quot.sound

```lean
theorem price (b : Nat) (w : List Nat) :
    (20^w.length)^40 ≤ 2^(pay b w) * (mass b w)^40
```

### L26　`RumorH1.BinaryCost.mass_bound`

[公开 theorem](../全库检索.html#X469fa8ead0d6:26)　公理依赖为 propext, Quot.sound

```lean
theorem mass_bound (b k : Nat) (w : List Nat) (h : pay b w ≤ 40*k) :
    20^w.length ≤ 2^k*mass b w
```

### L35　`RumorH1.BinaryCost.savings`

[公开 theorem](../全库检索.html#X469fa8ead0d6:35)　公理依赖为 propext, Quot.sound

```lean
theorem savings (b k : Nat) (w : List Nat) :
    (40*k-pay b w)*20^w.length ≤ 40*(2^k*mass b w)
```

### L51　`RumorH1.BinaryCost.binary`

[公开 def](../全库检索.html#X469fa8ead0d6:51)　随模块编译

```lean
def binary : Nat → List (List Nat)
```

### L55　`RumorH1.BinaryCost.total_mass`

[公开 theorem](../全库检索.html#X469fa8ead0d6:55)　公理依赖为 propext, Quot.sound

```lean
theorem total_mass {b : Nat} (hb : b = 0 ∨ b = 1) (d : Nat) :
    ((binary d).map (mass b)).sum = 20^d
```

### L70　`RumorH1.BinaryCost.mem_binary`

[公开 theorem](../全库检索.html#X469fa8ead0d6:70)　公理依赖为 propext, Quot.sound

```lean
theorem mem_binary {w : List Nat} (hw : ∀ a ∈ w, a = 0 ∨ a = 1) :
    w ∈ binary w.length
```

### L82　`RumorH1.BinaryCost.removed`

[私有 theorem](../全库检索.html#X469fa8ead0d6:82)　公理依赖为 propext, Quot.sound

```lean
private theorem removed (f : List Nat → Nat) {w : List Nat} {ys : List (List Nat)}
    (h : w ∈ ys) : f w + ((ys.erase w).map f).sum = (ys.map f).sum
```

### L93　`RumorH1.BinaryCost.mass_subset`

[公开 theorem](../全库检索.html#X469fa8ead0d6:93)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mass_subset (f : List Nat → Nat) (xs ys : List (List Nat)) (hn : xs.Nodup)
    (hs : ∀ w ∈ xs, w ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum
```

### L107　`RumorH1.BinaryCost.price_total`

[公开 theorem](../全库检索.html#X469fa8ead0d6:107)　公理依赖为 propext, Quot.sound

```lean
theorem price_total (b k d : Nat) (xs : List (List Nat))
    (hl : ∀ w ∈ xs, w.length = d) :
    (40*k*xs.length)*20^d ≤ (xs.map (pay b)).sum*20^d +
      40*(2^k * (xs.map (mass b)).sum)
```

### L124　`RumorH1.BinaryCost.price_lower`

[公开 theorem](../全库检索.html#X469fa8ead0d6:124)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem price_lower {b : Nat} (hb : b = 0 ∨ b = 1) (k d : Nat)
    (xs : List (List Nat)) (hn : xs.Nodup) (hl : ∀ w ∈ xs, w.length = d)
    (hbw : ∀ w ∈ xs, ∀ a ∈ w, a = 0 ∨ a = 1) :
    40*k*xs.length ≤ (xs.map (pay b)).sum + 40*2^k
```
