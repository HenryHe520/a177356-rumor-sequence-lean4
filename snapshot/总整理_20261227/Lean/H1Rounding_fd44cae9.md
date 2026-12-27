# H1Rounding　离散舍入与单位间隙

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X66800b7f1065) · [源码文件](../../release_bundle/lean/H1Rounding.lean) · [原始审计输出](../核查/Lean日志/fd44cae9cd8ad047_H1Rounding.log)

本次归组为 发布。8 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `fd44cae9cd8ad047`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Prices · 04b681](H1Prices_04b68179.md)

**直接引用本版**　[H1Distinct · adcd4a](H1Distinct_adcd4a52.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Rounding.lean](../全库检索.html#X66800b7f1065)

## 声明顺序与原签名


### L10　`RumorH1.Rounding.B`

[公开 def](../全库检索.html#X66800b7f1065:10)　随模块编译

```lean
def B (t x i : Nat) (p q : Int) (k : Nat) : Int
```

### L13　`RumorH1.Rounding.step_B`

[公开 theorem](../全库检索.html#X66800b7f1065:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem step_B (hx : x ≤ t) (i k : Nat) (p q : Int) :
    B t x i p q (k+1) = 2*B t x i p q k - E t x i p q (k+1)
```

### L25　`RumorH1.Rounding.range_step`

[公开 theorem](../全库检索.html#X66800b7f1065:25)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem range_step (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D+J) : 0 ≤ E t x i p q k ∧ E t x i p q k ≤ q
```

### L32　`RumorH1.Rounding.expand`

[私有 theorem](../全库检索.html#X66800b7f1065:32)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem expand (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D) {a : Nat} (ha : a ≤ J) :
    B t x i p q (k+a) ≤ R a*B t x i p q k ∧
    q-B t x i p q (k+a) ≤ R a*(q-B t x i p q k)
```

### L46　`RumorH1.Rounding.closed`

[公开 theorem](../全库检索.html#X66800b7f1065:46)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem closed (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D) : 0 ≤ B t x i p q k ∧ B t x i p q k ≤ q
```

### L69　`RumorH1.Rounding.slope_open`

[公开 theorem](../全库检索.html#X66800b7f1065:69)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slope_open (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k < D) : 0 < E t x i p q k ∧ E t x i p q k < q
```

### L105　`RumorH1.Rounding.rounding`

[公开 theorem](../全库检索.html#X66800b7f1065:105)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rounding (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) :
    let T
```

### L117　`RumorH1.Rounding.edge_bound`

[公开 theorem](../全库检索.html#X66800b7f1065:117)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_bound (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) :
    let T
```

### L133　`RumorH1.Rounding.unit_gap`

[公开 theorem](../全库检索.html#X66800b7f1065:133)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_gap (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) (hz : run t x (i+k) = 1) :
    (t : Int)+(i+k : Nat)+1 < q
```

### L139　`RumorH1.Rounding.no_multiple`

[公开 theorem](../全库检索.html#X66800b7f1065:139)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_multiple (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) : ¬ q ∣ ((t : Int)+(i+k : Nat)+1)*R k
```
