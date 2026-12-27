# H1Distinct　短段互异与奇部界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xab81000861f5) · [源码文件](../../release_bundle/lean/H1Distinct.lean) · [原始审计输出](../核查/Lean日志/adcd4a52d3d7aa1c_H1Distinct.log)

本次归组为 发布。3 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `adcd4a52d3d7aa1c`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Rounding · fd44ca](H1Rounding_fd44cae9.md)

**直接引用本版**　[H1Cutoff · 6353bf](H1Cutoff_6353bf71.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Distinct.lean](../全库检索.html#Xab81000861f5)

## 声明顺序与原签名


### L9　`RumorH1.Distinct.endpoints`

[私有 theorem](../全库检索.html#Xab81000861f5:9)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem endpoints (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a ≤ b) (hb : b ≤ D+J) :
    (E t x i p q a = 0 → E t x i p q b = 0) ∧
    (E t x i p q a = q → E t x i p q b = q)
```

### L31　`RumorH1.Distinct.injective_E`

[公开 theorem](../全库检索.html#Xab81000861f5:31)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem injective_E (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a < b) (hb : b ≤ D) : E t x i p q a ≠ E t x i p q b
```

### L62　`RumorH1.Distinct.distinct_short`

[公开 theorem](../全库检索.html#Xab81000861f5:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem distinct_short (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a < b) (hb : b ≤ D) (hd : b+d ≤ D+J) (hq : q < R d) :
    word t x (i+a) d ≠ word t x (i+b) d
```

### L75　`RumorH1.Distinct.odd_part_bound`

[公开 theorem](../全库检索.html#Xab81000861f5:75)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem odd_part_bound (h : Scale t x N l H J D) (m : Match t x N l i p q)
    {r : Nat} (hr : q = R a * r) : D ≤ a+r
```
