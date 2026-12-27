# H1Excursion　预定商字时避开形式小命中

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X54a6d4bd93b7) · [源码文件](../../release_bundle/lean/H1Excursion.lean) · [原始审计输出](../核查/Lean日志/9d7390c97218caf6_H1Excursion.log)

本次归组为 发布。2 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `9d7390c97218caf6`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Universal · 9f1e1d](H1Universal_9f1e1dba.md)

**直接引用本版**　[H1Grid · 96483b](H1Grid_96483bf8.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Excursion · 24f152](H1Excursion_24f152a2.md) · [H1Excursion · b318da](H1Excursion_b318da39.md)

## 版本出处

- [release_bundle/lean/H1Excursion.lean](../全库检索.html#X54a6d4bd93b7)

## 声明顺序与原签名


### L6　`RumorH1.Excursion.upper`

[私有 theorem](../全库检索.html#X54a6d4bd93b7:6)　公理依赖为 propext, Quot.sound

```lean
private theorem upper (T X i d : Nat) : run T X (i+d) ≤ 2^d * run T X i
```

### L13　`RumorH1.Excursion.clear_word`

[公开 theorem](../全库检索.html#X54a6d4bd93b7:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem clear_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (h m : Nat) (hm : h+2*w.length+10 ≤ m) :
    ∃ t y, 2^m ≤ t ∧ t%2^(h+1) = 2^(h+1)-1 ∧
      1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 ∧
      word t 1 (m+1) w.length = w ∧ ClearBefore t 1 (m+1+w.length+1)
```

### L54　`RumorH1.Excursion.no_formal_hit`

[公开 theorem](../全库检索.html#X54a6d4bd93b7:54)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_formal_hit {T n : Nat} (ht : 1 ≤ T) (hc : ClearBefore T 1 n)
    {i : Nat} (hi : i < n) (r : Nat) : ¬ Raw T 1 i r
```
