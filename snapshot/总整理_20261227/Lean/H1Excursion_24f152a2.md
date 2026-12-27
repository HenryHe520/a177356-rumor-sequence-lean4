# H1Excursion　预定商字时避开形式小命中

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xc2e029626ffc) · [压缩包](../../历史存档/归档包/H1_351_Lean.zip) · [原始审计输出](../核查/Lean日志/24f152a2b3ca0d9a_H1Excursion.log)

本次归组为 压缩包版本。2 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `24f152a2b3ca0d9a`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Universal · 8a4ea0](H1Universal_8a4ea0c4.md)

**直接引用本版**　[H1Grid · 69b431](H1Grid_69b43101.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md)

**同名其他版本**　[H1Excursion · 9d7390](H1Excursion_9d7390c9.md) · [H1Excursion · b318da](H1Excursion_b318da39.md)

## 版本出处

- [历史存档/归档包/H1_351_Lean.zip!/H1Excursion.lean](../全库检索.html#Xc2e029626ffc)

## 声明顺序与原签名


### L6　`RumorH1.Excursion.upper`

[私有 theorem](../全库检索.html#Xc2e029626ffc:6)　公理依赖为 propext, Quot.sound

```lean
private theorem upper (T X i d : Nat) : run T X (i+d) ≤ 2^d * run T X i
```

### L13　`RumorH1.Excursion.clear_word`

[公开 theorem](../全库检索.html#Xc2e029626ffc:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem clear_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (h m : Nat) (hm : h+2*w.length+10 ≤ m) :
    ∃ t y, 2^m ≤ t ∧ t%2^(h+1) = 2^(h+1)-1 ∧
      1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 ∧
      word t 1 (m+1) w.length = w ∧ ClearBefore t 1 (m+1+w.length+1)
```

### L54　`RumorH1.Excursion.no_formal_hit`

[公开 theorem](../全库检索.html#Xc2e029626ffc:54)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_formal_hit {T n : Nat} (ht : 1 ≤ T) (hc : ClearBefore T 1 n)
    {i : Nat} (hi : i < n) (r : Nat) : ¬ Raw T 1 i r
```
