# H1Coalesce27　分母 27 的修正例子，正性与永不合流

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X237202cd16b9) · [源码文件](../../release_bundle/lean/H1Coalesce27.lean) · [原始审计输出](../核查/Lean日志/4dede0766045863f_H1Coalesce27.log)

本次归组为 发布。10 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `4dede0766045863f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · f44a8d](Audit_f44a8db1.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Coalesce27.lean](../全库检索.html#X237202cd16b9)

## 声明顺序与原签名


### L6　`RumorH1.Coalesce27.runScale`

[公开 def](../全库检索.html#X237202cd16b9:6)　随模块编译

```lean
def runScale (q u w : Nat) : Nat → Nat
```

### L10　`RumorH1.Coalesce27.runScale_add`

[公开 theorem](../全库检索.html#X237202cd16b9:10)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_add (q u w k m : Nat) :
    runScale q u w (k+m) = runScale q (u+k) (runScale q u w k) m
```

### L21　`RumorH1.Coalesce27.orbit1_six`

[公开 theorem](../全库检索.html#X237202cd16b9:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_six (n : Nat) :
    runScale 27 (13+6*n) (53+18*n) 6 = 53+18*(n+1)
```

### L56　`RumorH1.Coalesce27.orbit1_6n`

[公开 theorem](../全库检索.html#X237202cd16b9:56)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_6n (n : Nat) : runScale 27 13 53 (6*n) = 53+18*n
```

### L63　`RumorH1.Coalesce27.orbit2_six`

[公开 theorem](../全库检索.html#X237202cd16b9:63)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_six (n : Nat) :
    runScale 27 (13+6*n) (188+72*n) 6 = 188+72*(n+1)
```

### L98　`RumorH1.Coalesce27.orbit2_6n`

[公开 theorem](../全库检索.html#X237202cd16b9:98)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_6n (n : Nat) : runScale 27 13 188 (6*n) = 188+72*n
```

### L105　`RumorH1.Coalesce27.runScale_zero_future`

[公开 theorem](../全库检索.html#X237202cd16b9:105)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_zero_future (q u w k m : Nat)
    (h : runScale q u w k = 0) : runScale q u w (k+m) = 0
```

### L115　`RumorH1.Coalesce27.gap_6n`

[公开 theorem](../全库检索.html#X237202cd16b9:115)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gap_6n (n : Nat) :
    runScale 27 13 188 (6*n) - runScale 27 13 53 (6*n) = 27*(5+2*n)
```

### L120　`RumorH1.Coalesce27.non_coalescing_coset_27`

[公开 theorem](../全库检索.html#X237202cd16b9:120)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem non_coalescing_coset_27 : ∀ k : Nat,
    runScale 27 13 53 k ≠ runScale 27 13 188 k ∧
    runScale 27 13 53 k ≠ 0 ∧ runScale 27 13 188 k ≠ 0
```

### L149　`RumorH1.Coalesce27.positive_and_non_coalescing_27`

[公开 theorem](../全库检索.html#X237202cd16b9:149)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem positive_and_non_coalescing_27 : ∀ k : Nat,
    0 < runScale 27 13 53 k ∧ 0 < runScale 27 13 188 k ∧
    runScale 27 13 53 k ≠ runScale 27 13 188 k
```

### L156　`RumorH1.Coalesce27.seeds_coset`

[公开 theorem](../全库检索.html#X237202cd16b9:156)　无公理依赖

```lean
theorem seeds_coset : 53 % 27 = 26 ∧ 188 % 27 = 26
```
