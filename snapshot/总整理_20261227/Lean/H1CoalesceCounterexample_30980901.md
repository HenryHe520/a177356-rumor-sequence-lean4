# H1CoalesceCounterexample　分母 49 的缩放反例，周期性与不合流

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X42b6ce55ff62) · [源码文件](../../release_bundle/lean/H1CoalesceCounterexample.lean) · [原始审计输出](../核查/Lean日志/3098090100a3017d_H1CoalesceCounterexample.log)

本次归组为 发布。7 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `3098090100a3017d`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1CoalesceCounterexample · d0c457](H1CoalesceCounterexample_d0c457eb.md)

## 版本出处

- [release_bundle/lean/H1CoalesceCounterexample.lean](../全库检索.html#X42b6ce55ff62)

## 声明顺序与原签名


### L6　`RumorH1.Coalesce49.runScale`

[公开 def](../全库检索.html#X42b6ce55ff62:6)　随模块编译

```lean
def runScale (q u w : Nat) : Nat → Nat
```

### L10　`RumorH1.Coalesce49.runScale_add`

[公开 theorem](../全库检索.html#X42b6ce55ff62:10)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_add (q u w k m : Nat) :
    runScale q u w (k+m) = runScale q (u+k) (runScale q u w k) m
```

### L21　`RumorH1.Coalesce49.orbit1_six`

[公开 theorem](../全库检索.html#X42b6ce55ff62:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_six (n : Nat) :
    runScale 49 (21+6*n) (228+56*n) 6 = 228+56*(n+1)
```

### L56　`RumorH1.Coalesce49.orbit1_6n`

[公开 theorem](../全库检索.html#X42b6ce55ff62:56)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_6n (n : Nat) : runScale 49 21 228 (6*n) = 228+56*n
```

### L64　`RumorH1.Coalesce49.orbit2_six`

[公开 theorem](../全库检索.html#X42b6ce55ff62:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_six (n : Nat) :
    runScale 49 (21+6*n) (571+154*n) 6 = 571+154*(n+1)
```

### L99　`RumorH1.Coalesce49.orbit2_6n`

[公开 theorem](../全库检索.html#X42b6ce55ff62:99)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_6n (n : Nat) : runScale 49 21 571 (6*n) = 571+154*n
```

### L106　`RumorH1.Coalesce49.runScale_zero_future`

[公开 theorem](../全库检索.html#X42b6ce55ff62:106)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_zero_future (q u w k m : Nat)
    (h : runScale q u w k = 0) : runScale q u w (k+m) = 0
```

### L116　`RumorH1.Coalesce49.non_coalescing_coset_49`

[公开 theorem](../全库检索.html#X42b6ce55ff62:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem non_coalescing_coset_49 : ∀ k : Nat,
    runScale 49 21 228 k ≠ runScale 49 21 571 k ∧
    runScale 49 21 228 k ≠ 0 ∧ runScale 49 21 571 k ≠ 0
```
