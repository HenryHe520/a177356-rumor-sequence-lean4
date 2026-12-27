# H1CoalesceCounterexample　分母 49 的缩放反例，周期性与不合流

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X891df555899d) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/d0c457ebbed0ed03_H1CoalesceCounterexample.log)

本次归组为 压缩包版本。7 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `d0c457ebbed0ed03`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1CoalesceCounterexample · 309809](H1CoalesceCounterexample_30980901.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1CoalesceCounterexample.lean](../全库检索.html#X4cc0cfea58a4)
- [历史存档/归档包/A177356_H1_density.zip!/H1CoalesceCounterexample.lean](../全库检索.html#Xbdcfde871f51)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1CoalesceCounterexample.lean](../全库检索.html#X07ef09d9d0fa)
- [历史存档/归档包/H1_331_Lean.zip!/H1CoalesceCounterexample.lean](../全库检索.html#X891df555899d)
- [历史存档/归档包/H1_351_Lean.zip!/H1CoalesceCounterexample.lean](../全库检索.html#X160e1a98ba8a)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1CoalesceCounterexample.lean](../全库检索.html#Xcbcba629a292)

## 声明顺序与原签名


### L6　`RumorH1.Coalesce49.runScale`

[公开 def](../全库检索.html#X891df555899d:6)　随模块编译

```lean
def runScale (q u w : Nat) : Nat → Nat
```

### L10　`RumorH1.Coalesce49.runScale_add`

[公开 theorem](../全库检索.html#X891df555899d:10)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_add (q u w k m : Nat) :
    runScale q u w (k+m) = runScale q (u+k) (runScale q u w k) m
```

### L21　`RumorH1.Coalesce49.orbit1_six`

[公开 theorem](../全库检索.html#X891df555899d:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_six (n : Nat) :
    runScale 49 (21+6*n) (228+56*n) 6 = 228+56*(n+1)
```

### L56　`RumorH1.Coalesce49.orbit1_6n`

[公开 theorem](../全库检索.html#X891df555899d:56)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit1_6n (n : Nat) : runScale 49 21 228 (6*n) = 228+56*n
```

### L64　`RumorH1.Coalesce49.orbit2_six`

[公开 theorem](../全库检索.html#X891df555899d:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_six (n : Nat) :
    runScale 49 (21+6*n) (571+154*n) 6 = 571+154*(n+1)
```

### L99　`RumorH1.Coalesce49.orbit2_6n`

[公开 theorem](../全库检索.html#X891df555899d:99)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit2_6n (n : Nat) : runScale 49 21 571 (6*n) = 571+154*n
```

### L106　`RumorH1.Coalesce49.runScale_zero_future`

[公开 theorem](../全库检索.html#X891df555899d:106)　公理依赖为 propext, Quot.sound

```lean
theorem runScale_zero_future (q u w k m : Nat)
    (h : runScale q u w k = 0) : runScale q u w (k+m) = 0
```

### L116　`RumorH1.Coalesce49.non_coalescing_coset_49`

[公开 theorem](../全库检索.html#X891df555899d:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem non_coalescing_coset_49 : ∀ k : Nat,
    runScale 49 21 228 k ≠ runScale 49 21 571 k ∧
    runScale 49 21 228 k ≠ 0 ∧ runScale 49 21 571 k ≠ 0
```
