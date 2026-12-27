# H1SquareBand　平方根历史的排除检验

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd07a0d564c64) · [源码文件](../../研究资料/R29/H1SquareBand.lean) · [原始审计输出](../核查/Lean日志/5329f8a9fc1c0557_H1SquareBand.log)

本次归组为 R25–35。5 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `5329f8a9fc1c0557`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ParityTest · 36b5e6](H1ParityTest_36b5e6c5.md) · [H1MirrorCohort · 2b1d9e](H1MirrorCohort_2b1d9e0f.md)

**直接引用本版**　[H1KernelSplit · 04fdab](H1KernelSplit_04fdab5e.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R29/H1SquareBand.lean](../全库检索.html#Xd07a0d564c64)

## 声明顺序与原签名


### L9　`RumorH1.SquareBand.DiagonalFirst`

[公开 def](../全库检索.html#Xd07a0d564c64:9)　随模块编译

```lean
def DiagonalFirst (u : Nat) : Prop
```

### L12　`RumorH1.SquareBand.shift`

[私有 theorem](../全库检索.html#Xd07a0d564c64:12)　公理依赖为 propext, Quot.sound

```lean
private theorem shift {u : Nat} (hu : 2 ≤ u) (k : Nat) :
    run u 1 (k+1) = run (u+1) 2 k
```

### L16　`RumorH1.SquareBand.twoFirst_iff`

[公开 theorem](../全库检索.html#Xd07a0d564c64:16)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem twoFirst_iff {u : Nat} (hu : 2 ≤ u) : TwoFirst u ↔ DiagonalFirst u
```

### L95　`RumorH1.SquareBand.history_iff`

[公开 theorem](../全库检索.html#Xd07a0d564c64:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem history_iff {s u : Nat} (hs : s ≤ u) :
    (∃ t x, t ≤ s ∧ x ≤ t ∧ run t x (u-t) = 1) ↔
    ∃ y, 1 ≤ y ∧ y ≤ s ∧ Compatible s y (u-s) ∧ unitBit s y (u-s) = 1
```

### L123　`RumorH1.SquareBand.band_exclusion`

[公开 theorem](../全库检索.html#Xd07a0d564c64:123)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem band_exclusion {s a u : Nat} (hsa : s ≤ a) (hau : a ≤ u)
    (hdead : ∀ y, 1 ≤ y → y ≤ s → run s y (a-s) = 0) :
    ¬ ∃ t x, t ≤ s ∧ x ≤ t ∧ run t x (u-t) = 1
```

### L133　`RumorH1.SquareBand.probe_test`

[公开 theorem](../全库检索.html#Xd07a0d564c64:133)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem probe_test {f : Nat → Nat} {u : Nat} (hu : 16 ≤ u) (hf : 2*f u ≤ u) :
    Probe f u ↔ DiagonalFirst u ∧
      ∃ y, 1 ≤ y ∧ y ≤ f u ∧ Compatible (f u) y (u-f u) ∧
        unitBit (f u) y (u-f u) = 1
```

### L147　`RumorH1.SquareBand.square_exclusion`

[公开 theorem](../全库检索.html#Xd07a0d564c64:147)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem square_exclusion {s a u : Nat} (hsa : s ≤ a) (hau : a ≤ u)
    (hu : u < (s+1)^2) (hdead : ∀ y, 1 ≤ y → y ≤ s → run s y (a-s) = 0) :
    ¬ ∃ t x, t^2 ≤ u ∧ x ≤ t ∧ run t x (u-t) = 1
```
