# H1TailResidues　高次模数下的尾部余类

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X0829d31bd539) · [源码文件](../../研究资料/R30/H1TailResidues.lean) · [原始审计输出](../核查/Lean日志/330623e86f918d5e_H1TailResidues.log)

本次归组为 R25–35。8 条公开定理，1 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `330623e86f918d5e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1RecordGain · 6ab567](H1RecordGain_6ab5676e.md)

**直接引用本版**　[H1SignedTail · b9bdcd](H1SignedTail_b9bdcd58.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R30/H1TailResidues.lean](../全库检索.html#X0829d31bd539)

## 声明顺序与原签名


### L6　`RumorH1.TailResidues.total`

[公开 def](../全库检索.html#X0829d31bd539:6)　随模块编译

```lean
def total (u h : Nat)
```

### L8　`RumorH1.TailResidues.NaturalTail`

[公开 def](../全库检索.html#X0829d31bd539:8)　随模块编译

```lean
def NaturalTail (u a : Nat) : Prop
```

### L11　`RumorH1.TailResidues.total_step`

[公开 theorem](../全库检索.html#X0829d31bd539:11)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem total_step {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    total u (v-u+k) = total u (v-u) + 2*total v k
```

### L17　`RumorH1.TailResidues.pos`

[私有 theorem](../全库检索.html#X0829d31bd539:17)　公理依赖为 propext, Quot.sound

```lean
private theorem pos {s} (hr : Rows s) (i : Nat) : 1 ≤ s i
```

### L22　`RumorH1.TailResidues.stable`

[公开 theorem](../全库检索.html#X0829d31bd539:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem stable {s} (hr : Rows s) (b i : Nat) :
    ∃ h, ∀ k, h ≤ k → total (s i) k % (2^b) = total (s i) h % (2^b)
```

### L40　`RumorH1.TailResidues.lift_tail`

[公开 theorem](../全库检索.html#X0829d31bd539:40)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem lift_tail {u v a} (hu : 1 ≤ u) (e : Edge u v) (ht : NaturalTail v a) :
    NaturalTail u (total u (v-u)+2*a)
```

### L50　`RumorH1.TailResidues.unique_tail`

[公开 theorem](../全库检索.html#X0829d31bd539:50)　公理依赖为 propext, Quot.sound

```lean
theorem unique_tail {u a b} (ha : NaturalTail u a) (hb : NaturalTail u b) : a=b
```

### L59　`RumorH1.TailResidues.propagate`

[公开 theorem](../全库检索.html#X0829d31bd539:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem propagate {s} (hr : Rows s) {i j : Nat} (hij : i ≤ j)
    (hj : ∃ a, NaturalTail (s j) a) : ∃ a, NaturalTail (s i) a
```

### L67　`RumorH1.TailResidues.no_cofinal_natural`

[公开 theorem](../全库检索.html#X0829d31bd539:67)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_cofinal_natural {s} (hr : Rows s) (hm : Often s) :
    ∃ b, ∀ i, b ≤ i → ∀ a, ¬ NaturalTail (s i) a
```

### L101　`RumorH1.TailResidues.freeze`

[公开 theorem](../全库检索.html#X0829d31bd539:101)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem freeze {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) (k : Nat) :
    K0 u (w-u+k) = K0 u (w-u) + 2*total w k
```

### L113　`RumorH1.TailResidues.all_iff_residue`

[公开 theorem](../全库检索.html#X0829d31bd539:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_iff_residue {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧
      ∀ s, Rows s → ∀ b, ∃ i a, b ≤ i ∧ NaturalTail (s i) a
```
