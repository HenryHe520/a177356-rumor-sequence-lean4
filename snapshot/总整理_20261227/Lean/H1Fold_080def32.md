# H1Fold　正代表、互补、折叠和反复到达边界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb15fbdd62347) · [源码文件](../../release_bundle/lean/H1Fold.lean) · [原始审计输出](../核查/Lean日志/080def32f3d64a20_H1Fold.log)

本次归组为 发布。19 条公开定理，2 条私有定理，另有 7 条定义、类型或例子。复编通过，警告数 0。

版本键 `080def32f3d64a20`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1UnitChain · 3d00b3](H1UnitChain_3d00b3f7.md)

**直接引用本版**　[H1Support · cb00d4](H1Support_cb00d412.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Fold · 79197e](H1Fold_79197e6a.md)

## 版本出处

- [release_bundle/lean/H1Fold.lean](../全库检索.html#Xb15fbdd62347)

## 声明顺序与原签名


### L9　`RumorH1.Fold.Rep`

[公开 def](../全库检索.html#Xb15fbdd62347:9)　随模块编译

```lean
def Rep (t y k r : Nat) : Prop
```

### L12　`RumorH1.Fold.topStep`

[公开 def](../全库检索.html#Xb15fbdd62347:12)　随模块编译

```lean
def topStep (n z : Nat) : Nat
```

### L14　`RumorH1.Fold.top`

[公开 def](../全库检索.html#Xb15fbdd62347:14)　随模块编译

```lean
def top (t y : Nat) : Nat → Nat
```

### L18　`RumorH1.Fold.Seen`

[公开 def](../全库检索.html#Xb15fbdd62347:18)　随模块编译

```lean
def Seen (t y k : Nat) : Prop
```

### L21　`RumorH1.Fold.split_end`

[私有 theorem](../全库检索.html#Xb15fbdd62347:21)　公理依赖为 propext

```lean
private theorem split_end (w : List Nat) (hw : 0 < w.length) :
    ∃ v b, w = v ++ [b]
```

### L31　`RumorH1.Fold.extend_eq`

[私有 theorem](../全库检索.html#Xb15fbdd62347:31)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem extend_eq (t : Nat) (v : List Nat) (b r : Nat) :
    t*Cw (v ++ [b]) + Dw (v ++ [b]) + r =
    2*(t*Cw v + Dw v) + b*(t+v.length+1) + r
```

### L38　`RumorH1.Fold.rep_zero`

[公开 theorem](../全库检索.html#Xb15fbdd62347:38)　公理依赖为 propext, Quot.sound

```lean
theorem rep_zero {t y r : Nat} : Rep t y 0 r ↔ r = y
```

### L47　`RumorH1.Fold.rep_step`

[公开 theorem](../全库检索.html#Xb15fbdd62347:47)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rep_step {t y k r : Nat} : Rep t y (k+1) r ↔
    ∃ v, Rep t y k v ∧ (2*v = r ∨ 2*v = t+k+1+r)
```

### L73　`RumorH1.Fold.top_bounds`

[公开 theorem](../全库检索.html#Xb15fbdd62347:73)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem top_bounds {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    1 ≤ top t y k ∧ top t y k ≤ t+k
```

### L82　`RumorH1.Fold.seen_succ`

[公开 theorem](../全库检索.html#Xb15fbdd62347:82)　公理依赖为 propext, Quot.sound

```lean
theorem seen_succ {t y k : Nat} : Seen t y (k+1) ↔ Seen t y k ∨ top t y (k+1) = 1
```

### L92　`RumorH1.Fold.top_rep`

[公开 theorem](../全库检索.html#Xb15fbdd62347:92)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem top_rep {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    Rep t y k (top t y k)
```

### L106　`RumorH1.Fold.positive_iff`

[公开 theorem](../全库检索.html#Xb15fbdd62347:106)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem positive_iff {t y k r : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hr : 1 ≤ r) (hr' : r ≤ t+k+1) :
    Rep t y k r ↔ r = top t y k ∨ (Seen t y k ∧ r+top t y k = t+k+2)
```

### L143　`RumorH1.Fold.unit_exact`

[公开 theorem](../全库检索.html#Xb15fbdd62347:143)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_exact {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Rep t y k 1 ↔ top t y k = 1
```

### L149　`RumorH1.Fold.top_or_zero`

[公开 theorem](../全库检索.html#Xb15fbdd62347:149)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem top_or_zero {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    run t y k = top t y k ∨ run t y k = 0
```

### L168　`RumorH1.Fold.raw_one_at_time`

[公开 theorem](../全库检索.html#Xb15fbdd62347:168)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem raw_one_at_time {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hw : Raw t y k 1) :
    run t y k = 0 ∨ run t y k = 1
```

### L176　`RumorH1.Fold.Primitive`

[公开 def](../全库检索.html#Xb15fbdd62347:176)　随模块编译

```lean
def Primitive (t y h : Nat) : Prop
```

### L180　`RumorH1.Fold.primitive_step`

[公开 theorem](../全库检索.html#Xb15fbdd62347:180)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem primitive_step {t y k : Nat} :
    Primitive t y (k+1) ↔ ∃ v, Rep t y k v ∧ 2*v = t+k+1
```

### L196　`RumorH1.Fold.primitive_exact`

[公开 theorem](../全库检索.html#Xb15fbdd62347:196)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem primitive_exact {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Primitive t y (k+1) ↔
      2*top t y k = t+k+1 ∨ (Seen t y k ∧ 2*top t y k = t+k+3)
```

### L213　`RumorH1.Fold.primitive_at_time`

[公开 theorem](../全库检索.html#Xb15fbdd62347:213)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem primitive_at_time {t y h : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hw : Primitive t y h) : run t y h = 0 ∨ run t y h = 2
```

### L232　`RumorH1.Fold.dies_iff_boundary`

[公开 theorem](../全库检索.html#Xb15fbdd62347:232)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_iff_boundary {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Dies t y ↔ ∃ k, 2*top t y k = t+k+1
```

### L255　`RumorH1.Fold.false_primitive_iff`

[公开 theorem](../全库检索.html#Xb15fbdd62347:255)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem false_primitive_iff {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    (Primitive t y (k+1) ∧ run t y (k+1) ≠ 0) ↔
      ((∃ i, 1 ≤ i ∧ i ≤ k ∧ run t y i = 1) ∧ 2*run t y k = t+k+3)
```

### L278　`RumorH1.Fold.top_add`

[公开 theorem](../全库检索.html#Xb15fbdd62347:278)　无公理依赖

```lean
theorem top_add (t y k i : Nat) : top t y (k+i) = top (t+k) (top t y k) i
```

### L284　`RumorH1.Fold.all_iff_recurrent_boundary`

[公开 theorem](../全库检索.html#Xb15fbdd62347:284)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_iff_recurrent_boundary : AllDie ↔
    ∀ t y : Nat, 1 ≤ y → y ≤ t → ∀ M, ∃ k, M ≤ k ∧ 2*top t y k = t+k+1
```

### L296　`RumorH1.Fold.low`

[公开 def](../全库检索.html#Xb15fbdd62347:296)　随模块编译

```lean
def low (n z : Nat) : Nat
```

### L298　`RumorH1.Fold.tent`

[公开 def](../全库检索.html#Xb15fbdd62347:298)　随模块编译

```lean
def tent (t d : Nat) : Nat → Nat
```

### L302　`RumorH1.Fold.top_fold`

[公开 theorem](../全库检索.html#Xb15fbdd62347:302)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem top_fold {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    low (t+k) (top t y k) = tent t (low t y) k
```

### L312　`RumorH1.Fold.rep_fold`

[公开 theorem](../全库检索.html#Xb15fbdd62347:312)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rep_fold {t y k r : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hr : 1 ≤ r) (hr' : r ≤ t+k+1) (he : Rep t y k r) :
    low (t+k) r = tent t (low t y) k
```

### L320　`RumorH1.Fold.unit_iff_tent`

[公开 theorem](../全库检索.html#Xb15fbdd62347:320)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_iff_tent {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Rep t y k 1 ↔ tent t (low t y) k = 1
```
