# H1Renewal　按首段分解，重构最大元信号

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb9cf744ead2d) · [源码文件](../../研究资料/R29/H1Renewal.lean) · [原始审计输出](../核查/Lean日志/23a13e4340716304_H1Renewal.log)

本次归组为 R25–35。9 条公开定理，2 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `23a13e4340716304`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Columns · fa811f](H1Columns_fa811f61.md)

**直接引用本版**　[H1ParityTest · 36b5e6](H1ParityTest_36b5e6c5.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R29/H1Renewal.lean](../全库检索.html#Xb9cf744ead2d)

## 声明顺序与原签名


### L8　`RumorH1.Renewal.hits`

[公开 def](../全库检索.html#Xb9cf744ead2d:8)　随模块编译

```lean
def hits (t x : Nat) : Nat → Nat
```

### L12　`RumorH1.Renewal.unitBit`

[公开 def](../全库检索.html#Xb9cf744ead2d:12)　随模块编译

```lean
def unitBit (t x i : Nat) : Nat
```

### L15　`RumorH1.Renewal.conv`

[公开 def](../全库检索.html#Xb9cf744ead2d:15)　随模块编译

```lean
def conv (t h a : Nat) (d : Nat → Nat) : Nat
```

### L19　`RumorH1.Renewal.bill`

[公开 def](../全库检索.html#Xb9cf744ead2d:19)　随模块编译

```lean
def bill (t x h a : Nat) : Nat
```

### L21　`RumorH1.Renewal.top_shift`

[私有 theorem](../全库检索.html#Xb9cf744ead2d:21)　无公理依赖

```lean
private theorem top_shift (t x i : Nat) :
    top t x (i+1) = top (t+1) (topStep (t+1) x) i
```

### L26　`RumorH1.Renewal.step_bound`

[私有 theorem](../全库检索.html#Xb9cf744ead2d:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem step_bound {t x} (hp : 1 ≤ x) (ht : x ≤ t) :
    1 ≤ topStep (t+1) x ∧ topStep (t+1) x ≤ t+1
```

### L30　`RumorH1.Renewal.unit_bit`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:30)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_bit {t x} (hp : 1 ≤ x) (ht : x ≤ t) (i : Nat) :
    unitBit t x i = if top t x i = 1 then 1 else 0
```

### L34　`RumorH1.Renewal.bill_step`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bill_step {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h a : Nat) :
    bill t x (h+1) a =
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0)
      + bill (t+1) (topStep (t+1) x) h a
```

### L51　`RumorH1.Renewal.zero_column`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem zero_column {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    col t x h 0 = bill t x h 0 + hits t x h
```

### L61　`RumorH1.Renewal.one_column`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:61)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem one_column {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    col t x h 1 = bill t x h 1 + unitBit t x h
```

### L72　`RumorH1.Renewal.hits_positive`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:72)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hits_positive {t x} (h : Nat) :
    0 < hits t x h ↔ ∃ i, i < h ∧ 2*top t x i = t+i+1
```

### L90　`RumorH1.Renewal.first_one`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:90)　公理依赖为 propext, Quot.sound

```lean
theorem first_one {t x h} (hh : 0 < hits t x h) :
    ∃ k, k ≤ h ∧ hits t x k = 1
```

### L101　`RumorH1.Renewal.Signal`

[公开 def](../全库检索.html#Xb9cf744ead2d:101)　随模块编译

```lean
def Signal (t x h : Nat) : Prop
```

### L103　`RumorH1.Renewal.signal_iff_dies`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem signal_iff_dies {t x} (hp : 1 ≤ x) (ht : x ≤ t) :
    (∃ h, Signal t x h) ↔ Dies t x
```

### L119　`RumorH1.Renewal.signal_best`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:119)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem signal_best {t x} (hp : 1 ≤ x) (ht : x ≤ t) (hs : ∃ h, Signal t x h) :
    HasBest t x
```

### L124　`RumorH1.Renewal.allDie_iff_signal`

[公开 theorem](../全库检索.html#Xb9cf744ead2d:124)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_signal {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S (fun t x => ∃ h, Signal t x h)
```
