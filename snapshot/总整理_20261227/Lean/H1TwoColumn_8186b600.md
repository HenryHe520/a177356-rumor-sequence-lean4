# H1TwoColumn　两列与单列读数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xec245c24d55b) · [源码文件](../../研究资料/R33/H1TwoColumn.lean) · [原始审计输出](../核查/Lean日志/8186b600b893ad9f_H1TwoColumn.log)

本次归组为 R25–35。2 条公开定理，5 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `8186b600b893ad9f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1EndpointMass · c7ba59](H1EndpointMass_c7ba59cb.md)

**直接引用本版**　[H1ResetReadout · 3775c6](H1ResetReadout_3775c648.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1TwoColumn.lean](../全库检索.html#Xec245c24d55b)

## 声明顺序与原签名


### L7　`RumorH1.TwoColumn.outside`

[私有 theorem](../全库检索.html#Xec245c24d55b:7)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem outside {t x} (ht : 1 ≤ t) (hx : t+2 ≤ x) (h : Nat) :
    col t x h 2 = 0
```

### L18　`RumorH1.TwoColumn.one_step`

[私有 theorem](../全库检索.html#Xec245c24d55b:18)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem one_step {t x} (hn : 2*x ≠ t+2) (h : Nat) :
    col t x (h+1) 2 = col (t+1) (topStep (t+1) x) h 2
```

### L29　`RumorH1.TwoColumn.child`

[私有 theorem](../全库检索.html#Xec245c24d55b:29)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem child {t x y} (hp : 1 ≤ x) (hq : 1 ≤ y) (hs : x+y=t+2)
    (hn : 2*x ≠ t+2) :
    1 ≤ topStep (t+1) x ∧ 1 ≤ topStep (t+1) y ∧
    topStep (t+1) x + topStep (t+1) y = t+1+2 ∧
    low (t+1) (topStep (t+1) x) = path t x 1 ∧ path t x 1 ≠ 1
```

### L38　`RumorH1.TwoColumn.shift`

[私有 theorem](../全库检索.html#Xec245c24d55b:38)　公理依赖为 propext, Quot.sound

```lean
private theorem shift {t x y} (he : low (t+1) y = path t x 1) (h : Nat) :
    path t x (h+1) = path (t+1) y h ∧
    units t x (h+1) = units t x 1 + units (t+1) y h
```

### L49　`RumorH1.TwoColumn.part_step`

[私有 theorem](../全库检索.html#Xec245c24d55b:49)　公理依赖为 propext, Quot.sound

```lean
private theorem part_step {t x y} (he : low (t+1) y = path t x 1) (h : Nat) :
    part t (h+1) 2 x = (if path t x 1=1 then 2 else 1)*part (t+1) h 2 y
```

### L56　`RumorH1.TwoColumn.pair_column`

[公开 theorem](../全库检索.html#Xec245c24d55b:56)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pair_column {t x y} (ht : 4 ≤ t) (hp : 1 ≤ x) (hq : 1 ≤ y) (hs : x+y=t+2)
    (h : Nat) : col t x h 2 + col t y h 2 = part t h 2 x
```

### L77　`RumorH1.TwoColumn.single_column`

[公开 theorem](../全库检索.html#Xec245c24d55b:77)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem single_column {s} (hs : 4 ≤ s) (ho : s%2=1) (h : Nat) :
    col (s-1) ((s+1)/2) (h+1) 2 = part s h 2 1
```
