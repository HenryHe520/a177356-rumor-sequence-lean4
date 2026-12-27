# H1CarryTemplate　进位模板的精确代价和偏差

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa702ffb7d567) · [源码文件](../../研究资料/R34/H1CarryTemplate.lean) · [原始审计输出](../核查/Lean日志/a3d27831816ff7ac_H1CarryTemplate.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `a3d27831816ff7ac`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1TaggedGrowth · 5ea3bf](H1TaggedGrowth_5ea3bf84.md)

**直接引用本版**　[H1RareSpikes · 027fd3](H1RareSpikes_027fd354.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1CarryTemplate.lean](../全库检索.html#Xa702ffb7d567)

## 声明顺序与原签名


### L7　`RumorH1.CarryTemplate.rem1`

[公开 def](../全库检索.html#Xa702ffb7d567:7)　随模块编译

```lean
def rem1 (q d : Nat)
```

### L8　`RumorH1.CarryTemplate.extra`

[公开 def](../全库检索.html#Xa702ffb7d567:8)　随模块编译

```lean
def extra (q d : Nat)
```

### L10　`RumorH1.CarryTemplate.Template`

[公开 def](../全库检索.html#Xa702ffb7d567:10)　随模块编译

```lean
def Template (q : Nat) (r e : Nat → Nat) (N : Nat) : Prop
```

### L14　`RumorH1.CarryTemplate.Adjustment`

[公开 def](../全库检索.html#Xa702ffb7d567:14)　随模块编译

```lean
def Adjustment (c e a : Nat → Nat) (N : Nat) : Prop
```

### L17　`RumorH1.CarryTemplate.split_carry`

[公开 theorem](../全库检索.html#Xa702ffb7d567:17)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem split_carry {q d : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    1 ≤ rem1 q d ∧ rem1 q d ≤ q ∧ d=rem1 q d+q*extra q d
```

### L24　`RumorH1.CarryTemplate.normalize`

[公开 theorem](../全库检索.html#Xa702ffb7d567:24)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem normalize {q c D N} (hq : 1 ≤ q) (hc : Carry c q D N) :
    ∃ r e a, Template q r e N ∧ Adjustment c e a N ∧
      ∀ i, N ≤ i → D i=r i+q*a i
```

### L57　`RumorH1.CarryTemplate.lift_carry`

[公开 theorem](../全库检索.html#Xa702ffb7d567:57)　公理依赖为 propext, Quot.sound

```lean
theorem lift_carry {q c r e a N} (ht : Template q r e N) (ha : Adjustment c e a N) :
    Carry c q (fun i => r i+q*a i) N
```

### L69　`RumorH1.CarryTemplate.real_iff`

[公开 theorem](../全库检索.html#Xa702ffb7d567:69)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem real_iff {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q) :
    HasRatio (s 0) q ↔ ∃ N r e a, Template q r e N ∧ Adjustment (digit s) e a N
```

### L79　`RumorH1.CarryTemplate.err`

[公开 def](../全库检索.html#Xa702ffb7d567:79)　随模块编译

```lean
def err (c e : Nat → Nat) (i : Nat)
```

### L80　`RumorH1.CarryTemplate.diff`

[公开 def](../全库检索.html#Xa702ffb7d567:80)　随模块编译

```lean
def diff (c e : Nat → Nat) (i : Nat)
```

### L82　`RumorH1.CarryTemplate.exact_cost`

[公开 theorem](../全库检索.html#Xa702ffb7d567:82)　公理依赖为 propext, Quot.sound

```lean
theorem exact_cost {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    count c i n+2*a i = count e i n+count a i n+2*a (i+n)
```

### L90　`RumorH1.CarryTemplate.deviation`

[公开 theorem](../全库检索.html#Xa702ffb7d567:90)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem deviation {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    count (err c e) i n+3*count e i n+4*a (i+n) ≤ 3*count c i n+4*a i ∧
    count (diff c e) i n+2*count e i n+3*a (i+n) ≤ 2*count c i n+3*a i
```
