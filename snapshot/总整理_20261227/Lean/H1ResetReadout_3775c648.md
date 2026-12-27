# H1ResetReadout　重设后分段取值

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X65e727ca2b38) · [源码文件](../../研究资料/R33/H1ResetReadout.lean) · [原始审计输出](../核查/Lean日志/3775c64853ee3da3_H1ResetReadout.log)

本次归组为 R25–35。4 条公开定理，2 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `3775c64853ee3da3`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1TwoColumn · 8186b6](H1TwoColumn_8186b600.md)

**直接引用本版**　[H1TaggedColumn · 955a61](H1TaggedColumn_955a617d.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1ResetReadout.lean](../全库检索.html#X65e727ca2b38)

## 声明顺序与原签名


### L8　`RumorH1.ResetReadout.readout`

[公开 def](../全库检索.html#X65e727ca2b38:8)　随模块编译

```lean
def readout (u h : Nat)
```

### L10　`RumorH1.ResetReadout.hitsTwo`

[公开 def](../全库检索.html#X65e727ca2b38:10)　随模块编译

```lean
def hitsTwo (t x : Nat) : Nat → Nat
```

### L14　`RumorH1.ResetReadout.value`

[公开 theorem](../全库检索.html#X65e727ca2b38:14)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem value {u h} (hu : 4 ≤ u) (ho : u%2=1) (hh : 1 ≤ h)
    (hp : run u 1 h ≠ 0) :
    readout u h = if run u 1 h=2 then 2^units u 1 h else 0
```

### L25　`RumorH1.ResetReadout.counts`

[私有 theorem](../全库检索.html#X65e727ca2b38:25)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem counts {t x d} (ht : 4 ≤ t) (hx : x ≤ t)
    (hf : FirstSmall t x d 1) :
    hitsTwo t x d = mirrors t x d + if x=1 then 1 else 0
```

### L55　`RumorH1.ResetReadout.hit_count`

[公开 theorem](../全库检索.html#X65e727ca2b38:55)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hit_count {s} (hc : Chain s) (i : Nat) :
    hitsTwo (s i) 1 (s (i+1)-s i) = digit s i + 1
```

### L62　`RumorH1.ResetReadout.increment`

[私有 theorem](../全库检索.html#X65e727ca2b38:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem increment {u h} (hu : 4 ≤ u) (hp : run u 1 (h+1) ≠ 0) :
    units u 1 (h+1) = units u 1 h + if run u 1 (h+1)=1 then 1 else 0
```

### L69　`RumorH1.ResetReadout.segment`

[公开 theorem](../全库检索.html#X65e727ca2b38:69)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem segment {s} (hc : Chain s) (i : Nat) :
    (∀ j, j < s (i+1)-s i →
      units (s 0) 1 (s i-s 0+j) = units (s 0) 1 (s i-s 0)) ∧
    units (s 0) 1 (s (i+1)-s 0) = units (s 0) 1 (s i-s 0)+1
```

### L98　`RumorH1.ResetReadout.segment_value`

[公开 theorem](../全库检索.html#X65e727ca2b38:98)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem segment_value {s} (hc : Chain s) (i j : Nat) (hj : 1 ≤ j)
    (hk : j < s (i+1)-s i) :
    readout (s 0) (s i-s 0+j) = if run (s i) 1 j=2 then 2^i else 0
```
