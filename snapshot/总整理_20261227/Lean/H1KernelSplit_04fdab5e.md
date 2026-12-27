# H1KernelSplit　按首次切点分解及奇数条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xab6de929a63c) · [源码文件](../../研究资料/R30/H1KernelSplit.lean) · [原始审计输出](../核查/Lean日志/04fdab5e4097994a_H1KernelSplit.log)

本次归组为 R25–35。5 条公开定理，1 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `04fdab5e4097994a`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SquareBand · 5329f8](H1SquareBand_5329f8a9.md)

**直接引用本版**　[H1Adjacent · 9a3549](H1Adjacent_9a354942.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R30/H1KernelSplit.lean](../全库检索.html#Xab6de929a63c)

## 声明顺序与原签名


### L6　`RumorH1.KernelSplit.K0`

[公开 def](../全库检索.html#Xab6de929a63c:6)　随模块编译

```lean
def K0 (u d : Nat)
```

### L7　`RumorH1.KernelSplit.K1`

[公开 def](../全库检索.html#Xab6de929a63c:7)　随模块编译

```lean
def K1 (u d : Nat)
```

### L8　`RumorH1.KernelSplit.Low`

[公开 def](../全库检索.html#Xab6de929a63c:8)　随模块编译

```lean
def Low (u d : Nat)
```

### L10　`RumorH1.KernelSplit.First`

[公开 def](../全库检索.html#Xab6de929a63c:10)　随模块编译

```lean
def First (t x d : Nat) : Prop
```

### L13　`RumorH1.KernelSplit.wide_step`

[公开 theorem](../全库检索.html#Xab6de929a63c:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem wide_step {t x a : Nat} (hp : 1 ≤ x) (ht : x ≤ t+1) (ha : a ≤ 1) (h : Nat) :
    col t x (h+1) a = col (t+1) (topStep (t+1) x) h a +
      (if 2*x=t+1 ∧ a=0 then 1 else 0) +
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0)
```

### L30　`RumorH1.KernelSplit.mirror_one`

[公开 theorem](../全库检索.html#Xab6de929a63c:30)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_one {t x y h : Nat} (ht : 1 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : x+y=t+2) (hh : 1 ≤ h) : col t x h 1 = col t y h 1
```

### L51　`RumorH1.KernelSplit.k1_low`

[公开 theorem](../全库检索.html#Xab6de929a63c:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem k1_low {u h} (hu : 1 ≤ u) (hh : 1 ≤ h) : K1 u h = col u 1 h 1
```

### L54　`RumorH1.KernelSplit.at_one`

[私有 theorem](../全库检索.html#Xab6de929a63c:54)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem at_one {t x} (hp : 1 ≤ x) (ht : x ≤ t+1) :
    col t x 1 1 = if topStep (t+1) x = 1 then 1 else 0
```

### L59　`RumorH1.KernelSplit.split_at_first`

[公开 theorem](../全库检索.html#Xab6de929a63c:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem split_at_first {t x d} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1)
    (hf : First t x d) (k : Nat) :
    col t x (d+k) 0 = col t x d 0 + Low (t+d) k + K0 (t+d) k ∧
    col t x (d+k) 1 = col (t+d) 1 k 1 + K1 (t+d) k
```

### L98　`RumorH1.KernelSplit.first_odd`

[公开 theorem](../全库检索.html#Xab6de929a63c:98)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_odd {t x d} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1) (hd : 1 ≤ d) :
    col t x d 1 % 2 = 1 ↔ First t x d
```
