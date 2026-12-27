# H1RareSpikes　大重复的代价和不符位置

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xfd666072ac64) · [源码文件](../../研究资料/R34/H1RareSpikes.lean) · [原始审计输出](../核查/Lean日志/027fd3542a880287_H1RareSpikes.log)

本次归组为 R25–35。3 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `027fd3542a880287`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1CarryTemplate · a3d278](H1CarryTemplate_a3d27831.md)

**直接引用本版**　[H1PeriodicDigits · 86aa50](H1PeriodicDigits_86aa50e2.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1RareSpikes.lean](../全库检索.html#Xfd666072ac64)

## 声明顺序与原签名


### L6　`RumorH1.RareSpikes.height`

[公开 def](../全库检索.html#Xfd666072ac64:6)　随模块编译

```lean
def height (q d : Nat)
```

### L7　`RumorH1.RareSpikes.high`

[公开 def](../全库检索.html#Xfd666072ac64:7)　随模块编译

```lean
def high (q : Nat) (D : Nat → Nat) (i : Nat)
```

### L8　`RumorH1.RareSpikes.bill`

[公开 def](../全库检索.html#Xfd666072ac64:8)　随模块编译

```lean
def bill (q : Nat) (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L12　`RumorH1.RareSpikes.pay`

[公开 theorem](../全库检索.html#Xfd666072ac64:12)　公理依赖为 propext, Quot.sound

```lean
theorem pay {q d v x : Nat} (he : 2*v=d+q*x) :
    (if q<v then 2 else 1) * height q v ≤ height q d * (1+q*(x-1))
```

### L26　`RumorH1.RareSpikes.spent`

[公开 theorem](../全库检索.html#Xfd666072ac64:26)　公理依赖为 propext, Quot.sound

```lean
theorem spent {q c D N} (hc : Carry c q D N) {i} (hi : N ≤ i) (n : Nat) :
    2^(count (high q D) (i+1) n)*height q (D (i+n)) ≤ height q (D i)*bill q c i n
```

### L39　`RumorH1.RareSpikes.disagreement`

[公开 theorem](../全库检索.html#Xfd666072ac64:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem disagreement {q c D N} (hq : 1 ≤ q) (hc : Carry c q D N) :
    ∃ r e, Template q r e N ∧ ∀ i, N ≤ i → ∀ n,
      count (diff c e) i n + high q D (i+n) ≤
        high q D i + 2*count (high q D) (i+1) n
```
