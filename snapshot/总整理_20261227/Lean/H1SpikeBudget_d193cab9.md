# H1SpikeBudget　异常重复所占预算与干净区块

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5e7c15d5dd65) · [源码文件](../../研究资料/R35/H1SpikeBudget.lean) · [原始审计输出](../核查/Lean日志/d193cab991a18721_H1SpikeBudget.log)

本次归组为 R25–35。5 条公开定理，0 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `d193cab991a18721`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PeriodTest · 2eb939](H1PeriodTest_2eb939f9.md)

**直接引用本版**　[H1BlockBudget · 5ed902](H1BlockBudget_5ed90294.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R35/H1SpikeBudget.lean](../全库检索.html#X5e7c15d5dd65)

## 声明顺序与原签名


### L6　`RumorH1.SpikeBudget.phi`

[公开 def](../全库检索.html#X5e7c15d5dd65:6)　随模块编译

```lean
def phi (x : Nat)
```

### L7　`RumorH1.SpikeBudget.fee`

[公开 def](../全库检索.html#X5e7c15d5dd65:7)　随模块编译

```lean
def fee (x : Nat)
```

### L8　`RumorH1.SpikeBudget.drain`

[公开 def](../全库检索.html#X5e7c15d5dd65:8)　随模块编译

```lean
def drain (x e a : Nat)
```

### L9　`RumorH1.SpikeBudget.charge`

[公开 def](../全库检索.html#X5e7c15d5dd65:9)　随模块编译

```lean
def charge (c e a : Nat → Nat) (j : Nat)
```

### L10　`RumorH1.SpikeBudget.cost`

[公开 def](../全库检索.html#X5e7c15d5dd65:10)　随模块编译

```lean
def cost (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L14　`RumorH1.SpikeBudget.positive`

[公开 theorem](../全库检索.html#X5e7c15d5dd65:14)　公理依赖为 propext, Quot.sound

```lean
theorem positive (c : Nat → Nat) (i n : Nat) : 1 ≤ cost c i n
```

### L19　`RumorH1.SpikeBudget.mul_cost`

[公开 theorem](../全库检索.html#X5e7c15d5dd65:19)　公理依赖为 propext

```lean
theorem mul_cost (c : Nat → Nat) (i n m : Nat) :
    cost c i (n+m)=cost c i n*cost c (i+n) m
```

### L25　`RumorH1.SpikeBudget.pay`

[公开 theorem](../全库检索.html#X5e7c15d5dd65:25)　公理依赖为 propext, Quot.sound

```lean
theorem pay {x e a b : Nat} (h : x+a=e+2*b) :
    2^drain x e a * phi b ≤ phi a * fee x
```

### L43　`RumorH1.SpikeBudget.spent`

[公开 theorem](../全库检索.html#X5e7c15d5dd65:43)　公理依赖为 propext, Quot.sound

```lean
theorem spent {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    2^count (charge c e a) i n * phi (a (i+n)) ≤ phi (a i)*cost c i n
```

### L53　`RumorH1.SpikeBudget.clean`

[公开 theorem](../全库检索.html#X5e7c15d5dd65:53)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem clean {c e a N q r} (ht : Template q r e N) (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat)
    (hc : cost c i n=1) (hd : count (charge c e a) i n=0) :
    (0 < a i → 0 < a (i+n)) ∧
    (a i=0 → a (i+n)=0 ∧ count (diff c e) i n=0) ∧
    (0 < a i → count e i n=0)
```
