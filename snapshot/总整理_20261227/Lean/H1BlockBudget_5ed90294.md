# H1BlockBudget　周期块的对数预算

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X765ac08c3491) · [源码文件](../../研究资料/R35/H1BlockBudget.lean) · [原始审计输出](../核查/Lean日志/5ed90294f42f1daf_H1BlockBudget.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `5ed90294f42f1daf`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SpikeBudget · d193ca](H1SpikeBudget_d193cab9.md)

**直接引用本版**　[H1ContactSieve · ee4231](H1ContactSieve_ee42312d.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R35/H1BlockBudget.lean](../全库检索.html#X765ac08c3491)

## 声明顺序与原签名


### L7　`RumorH1.BlockBudget.bad`

[公开 def](../全库检索.html#X765ac08c3491:7)　随模块编译

```lean
def bad (c e : Nat → Nat) (i k : Nat) : Nat
```

### L10　`RumorH1.BlockBudget.blocks`

[公开 def](../全库检索.html#X765ac08c3491:10)　随模块编译

```lean
def blocks (c e : Nat → Nat) (i k : Nat) : Nat → Nat
```

### L14　`RumorH1.BlockBudget.mass_zero`

[公开 theorem](../全库检索.html#X765ac08c3491:14)　公理依赖为 propext, Quot.sound

```lean
theorem mass_zero {e : Nat → Nat} {i k} (hz : count e i k=0) :
    mass (fun j => e (i+j)) k = 0
```

### L22　`RumorH1.BlockBudget.nonempty`

[公开 theorem](../全库检索.html#X765ac08c3491:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem nonempty {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    (hk : 1 ≤ k) {i} (hi : N ≤ i) : 0 < count e i k
```

### L31　`RumorH1.BlockBudget.single`

[公开 theorem](../全库检索.html#X765ac08c3491:31)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem single {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    {i} (hi : N ≤ i) (he : 0 < count e i k) :
    2^bad c e i k ≤ 2^count (charge c e a) i k * cost c i k
```

### L49　`RumorH1.BlockBudget.many`

[公开 theorem](../全库检索.html#X765ac08c3491:49)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem many {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    (hp : q ∣ 2^k-1) (hk : 1 ≤ k) {i} (hi : N ≤ i) (n : Nat) :
    2^blocks c e i k n ≤ 2^count (charge c e a) i (k*n) * cost c i (k*n)
```

### L60　`RumorH1.BlockBudget.budget`

[公开 theorem](../全库检索.html#X765ac08c3491:60)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem budget {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    (hp : q ∣ 2^k-1) (hk : 1 ≤ k) {i} (hi : N ≤ i) (n : Nat) :
    2^blocks c e i k n * phi (a (i+k*n)) ≤ phi (a i) * cost c i (k*n)^2
```

### L67　`RumorH1.BlockBudget.real_budget`

[公开 theorem](../全库检索.html#X765ac08c3491:67)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem real_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hr : HasRatio (s 0) q) :
    ∃ N r e a, Template q r e N ∧ Adjustment (digit s) e a N ∧
      ∀ k, 1 ≤ k → q ∣ 2^k-1 → ∀ i, N ≤ i → ∀ n,
      2^blocks (digit s) e i k n * phi (a (i+k*n)) ≤ phi (a i) * cost (digit s) i (k*n)^2
```
