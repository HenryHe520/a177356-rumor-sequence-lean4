# CostBarrier　附给定替换规则的正整数代价函数不可能存在

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X500397220f11) · [源码文件](../../研究资料/专题调研/CostBarrier.lean) · [原始审计输出](../核查/Lean日志/373c1767b01c799e_CostBarrier.log)

本次归组为 专题。4 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `373c1767b01c799e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/专题调研/CostBarrier.lean](../全库检索.html#X500397220f11)

## 声明顺序与原签名


### L6　`CantorSurvey.Tail`

[公开 def](../全库检索.html#X500397220f11:6)　随模块编译

```lean
def Tail (j : Nat) (ks : List Nat) : Prop
```

### L10　`CantorSurvey.one`

[公开 theorem](../全库检索.html#X500397220f11:10)　公理依赖为 propext, Quot.sound

```lean
theorem one {k j} (h : Tail j [k]) : k+2=2^(k+1-j)
```

### L17　`CantorSurvey.not_single_three`

[公开 theorem](../全库检索.html#X500397220f11:17)　公理依赖为 propext, Quot.sound

```lean
theorem not_single_three (k : Nat) : ¬ Tail 3 [k]
```

### L34　`CantorSurvey.earliest_min`

[公开 theorem](../全库检索.html#X500397220f11:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem earliest_min (g : Nat → Nat) (i : Nat) :
    ∃ j, i ≤ j ∧ (∀ k, i ≤ k → g j ≤ g k) ∧ (j=i ∨ g j < g (j-1))
```

### L62　`CantorSurvey.impossible`

[公开 theorem](../全库检索.html#X500397220f11:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem impossible (g : Nat → Nat) (pos : ∀ j, 1 ≤ g j)
    (rule : ∀ j, 3 ≤ j → ∃ ks, Tail j ks ∧
        g (j-1)+(ks.map g).sum ≤ 2*g j) : False
```
