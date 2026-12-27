# H1ReturnRatio　回返比例与长段条件下的无理性

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6d650bbba637) · [源码文件](../../研究资料/R32/H1ReturnRatio.lean) · [原始审计输出](../核查/Lean日志/f89c2f2620bd25e2_H1ReturnRatio.log)

本次归组为 R25–35。5 条公开定理，1 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `f89c2f2620bd25e2`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1MirrorCount · 1c57b1](H1MirrorCount_1c57b117.md)

**直接引用本版**　[H1ZeroWindows · 561f31](H1ZeroWindows_561f31b3.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R32/H1ReturnRatio.lean](../全库检索.html#X6d650bbba637)

## 声明顺序与原签名


### L8　`RumorH1.ReturnRatio.A`

[公开 def](../全库检索.html#X6d650bbba637:8)　随模块编译

```lean
def A (s : Nat → Nat) (n : Nat)
```

### L9　`RumorH1.ReturnRatio.B`

[公开 def](../全库检索.html#X6d650bbba637:9)　随模块编译

```lean
def B (s : Nat → Nat) (n : Nat)
```

### L11　`RumorH1.ReturnRatio.first_one`

[私有 theorem](../全库检索.html#X6d650bbba637:11)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_one {u v} (hu : 1 ≤ u) (he : Edge u v) :
    K1 u (v-u) = 1
```

### L18　`RumorH1.ReturnRatio.unit_column`

[公开 theorem](../全库检索.html#X6d650bbba637:18)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_column {s} (hc : Chain s) (n : Nat) : B s (n+1) = 2^n
```

### L47　`RumorH1.ReturnRatio.zero_column_step`

[公开 theorem](../全库检索.html#X6d650bbba637:47)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem zero_column_step {s} (hc : Chain s) (n : Nat) :
    A s (n+2) = A s (n+1) + B s (n+1) * digit s (n+1)
```

### L52　`RumorH1.ReturnRatio.shifted_mass`

[公开 theorem](../全库检索.html#X6d650bbba637:52)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shifted_mass {s} (hc : Chain s) (n : Nat) :
    mass (digit s) (n+1) = digit s 0 + 2*A s (n+1)
```

### L63　`RumorH1.ReturnRatio.Thin`

[公开 def](../全库检索.html#X6d650bbba637:63)　随模块编译

```lean
def Thin (s : Nat → Nat) : Prop
```

### L66　`RumorH1.ReturnRatio.lattice_floor`

[公开 theorem](../全库检索.html#X6d650bbba637:66)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem lattice_floor {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) :
    ∃ N, ∀ n, N ≤ n → B s (n+1) ≤ 2*q*A s (n+1)
```

### L83　`RumorH1.ReturnRatio.thin_irrational`

[公开 theorem](../全库检索.html#X6d650bbba637:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem thin_irrational {s} (hc : Chain s) (hm : Often s) (ht : Thin s) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q
```
