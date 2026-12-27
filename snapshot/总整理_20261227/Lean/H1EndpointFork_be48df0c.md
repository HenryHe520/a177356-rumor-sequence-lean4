# H1EndpointFork　同一终层的有限分叉

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X95f0026c50b8) · [源码文件](../../研究资料/R33/H1EndpointFork.lean) · [原始审计输出](../核查/Lean日志/be48df0cc27a1c50_H1EndpointFork.log)

本次归组为 R25–35。7 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `be48df0cc27a1c50`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1EndpointSupport · f515a0](H1EndpointSupport_f515a097.md)

**直接引用本版**　[H1EndpointChoice · 9495a8](H1EndpointChoice_9495a853.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1EndpointFork.lean](../全库检索.html#X95f0026c50b8)

## 声明顺序与原签名


### L6　`RumorH1.EndpointFork.Fork`

[公开 def](../全库检索.html#X95f0026c50b8:6)　随模块编译

```lean
def Fork (t h : Nat) : Prop
```

### L10　`RumorH1.EndpointFork.forks`

[公开 def](../全库检索.html#X95f0026c50b8:10)　随模块编译

```lean
noncomputable def forks (t : Nat) : Nat → Nat
```

### L14　`RumorH1.EndpointFork.pool_live`

[公开 theorem](../全库检索.html#X95f0026c50b8:14)　公理依赖为 propext, Quot.sound

```lean
theorem pool_live (t h : Nat) : 1 ≤ (pool t h).length
```

### L24　`RumorH1.EndpointFork.pool_mono`

[公开 theorem](../全库检索.html#X95f0026c50b8:24)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pool_mono (t h : Nat) : (pool t (h+1)).length ≤ (pool t h).length
```

### L31　`RumorH1.EndpointFork.merge_drop`

[公开 theorem](../全库检索.html#X95f0026c50b8:31)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem merge_drop {t h a b} (ha : a ∈ pool t h) (hb : b ∈ pool t h)
    (hne : a ≠ b) (he : turn (t+h) a = turn (t+h) b) :
    (pool t (h+1)).length + 1 ≤ (pool t h).length
```

### L49　`RumorH1.EndpointFork.fork_drop`

[公开 theorem](../全库检索.html#X95f0026c50b8:49)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem fork_drop {t h} (ht : 4 ≤ t) (hf : Fork t h) :
    (pool t (h+1)).length + 1 ≤ (pool t h).length
```

### L58　`RumorH1.EndpointFork.budget`

[公开 theorem](../全库检索.html#X95f0026c50b8:58)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem budget {t} (ht : 4 ≤ t) (h : Nat) :
    forks t h + (pool t h).length ≤ (t+2)/2
```

### L68　`RumorH1.EndpointFork.tail_budget`

[公开 theorem](../全库检索.html#X95f0026c50b8:68)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem tail_budget {t} (ht : 4 ≤ t) (i n : Nat) :
    forks t (i+n) + 1 ≤ forks t i + (pool t i).length
```

### L83　`RumorH1.EndpointFork.finite_forks`

[公开 theorem](../全库检索.html#X95f0026c50b8:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem finite_forks {t} (ht : 4 ≤ t) : ∃ k, ∀ h, k ≤ h → ¬ Fork t h
```
