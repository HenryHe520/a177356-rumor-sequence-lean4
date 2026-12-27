# H1Observe　稀疏观测、无界二次幂子列与固定整层消失

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xbb05c68e7bbe) · [源码文件](../../release_bundle/lean/H1Observe.lean) · [原始审计输出](../核查/Lean日志/831df60f82ba6bd8_H1Observe.log)

本次归组为 发布。8 条公开定理，3 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `831df60f82ba6bd8`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1LayerPack · 4c4c2a](H1LayerPack_4c4c2a4b.md)

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · f44a8d](Audit_f44a8db1.md) · [H1PrefixCount · 26da16](H1PrefixCount_26da16c4.md) · [H1MirrorCohort · 2b1d9e](H1MirrorCohort_2b1d9e0f.md) · [H1Lex · 6f48a0](H1Lex_6f48a075.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Observe.lean](../全库检索.html#Xbb05c68e7bbe)

## 声明顺序与原签名


### L14　`RumorH1.Observe.Dyadic`

[公开 def](../全库检索.html#Xbb05c68e7bbe:14)　随模块编译

```lean
def Dyadic (N : Nat) : Prop
```

### L17　`RumorH1.Observe.K`

[公开 def](../全库检索.html#Xbb05c68e7bbe:17)　随模块编译

```lean
def K (N r : Nat) : Prop
```

### L21　`RumorH1.Observe.ObsWordOn`

[公开 def](../全库检索.html#Xbb05c68e7bbe:21)　随模块编译

```lean
def ObsWordOn (S : Nat → Prop) : Prop
```

### L25　`RumorH1.Observe.ObsWord`

[公开 def](../全库检索.html#Xbb05c68e7bbe:25)　随模块编译

```lean
def ObsWord : Prop
```

### L27　`RumorH1.Observe.UnboundedDyadic`

[公开 def](../全库检索.html#Xbb05c68e7bbe:27)　随模块编译

```lean
def UnboundedDyadic (S : Nat → Prop) : Prop
```

### L30　`RumorH1.Observe.unbounded_true`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:30)　公理依赖为 propext, Quot.sound

```lean
theorem unbounded_true : UnboundedDyadic (fun _ => True)
```

### L38　`RumorH1.Observe.raw_zero_of_dies`

[私有 theorem](../全库检索.html#Xbb05c68e7bbe:38)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem raw_zero_of_dies {A r k : Nat} (hr : r ≤ A) (hk : 1 ≤ k)
    (hz : run A r k = 0) : Raw A r k 0
```

### L48　`RumorH1.Observe.all_dies_common_time`

[私有 theorem](../全库检索.html#Xbb05c68e7bbe:48)　公理依赖为 propext, Quot.sound

```lean
private theorem all_dies_common_time {A : Nat} {L : List Nat}
    (h : ∀ x ∈ L, Dies A x) : ∃ T, ∀ x ∈ L, run A x T = 0
```

### L65　`RumorH1.Observe.step_eventually_large`

[私有 theorem](../全库检索.html#Xbb05c68e7bbe:65)　公理依赖为 propext, Quot.sound

```lean
private theorem step_eventually_large (N T : Nat) (hN : 2 ≤ N) :
    T ≤ 2^(T+2) * N - N
```

### L78　`RumorH1.Observe.allDie_iff_obsWordOn_and_longUnitDies`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_obsWordOn_and_longUnitDies (S : Nat → Prop)
    (hS : UnboundedDyadic S) :
    AllDie ↔ ObsWordOn S ∧ LongUnitDies
```

### L171　`RumorH1.Observe.allDie_iff_obsWord_and_longUnitDies`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:171)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_obsWord_and_longUnitDies :
    AllDie ↔ ObsWord ∧ LongUnitDies
```

### L176　`RumorH1.Observe.theorem_8_2`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:176)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem theorem_8_2 : AllDie ↔ ObsWord ∧ LongUnitDies
```

### L181　`RumorH1.Observe.allDie_iff_obsWord_unbounded`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:181)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_obsWord_unbounded :
    ∀ S, UnboundedDyadic S → (AllDie ↔ ObsWordOn S ∧ LongUnitDies)
```

### L190　`RumorH1.Observe.D`

[公开 def](../全库检索.html#Xbb05c68e7bbe:190)　随模块编译

```lean
def D (N j : Nat) : List Nat
```

### L195　`RumorH1.Observe.mem_D`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:195)　公理依赖为 propext, Quot.sound

```lean
theorem mem_D {N j r : Nat} :
    r ∈ D N j ↔ 0 < r ∧ ∃ y, 1 ≤ y ∧ y ≤ N ∧
      run N y (2^(j+1)*N - N) = r
```

### L206　`RumorH1.Observe.allDie_iff_cohorts_empty`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:206)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_cohorts_empty :
    AllDie ↔ ∀ n, 1 ≤ n → ∃ j, D (2^n) j = []
```

### L285　`RumorH1.Observe.section_10_1`

[公开 theorem](../全库检索.html#Xbb05c68e7bbe:285)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem section_10_1 :
    AllDie ↔ ∀ n, 1 ≤ n → ∃ j, D (2^n) j = []
```
