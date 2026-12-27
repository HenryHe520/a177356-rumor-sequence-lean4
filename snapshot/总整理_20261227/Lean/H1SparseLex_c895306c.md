# H1SparseLex　稀疏观测上的最大元和混合条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe27516263c40) · [源码文件](../../研究资料/R28/H1SparseLex.lean) · [原始审计输出](../核查/Lean日志/c895306cf565248f_H1SparseLex.log)

本次归组为 R25–35。10 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `c895306cf565248f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Lex · 6f48a0](H1Lex_6f48a075.md)

**直接引用本版**　[H1Excursion · b318da](H1Excursion_b318da39.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R28/H1SparseLex.lean](../全库检索.html#Xe27516263c40)

## 声明顺序与原签名


### L7　`RumorH1.SparseLex.OnK`

[公开 def](../全库检索.html#Xe27516263c40:7)　随模块编译

```lean
def OnK (S : Nat → Prop) (P : Nat → Nat → Prop) : Prop
```

### L10　`RumorH1.SparseLex.Everywhere`

[公开 def](../全库检索.html#Xe27516263c40:10)　随模块编译

```lean
def Everywhere (P : Nat → Nat → Prop) : Prop
```

### L13　`RumorH1.SparseLex.restrict_K`

[公开 theorem](../全库检索.html#Xe27516263c40:13)　公理依赖为 propext, Quot.sound

```lean
theorem restrict_K {P S} (h : Everywhere P) : OnK S P
```

### L20　`RumorH1.SparseLex.observe_late`

[公开 theorem](../全库检索.html#Xe27516263c40:20)　公理依赖为 propext, Quot.sound

```lean
theorem observe_late {P S} (hs : UnboundedDyadic S) (ho : OnK S P)
    {t x} (hx : x ≤ t) (hn : ¬ Dies t x) (b : Nat) :
    ∃ k, b ≤ k ∧ P (t+k) (run t x k)
```

### L34　`RumorH1.SparseLex.onK_word_iff`

[公开 theorem](../全库检索.html#Xe27516263c40:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem onK_word_iff {S} (hs : UnboundedDyadic S) :
    OnK S HasWord ↔ Everywhere HasWord
```

### L44　`RumorH1.SparseLex.best_forces_zero`

[公开 theorem](../全库检索.html#Xe27516263c40:44)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem best_forces_zero (hall : Everywhere HasWord) {t x} (hx : x ≤ t)
    {w} (hw : Exact t x w) (hmax : ∀ v, Exact t x v → ¬ Improves w v) :
    run t x w.length = 0
```

### L52　`RumorH1.SparseLex.allDie_iff_onK_best`

[公开 theorem](../全库检索.html#Xe27516263c40:52)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_onK_best {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasBest
```

### L70　`RumorH1.SparseLex.exact_has_primitive`

[公开 theorem](../全库检索.html#Xe27516263c40:70)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exact_has_primitive {t x} (hp : 1 ≤ x) {w} (hw : Exact t x w) :
    ∃ k, k < w.length ∧ Primitive t x (k+1)
```

### L90　`RumorH1.SparseLex.primitive_has_word`

[公开 theorem](../全库检索.html#Xe27516263c40:90)　公理依赖为 propext

```lean
theorem primitive_has_word {t x h} (hw : Primitive t x h) : HasWord t x
```

### L99　`RumorH1.SparseLex.Mixed`

[公开 def](../全库检索.html#Xe27516263c40:99)　随模块编译

```lean
def Mixed (t x : Nat) : Prop
```

### L102　`RumorH1.SparseLex.mixed_live`

[公开 theorem](../全库检索.html#Xe27516263c40:102)　公理依赖为 propext, Quot.sound

```lean
theorem mixed_live {t x} (hm : Mixed t x) : ¬ Dies t x
```

### L109　`RumorH1.SparseLex.cut_iff`

[公开 theorem](../全库检索.html#Xe27516263c40:109)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cut_iff {t x} (hx : x ≤ t) (hn : ¬ Dies t x) (b : Nat) :
    HasWord (t+b) (run t x b) ↔
      ∃ i j, b < i ∧ i ≤ j ∧ run t x i = 1 ∧ 2*run t x j = t+j+3
```

### L129　`RumorH1.SparseLex.onK_iff_mixed`

[公开 theorem](../全库检索.html#Xe27516263c40:129)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem onK_iff_mixed {S} (hs : UnboundedDyadic S) :
    OnK S HasWord ↔ Everywhere (fun t x => ¬ Dies t x → Mixed t x)
```
