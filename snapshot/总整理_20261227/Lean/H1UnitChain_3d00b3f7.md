# H1UnitChain　单位首返图与无无限链

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X991ed7089a5c) · [源码文件](../../release_bundle/lean/H1UnitChain.lean) · [原始审计输出](../核查/Lean日志/3d00b3f770784078_H1UnitChain.log)

本次归组为 发布。7 条公开定理，1 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `3d00b3f770784078`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Synthesis · d80430](H1Synthesis_d80430f4.md)

**直接引用本版**　[H1ReturnGap · d7d9f7](H1ReturnGap_d7d9f785.md) · [H1Fold · 080def](H1Fold_080def32.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1UnitChain · eb4bb7](H1UnitChain_eb4bb7c2.md)

## 版本出处

- [release_bundle/lean/H1UnitChain.lean](../全库检索.html#X991ed7089a5c)

## 声明顺序与原签名


### L7　`RumorH1.UnitChain.Eligible`

[公开 def](../全库检索.html#X991ed7089a5c:7)　随模块编译

```lean
def Eligible (T : Nat) : Prop
```

### L10　`RumorH1.UnitChain.Link`

[公开 def](../全库检索.html#X991ed7089a5c:10)　随模块编译

```lean
def Link (T U : Nat) : Prop
```

### L13　`RumorH1.UnitChain.Chain`

[公开 def](../全库检索.html#X991ed7089a5c:13)　随模块编译

```lean
def Chain (s : Nat → Nat) : Prop
```

### L16　`RumorH1.UnitChain.UnitWord`

[公开 def](../全库检索.html#X991ed7089a5c:16)　随模块编译

```lean
def UnitWord : Prop
```

### L19　`RumorH1.UnitChain.NoChain`

[公开 def](../全库检索.html#X991ed7089a5c:19)　随模块编译

```lean
def NoChain : Prop
```

### L21　`RumorH1.UnitChain.link_spec`

[公开 theorem](../全库检索.html#X991ed7089a5c:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem link_spec {T U : Nat} (ht : 16 ≤ T) (hl : Link T U) :
    T+4 ≤ U ∧ U % 4 = 3 ∧ Eligible U ∧ run T 1 (U-T) = 1
```

### L41　`RumorH1.UnitChain.chain_run`

[公开 theorem](../全库检索.html#X991ed7089a5c:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_run {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    s 0 + 4*i ≤ s i ∧ Eligible (s i) ∧ run (s 0) 1 (s i - s 0) = 1
```

### L53　`RumorH1.UnitChain.chain_never_dies`

[公开 theorem](../全库检索.html#X991ed7089a5c:53)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_never_dies {s : Nat → Nat} (hc : Chain s) : ¬ Dies (s 0) 1
```

### L59　`RumorH1.UnitChain.first_of_word`

[私有 theorem](../全库检索.html#X991ed7089a5c:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_of_word {T : Nat} (ht : 16 ≤ T)
    (hw : ∃ h r, Raw T 1 h r) : ∃ j r, FirstSmall T 1 j r
```

### L78　`RumorH1.UnitChain.chain_of_survivor`

[公开 theorem](../全库检索.html#X991ed7089a5c:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_of_survivor (hw : UnitWord) {T : Nat} (ht : Eligible T)
    (hd : ¬ Dies T 1) : ∃ s, Chain s ∧ s 0 = T
```

### L103　`RumorH1.UnitChain.unit_iff_word_noChain`

[公开 theorem](../全库检索.html#X991ed7089a5c:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_iff_word_noChain : UnitDies ↔ UnitWord ∧ NoChain
```

### L128　`RumorH1.UnitChain.h1_iff_kept_unit_noChain`

[公开 theorem](../全库检索.html#X991ed7089a5c:128)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_kept_unit_noChain : AllDie ↔ KeptWord ∧ UnitWord ∧ NoChain
```

### L131　`RumorH1.UnitChain.h1_iff_word_noChain`

[公开 theorem](../全库检索.html#X991ed7089a5c:131)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_word_noChain : AllDie ↔ HasSmallWord ∧ NoChain
```
