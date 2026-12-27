# H1UnitChain　单位首返图与无无限链

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X2ed552230753) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/eb4bb7c2280ab52c_H1UnitChain.log)

本次归组为 压缩包版本。7 条公开定理，1 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `eb4bb7c2280ab52c`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Synthesis · 726705](H1Synthesis_72670594.md)

**直接引用本版**　[H1Fold · 79197e](H1Fold_79197e6a.md) · [H1ReturnGap · c2d47d](H1ReturnGap_c2d47d61.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1UnitChain · 3d00b3](H1UnitChain_3d00b3f7.md)

## 版本出处

- [历史存档/归档包/A177356_H1_density.zip!/H1UnitChain.lean](../全库检索.html#Xb735d41f0994)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1UnitChain.lean](../全库检索.html#X361c6d071c22)
- [历史存档/归档包/H1_331_Lean.zip!/H1UnitChain.lean](../全库检索.html#X2ed552230753)
- [历史存档/归档包/H1_351_Lean.zip!/H1UnitChain.lean](../全库检索.html#Xda7fccf805cf)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1UnitChain.lean](../全库检索.html#X92fc36596088)

## 声明顺序与原签名


### L7　`RumorH1.UnitChain.Eligible`

[公开 def](../全库检索.html#X2ed552230753:7)　随模块编译

```lean
def Eligible (T : Nat) : Prop
```

### L10　`RumorH1.UnitChain.Link`

[公开 def](../全库检索.html#X2ed552230753:10)　随模块编译

```lean
def Link (T U : Nat) : Prop
```

### L13　`RumorH1.UnitChain.Chain`

[公开 def](../全库检索.html#X2ed552230753:13)　随模块编译

```lean
def Chain (s : Nat → Nat) : Prop
```

### L16　`RumorH1.UnitChain.UnitWord`

[公开 def](../全库检索.html#X2ed552230753:16)　随模块编译

```lean
def UnitWord : Prop
```

### L19　`RumorH1.UnitChain.NoChain`

[公开 def](../全库检索.html#X2ed552230753:19)　随模块编译

```lean
def NoChain : Prop
```

### L21　`RumorH1.UnitChain.link_spec`

[公开 theorem](../全库检索.html#X2ed552230753:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem link_spec {T U : Nat} (ht : 16 ≤ T) (hl : Link T U) :
    T+4 ≤ U ∧ U % 4 = 3 ∧ Eligible U ∧ run T 1 (U-T) = 1
```

### L41　`RumorH1.UnitChain.chain_run`

[公开 theorem](../全库检索.html#X2ed552230753:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_run {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    s 0 + 4*i ≤ s i ∧ Eligible (s i) ∧ run (s 0) 1 (s i - s 0) = 1
```

### L53　`RumorH1.UnitChain.chain_never_dies`

[公开 theorem](../全库检索.html#X2ed552230753:53)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_never_dies {s : Nat → Nat} (hc : Chain s) : ¬ Dies (s 0) 1
```

### L59　`RumorH1.UnitChain.first_of_word`

[私有 theorem](../全库检索.html#X2ed552230753:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_of_word {T : Nat} (ht : 16 ≤ T)
    (hw : ∃ h r, Raw T 1 h r) : ∃ j r, FirstSmall T 1 j r
```

### L78　`RumorH1.UnitChain.chain_of_survivor`

[公开 theorem](../全库检索.html#X2ed552230753:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_of_survivor (hw : UnitWord) {T : Nat} (ht : Eligible T)
    (hd : ¬ Dies T 1) : ∃ s, Chain s ∧ s 0 = T
```

### L103　`RumorH1.UnitChain.unit_iff_word_noChain`

[公开 theorem](../全库检索.html#X2ed552230753:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_iff_word_noChain : UnitDies ↔ UnitWord ∧ NoChain
```

### L128　`RumorH1.UnitChain.h1_iff_kept_unit_noChain`

[公开 theorem](../全库检索.html#X2ed552230753:128)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_kept_unit_noChain : AllDie ↔ KeptWord ∧ UnitWord ∧ NoChain
```

### L131　`RumorH1.UnitChain.h1_iff_word_noChain`

[公开 theorem](../全库检索.html#X2ed552230753:131)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_word_noChain : AllDie ↔ HasSmallWord ∧ NoChain
```
