# H1Synthesis　把保留候选与单位归零合并成等价命题

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5fb6b81e21a5) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/7267059424f3e6e8_H1Synthesis.log)

本次归组为 压缩包版本。2 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `7267059424f3e6e8`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SmallHit · 6f27d1](H1SmallHit_6f27d14b.md)

**直接引用本版**　[H1UnitChain · eb4bb7](H1UnitChain_eb4bb7c2.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Synthesis · d80430](H1Synthesis_d80430f4.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Synthesis.lean](../全库检索.html#X41bcaab881ef)
- [历史存档/归档包/A177356_H1_density.zip!/H1Synthesis.lean](../全库检索.html#Xbd91e3a48ec6)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Synthesis.lean](../全库检索.html#Xdcb052a3c45d)
- [历史存档/归档包/H1_331_Lean.zip!/H1Synthesis.lean](../全库检索.html#X5fb6b81e21a5)
- [历史存档/归档包/H1_351_Lean.zip!/H1Synthesis.lean](../全库检索.html#Xfed5eaec7f36)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Synthesis.lean](../全库检索.html#Xa89780b9a5d9)

## 声明顺序与原签名


### L11　`RumorH1.Synthesis.KeptWord`

[公开 def](../全库检索.html#X5fb6b81e21a5:11)　随模块编译

```lean
def KeptWord : Prop
```

### L14　`RumorH1.Synthesis.keptWord_of_hasSmallWord`

[公开 theorem](../全库检索.html#X5fb6b81e21a5:14)　公理依赖为 propext, Quot.sound

```lean
theorem keptWord_of_hasSmallWord (hw : HasSmallWord) : KeptWord
```

### L21　`RumorH1.Synthesis.h1_iff_keptWord_and_unit`

[公开 theorem](../全库检索.html#X5fb6b81e21a5:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_keptWord_and_unit : AllDie ↔ KeptWord ∧ UnitDies
```
