# H1Synthesis　把保留候选与单位归零合并成等价命题

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X1b011edabcce) · [源码文件](../../release_bundle/lean/H1Synthesis.lean) · [原始审计输出](../核查/Lean日志/d80430f4f6e90e34_H1Synthesis.log)

本次归组为 发布。2 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `d80430f4f6e90e34`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SmallHit · ac5aec](H1SmallHit_ac5aece5.md)

**直接引用本版**　[H1UnitChain · 3d00b3](H1UnitChain_3d00b3f7.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Synthesis · 726705](H1Synthesis_72670594.md)

## 版本出处

- [release_bundle/lean/H1Synthesis.lean](../全库检索.html#X1b011edabcce)

## 声明顺序与原签名


### L11　`RumorH1.Synthesis.KeptWord`

[公开 def](../全库检索.html#X1b011edabcce:11)　随模块编译

```lean
def KeptWord : Prop
```

### L14　`RumorH1.Synthesis.keptWord_of_hasSmallWord`

[公开 theorem](../全库检索.html#X1b011edabcce:14)　公理依赖为 propext, Quot.sound

```lean
theorem keptWord_of_hasSmallWord (hw : HasSmallWord) : KeptWord
```

### L21　`RumorH1.Synthesis.h1_iff_keptWord_and_unit`

[公开 theorem](../全库检索.html#X1b011edabcce:21)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_keptWord_and_unit : AllDie ↔ KeptWord ∧ UnitDies
```
