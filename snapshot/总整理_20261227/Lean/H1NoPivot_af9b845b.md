# H1NoPivot　没有单点对齐的例子与精确 14 步

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5abd8da55415) · [源码文件](../../研究资料/R26/H1NoPivot.lean) · [原始审计输出](../核查/Lean日志/af9b845bc626300b_H1NoPivot.log)

本次归组为 R25–35。2 条公开定理，2 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `af9b845bc626300b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SharpJoint · 391328](H1SharpJoint_391328db.md) · [H1Periodic · 5a0923](H1Periodic_5a0923ab.md) · [H1Joint · 87e070](H1Joint_87e07036.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R26/H1NoPivot.lean](../全库检索.html#X5abd8da55415)

## 声明顺序与原签名


### L8　`RumorH1.NoPivot.grows`

[私有 theorem](../全库检索.html#X5abd8da55415:8)　公理依赖为 propext, Quot.sound

```lean
private theorem grows {i : Nat} (hi : 9 ≤ i) : 361+i < 2^i
```

### L17　`RumorH1.NoPivot.tiny`

[私有 theorem](../全库检索.html#X5abd8da55415:17)　公理依赖为 propext, Quot.sound

```lean
private theorem tiny {i : Nat} (hi : 1 ≤ i) (hl : i < 9) : ¬ 2^i ∣ 360+i
```

### L22　`RumorH1.NoPivot.no_single`

[公开 theorem](../全库检索.html#X5abd8da55415:22)　公理依赖为 propext, Quot.sound

```lean
theorem no_single {t : Nat} (ht : 15 ≤ t) (i : Nat) (hi : 1 ≤ i) :
    ¬ 2^i ∣ 2^t+360+i
```

### L41　`RumorH1.NoPivot.exact_fourteen`

[公开 theorem](../全库检索.html#X5abd8da55415:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exact_fourteen {t : Nat} (ht : 15 ≤ t) :
    let n
```
