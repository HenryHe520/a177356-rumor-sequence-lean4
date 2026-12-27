# H1Cells　各小区间容量与超额计数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X61edc025341e) · [源码文件](../../研究资料/R32/H1Cells.lean) · [原始审计输出](../核查/Lean日志/e63e1e599d72ca4b_H1Cells.log)

本次归组为 R25–35。3 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `e63e1e599d72ca4b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SparseRefresh · d08524](H1SparseRefresh_d0852470.md) · [H1MixedWindow · b884ec](H1MixedWindow_b884ece7.md)

**直接引用本版**　[H1EndpointSupport · f515a0](H1EndpointSupport_f515a097.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R32/H1Cells.lean](../全库检索.html#X61edc025341e)

## 声明顺序与原签名


### L10　`RumorH1.Cells.Partition`

[公开 inductive](../全库检索.html#X61edc025341e:10)　随模块编译

```lean
inductive Partition (H : Nat) : Nat → Nat → Nat → Nat → Prop
```

### L17　`RumorH1.Cells.first_mirror`

[私有 theorem](../全库检索.html#X61edc025341e:17)　公理依赖为 propext, Quot.sound

```lean
private theorem first_mirror {t x d} (ht : 2 ≤ t) (hm : 0 < mirrors t x d) :
    ∃ k r, d=k+1+r ∧ 2*run t x k=t+k+3 ∧
      mirrors t x d = mirrors (t+k+1) 2 r + 1
```

### L38　`RumorH1.Cells.partition`

[公开 theorem](../全库检索.html#X61edc025341e:38)　公理依赖为 propext, Quot.sound

```lean
theorem partition {t d} (ht : 16 ≤ t) (hr : run t 1 d=1) (hd : 1 ≤ d) (H : Nat) :
    ∃ e, Partition H t (t+d) (mirrors t 1 d+1) e
```

### L68　`RumorH1.Cells.capacity`

[公开 theorem](../全库检索.html#X61edc025341e:68)　公理依赖为 propext, Quot.sound

```lean
theorem capacity {H t v k e} (hp : Partition H t v k e) :
    t+H*k ≤ v+H*e
```

### L78　`RumorH1.Cells.real_excess`

[公开 theorem](../全库检索.html#X61edc025341e:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem real_excess {s} (hc : Chain s) (i H : Nat) (hH : 1 ≤ H) :
    ∃ e, Partition H (s i) (s (i+1)) (digit s i+1) e ∧
      digit s i ≤ e + ((s (i+1)-s i)/H-1)
```
