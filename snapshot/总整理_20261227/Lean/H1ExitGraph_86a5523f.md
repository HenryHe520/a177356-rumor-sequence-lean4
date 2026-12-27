# H1ExitGraph　退出图的边证书和间距

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X90eba86fc632) · [源码文件](../../release_bundle/lean/H1ExitGraph.lean) · [原始审计输出](../核查/Lean日志/86a5523fe4cfa936_H1ExitGraph.log)

本次归组为 发布。5 条公开定理，8 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `86a5523fe4cfa936`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1InverseExit · 38d685](H1InverseExit_38d6856c.md)

**直接引用本版**　[H1ExitSieve · 798be3](H1ExitSieve_798be397.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1ExitGraph · 3029ff](H1ExitGraph_3029ffea.md)

## 版本出处

- [release_bundle/lean/H1ExitGraph.lean](../全库检索.html#X90eba86fc632)

## 声明顺序与原签名


### L14　`RumorH1.ExitGraph.witnessQ`

[公开 def](../全库检索.html#X90eba86fc632:14)　随模块编译

```lean
def witnessQ (n : Nat) : Nat
```

### L16　`RumorH1.ExitGraph.missing_hend_counterexample`

[公开 theorem](../全库检索.html#X90eba86fc632:16)　公理依赖为 propext, Quot.sound

```lean
theorem missing_hend_counterexample :
    Realizes 10 3 3 witnessQ 2 ∧
    QShape witnessQ 3 1 1 0 ∧
    witnessQ 3 ≠ bit (10 + 3) 3 ∧
    ExitAt (10 + 3) 3 0 ∧
    ¬ ExitAt 10 2 0
```

### L51　`RumorH1.ExitGraph.old_statement_without_hend_false`

[公开 theorem](../全库检索.html#X90eba86fc632:51)　公理依赖为 propext, Quot.sound

```lean
theorem old_statement_without_hend_false :
    ¬ (∀ (t D z x a m k : Nat) (q : Nat → Nat),
      Realizes t D z q x → QShape q D a m k →
      ExitAt (t + D) z 0 → Adj (ExitAt t x) 0 D)
```

### L60　`RumorH1.ExitGraph.Edge`

[公开 def](../全库检索.html#X90eba86fc632:60)　随模块编译

```lean
def Edge (t D z x : Nat) : Prop
```

### L63　`RumorH1.ExitGraph.Cert`

[公开 def](../全库检索.html#X90eba86fc632:63)　随模块编译

```lean
def Cert (t D z : Nat) : Prop
```

### L71　`RumorH1.ExitGraph.fl`

[私有 abbrev](../全库检索.html#X90eba86fc632:71)　随模块编译

```lean
private abbrev fl (u x i : Nat) : Nat
```

### L73　`RumorH1.ExitGraph.digit_binary_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:73)　公理依赖为 propext

```lean
private theorem digit_binary_graph (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1
```

### L80　`RumorH1.ExitGraph.digit_le_one_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:80)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_le_one_graph (u x i : Nat) : digit u x i ≤ 1
```

### L83　`RumorH1.ExitGraph.fl_binary_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:83)　公理依赖为 propext

```lean
private theorem fl_binary_graph (u x i : Nat) :
    fl u x i = 0 ∨ fl u x i = 1
```

### L90　`RumorH1.ExitGraph.fl_zero_iff_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:90)　公理依赖为 propext

```lean
private theorem fl_zero_iff_graph (u x i : Nat) :
    fl u x i = 0 ↔ digit u x i = digit u x (i + 1)
```

### L95　`RumorH1.ExitGraph.fl_one_iff_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:95)　公理依赖为 propext

```lean
private theorem fl_one_iff_graph (u x i : Nat) :
    fl u x i = 1 ↔ digit u x i ≠ digit u x (i + 1)
```

### L100　`RumorH1.ExitGraph.digit_restart_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:100)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_restart_graph (u x k n : Nat) :
    digit (u + k) (run u x k) n = digit u x (k + n)
```

### L106　`RumorH1.ExitGraph.exitAt_restart_graph`

[私有 theorem](../全库检索.html#X90eba86fc632:106)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_restart_graph (u x k n : Nat) :
    ExitAt (u + k) (run u x k) n ↔ ExitAt u x (k + n)
```

### L134　`RumorH1.ExitGraph.exitAt_local_iff`

[私有 theorem](../全库检索.html#X90eba86fc632:134)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_local_iff {u x n : Nat} :
    ExitAt u x n ↔
      (fl u x n = 0 ∧ fl u x (n + 1) = 1) ∧
      ¬ (fl u x (n + 2) = 1 ∧ fl u x (n + 3) = 0 ∧ fl u x (n + 4) = 1)
```

### L221　`RumorH1.ExitGraph.realizes_qshape_adjacent_exit`

[公开 theorem](../全库检索.html#X90eba86fc632:221)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realizes_qshape_adjacent_exit {t D z x a m k : Nat} {q : Nat → Nat}
    (hreal : Realizes t D z q x) (hshape : QShape q D a m k)
    (hend : q D = bit (t + D) z)
    (hendpoint : ExitAt (t + D) z 0) :
    Adj (ExitAt t x) 0 D
```

### L443　`RumorH1.ExitGraph.edge_iff_cert`

[公开 theorem](../全库检索.html#X90eba86fc632:443)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_iff_cert {t D z : Nat}
    (ht : 10 ≤ t) (hz : 1 ≤ z) (hlt : z < t + D)
    (he : ExitAt (t + D) z 0) :
    (∃ x, Edge t D z x) ↔ Cert t D z
```

### L486　`RumorH1.ExitGraph.edge_gap_bound`

[公开 theorem](../全库检索.html#X90eba86fc632:486)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_gap_bound {t D z x h : Nat}
    (he : Edge t D z x) (hz : 1 ≤ z)
    (hh : 1 ≤ h) (hb : t + D ≤ 2^h) :
    D ≤ 3*h + 7
```
