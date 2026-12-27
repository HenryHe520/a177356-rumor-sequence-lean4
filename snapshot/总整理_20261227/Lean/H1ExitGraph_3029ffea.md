# H1ExitGraph　退出图的边证书和间距

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xfd80171d6e60) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/3029ffea1a90c5b9_H1ExitGraph.log)

本次归组为 压缩包版本。5 条公开定理，8 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `3029ffea1a90c5b9`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1InverseExit · b769d6](H1InverseExit_b769d647.md)

**直接引用本版**　[H1ExitSieve · a68138](H1ExitSieve_a681381d.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ExitGraph · 86a552](H1ExitGraph_86a5523f.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1ExitGraph.lean](../全库检索.html#X720ef593a3e3)
- [历史存档/归档包/A177356_H1_density.zip!/H1ExitGraph.lean](../全库检索.html#X2cf0c4e473d2)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ExitGraph.lean](../全库检索.html#Xd4a67b19fa27)
- [历史存档/归档包/H1_331_Lean.zip!/H1ExitGraph.lean](../全库检索.html#Xfd80171d6e60)
- [历史存档/归档包/H1_351_Lean.zip!/H1ExitGraph.lean](../全库检索.html#Xbe93380a02fb)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ExitGraph.lean](../全库检索.html#X65bde8f4313d)

## 声明顺序与原签名


### L14　`RumorH1.ExitGraph.witnessQ`

[公开 def](../全库检索.html#Xfd80171d6e60:14)　随模块编译

```lean
def witnessQ (n : Nat) : Nat
```

### L16　`RumorH1.ExitGraph.missing_hend_counterexample`

[公开 theorem](../全库检索.html#Xfd80171d6e60:16)　公理依赖为 propext, Quot.sound

```lean
theorem missing_hend_counterexample :
    Realizes 10 3 3 witnessQ 2 ∧
    QShape witnessQ 3 1 1 0 ∧
    witnessQ 3 ≠ bit (10 + 3) 3 ∧
    ExitAt (10 + 3) 3 0 ∧
    ¬ ExitAt 10 2 0
```

### L51　`RumorH1.ExitGraph.old_statement_without_hend_false`

[公开 theorem](../全库检索.html#Xfd80171d6e60:51)　公理依赖为 propext, Quot.sound

```lean
theorem old_statement_without_hend_false :
    ¬ (∀ (t D z x a m k : Nat) (q : Nat → Nat),
      Realizes t D z q x → QShape q D a m k →
      ExitAt (t + D) z 0 → Adj (ExitAt t x) 0 D)
```

### L60　`RumorH1.ExitGraph.Edge`

[公开 def](../全库检索.html#Xfd80171d6e60:60)　随模块编译

```lean
def Edge (t D z x : Nat) : Prop
```

### L63　`RumorH1.ExitGraph.Cert`

[公开 def](../全库检索.html#Xfd80171d6e60:63)　随模块编译

```lean
def Cert (t D z : Nat) : Prop
```

### L71　`RumorH1.ExitGraph.fl`

[私有 abbrev](../全库检索.html#Xfd80171d6e60:71)　随模块编译

```lean
private abbrev fl (u x i : Nat) : Nat
```

### L73　`RumorH1.ExitGraph.digit_binary_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:73)　公理依赖为 propext

```lean
private theorem digit_binary_graph (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1
```

### L80　`RumorH1.ExitGraph.digit_le_one_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:80)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_le_one_graph (u x i : Nat) : digit u x i ≤ 1
```

### L83　`RumorH1.ExitGraph.fl_binary_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:83)　公理依赖为 propext

```lean
private theorem fl_binary_graph (u x i : Nat) :
    fl u x i = 0 ∨ fl u x i = 1
```

### L90　`RumorH1.ExitGraph.fl_zero_iff_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:90)　公理依赖为 propext

```lean
private theorem fl_zero_iff_graph (u x i : Nat) :
    fl u x i = 0 ↔ digit u x i = digit u x (i + 1)
```

### L95　`RumorH1.ExitGraph.fl_one_iff_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:95)　公理依赖为 propext

```lean
private theorem fl_one_iff_graph (u x i : Nat) :
    fl u x i = 1 ↔ digit u x i ≠ digit u x (i + 1)
```

### L100　`RumorH1.ExitGraph.digit_restart_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:100)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_restart_graph (u x k n : Nat) :
    digit (u + k) (run u x k) n = digit u x (k + n)
```

### L106　`RumorH1.ExitGraph.exitAt_restart_graph`

[私有 theorem](../全库检索.html#Xfd80171d6e60:106)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_restart_graph (u x k n : Nat) :
    ExitAt (u + k) (run u x k) n ↔ ExitAt u x (k + n)
```

### L134　`RumorH1.ExitGraph.exitAt_local_iff`

[私有 theorem](../全库检索.html#Xfd80171d6e60:134)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_local_iff {u x n : Nat} :
    ExitAt u x n ↔
      (fl u x n = 0 ∧ fl u x (n + 1) = 1) ∧
      ¬ (fl u x (n + 2) = 1 ∧ fl u x (n + 3) = 0 ∧ fl u x (n + 4) = 1)
```

### L221　`RumorH1.ExitGraph.realizes_qshape_adjacent_exit`

[公开 theorem](../全库检索.html#Xfd80171d6e60:221)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realizes_qshape_adjacent_exit {t D z x a m k : Nat} {q : Nat → Nat}
    (hreal : Realizes t D z q x) (hshape : QShape q D a m k)
    (hend : q D = bit (t + D) z)
    (hendpoint : ExitAt (t + D) z 0) :
    Adj (ExitAt t x) 0 D
```

### L443　`RumorH1.ExitGraph.edge_iff_cert`

[公开 theorem](../全库检索.html#Xfd80171d6e60:443)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_iff_cert {t D z : Nat}
    (ht : 10 ≤ t) (hz : 1 ≤ z) (hlt : z < t + D)
    (he : ExitAt (t + D) z 0) :
    (∃ x, Edge t D z x) ↔ Cert t D z
```

### L486　`RumorH1.ExitGraph.edge_gap_bound`

[公开 theorem](../全库检索.html#Xfd80171d6e60:486)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_gap_bound {t D z x h : Nat}
    (he : Edge t D z x) (hz : 1 ≤ z)
    (hh : 1 ≤ h) (hb : t + D ≤ 2^h) :
    D ≤ 3*h + 7
```
