# H1Block　连续返回的秩下降与退出判据

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X19bee9837f78) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/8b82cd154d85c9a0_H1Block.log)

本次归组为 压缩包版本。6 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `8b82cd154d85c9a0`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Return · a88c23](H1Return_a88c23a8.md)

**直接引用本版**　[H1Four · 35cbb7](H1Four_35cbb748.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Block · 32e513](H1Block_32e513fc.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Block.lean](../全库检索.html#X7cbedb80a324)
- [历史存档/归档包/A177356_H1_density.zip!/H1Block.lean](../全库检索.html#X3e41dcc27733)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Block.lean](../全库检索.html#Xc93b0a8fcc7a)
- [历史存档/归档包/H1_331_Lean.zip!/H1Block.lean](../全库检索.html#X3e162198eb56)
- [历史存档/归档包/H1_351_Lean.zip!/H1Block.lean](../全库检索.html#X0d64e2728b79)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Block.lean](../全库检索.html#X962c00f1569f)
- [历史存档/归档包/H1_Gemini.zip!/H1Block.lean](../全库检索.html#X19bee9837f78)

## 声明顺序与原签名


### L10　`RumorH1.Block.gap`

[公开 def](../全库检索.html#X19bee9837f78:10)　随模块编译

```lean
def gap (t x : Nat) : Nat
```

### L13　`RumorH1.Block.rank`

[公开 def](../全库检索.html#X19bee9837f78:13)　随模块编译

```lean
def rank (t x : Nat) : Nat
```

### L16　`RumorH1.Block.gap_min`

[公开 theorem](../全库检索.html#X19bee9837f78:16)　公理依赖为 propext, Quot.sound

```lean
theorem gap_min (t x : Nat) : 3 ≤ gap t x
```

### L20　`RumorH1.Block.gap_max`

[公开 theorem](../全库检索.html#X19bee9837f78:20)　公理依赖为 propext, Quot.sound

```lean
theorem gap_max {K t x : Nat} (h : WindowState K t x) :
    gap t x ≤ 7*t+24
```

### L26　`RumorH1.Block.gap_eight`

[公开 theorem](../全库检索.html#X19bee9837f78:26)　公理依赖为 propext, Quot.sound

```lean
theorem gap_eight {K t x : Nat} (h : WindowState K t x) :
    gap (t+3) (run t x 3) = 8 * gap t x
```

### L33　`RumorH1.Block.first_two_out`

[公开 theorem](../全库检索.html#X19bee9837f78:33)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_two_out {K t x : Nat} (h : WindowState K t x) :
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2)
```

### L48　`RumorH1.Block.rank_drop`

[公开 theorem](../全库检索.html#X19bee9837f78:48)　公理依赖为 propext, Quot.sound

```lean
theorem rank_drop {K t x : Nat} (h : WindowState K t x)
    (g : WindowState K (t+3) (run t x 3)) :
    rank (t+3) (run t x 3) < rank t x
```

### L58　`RumorH1.Block.ExitGoal`

[公开 def](../全库检索.html#X19bee9837f78:58)　随模块编译

```lean
def ExitGoal (K : Nat) : Prop
```

### L61　`RumorH1.Block.h1_iff_exit`

[公开 theorem](../全库检索.html#X19bee9837f78:61)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_exit (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ ExitGoal K
```
