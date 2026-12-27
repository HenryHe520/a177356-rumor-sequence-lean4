# H1Block　连续返回的秩下降与退出判据

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X65dbd82aad22) · [源码文件](../../release_bundle/lean/H1Block.lean) · [原始审计输出](../核查/Lean日志/32e513fce58837c3_H1Block.log)

本次归组为 发布。6 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `32e513fce58837c3`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Return · 52feba](H1Return_52feba2b.md)

**直接引用本版**　[H1Four · 8a82ea](H1Four_8a82ea93.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Block · 8b82cd](H1Block_8b82cd15.md)

## 版本出处

- [release_bundle/lean/H1Block.lean](../全库检索.html#X65dbd82aad22)

## 声明顺序与原签名


### L10　`RumorH1.Block.gap`

[公开 def](../全库检索.html#X65dbd82aad22:10)　随模块编译

```lean
def gap (t x : Nat) : Nat
```

### L13　`RumorH1.Block.rank`

[公开 def](../全库检索.html#X65dbd82aad22:13)　随模块编译

```lean
def rank (t x : Nat) : Nat
```

### L16　`RumorH1.Block.gap_min`

[公开 theorem](../全库检索.html#X65dbd82aad22:16)　公理依赖为 propext, Quot.sound

```lean
theorem gap_min (t x : Nat) : 3 ≤ gap t x
```

### L20　`RumorH1.Block.gap_max`

[公开 theorem](../全库检索.html#X65dbd82aad22:20)　公理依赖为 propext, Quot.sound

```lean
theorem gap_max {K t x : Nat} (h : WindowState K t x) :
    gap t x ≤ 7*t+24
```

### L26　`RumorH1.Block.gap_eight`

[公开 theorem](../全库检索.html#X65dbd82aad22:26)　公理依赖为 propext, Quot.sound

```lean
theorem gap_eight {K t x : Nat} (h : WindowState K t x) :
    gap (t+3) (run t x 3) = 8 * gap t x
```

### L33　`RumorH1.Block.first_two_out`

[公开 theorem](../全库检索.html#X65dbd82aad22:33)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_two_out {K t x : Nat} (h : WindowState K t x) :
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2)
```

### L48　`RumorH1.Block.rank_drop`

[公开 theorem](../全库检索.html#X65dbd82aad22:48)　公理依赖为 propext, Quot.sound

```lean
theorem rank_drop {K t x : Nat} (h : WindowState K t x)
    (g : WindowState K (t+3) (run t x 3)) :
    rank (t+3) (run t x 3) < rank t x
```

### L58　`RumorH1.Block.ExitGoal`

[公开 def](../全库检索.html#X65dbd82aad22:58)　随模块编译

```lean
def ExitGoal (K : Nat) : Prop
```

### L61　`RumorH1.Block.h1_iff_exit`

[公开 theorem](../全库检索.html#X65dbd82aad22:61)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_exit (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ ExitGoal K
```
