# H1ExitSieve　退出候选的范围和单射

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd40070818931) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/a681381df64fd2f5_H1ExitSieve.log)

本次归组为 压缩包版本。7 条公开定理，5 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `a681381df64fd2f5`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ExitGraph · 3029ff](H1ExitGraph_3029ffea.md)

**直接引用本版**　[H1ResiduePack · 10302c](H1ResiduePack_10302cc9.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ExitSieve · 798be3](H1ExitSieve_798be397.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1ExitSieve.lean](../全库检索.html#X47cf941a5baf)
- [历史存档/归档包/A177356_H1_density.zip!/H1ExitSieve.lean](../全库检索.html#Xfb6b1b88df55)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ExitSieve.lean](../全库检索.html#Xfc20d3cb0804)
- [历史存档/归档包/H1_331_Lean.zip!/H1ExitSieve.lean](../全库检索.html#Xd40070818931)
- [历史存档/归档包/H1_351_Lean.zip!/H1ExitSieve.lean](../全库检索.html#X963657e2d8ab)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ExitSieve.lean](../全库检索.html#Xfdef877d4b7e)

## 声明顺序与原签名


### L13　`RumorH1.ExitSieve.Vertex`

[公开 def](../全库检索.html#Xd40070818931:13)　随模块编译

```lean
def Vertex (t x : Nat) : Prop
```

### L16　`RumorH1.ExitSieve.Prior`

[公开 def](../全库检索.html#Xd40070818931:16)　随模块编译

```lean
def Prior (u y t x : Nat) : Prop
```

### L19　`RumorH1.ExitSieve.posAt`

[公开 def](../全库检索.html#Xd40070818931:19)　随模块编译

```lean
def posAt (A t x : Nat) : Nat
```

### L21　`RumorH1.ExitSieve.Source`

[公开 def](../全库检索.html#Xd40070818931:21)　随模块编译

```lean
def Source (t x : Nat) : Prop
```

### L25　`RumorH1.ExitSieve.Kept`

[公开 def](../全库检索.html#Xd40070818931:25)　随模块编译

```lean
def Kept (t x : Nat) : Prop
```

### L30　`RumorH1.ExitSieve.AllDie`

[公开 def](../全库检索.html#Xd40070818931:30)　随模块编译

```lean
def AllDie : Prop
```

### L32　`RumorH1.ExitSieve.digit_restart_sieve`

[私有 theorem](../全库检索.html#Xd40070818931:32)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_restart_sieve (u x k n : Nat) :
    digit (u + k) (run u x k) n = digit u x (k + n)
```

### L38　`RumorH1.ExitSieve.exitAt_shift`

[私有 theorem](../全库检索.html#Xd40070818931:38)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_shift {u x k : Nat} (h : ExitAt u x k) :
    ExitAt (u + k) (run u x k) 0
```

### L53　`RumorH1.ExitSieve.meet_persists`

[公开 theorem](../全库检索.html#Xd40070818931:53)　公理依赖为 propext, Quot.sound

```lean
theorem meet_persists {u y t x A B : Nat}
    (hu : u ≤ A) (ht : t ≤ A) (hab : A ≤ B)
    (he : posAt A u y = posAt A t x) :
    posAt B u y = posAt B t x
```

### L66　`RumorH1.ExitSieve.dies_iff_of_meet`

[公开 theorem](../全库检索.html#Xd40070818931:66)　公理依赖为 propext, Quot.sound

```lean
theorem dies_iff_of_meet {u y t x A : Nat}
    (hu : u ≤ A) (ht : t ≤ A)
    (he : posAt A u y = posAt A t x) :
    Dies u y ↔ Dies t x
```

### L96　`RumorH1.ExitSieve.kept_is_source`

[公开 theorem](../全库检索.html#Xd40070818931:96)　公理依赖为 propext, Quot.sound

```lean
theorem kept_is_source {t x : Nat} (h : Kept t x) : Source t x
```

### L113　`RumorH1.ExitSieve.exists_minimal_le`

[私有 theorem](../全库检索.html#Xd40070818931:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False
```

### L131　`RumorH1.ExitSieve.minimal_bad_vertex`

[私有 theorem](../全库检索.html#Xd40070818931:131)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem minimal_bad_vertex
    (hex : ∃ t x, Vertex t x ∧ ¬ Dies t x) :
    ∃ t x, Vertex t x ∧ ¬ Dies t x ∧
      ∀ u y, Vertex u y → Prior u y t x → Dies u y
```

### L157　`RumorH1.ExitSieve.h1_iff_kept`

[公开 theorem](../全库检索.html#Xd40070818931:157)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_kept :
    AllDie ↔ ∀ t x, Kept t x → Dies t x
```

### L225　`RumorH1.ExitSieve.h1_iff_source`

[公开 theorem](../全库检索.html#Xd40070818931:225)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_source :
    AllDie ↔ ∀ t x, Source t x → Dies t x
```

### L235　`RumorH1.ExitSieve.two_mul_mod_two_mul_even`

[私有 theorem](../全库检索.html#Xd40070818931:235)　公理依赖为 propext, Quot.sound

```lean
private theorem two_mul_mod_two_mul_even (u N : Nat) :
    ∃ s, (2*u) % (2*N) = 2*s
```

### L244　`RumorH1.ExitSieve.kept_block_range`

[公开 theorem](../全库检索.html#Xd40070818931:244)　公理依赖为 propext, Quot.sound

```lean
theorem kept_block_range {N t x : Nat} (hn : N ≤ t) (ht : t < 2*N)
    (hk : Kept t x) :
    ∃ r, 1 ≤ r ∧ r < N ∧ posAt (2*N) t x = 2*r
```

### L283　`RumorH1.ExitSieve.kept_block_injective`

[公开 theorem](../全库检索.html#Xd40070818931:283)　公理依赖为 propext, Quot.sound

```lean
theorem kept_block_injective {N t x u y : Nat}
    (ht : N ≤ t) (ht' : t < 2*N) (hu : N ≤ u) (hu' : u < 2*N)
    (hk : Kept t x) (hl : Kept u y)
    (he : posAt (2*N) t x = posAt (2*N) u y) :
    t = u ∧ x = y
```
