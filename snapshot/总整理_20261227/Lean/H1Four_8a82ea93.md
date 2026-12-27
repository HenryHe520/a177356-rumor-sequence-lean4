# H1Four　四步分支、整除和商字系数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xdb9c1a9982a0) · [源码文件](../../release_bundle/lean/H1Four.lean) · [原始审计输出](../核查/Lean日志/8a82ea9346a553d6_H1Four.log)

本次归组为 发布。11 条公开定理，0 条私有定理，另有 11 条定义、类型或例子。复编通过，警告数 0。

版本键 `8a82ea9346a553d6`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Block · 32e513](H1Block_32e513fc.md)

**直接引用本版**　[H1Bits · 2bd447](H1Bits_2bd447a6.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Four · 35cbb7](H1Four_35cbb748.md) · [H1Four · 338505](H1Four_33850567.md)

## 版本出处

- [release_bundle/lean/H1Four.lean](../全库检索.html#Xdb9c1a9982a0)

## 声明顺序与原签名


### L15　`RumorH1.Four.rem3`

[公开 def](../全库检索.html#Xdb9c1a9982a0:15)　随模块编译

```lean
def rem3 (t x : Nat) : Nat
```

### L18　`RumorH1.Four.BranchA`

[公开 def](../全库检索.html#Xdb9c1a9982a0:18)　随模块编译

```lean
def BranchA (K t x : Nat) : Prop
```

### L22　`RumorH1.Four.BranchB`

[公开 def](../全库检索.html#Xdb9c1a9982a0:22)　随模块编译

```lean
def BranchB (K t x : Nat) : Prop
```

### L27　`RumorH1.Four.run_four_eq`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:27)　公理依赖为 propext, Quot.sound

```lean
theorem run_four_eq {t x : Nat} (h : WindowState K t x) :
    run t x 4 = (2 * rem3 t x) % (t+4)
```

### L34　`RumorH1.Four.rem3_lt_succ`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:34)　公理依赖为 propext, Quot.sound

```lean
theorem rem3_lt_succ {t x : Nat} (h : WindowState K t x) : rem3 t x < t+1
```

### L43　`RumorH1.Four.branchA_spec`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:43)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem branchA_spec {K t x : Nat} (h : BranchA K t x) :
    run t x 3 = rem3 t x ∧
    run t x 4 = 2 * rem3 t x ∧
    run t x 4 = 16*x - 2*t - 6 ∧
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2) ∧
    ¬ WindowState K (t+3) (run t x 3) ∧
    WindowState K (t+4) (run t x 4)
```

### L74　`RumorH1.Four.branchB_spec`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:74)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem branchB_spec {K t x : Nat} (h : BranchB K t x) :
    run t x 3 = rem3 t x ∧
    run t x 4 = 2 * rem3 t x - (t+4) ∧
    run t x 4 = 16*x - 3*t - 10 ∧
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2) ∧
    ¬ WindowState K (t+3) (run t x 3) ∧
    WindowState K (t+4) (run t x 4)
```

### L103　`RumorH1.Four.FirstReturn4`

[公开 def](../全库检索.html#Xdb9c1a9982a0:103)　随模块编译

```lean
def FirstReturn4 (K t x : Nat) : Prop
```

### L112　`RumorH1.Four.firstReturn4_iff_branches`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem firstReturn4_iff_branches {K t x : Nat} :
    FirstReturn4 K t x ↔ BranchA K t x ∨ BranchB K t x
```

### L145　`RumorH1.Four.Cw`

[公开 def](../全库检索.html#Xdb9c1a9982a0:145)　随模块编译

```lean
def Cw : List Nat → Nat
```

### L149　`RumorH1.Four.Dw`

[公开 def](../全库检索.html#Xdb9c1a9982a0:149)　随模块编译

```lean
def Dw : List Nat → Nat
```

### L154　`RumorH1.Four.wnext`

[公开 def](../全库检索.html#Xdb9c1a9982a0:154)　随模块编译

```lean
def wnext (t x q : Nat) : Nat
```

### L157　`RumorH1.Four.wfollow`

[公开 def](../全库检索.html#Xdb9c1a9982a0:157)　随模块编译

```lean
def wfollow (t x : Nat) : List Nat → Nat
```

### L162　`RumorH1.Four.WValid`

[公开 def](../全库检索.html#Xdb9c1a9982a0:162)　随模块编译

```lean
def WValid (t x : Nat) : List Nat → Prop
```

### L169　`RumorH1.Four.wfollow_affine`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:169)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem wfollow_affine (w : List Nat) :
    ∀ t x : Nat, WValid t x w →
      wfollow t x w + Cw w * t + Dw w = 2 ^ w.length * x
```

### L191　`RumorH1.Four.wfollow_affine_int`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:191)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem wfollow_affine_int (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    (wfollow t x w : Int) + (Cw w : Int) * (t : Int) + (Dw w : Int) =
      ((2 ^ w.length : Nat) : Int) * (x : Int)
```

### L198　`RumorH1.Four.hval`

[公开 def](../全库检索.html#Xdb9c1a9982a0:198)　随模块编译

```lean
def hval (p : Nat) : Nat
```

### L202　`RumorH1.Four.ew`

[公开 def](../全库检索.html#Xdb9c1a9982a0:202)　随模块编译

```lean
def ew (w : List Nat) (t x : Nat) : Int
```

### L210　`RumorH1.Four.hval_pos`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:210)　公理依赖为 propext, Quot.sound

```lean
theorem hval_pos {p : Nat} (hp : 1 ≤ p) : 0 < hval p
```

### L220　`RumorH1.Four.ew_scale`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:220)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_scale (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    ew w (t + w.length) (wfollow t x w) =
      ((2 ^ w.length : Nat) : Int) * ew w t x
```

### L233　`RumorH1.Four.ew_zero_dvd`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:233)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_zero_dvd (w : List Nat) {t x : Nat}
    (he : ew w t x = 0) :
    ∃ k : Int, (w.length : Int) * (Cw w : Int) = (hval w.length : Int) * k
```

### L251　`RumorH1.Four.branch_word_coefficients`

[公开 theorem](../全库检索.html#Xdb9c1a9982a0:251)　无公理依赖

```lean
theorem branch_word_coefficients :
    Cw [0,0,1,0] = 2 ∧ Dw [0,0,1,0] = 6 ∧
    Cw [0,0,1,1] = 3 ∧ Dw [0,0,1,1] = 10
```
