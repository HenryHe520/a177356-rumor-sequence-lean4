# H1Four　四步分支、整除和商字系数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xca4a58bc599f) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/35cbb748093bae96_H1Four.log)

本次归组为 压缩包版本。11 条公开定理，0 条私有定理，另有 11 条定义、类型或例子。复编通过，警告数 0。

版本键 `35cbb748093bae96`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Block · 8b82cd](H1Block_8b82cd15.md)

**直接引用本版**　[H1Bits · 6d5457](H1Bits_6d5457b7.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Four · 8a82ea](H1Four_8a82ea93.md) · [H1Four · 338505](H1Four_33850567.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Four.lean](../全库检索.html#X33c8c77b5c35)
- [历史存档/归档包/A177356_H1_density.zip!/H1Four.lean](../全库检索.html#X329d3a5f437b)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Four.lean](../全库检索.html#Xbc46bd465d43)
- [历史存档/归档包/H1_331_Lean.zip!/H1Four.lean](../全库检索.html#X7805063f8eb6)
- [历史存档/归档包/H1_351_Lean.zip!/H1Four.lean](../全库检索.html#X7565507eccf2)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Four.lean](../全库检索.html#X9ecc3faee556)
- [历史存档/归档包/H1_Gemini.zip!/H1Four.lean](../全库检索.html#Xca4a58bc599f)

## 声明顺序与原签名


### L15　`RumorH1.Four.rem3`

[公开 def](../全库检索.html#Xca4a58bc599f:15)　随模块编译

```lean
def rem3 (t x : Nat) : Nat
```

### L18　`RumorH1.Four.BranchA`

[公开 def](../全库检索.html#Xca4a58bc599f:18)　随模块编译

```lean
def BranchA (K t x : Nat) : Prop
```

### L22　`RumorH1.Four.BranchB`

[公开 def](../全库检索.html#Xca4a58bc599f:22)　随模块编译

```lean
def BranchB (K t x : Nat) : Prop
```

### L27　`RumorH1.Four.run_four_eq`

[公开 theorem](../全库检索.html#Xca4a58bc599f:27)　公理依赖为 propext, Quot.sound

```lean
theorem run_four_eq {t x : Nat} (h : WindowState K t x) :
    run t x 4 = (2 * rem3 t x) % (t+4)
```

### L34　`RumorH1.Four.rem3_lt_succ`

[公开 theorem](../全库检索.html#Xca4a58bc599f:34)　公理依赖为 propext, Quot.sound

```lean
theorem rem3_lt_succ {t x : Nat} (h : WindowState K t x) : rem3 t x < t+1
```

### L43　`RumorH1.Four.branchA_spec`

[公开 theorem](../全库检索.html#Xca4a58bc599f:43)　公理依赖为 propext, Classical.choice, Quot.sound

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

[公开 theorem](../全库检索.html#Xca4a58bc599f:74)　公理依赖为 propext, Classical.choice, Quot.sound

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

[公开 def](../全库检索.html#Xca4a58bc599f:103)　随模块编译

```lean
def FirstReturn4 (K t x : Nat) : Prop
```

### L112　`RumorH1.Four.firstReturn4_iff_branches`

[公开 theorem](../全库检索.html#Xca4a58bc599f:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem firstReturn4_iff_branches {K t x : Nat} :
    FirstReturn4 K t x ↔ BranchA K t x ∨ BranchB K t x
```

### L145　`RumorH1.Four.Cw`

[公开 def](../全库检索.html#Xca4a58bc599f:145)　随模块编译

```lean
def Cw : List Nat → Nat
```

### L149　`RumorH1.Four.Dw`

[公开 def](../全库检索.html#Xca4a58bc599f:149)　随模块编译

```lean
def Dw : List Nat → Nat
```

### L154　`RumorH1.Four.wnext`

[公开 def](../全库检索.html#Xca4a58bc599f:154)　随模块编译

```lean
def wnext (t x q : Nat) : Nat
```

### L157　`RumorH1.Four.wfollow`

[公开 def](../全库检索.html#Xca4a58bc599f:157)　随模块编译

```lean
def wfollow (t x : Nat) : List Nat → Nat
```

### L162　`RumorH1.Four.WValid`

[公开 def](../全库检索.html#Xca4a58bc599f:162)　随模块编译

```lean
def WValid (t x : Nat) : List Nat → Prop
```

### L169　`RumorH1.Four.wfollow_affine`

[公开 theorem](../全库检索.html#Xca4a58bc599f:169)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem wfollow_affine (w : List Nat) :
    ∀ t x : Nat, WValid t x w →
      wfollow t x w + Cw w * t + Dw w = 2 ^ w.length * x
```

### L191　`RumorH1.Four.wfollow_affine_int`

[公开 theorem](../全库检索.html#Xca4a58bc599f:191)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem wfollow_affine_int (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    (wfollow t x w : Int) + (Cw w : Int) * (t : Int) + (Dw w : Int) =
      ((2 ^ w.length : Nat) : Int) * (x : Int)
```

### L198　`RumorH1.Four.hval`

[公开 def](../全库检索.html#Xca4a58bc599f:198)　随模块编译

```lean
def hval (p : Nat) : Nat
```

### L202　`RumorH1.Four.ew`

[公开 def](../全库检索.html#Xca4a58bc599f:202)　随模块编译

```lean
def ew (w : List Nat) (t x : Nat) : Int
```

### L210　`RumorH1.Four.hval_pos`

[公开 theorem](../全库检索.html#Xca4a58bc599f:210)　公理依赖为 propext, Quot.sound

```lean
theorem hval_pos {p : Nat} (hp : 1 ≤ p) : 0 < hval p
```

### L220　`RumorH1.Four.ew_scale`

[公开 theorem](../全库检索.html#Xca4a58bc599f:220)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_scale (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    ew w (t + w.length) (wfollow t x w) =
      ((2 ^ w.length : Nat) : Int) * ew w t x
```

### L233　`RumorH1.Four.ew_zero_dvd`

[公开 theorem](../全库检索.html#Xca4a58bc599f:233)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_zero_dvd (w : List Nat) {t x : Nat}
    (he : ew w t x = 0) :
    ∃ k : Int, (w.length : Int) * (Cw w : Int) = (hval w.length : Int) * k
```

### L251　`RumorH1.Four.branch_word_coefficients`

[公开 theorem](../全库检索.html#Xca4a58bc599f:251)　无公理依赖

```lean
theorem branch_word_coefficients :
    Cw [0,0,1,0] = 2 ∧ Dw [0,0,1,0] = 6 ∧
    Cw [0,0,1,1] = 3 ∧ Dw [0,0,1,1] = 10
```
