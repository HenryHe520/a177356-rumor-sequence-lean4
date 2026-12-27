# H1ExitTransition　相邻退出的形状、步数和闭式

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X44f9bb82a267) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/c2f77e3fc61bcf86_H1ExitTransition.log)

本次归组为 压缩包版本。6 条公开定理，29 条私有定理，另有 7 条定义、类型或例子。复编通过，警告数 0。

版本键 `c2f77e3fc61bcf86`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ExitRecurrence · 73e28f](H1ExitRecurrence_73e28fdc.md)

**直接引用本版**　[H1InverseExit · b769d6](H1InverseExit_b769d647.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ExitTransition · ef4d78](H1ExitTransition_ef4d78ac.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1ExitTransition.lean](../全库检索.html#X0eece19b8e21)
- [历史存档/归档包/A177356_H1_density.zip!/H1ExitTransition.lean](../全库检索.html#Xe8284ec91bf7)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ExitTransition.lean](../全库检索.html#X4aa7cf7723ab)
- [历史存档/归档包/H1_331_Lean.zip!/H1ExitTransition.lean](../全库检索.html#X44f9bb82a267)
- [历史存档/归档包/H1_351_Lean.zip!/H1ExitTransition.lean](../全库检索.html#X51621fa73411)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ExitTransition.lean](../全库检索.html#X6da164e7d713)

## 声明顺序与原签名


### L14　`RumorH1.ExitTransition.Adj`

[公开 def](../全库检索.html#X44f9bb82a267:14)　随模块编译

```lean
def Adj (P : Nat → Prop) (i j : Nat) : Prop
```

### L17　`RumorH1.ExitTransition.flip`

[公开 def](../全库检索.html#X44f9bb82a267:17)　随模块编译

```lean
def flip (u x i : Nat) : Nat
```

### L20　`RumorH1.ExitTransition.Shape`

[公开 def](../全库检索.html#X44f9bb82a267:20)　随模块编译

```lean
def Shape (u x i j a m k : Nat) : Prop
```

### L28　`RumorH1.ExitTransition.flip_apply`

[私有 theorem](../全库检索.html#X44f9bb82a267:28)　无公理依赖

```lean
@[simp] private theorem flip_apply (u x i : Nat) :
    flip u x i = if digit u x i = digit u x (i + 1) then 0 else 1
```

### L31　`RumorH1.ExitTransition.digit_binary`

[私有 theorem](../全库检索.html#X44f9bb82a267:31)　公理依赖为 propext

```lean
private theorem digit_binary (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1
```

### L36　`RumorH1.ExitTransition.digit_le_one`

[私有 theorem](../全库检索.html#X44f9bb82a267:36)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_le_one (u x i : Nat) : digit u x i ≤ 1
```

### L39　`RumorH1.ExitTransition.flip_binary`

[私有 theorem](../全库检索.html#X44f9bb82a267:39)　公理依赖为 propext

```lean
private theorem flip_binary (u x i : Nat) :
    flip u x i = 0 ∨ flip u x i = 1
```

### L44　`RumorH1.ExitTransition.flip_eq_zero_iff`

[私有 theorem](../全库检索.html#X44f9bb82a267:44)　公理依赖为 propext

```lean
private theorem flip_eq_zero_iff (u x i : Nat) :
    flip u x i = 0 ↔ digit u x i = digit u x (i + 1)
```

### L50　`RumorH1.ExitTransition.flip_eq_one_iff`

[私有 theorem](../全库检索.html#X44f9bb82a267:50)　公理依赖为 propext

```lean
private theorem flip_eq_one_iff (u x i : Nat) :
    flip u x i = 1 ↔ digit u x i ≠ digit u x (i + 1)
```

### L57　`RumorH1.ExitTransition.RP`

[公开 def](../全库检索.html#X44f9bb82a267:57)　随模块编译

```lean
def RP (u x i : Nat) : Prop
```

### L60　`RumorH1.ExitTransition.exitAt_imp_RP`

[私有 theorem](../全库检索.html#X44f9bb82a267:60)　公理依赖为 propext

```lean
private theorem exitAt_imp_RP {u x i : Nat} (h : ExitAt u x i) : RP u x i
```

### L68　`RumorH1.ExitTransition.RP_digit_eq`

[私有 theorem](../全库检索.html#X44f9bb82a267:68)　公理依赖为 propext

```lean
private theorem RP_digit_eq {u x i : Nat} (h : RP u x i) :
    digit u x i = digit u x (i + 1)
```

### L72　`RumorH1.ExitTransition.RP_digit_ne`

[私有 theorem](../全库检索.html#X44f9bb82a267:72)　公理依赖为 propext

```lean
private theorem RP_digit_ne {u x i : Nat} (h : RP u x i) :
    digit u x (i + 1) ≠ digit u x (i + 2)
```

### L76　`RumorH1.ExitTransition.RP_mk_from_digits`

[私有 theorem](../全库检索.html#X44f9bb82a267:76)　公理依赖为 propext

```lean
private theorem RP_mk_from_digits {u x i : Nat}
    (h1 : digit u x i = digit u x (i + 1))
    (h2 : digit u x (i + 1) ≠ digit u x (i + 2)) : RP u x i
```

### L83　`RumorH1.ExitTransition.exists_minimal_pos_le`

[私有 theorem](../全库检索.html#X44f9bb82a267:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_pos_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k) :
    ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k ∧ ∀ t, 1 ≤ t → t < k → ¬ P t
```

### L105　`RumorH1.ExitTransition.adjacent_R_decomp`

[私有 theorem](../全库检索.html#X44f9bb82a267:105)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem adjacent_R_decomp {u x i r : Nat}
    (hi : RP u x i) (hr : RP u x r) (hir : i < r)
    (hno : ∀ n, i < n → n < r → ¬ RP u x n) :
    ∃ a m, 1 ≤ a ∧ r = i + 1 + a + m ∧
      flip u x i = 0 ∧
      (∀ n < a, flip u x (i + 1 + n) = 1) ∧
      (∀ n < m, flip u x (i + 1 + a + n) = 0)
```

### L176　`RumorH1.ExitTransition.adjacent_R_exit_iff`

[私有 theorem](../全库检索.html#X44f9bb82a267:176)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem adjacent_R_exit_iff {u x i r a m : Nat}
    (ha : 1 ≤ a) (hr_eq : r = i + 1 + a + m)
    (hi : RP u x i)
    (hA : ∀ n < a, flip u x (i + 1 + n) = 1)
    (hM : ∀ n < m, flip u x (i + 1 + a + n) = 0)
    (hr : RP u x r) :
    ¬ ExitAt u x i ↔ (a = 2 ∧ m = 0)
```

### L295　`RumorH1.ExitTransition.RP_progress`

[私有 theorem](../全库检索.html#X44f9bb82a267:295)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem RP_progress {u x t : Nat} (hR : RP u x t) (hnotE : ¬ ExitAt u x t) :
    RP u x (t + 3) ∧ flip u x t = 0 ∧ flip u x (t + 1) = 1 ∧
      flip u x (t + 2) = 1
```

### L326　`RumorH1.ExitTransition.RP_iter_to_exit`

[私有 theorem](../全库检索.html#X44f9bb82a267:326)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem RP_iter_to_exit {u x r j : Nat}
    (hrj : r ≤ j) (hr : RP u x r) (hj : RP u x j)
    (hnoE : ∀ t, r ≤ t → t < j → ¬ ExitAt u x t) :
    ∃ k, j = r + 3*k ∧
      ∀ n < k, flip u x (r + 3*n) = 0 ∧
        flip u x (r + 3*n + 1) = 1 ∧ flip u x (r + 3*n + 2) = 1
```

### L386　`RumorH1.ExitTransition.adjacent_exit_shape`

[公开 theorem](../全库检索.html#X44f9bb82a267:386)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem adjacent_exit_shape {u x i j : Nat}
    (h : Adj (ExitAt u x) i j) :
    ∃ a m k, Shape u x i j a m k
```

### L440　`RumorH1.ExitTransition.y`

[公开 def](../全库检索.html#X44f9bb82a267:440)　随模块编译

```lean
def y (u x i : Nat) : Nat
```

### L443　`RumorH1.ExitTransition.digit_zero_bound`

[私有 theorem](../全库检索.html#X44f9bb82a267:443)　公理依赖为 propext

```lean
private theorem digit_zero_bound {u x i : Nat} (h : digit u x i = 0) :
    2 * run u x i < u + i + 1
```

### L450　`RumorH1.ExitTransition.digit_one_bound`

[私有 theorem](../全库检索.html#X44f9bb82a267:450)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_one_bound {u x i : Nat} (h : digit u x i = 1) :
    u + i + 1 ≤ 2 * run u x i
```

### L457　`RumorH1.ExitTransition.digit_eq_zero_of_lt`

[私有 theorem](../全库检索.html#X44f9bb82a267:457)　公理依赖为 propext

```lean
private theorem digit_eq_zero_of_lt {u x i : Nat}
    (h : 2 * run u x i < u + i + 1) : digit u x i = 0
```

### L462　`RumorH1.ExitTransition.digit_eq_one_of_le`

[私有 theorem](../全库检索.html#X44f9bb82a267:462)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_eq_one_of_le {u x i : Nat}
    (h : u + i + 1 ≤ 2 * run u x i) : digit u x i = 1
```

### L468　`RumorH1.ExitTransition.run_digit_step`

[私有 theorem](../全库检索.html#X44f9bb82a267:468)　公理依赖为 propext, Quot.sound

```lean
private theorem run_digit_step {u x i : Nat} (hx : x ≤ u) :
    run u x (i + 1) = 2 * run u x i - digit u x i * (u + i + 1)
```

### L476　`RumorH1.ExitTransition.run_next_of_digit_zero`

[私有 theorem](../全库检索.html#X44f9bb82a267:476)　公理依赖为 propext, Quot.sound

```lean
private theorem run_next_of_digit_zero {u x i : Nat} (h : digit u x i = 0)
    (hx : x ≤ u) : run u x (i + 1) = 2 * run u x i
```

### L481　`RumorH1.ExitTransition.run_next_of_digit_one`

[私有 theorem](../全库检索.html#X44f9bb82a267:481)　公理依赖为 propext, Quot.sound

```lean
private theorem run_next_of_digit_one {u x i : Nat} (h : digit u x i = 1)
    (hx : x ≤ u) : run u x (i + 1) = 2 * run u x i - (u + i + 1)
```

### L486　`RumorH1.ExitTransition.y_eq_zero`

[私有 theorem](../全库检索.html#X44f9bb82a267:486)　公理依赖为 propext

```lean
private theorem y_eq_zero {u x i : Nat} (h : digit u x i = 0) :
    y u x i = run u x i
```

### L490　`RumorH1.ExitTransition.y_eq_one`

[私有 theorem](../全库检索.html#X44f9bb82a267:490)　公理依赖为 propext

```lean
private theorem y_eq_one {u x i : Nat} (h : digit u x i = 1) :
    y u x i = u + i + 2 - run u x i
```

### L494　`RumorH1.ExitTransition.y_step`

[公开 theorem](../全库检索.html#X44f9bb82a267:494)　公理依赖为 propext, Quot.sound

```lean
theorem y_step {u x i : Nat} (hx : x ≤ u) :
    (flip u x i = 0 → y u x (i + 1) = 2 * y u x i) ∧
    (flip u x i = 1 → y u x (i + 1) + 2 * y u x i = u + i + 3)
```

### L527　`RumorH1.ExitTransition.flip_iff`

[公开 theorem](../全库检索.html#X44f9bb82a267:527)　公理依赖为 propext, Quot.sound

```lean
theorem flip_iff {u x i : Nat} (hx : x ≤ u) :
    flip u x i = 1 ↔
      (digit u x i = 0 ∧ u + i + 2 ≤ 4 * y u x i) ∨
      (digit u x i = 1 ∧ u + i + 4 < 4 * y u x i)
```

### L580　`RumorH1.ExitTransition.exists_next_exit`

[公开 theorem](../全库检索.html#X44f9bb82a267:580)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_next_exit {u x i : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hnotDies : ¬ Dies u x)
    (hi : ExitAt u x i) :
    ∃ j, Adj (ExitAt u x) i j ∧ ∃ a m k, Shape u x i j a m k
```

### L616　`RumorH1.ExitTransition.exists_next_exit_bound`

[公开 theorem](../全库检索.html#X44f9bb82a267:616)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_next_exit_bound {u x i h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hnotDies : ¬ Dies u x)
    (hi : ExitAt u x i) (hh : 1 ≤ h)
    (hb : u + (i + 1) + 3*h + 7 ≤ 2^h) :
    ∃ j, Adj (ExitAt u x) i j ∧
      (∃ a m k, Shape u x i j a m k) ∧ j ≤ i + (3*h + 7)
```

### L655　`RumorH1.ExitTransition.J`

[公开 def](../全库检索.html#X44f9bb82a267:655)　随模块编译

```lean
def J (u x n : Nat) : Int
```

### L658　`RumorH1.ExitTransition.K`

[公开 def](../全库检索.html#X44f9bb82a267:658)　随模块编译

```lean
def K (u x n : Nat) : Int
```

### L661　`RumorH1.ExitTransition.J_step_one`

[私有 theorem](../全库检索.html#X44f9bb82a267:661)　公理依赖为 propext, Quot.sound

```lean
private theorem J_step_one {u x n : Nat} (hx : x ≤ u)
    (hf : flip u x n = 1) :
    J u x (n + 1) = -2 * J u x n
```

### L668　`RumorH1.ExitTransition.y_run_zero`

[私有 theorem](../全库检索.html#X44f9bb82a267:668)　公理依赖为 propext, Quot.sound

```lean
private theorem y_run_zero {u x start m : Nat} (hx : x ≤ u)
    (hzero : ∀ n < m, flip u x (start + n) = 0) :
    y u x (start + m) = 2 ^ m * y u x start
```

### L687　`RumorH1.ExitTransition.J_run_one`

[私有 theorem](../全库检索.html#X44f9bb82a267:687)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem J_run_one {u x start a : Nat} (hx : x ≤ u)
    (hone : ∀ n < a, flip u x (start + n) = 1) :
    J u x (start + a) = (-2 : Int) ^ a * J u x start
```

### L706　`RumorH1.ExitTransition.K_step_triplet`

[私有 theorem](../全库检索.html#X44f9bb82a267:706)　公理依赖为 propext, Quot.sound

```lean
private theorem K_step_triplet {u x v : Nat} (hx : x ≤ u)
    (h0 : flip u x v = 0) (h1 : flip u x (v + 1) = 1)
    (h2 : flip u x (v + 2) = 1) :
    K u x (v + 3) = 8 * K u x v
```

### L722　`RumorH1.ExitTransition.K_run_blocks`

[私有 theorem](../全库检索.html#X44f9bb82a267:722)　公理依赖为 propext, Quot.sound

```lean
private theorem K_run_blocks {u x start k : Nat} (hx : x ≤ u)
    (ht : ∀ n < k, flip u x (start + 3*n) = 0 ∧
      flip u x (start + 3*n + 1) = 1 ∧ flip u x (start + 3*n + 2) = 1) :
    K u x (start + 3*k) = 8 ^ k * K u x start
```

### L749　`RumorH1.ExitTransition.shape_closed_forms`

[公开 theorem](../全库检索.html#X44f9bb82a267:749)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shape_closed_forms {u x i j a m k : Nat}
    (hxu : x ≤ u) (hs : Shape u x i j a m k) :
    let s
```
