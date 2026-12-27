# H1ExitRecurrence　归零或退出，最终无退出的等价条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X66bbdb5e5328) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/73e28fdcb0763f4b_H1ExitRecurrence.log)

本次归组为 压缩包版本。4 条公开定理，5 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `73e28fdcb0763f4b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SecondDiff · 6a5c53](H1SecondDiff_6a5c533b.md)

**直接引用本版**　[H1ExitTransition · c2f77e](H1ExitTransition_c2f77e3f.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ExitRecurrence · ecdfe7](H1ExitRecurrence_ecdfe793.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1ExitRecurrence.lean](../全库检索.html#X84633184c334)
- [历史存档/归档包/A177356_H1_density.zip!/H1ExitRecurrence.lean](../全库检索.html#X8de38427d957)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ExitRecurrence.lean](../全库检索.html#X2108aa819301)
- [历史存档/归档包/H1_331_Lean.zip!/H1ExitRecurrence.lean](../全库检索.html#X66bbdb5e5328)
- [历史存档/归档包/H1_351_Lean.zip!/H1ExitRecurrence.lean](../全库检索.html#Xf032c60dff03)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ExitRecurrence.lean](../全库检索.html#X126472c4bbe3)

## 声明顺序与原签名


### L13　`RumorH1.ExitRecurrence.digit`

[公开 def](../全库检索.html#X66bbdb5e5328:13)　随模块编译

```lean
def digit (u x i : Nat) : Nat
```

### L15　`RumorH1.ExitRecurrence.ExitAt`

[公开 def](../全库检索.html#X66bbdb5e5328:15)　随模块编译

```lean
def ExitAt (u x i : Nat) : Prop
```

### L20　`RumorH1.ExitRecurrence.digit_zero_or_one`

[私有 theorem](../全库检索.html#X66bbdb5e5328:20)　公理依赖为 propext

```lean
private theorem digit_zero_or_one (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1
```

### L25　`RumorH1.ExitRecurrence.digit_restart`

[私有 theorem](../全库检索.html#X66bbdb5e5328:25)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_restart (u x s i : Nat) :
    digit (u + s) (run u x s) i = digit u x (s + i)
```

### L31　`RumorH1.ExitRecurrence.exitAt_restart_iff`

[私有 theorem](../全库检索.html#X66bbdb5e5328:31)　公理依赖为 propext, Quot.sound

```lean
private theorem exitAt_restart_iff (u x s i : Nat) :
    ExitAt (u + s) (run u x s) i ↔ ExitAt u x (s + i)
```

### L69　`RumorH1.ExitRecurrence.bits_eq_of_digit_eq`

[私有 theorem](../全库检索.html#X66bbdb5e5328:69)　公理依赖为 propext, Quot.sound

```lean
private theorem bits_eq_of_digit_eq {t x y p L : Nat}
    (h : ∀ i < L, bit (t + i) (run t x i) = bit ((t + p) + i) (run (t + p) y i)) :
    bits t x L = bits (t + p) y L
```

### L112　`RumorH1.ExitRecurrence.exists_minimal_pos_le`

[私有 theorem](../全库检索.html#X66bbdb5e5328:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_pos_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k) :
    ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k ∧ ∀ t, 1 ≤ t → t < k → ¬ P t
```

### L136　`RumorH1.ExitRecurrence.mismatch_exists`

[公开 theorem](../全库检索.html#X66bbdb5e5328:136)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mismatch_exists {u x a p h : Nat}
    (hxu : x ≤ u) (hpos : 0 < run u x a) (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hbound : u + a + (h + p + 1) ≤ 2 ^ h) :
    ∃ i < h + p + 1, digit u x (a + i) ≠ digit u x (a + p + i)
```

### L183　`RumorH1.ExitRecurrence.zero_or_exit`

[公开 theorem](../全库检索.html#X66bbdb5e5328:183)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem zero_or_exit {u x h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hh : 1 ≤ h)
    (hb : u + 3*h + 7 ≤ 2^h) :
    run u x (2*h+3) = 0 ∨ ∃ i ≤ 3*h+6, ExitAt u x i
```

### L384　`RumorH1.ExitRecurrence.zero_or_exit_from`

[公开 theorem](../全库检索.html#X66bbdb5e5328:384)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem zero_or_exit_from {u x s h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hh : 1 ≤ h)
    (hb : u + s + 3*h + 7 ≤ 2^h) :
    run u x (s + (2*h+3)) = 0 ∨
    ∃ i ≤ 3*h+6, ExitAt u x (s + i)
```

### L403　`RumorH1.ExitRecurrence.dies_iff_eventually_no_exit`

[公开 theorem](../全库检索.html#X66bbdb5e5328:403)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dies_iff_eventually_no_exit {u x : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) :
    Dies u x ↔ ∃ s, ∀ j, s ≤ j → ¬ ExitAt u x j
```
