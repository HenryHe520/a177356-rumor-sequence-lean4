# H1SmallHit　形式小命中到真实小命中，单位层的模限制

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X54cfd0382ac5) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/6f27d14b0ca6fbb2_H1SmallHit.log)

本次归组为 压缩包版本。7 条公开定理，5 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `6f27d14b0ca6fbb2`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1FirstHit · 3b4d5b](H1FirstHit_3b4d5b6d.md)

**直接引用本版**　[H1Synthesis · 726705](H1Synthesis_72670594.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1SmallHit · ac5aec](H1SmallHit_ac5aece5.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1SmallHit.lean](../全库检索.html#X13fe18c3a3e4)
- [历史存档/归档包/A177356_H1_density.zip!/H1SmallHit.lean](../全库检索.html#X44a05bad6b72)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1SmallHit.lean](../全库检索.html#Xa67d27fd3557)
- [历史存档/归档包/H1_331_Lean.zip!/H1SmallHit.lean](../全库检索.html#X54cfd0382ac5)
- [历史存档/归档包/H1_351_Lean.zip!/H1SmallHit.lean](../全库检索.html#X58debc581f5e)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1SmallHit.lean](../全库检索.html#X4d71ed8a4e07)

## 声明顺序与原签名


### L15　`RumorH1.SmallHit.Raw`

[公开 def](../全库检索.html#X54cfd0382ac5:15)　随模块编译

```lean
def Raw (A y h r : Nat) : Prop
```

### L19　`RumorH1.SmallHit.ClearBefore`

[公开 def](../全库检索.html#X54cfd0382ac5:19)　随模块编译

```lean
def ClearBefore (A y h : Nat) : Prop
```

### L22　`RumorH1.SmallHit.MinRaw`

[公开 def](../全库检索.html#X54cfd0382ac5:22)　随模块编译

```lean
def MinRaw (A y h r : Nat) : Prop
```

### L25　`RumorH1.SmallHit.FirstSmall`

[公开 def](../全库检索.html#X54cfd0382ac5:25)　随模块编译

```lean
def FirstSmall (A y h r : Nat) : Prop
```

### L28　`RumorH1.SmallHit.realize_before_small`

[公开 theorem](../全库检索.html#X54cfd0382ac5:28)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realize_before_small {A y r : Nat} {w : List Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hr : r ≤ 1) (hw : Binary w)
    (he : 2^w.length * y = A * Cw w + Dw w + r)
    (hc : ClearBefore A y w.length) :
    bits A y w.length = w ∧ run A y w.length = r
```

### L218　`RumorH1.SmallHit.raw_forces_small`

[公开 theorem](../全库检索.html#X54cfd0382ac5:218)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem raw_forces_small {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hw : Raw A y h r) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ run A y i ≤ 1
```

### L241　`RumorH1.SmallHit.first_small_iff_min_raw`

[公开 theorem](../全库检索.html#X54cfd0382ac5:241)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_small_iff_min_raw {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) :
    FirstSmall A y h r ↔ MinRaw A y h r
```

### L294　`RumorH1.SmallHit.bit_zero_one_small`

[私有 theorem](../全库检索.html#X54cfd0382ac5:294)　公理依赖为 propext

```lean
private theorem bit_zero_one_small (t x : Nat) :
    bit t x = 0 ∨ bit t x = 1
```

### L301　`RumorH1.SmallHit.four_bits_residue`

[私有 theorem](../全库检索.html#X54cfd0382ac5:301)　公理依赖为 propext, Quot.sound

```lean
private theorem four_bits_residue {a b c r : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hr : r < 16)
    (hdiv : 16 ∣ (8*a + 4*b + 2*c + 1)*r + (5 + 8*a + 8*b + 6*c)) :
    (r+4) % 16 = 11 ∨ (r+4) % 16 = 15
```

### L319　`RumorH1.SmallHit.run_four_residue`

[私有 theorem](../全库检索.html#X54cfd0382ac5:319)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem run_four_residue {B v : Nat} (hv : v ≤ B) (h4 : run B v 4 = 1) :
    (B+4) % 16 = 11 ∨ (B+4) % 16 = 15
```

### L401　`RumorH1.SmallHit.unit_layer_mod16`

[公开 theorem](../全库检索.html#X54cfd0382ac5:401)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_layer_mod16 {A y h : Nat}
    (hy : y ≤ A) (hh : 4 ≤ h) (he : run A y h = 1) :
    (A+h) % 16 = 11 ∨ (A+h) % 16 = 15
```

### L419　`RumorH1.SmallHit.HasSmallWord`

[公开 def](../全库检索.html#X54cfd0382ac5:419)　随模块编译

```lean
def HasSmallWord : Prop
```

### L422　`RumorH1.SmallHit.UnitDies`

[公开 def](../全库检索.html#X54cfd0382ac5:422)　随模块编译

```lean
def UnitDies : Prop
```

### L425　`RumorH1.SmallHit.dies_from_unit_layer`

[私有 theorem](../全库检索.html#X54cfd0382ac5:425)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem dies_from_unit_layer {t x T : Nat}
    (hxt : x ≤ t) (hT : T = t + (T - t)) (hd : 4 ≤ T - t) (hT16 : 16 ≤ T)
    (hval : run t x (T-t) = 1)
    (hU : UnitDies) : Dies t x
```

### L438　`RumorH1.SmallHit.h1_iff_word_and_unit`

[公开 theorem](../全库检索.html#X54cfd0382ac5:438)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_word_and_unit :
    AllDie ↔ HasSmallWord ∧ UnitDies
```

### L501　`RumorH1.SmallHit.exists_minimal_le_small`

[私有 theorem](../全库检索.html#X54cfd0382ac5:501)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_le_small {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False
```

### L519　`RumorH1.SmallHit.unit_next_small_exists`

[公开 theorem](../全库检索.html#X54cfd0382ac5:519)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_next_small_exists (hW : HasSmallWord) {T : Nat} (hT : 16 ≤ T) :
    ∃ h r, FirstSmall T 1 h r
```

### L549　`RumorH1.SmallHit.first_small_unique`

[公开 theorem](../全库检索.html#X54cfd0382ac5:549)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_small_unique {A y h r h' r' : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A)
    (h1 : FirstSmall A y h r) (h2 : FirstSmall A y h' r') :
    h = h' ∧ r = r'
```
