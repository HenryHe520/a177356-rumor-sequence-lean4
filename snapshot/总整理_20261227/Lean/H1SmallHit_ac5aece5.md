# H1SmallHit　形式小命中到真实小命中，单位层的模限制

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X30d6ecdab91d) · [源码文件](../../release_bundle/lean/H1SmallHit.lean) · [原始审计输出](../核查/Lean日志/ac5aece56e84faff_H1SmallHit.log)

本次归组为 发布。7 条公开定理，5 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `ac5aece56e84faff`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1FirstHit · 3931d0](H1FirstHit_3931d067.md)

**直接引用本版**　[H1Synthesis · d80430](H1Synthesis_d80430f4.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1SmallHit · 6f27d1](H1SmallHit_6f27d14b.md)

## 版本出处

- [release_bundle/lean/H1SmallHit.lean](../全库检索.html#X30d6ecdab91d)

## 声明顺序与原签名


### L15　`RumorH1.SmallHit.Raw`

[公开 def](../全库检索.html#X30d6ecdab91d:15)　随模块编译

```lean
def Raw (A y h r : Nat) : Prop
```

### L19　`RumorH1.SmallHit.ClearBefore`

[公开 def](../全库检索.html#X30d6ecdab91d:19)　随模块编译

```lean
def ClearBefore (A y h : Nat) : Prop
```

### L22　`RumorH1.SmallHit.MinRaw`

[公开 def](../全库检索.html#X30d6ecdab91d:22)　随模块编译

```lean
def MinRaw (A y h r : Nat) : Prop
```

### L25　`RumorH1.SmallHit.FirstSmall`

[公开 def](../全库检索.html#X30d6ecdab91d:25)　随模块编译

```lean
def FirstSmall (A y h r : Nat) : Prop
```

### L28　`RumorH1.SmallHit.realize_before_small`

[公开 theorem](../全库检索.html#X30d6ecdab91d:28)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realize_before_small {A y r : Nat} {w : List Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hr : r ≤ 1) (hw : Binary w)
    (he : 2^w.length * y = A * Cw w + Dw w + r)
    (hc : ClearBefore A y w.length) :
    bits A y w.length = w ∧ run A y w.length = r
```

### L218　`RumorH1.SmallHit.raw_forces_small`

[公开 theorem](../全库检索.html#X30d6ecdab91d:218)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem raw_forces_small {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hw : Raw A y h r) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ run A y i ≤ 1
```

### L241　`RumorH1.SmallHit.first_small_iff_min_raw`

[公开 theorem](../全库检索.html#X30d6ecdab91d:241)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_small_iff_min_raw {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) :
    FirstSmall A y h r ↔ MinRaw A y h r
```

### L294　`RumorH1.SmallHit.bit_zero_one_small`

[私有 theorem](../全库检索.html#X30d6ecdab91d:294)　公理依赖为 propext

```lean
private theorem bit_zero_one_small (t x : Nat) :
    bit t x = 0 ∨ bit t x = 1
```

### L301　`RumorH1.SmallHit.four_bits_residue`

[私有 theorem](../全库检索.html#X30d6ecdab91d:301)　公理依赖为 propext, Quot.sound

```lean
private theorem four_bits_residue {a b c r : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hr : r < 16)
    (hdiv : 16 ∣ (8*a + 4*b + 2*c + 1)*r + (5 + 8*a + 8*b + 6*c)) :
    (r+4) % 16 = 11 ∨ (r+4) % 16 = 15
```

### L319　`RumorH1.SmallHit.run_four_residue`

[私有 theorem](../全库检索.html#X30d6ecdab91d:319)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem run_four_residue {B v : Nat} (hv : v ≤ B) (h4 : run B v 4 = 1) :
    (B+4) % 16 = 11 ∨ (B+4) % 16 = 15
```

### L401　`RumorH1.SmallHit.unit_layer_mod16`

[公开 theorem](../全库检索.html#X30d6ecdab91d:401)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_layer_mod16 {A y h : Nat}
    (hy : y ≤ A) (hh : 4 ≤ h) (he : run A y h = 1) :
    (A+h) % 16 = 11 ∨ (A+h) % 16 = 15
```

### L419　`RumorH1.SmallHit.HasSmallWord`

[公开 def](../全库检索.html#X30d6ecdab91d:419)　随模块编译

```lean
def HasSmallWord : Prop
```

### L422　`RumorH1.SmallHit.UnitDies`

[公开 def](../全库检索.html#X30d6ecdab91d:422)　随模块编译

```lean
def UnitDies : Prop
```

### L425　`RumorH1.SmallHit.dies_from_unit_layer`

[私有 theorem](../全库检索.html#X30d6ecdab91d:425)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem dies_from_unit_layer {t x T : Nat}
    (hxt : x ≤ t) (hT : T = t + (T - t)) (hd : 4 ≤ T - t) (hT16 : 16 ≤ T)
    (hval : run t x (T-t) = 1)
    (hU : UnitDies) : Dies t x
```

### L438　`RumorH1.SmallHit.h1_iff_word_and_unit`

[公开 theorem](../全库检索.html#X30d6ecdab91d:438)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_word_and_unit :
    AllDie ↔ HasSmallWord ∧ UnitDies
```

### L501　`RumorH1.SmallHit.exists_minimal_le_small`

[私有 theorem](../全库检索.html#X30d6ecdab91d:501)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_le_small {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False
```

### L519　`RumorH1.SmallHit.unit_next_small_exists`

[公开 theorem](../全库检索.html#X30d6ecdab91d:519)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_next_small_exists (hW : HasSmallWord) {T : Nat} (hT : 16 ≤ T) :
    ∃ h r, FirstSmall T 1 h r
```

### L549　`RumorH1.SmallHit.first_small_unique`

[公开 theorem](../全库检索.html#X30d6ecdab91d:549)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_small_unique {A y h r h' r' : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A)
    (h1 : FirstSmall A y h r) (h2 : FirstSmall A y h' r') :
    h = h' ∧ r = r'
```
