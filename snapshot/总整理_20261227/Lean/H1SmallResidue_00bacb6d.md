# H1SmallResidue　小余数二分法与两尺度匹配

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X8e4b6f791757) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/00bacb6dba7fbc54_H1SmallResidue.log)

本次归组为 压缩包版本。8 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `00bacb6dba7fbc54`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1MatchBounds · 58d871](H1MatchBounds_58d871a7.md)

**直接引用本版**　[H1SecondDiff · 6a5c53](H1SecondDiff_6a5c533b.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1SmallResidue · df7303](H1SmallResidue_df730385.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1SmallResidue.lean](../全库检索.html#Xc632daf35aeb)
- [历史存档/归档包/A177356_H1_density.zip!/H1SmallResidue.lean](../全库检索.html#X375abce98374)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1SmallResidue.lean](../全库检索.html#X50e88e363d8b)
- [历史存档/归档包/H1_331_Lean.zip!/H1SmallResidue.lean](../全库检索.html#X8e4b6f791757)
- [历史存档/归档包/H1_351_Lean.zip!/H1SmallResidue.lean](../全库检索.html#Xaa3cedc95ff7)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1SmallResidue.lean](../全库检索.html#X7280bfafa28c)

## 声明顺序与原签名


### L13　`RumorH1.SmallResidue.run_lt_layer`

[公开 theorem](../全库检索.html#X8e4b6f791757:13)　公理依赖为 propext, Quot.sound

```lean
theorem run_lt_layer {t x k : Nat} (hk : 0 < k) : run t x k < t + k
```

### L21　`RumorH1.SmallResidue.bits_zero_of_zero`

[公开 theorem](../全库检索.html#X8e4b6f791757:21)　公理依赖为 propext, Quot.sound

```lean
theorem bits_zero_of_zero (t r : Nat) : ∀ q ∈ bits t 0 r, q = 0
```

### L32　`RumorH1.SmallResidue.dyadic_tail_J_01`

[公开 theorem](../全库检索.html#X8e4b6f791757:32)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_tail_J_01 {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    let p
```

### L207　`RumorH1.SmallResidue.dyadic_small_residue_dichotomy`

[公开 theorem](../全库检索.html#X8e4b6f791757:207)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_small_residue_dichotomy {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    let p
```

### L370　`RumorH1.SmallResidue.dyadic_small_residue_min`

[公开 theorem](../全库检索.html#X8e4b6f791757:370)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_small_residue_min {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    2^(L - h0) * min (run u x a) (u + a + 2 - run u x a) ≤
      u + a + (L - h0) + 1
```

### L391　`RumorH1.SmallResidue.dyadic_two_scale_upper`

[公开 theorem](../全库检索.html#X8e4b6f791757:391)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_two_scale_upper {u x y a h0 L h1 : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L)
    (hposX : 0 < run u x a) (hh1 : 1 ≤ h1)
    (hb1 : u + L ≤ 2^h1) :
    L < h0 + h1
```

### L438　`RumorH1.SmallResidue.pos_at_a_of_pos_shift`

[私有 theorem](../全库检索.html#X8e4b6f791757:438)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pos_at_a_of_pos_shift {u x a : Nat}
    (hpos : 0 < run u x (2^a)) : 0 < run u x a
```

### L449　`RumorH1.SmallResidue.same_orbit_dyadic_overlap`

[公开 theorem](../全库检索.html#X8e4b6f791757:449)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_dyadic_overlap {u x a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u)
    (hposP : 0 < run u x (2^a))
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) (run u x (2^a)) L) :
    L < h0 + 2^a
```

### L526　`RumorH1.SmallResidue.same_orbit_dyadic_unified`

[公开 theorem](../全库检索.html#X8e4b6f791757:526)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_dyadic_unified {u x a h0 L h1 : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u)
    (hposP : 0 < run u x (2^a))
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) (run u x (2^a)) L)
    (hh1 : 1 ≤ h1) (hb1 : u + L ≤ 2^h1) :
    L < h0 + min (2^a) h1
```
