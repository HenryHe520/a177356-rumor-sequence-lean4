# H1SecondDiff　二阶差分非零和任意位移上界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X595913cbae0c) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/6a5c533bbb07c16e_H1SecondDiff.log)

本次归组为 压缩包版本。24 条公开定理，7 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `6a5c533bbb07c16e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SmallResidue · 00bacb](H1SmallResidue_00bacb6d.md)

**直接引用本版**　[H1ExitRecurrence · 73e28f](H1ExitRecurrence_73e28fdc.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [H1Complexity · 6466a8](H1Complexity_6466a81b.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1SecondDiff · 081790](H1SecondDiff_081790b0.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1SecondDiff.lean](../全库检索.html#X4a2f2243047b)
- [历史存档/归档包/A177356_H1_density.zip!/H1SecondDiff.lean](../全库检索.html#Xcfe00304dcea)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1SecondDiff.lean](../全库检索.html#Xbac9a3b92d20)
- [历史存档/归档包/H1_331_Lean.zip!/H1SecondDiff.lean](../全库检索.html#X595913cbae0c)
- [历史存档/归档包/H1_351_Lean.zip!/H1SecondDiff.lean](../全库检索.html#Xea6d82c6a328)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1SecondDiff.lean](../全库检索.html#X7d057cd61131)

## 声明顺序与原签名


### L17　`RumorH1.SecondDiff.delta`

[公开 def](../全库检索.html#X595913cbae0c:17)　随模块编译

```lean
def delta (u x p j : Nat) : Int
```

### L23　`RumorH1.SecondDiff.bit_at_eq_of_bits_eq`

[私有 theorem](../全库检索.html#X595913cbae0c:23)　公理依赖为 propext, Quot.sound

```lean
private theorem bit_at_eq_of_bits_eq {t1 x1 t2 x2 L k : Nat} (hk : k < L)
    (h : bits t1 x1 L = bits t2 x2 L) :
    bit (t1 + k) (run t1 x1 k) = bit (t2 + k) (run t2 x2 k)
```

### L38　`RumorH1.SecondDiff.run_succ_bit`

[私有 theorem](../全库检索.html#X595913cbae0c:38)　公理依赖为 propext, Quot.sound

```lean
private theorem run_succ_bit {t x : Nat} (hx : x ≤ t) :
    run t x 1 = 2 * x - bit t x * (t + 1)
```

### L44　`RumorH1.SecondDiff.second_diff_step`

[公开 theorem](../全库检索.html#X595913cbae0c:44)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem second_diff_step {u x p L j : Nat}
    (hxu : x ≤ u) (hj : j + p + 1 ≤ L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p (j + 1) = 2 * delta u x p j
```

### L88　`RumorH1.SecondDiff.second_diff_pow`

[公开 theorem](../全库检索.html#X595913cbae0c:88)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem second_diff_pow {u x p L j : Nat}
    (hxu : x ≤ u) (hj : j ≤ L - p)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p j = ((2 ^ j : Nat) : Int) * delta u x p 0
```

### L102　`RumorH1.SecondDiff.delta0_eq_ew`

[公开 theorem](../全库检索.html#X595913cbae0c:102)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem delta0_eq_ew {u x p L : Nat}
    (hxu : x ≤ u) (hpL : p ≤ L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p 0 = ew (bits u x p) u x
```

### L138　`RumorH1.SecondDiff.second_diff_abs_upper`

[公开 theorem](../全库检索.html#X595913cbae0c:138)　公理依赖为 propext, Quot.sound

```lean
theorem second_diff_abs_upper {u x p L : Nat} (hp : 1 ≤ p) (hpL : p < L) :
    -(2 * ((u + L : Nat) : Int) - 2) ≤ delta u x p (L - p) ∧
      delta u x p (L - p) ≤ 2 * ((u + L : Nat) : Int) - 2
```

### L170　`RumorH1.SecondDiff.Cw_append`

[公开 theorem](../全库检索.html#X595913cbae0c:170)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Cw_append (w1 w2 : List Nat) :
    Cw (w1 ++ w2) = Cw w1 * 2 ^ w2.length + Cw w2
```

### L179　`RumorH1.SecondDiff.Dw_append`

[公开 theorem](../全库检索.html#X595913cbae0c:179)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Dw_append (w1 w2 : List Nat) :
    Dw (w1 ++ w2) = Dw w1 * 2 ^ w2.length + Dw w2 + w1.length * Cw w2
```

### L188　`RumorH1.SecondDiff.repeatWord`

[公开 def](../全库检索.html#X595913cbae0c:188)　随模块编译

```lean
def repeatWord (w : List Nat) : Nat → List Nat
```

### L192　`RumorH1.SecondDiff.repeatWord_length`

[公开 theorem](../全库检索.html#X595913cbae0c:192)　公理依赖为 propext

```lean
theorem repeatWord_length (w : List Nat) (t : Nat) :
    (repeatWord w t).length = t * w.length
```

### L199　`RumorH1.SecondDiff.repeatWord_mem`

[私有 theorem](../全库检索.html#X595913cbae0c:199)　公理依赖为 propext

```lean
private theorem repeatWord_mem {w : List Nat} (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (t : Nat) : ∀ q ∈ repeatWord w t, q = 0 ∨ q = 1
```

### L212　`RumorH1.SecondDiff.hval_add_mul`

[公开 theorem](../全库检索.html#X595913cbae0c:212)　公理依赖为 propext, Quot.sound

```lean
theorem hval_add_mul (a b : Nat) :
    hval (a + b) = hval a * 2 ^ b + hval b
```

### L226　`RumorH1.SecondDiff.Cw_repeat_nat`

[公开 theorem](../全库检索.html#X595913cbae0c:226)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Cw_repeat_nat (w : List Nat) (t : Nat) :
    hval w.length * Cw (repeatWord w t) =
      hval (t * w.length) * Cw w
```

### L241　`RumorH1.SecondDiff.Cw_repeat`

[公开 theorem](../全库检索.html#X595913cbae0c:241)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Cw_repeat (w : List Nat) (t : Nat) :
    (hval w.length : Int) * (Cw (repeatWord w t) : Int) =
      (hval (t * w.length) : Int) * (Cw w : Int)
```

### L246　`RumorH1.SecondDiff.Dw_repeat`

[公开 theorem](../全库检索.html#X595913cbae0c:246)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Dw_repeat (w : List Nat) (t : Nat) :
    (hval w.length : Int) ^ 2 * (Dw (repeatWord w t) : Int) =
      (hval (t * w.length) : Int) *
          ((hval w.length : Int) * (Dw w : Int) +
            (w.length : Int) * (Cw w : Int)) -
        ((t * w.length : Nat) : Int) * (hval w.length : Int) *
          (Cw w : Int)
```

### L302　`RumorH1.SecondDiff.ew_repeat`

[公开 theorem](../全库检索.html#X595913cbae0c:302)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_repeat (w : List Nat) (t u x : Nat) :
    (hval w.length : Int) ^ 2 * ew (repeatWord w t) u x =
      (hval (t * w.length) : Int) ^ 2 * ew w u x
```

### L328　`RumorH1.SecondDiff.Cw_inj`

[公开 theorem](../全库检索.html#X595913cbae0c:328)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Cw_inj : ∀ {w1 w2 : List Nat},
    w1.length = w2.length →
    (∀ q ∈ w1, q = 0 ∨ q = 1) →
    (∀ q ∈ w2, q = 0 ∨ q = 1) →
    Cw w1 = Cw w2 → w1 = w2
```

### L387　`RumorH1.SecondDiff.natToBits`

[公开 def](../全库检索.html#X595913cbae0c:387)　随模块编译

```lean
def natToBits : Nat → Nat → List Nat
```

### L391　`RumorH1.SecondDiff.natToBits_length`

[公开 theorem](../全库检索.html#X595913cbae0c:391)　公理依赖为 propext

```lean
theorem natToBits_length (k n : Nat) : (natToBits k n).length = k
```

### L397　`RumorH1.SecondDiff.natToBits_mem`

[公开 theorem](../全库检索.html#X595913cbae0c:397)　公理依赖为 propext, Quot.sound

```lean
theorem natToBits_mem (k n : Nat) :
    ∀ q ∈ natToBits k n, q = 0 ∨ q = 1
```

### L411　`RumorH1.SecondDiff.Cw_natToBits`

[公开 theorem](../全库检索.html#X595913cbae0c:411)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Cw_natToBits (k n : Nat) (h : n < 2 ^ k) :
    Cw (natToBits k n) = n
```

### L430　`RumorH1.SecondDiff.Dw_all_zero`

[公开 theorem](../全库检索.html#X595913cbae0c:430)　公理依赖为 propext

```lean
theorem Dw_all_zero (w : List Nat) (h : ∀ q ∈ w, q = 0) :
    Cw w = 0 ∧ Dw w = 0
```

### L443　`RumorH1.SecondDiff.Dw_all_one`

[公开 theorem](../全库检索.html#X595913cbae0c:443)　公理依赖为 propext, Quot.sound

```lean
theorem Dw_all_one (w : List Nat) (h : ∀ q ∈ w, q = 1) :
    Cw w = 2 ^ w.length - 1 ∧
      Dw w + w.length = 2 * (2 ^ w.length - 1)
```

### L466　`RumorH1.SecondDiff.coprime_two_of_odd`

[私有 theorem](../全库检索.html#X595913cbae0c:466)　公理依赖为 propext, Quot.sound

```lean
private theorem coprime_two_of_odd {B : Nat} (hodd : B % 2 = 1) :
    Nat.Coprime B 2
```

### L480　`RumorH1.SecondDiff.pigeonhole_nat`

[公开 theorem](../全库检索.html#X595913cbae0c:480)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pigeonhole_nat (n : Nat) (f : Nat → Nat)
    (hf : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
```

### L531　`RumorH1.SecondDiff.exists_pow2_dvd_lt`

[公开 theorem](../全库检索.html#X595913cbae0c:531)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_pow2_dvd_lt {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, 1 ≤ d ∧ d < B ∧ B ∣ (2 ^ d - 1)
```

### L575　`RumorH1.SecondDiff.exists_minimal_order`

[私有 theorem](../全库检索.html#X595913cbae0c:575)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_order {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, 1 ≤ d ∧ d < B ∧ B ∣ (2 ^ d - 1) ∧
      ∀ r, 1 ≤ r → r < d → ¬ B ∣ (2 ^ r - 1)
```

### L607　`RumorH1.SecondDiff.dvd_pow_sub_one_of_dvd`

[私有 theorem](../全库检索.html#X595913cbae0c:607)　公理依赖为 propext, Quot.sound

```lean
private theorem dvd_pow_sub_one_of_dvd {B a q : Nat} (hB : 1 < B) (ha1 : 1 ≤ a)
    (h : B ∣ a - 1) : B ∣ a ^ q - 1
```

### L622　`RumorH1.SecondDiff.minimal_order_dvd`

[私有 theorem](../全库检索.html#X595913cbae0c:622)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem minimal_order_dvd {B p d : Nat} (hB : 1 < B) (hdpos : 1 ≤ d)
    (hmin : ∀ r, 1 ≤ r → r < d → ¬ B ∣ (2 ^ r - 1))
    (hddiv : B ∣ (2 ^ d - 1)) (hpdiv : B ∣ (2 ^ p - 1)) : d ∣ p
```

### L678　`RumorH1.SecondDiff.ew_ne_zero_of_word`

[公开 theorem](../全库检索.html#X595913cbae0c:678)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_ne_zero_of_word {w : List Nat} {u x : Nat}
    (hbits : ∀ q ∈ w, q = 0 ∨ q = 1)
    (hlen : 1 ≤ w.length)
    (hx1 : 1 ≤ x) (hxu : x ≤ u) :
    ew w u x ≠ 0
```

### L917　`RumorH1.SecondDiff.ew_ne_zero_of_bits`

[公开 theorem](../全库检索.html#X595913cbae0c:917)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_ne_zero_of_bits {u x p : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p) :
    ew (bits u x p) u x ≠ 0
```

### L927　`RumorH1.SecondDiff.second_diff_power_bound`

[公开 theorem](../全库检索.html#X595913cbae0c:927)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem second_diff_power_bound {u x p L : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p) (hpL : p < L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    2 ^ (L - p - 1) ≤ u + L - 1
```

### L983　`RumorH1.SecondDiff.universal_lag_bound`

[公开 theorem](../全库检索.html#X595913cbae0c:983)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem universal_lag_bound {u x p L h1 : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p)
    (heq : bits u x L = bits (u + p) (run u x p) L)
    (hh1 : 1 ≤ h1) (hb1 : u + L ≤ 2 ^ h1) :
    L ≤ p + h1
```
