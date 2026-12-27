# H1Dyadic　二次幂位移的整数目标与乘法界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6ba916158202) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/f775916f0557fa16_H1Dyadic.log)

本次归组为 压缩包版本。24 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `f775916f0557fa16`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Bits · 6d5457](H1Bits_6d5457b7.md)

**直接引用本版**　[H1Sharp · b25e56](H1Sharp_b25e56ad.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Dyadic · aec43d](H1Dyadic_aec43dee.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Dyadic.lean](../全库检索.html#Xbff63c779616)
- [历史存档/归档包/A177356_H1_density.zip!/H1Dyadic.lean](../全库检索.html#X2efe9ff30a8c)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Dyadic.lean](../全库检索.html#X8b319e03e796)
- [历史存档/归档包/H1_331_Lean.zip!/H1Dyadic.lean](../全库检索.html#X9f2de79976d2)
- [历史存档/归档包/H1_351_Lean.zip!/H1Dyadic.lean](../全库检索.html#Xc4996b611cf6)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Dyadic.lean](../全库检索.html#X304a69528d0d)
- [历史存档/归档包/H1_Gemini.zip!/H1Dyadic.lean](../全库检索.html#X6ba916158202)

## 声明顺序与原签名


### L15　`RumorH1.Dyadic.bits_length`

[公开 theorem](../全库检索.html#X6ba916158202:15)　公理依赖为 propext

```lean
theorem bits_length (t x : Nat) : ∀ k, (bits t x k).length = k
```

### L21　`RumorH1.Dyadic.bits_len`

[公开 theorem](../全库检索.html#X6ba916158202:21)　公理依赖为 propext

```lean
theorem bits_len {t x : Nat} (_hx : x ≤ t) (k : Nat) : (bits t x k).length = k
```

### L24　`RumorH1.Dyadic.bits_mem`

[公开 theorem](../全库检索.html#X6ba916158202:24)　公理依赖为 propext, Quot.sound

```lean
theorem bits_mem {t x : Nat} (hx : x ≤ t) (k : Nat) :
    ∀ q ∈ bits t x k, q = 0 ∨ q = 1
```

### L28　`RumorH1.Dyadic.bits_wvalid`

[公开 theorem](../全库检索.html#X6ba916158202:28)　公理依赖为 propext, Quot.sound

```lean
theorem bits_wvalid {t x : Nat} (hx : x ≤ t) (k : Nat) :
    WValid t x (bits t x k)
```

### L32　`RumorH1.Dyadic.bits_wfollow`

[公开 theorem](../全库检索.html#X6ba916158202:32)　公理依赖为 propext, Quot.sound

```lean
theorem bits_wfollow {t x : Nat} (hx : x ≤ t) (k : Nat) :
    wfollow t x (bits t x k) = run t x k
```

### L37　`RumorH1.Dyadic.bits_take`

[公开 theorem](../全库检索.html#X6ba916158202:37)　公理依赖为 propext, Quot.sound

```lean
theorem bits_take (t x : Nat) : ∀ {k n : Nat}, k ≤ n →
    (bits t x n).take k = bits t x k
```

### L53　`RumorH1.Dyadic.bits_append`

[公开 theorem](../全库检索.html#X6ba916158202:53)　公理依赖为 propext, Quot.sound

```lean
theorem bits_append (t x k m : Nat) :
    bits t x (k+m) = bits t x k ++ bits (t+k) (run t x k) m
```

### L67　`RumorH1.Dyadic.bits_suffix`

[公开 theorem](../全库检索.html#X6ba916158202:67)　公理依赖为 propext, Quot.sound

```lean
theorem bits_suffix (t x k m : Nat) :
    bits (t+k) (run t x k) m = (bits t x (k+m)).drop k
```

### L74　`RumorH1.Dyadic.bits_prefix_eq`

[公开 theorem](../全库检索.html#X6ba916158202:74)　公理依赖为 propext, Quot.sound

```lean
theorem bits_prefix_eq {t1 x1 t2 x2 k n : Nat} (hk : k ≤ n)
    (h : bits t1 x1 n = bits t2 x2 n) : bits t1 x1 k = bits t2 x2 k
```

### L84　`RumorH1.Dyadic.Cw_lt_pow`

[公开 theorem](../全库检索.html#X6ba916158202:84)　公理依赖为 propext, Quot.sound

```lean
theorem Cw_lt_pow (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1) :
    Cw w < 2 ^ w.length
```

### L104　`RumorH1.Dyadic.Cw_eq_zero`

[公开 theorem](../全库检索.html#X6ba916158202:104)　公理依赖为 propext, Quot.sound

```lean
theorem Cw_eq_zero (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (h0 : Cw w = 0) : ∀ q ∈ w, q = 0
```

### L127　`RumorH1.Dyadic.Cw_eq_max`

[公开 theorem](../全库检索.html#X6ba916158202:127)　公理依赖为 propext, Quot.sound

```lean
theorem Cw_eq_max (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (hmax : Cw w = 2 ^ w.length - 1) : ∀ q ∈ w, q = 1
```

### L156　`RumorH1.Dyadic.eq_replicate_zero_of_Cw_zero`

[公开 theorem](../全库检索.html#X6ba916158202:156)　公理依赖为 propext, Quot.sound

```lean
theorem eq_replicate_zero_of_Cw_zero (w : List Nat)
    (hw : ∀ q ∈ w, q = 0 ∨ q = 1) (h0 : Cw w = 0) : w = List.replicate w.length 0
```

### L175　`RumorH1.Dyadic.run_le_layer`

[公开 theorem](../全库检索.html#X6ba916158202:175)　公理依赖为 propext, Quot.sound

```lean
theorem run_le_layer {t x : Nat} (hx : x ≤ t) : ∀ k, run t x k ≤ t+k
```

### L188　`RumorH1.Dyadic.run_add`

[公开 theorem](../全库检索.html#X6ba916158202:188)　公理依赖为 propext, Quot.sound

```lean
theorem run_add (t x k m : Nat) :
    run t x (k+m) = run (t+k) (run t x k) m
```

### L198　`RumorH1.Dyadic.run_one_of_bit_zero`

[公开 theorem](../全库检索.html#X6ba916158202:198)　公理依赖为 propext, Quot.sound

```lean
theorem run_one_of_bit_zero {t x : Nat} (hx : x ≤ t) (hb : bit t x = 0) :
    run t x 1 = 2*x
```

### L207　`RumorH1.Dyadic.run_one_of_bit_one`

[公开 theorem](../全库检索.html#X6ba916158202:207)　公理依赖为 propext, Quot.sound

```lean
theorem run_one_of_bit_one {t x : Nat} (hx : x ≤ t) (hb : bit t x = 1) :
    run t x 1 = 2*x - (t+1)
```

### L218　`RumorH1.Dyadic.run_of_bits_zero`

[公开 theorem](../全库检索.html#X6ba916158202:218)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem run_of_bits_zero {t x : Nat} (hx : x ≤ t) :
    ∀ k, (∀ q ∈ bits t x k, q = 0) → run t x k = 2^k * x
```

### L243　`RumorH1.Dyadic.mirror_of_bits_one`

[公开 theorem](../全库检索.html#X6ba916158202:243)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_of_bits_one {t x : Nat} (hx : x ≤ t) :
    ∀ k, (∀ q ∈ bits t x k, q = 1) →
      t + k + 2 - run t x k = 2^k * (t + 2 - x)
```

### L281　`RumorH1.Dyadic.run_diff_affine`

[公开 theorem](../全库检索.html#X6ba916158202:281)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem run_diff_affine {t p x y k : Nat} (hx : x ≤ t) (hy : y ≤ t+p)
    (hb : bits t x k = bits (t+p) y k) :
    (run (t+p) y k : Int) - (run t x k : Int) =
      ((2^k : Nat) : Int) * ((y : Int) - (x : Int)) -
        (p : Int) * (Cw (bits t x k) : Int)
```

### L303　`RumorH1.Dyadic.mid_pair_int`

[公开 theorem](../全库检索.html#X6ba916158202:303)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mid_pair_int {p h r : Nat} {j : Int} {Cr : Nat}
    (hp : 0 < p) (hpr : (p : Int) * ((2^r : Nat) : Int) = ((2^h : Nat) : Int))
    (hCr : (Cr : Int) < ((2^r : Nat) : Int))
    (hlo : -((2^h : Nat) : Int) <
      (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)))
    (hhi : (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)) <
      ((2^h : Nat) : Int)) :
    j = 0 ∨ j = 1
```

### L344　`RumorH1.Dyadic.int_mul_eq_zero_bounds`

[公开 theorem](../全库检索.html#X6ba916158202:344)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem int_mul_eq_zero_bounds {B K : Int} {C : Nat}
    (hB : 0 < B) (hC : (C : Int) < B) (hK : B * K = (C : Int)) :
    K = 0 ∧ (C : Int) = 0
```

### L364　`RumorH1.Dyadic.int_mul_eq_one_bounds`

[公开 theorem](../全库检索.html#X6ba916158202:364)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem int_mul_eq_one_bounds {B K : Int} {C : Nat}
    (hB : 0 < B) (hC : (C : Int) < B) (hK : B * K - (C : Int) = 1) :
    K = 1 ∧ (C : Int) = B - 1
```

### L388　`RumorH1.Dyadic.DyadicTarget`

[公开 def](../全库检索.html#X6ba916158202:388)　随模块编译

```lean
def DyadicTarget : Prop
```

### L398　`RumorH1.Dyadic.dyadic_target`

[公开 theorem](../全库检索.html#X6ba916158202:398)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_target : DyadicTarget
```
