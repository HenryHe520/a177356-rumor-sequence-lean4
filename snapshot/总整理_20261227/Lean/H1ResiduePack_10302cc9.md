# H1ResiduePack　余类容量与区块打包

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X3e81e9c72d3e) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/10302cc9e7e5f29d_H1ResiduePack.log)

本次归组为 压缩包版本。8 条公开定理，13 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `10302cc9e7e5f29d`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ExitSieve · a68138](H1ExitSieve_a681381d.md)

**直接引用本版**　[H1FirstHit · 3b4d5b](H1FirstHit_3b4d5b6d.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ResiduePack · cb0958](H1ResiduePack_cb09588d.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1ResiduePack.lean](../全库检索.html#X28859765d958)
- [历史存档/归档包/A177356_H1_density.zip!/H1ResiduePack.lean](../全库检索.html#Xc9d65f1e4f39)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ResiduePack.lean](../全库检索.html#X2e7702e2e8ad)
- [历史存档/归档包/H1_331_Lean.zip!/H1ResiduePack.lean](../全库检索.html#X3e81e9c72d3e)
- [历史存档/归档包/H1_351_Lean.zip!/H1ResiduePack.lean](../全库检索.html#X3d917f28dc67)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ResiduePack.lean](../全库检索.html#Xc55c5a4e80c0)

## 声明顺序与原签名


### L15　`RumorH1.ResiduePack.height`

[公开 def](../全库检索.html#X3e81e9c72d3e:15)　随模块编译

```lean
def height : Nat → Nat
```

### L19　`RumorH1.ResiduePack.slots`

[公开 def](../全库检索.html#X3e81e9c72d3e:19)　随模块编译

```lean
def slots (A : Nat) : Nat → Nat
```

### L23　`RumorH1.ResiduePack.code`

[公开 def](../全库检索.html#X3e81e9c72d3e:23)　随模块编译

```lean
def code (A x : Nat) : Nat → Nat
```

### L29　`RumorH1.ResiduePack.digit_binary_pack`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:29)　公理依赖为 propext

```lean
private theorem digit_binary_pack (A x n : Nat) :
    digit A x n = 0 ∨ digit A x n = 1
```

### L36　`RumorH1.ResiduePack.digit_le_one_pack`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:36)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_le_one_pack (A x n : Nat) : digit A x n ≤ 1
```

### L39　`RumorH1.ResiduePack.run_step_sum`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:39)　公理依赖为 propext, Quot.sound

```lean
private theorem run_step_sum {A x i : Nat} (hx : x ≤ A) :
    2 * run A x i = run A x (i + 1) + digit A x i * (A + i + 1)
```

### L53　`RumorH1.ResiduePack.int_dvd_of_nat_mod_eq`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:53)　公理依赖为 propext

```lean
private theorem int_dvd_of_nat_mod_eq {a b p : Nat} (h : a % p = b % p) :
    ((p : Nat) : Int) ∣ ((a : Int) - (b : Int))
```

### L61　`RumorH1.ResiduePack.nat_mod_eq_of_int_dvd`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:61)　公理依赖为 propext

```lean
private theorem nat_mod_eq_of_int_dvd {a b p : Nat} (_hp : 0 < p)
    (hd : ((p : Nat) : Int) ∣ ((a : Int) - (b : Int))) :
    a % p = b % p
```

### L71　`RumorH1.ResiduePack.code_lt`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:71)　公理依赖为 propext, Quot.sound

```lean
theorem code_lt (A x n : Nat) : code A x n < slots A n
```

### L81　`RumorH1.ResiduePack.code_mod`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:81)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem code_mod {A x y n : Nat} (hx : x ≤ A) (hy : y ≤ A)
    (he : code A x n = code A y n) :
    run A x n % (2^n) = run A y n % (2^n)
```

### L154　`RumorH1.ResiduePack.slots_step_le`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:154)　公理依赖为 propext, Quot.sound

```lean
private theorem slots_step_le (A n : Nat) :
    slots A (n + 1) ≤ 2 * slots A n
```

### L161　`RumorH1.ResiduePack.slots_run_le`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:161)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem slots_run_le (A n d : Nat) :
    slots A (n + d) ≤ 2^d * slots A n
```

### L177　`RumorH1.ResiduePack.slots_growth`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:177)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slots_growth (A n m : Nat) (hnm : n ≤ m) :
    slots A m ≤ 2^(m - n) * slots A n
```

### L184　`RumorH1.ResiduePack.slots_step_eq_of_dvd`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:184)　公理依赖为 propext

```lean
private theorem slots_step_eq_of_dvd {A n : Nat}
    (hdiv : 2 ^ (n + 1) ∣ A + (n + 1)) :
    slots A (n + 1) = slots A n
```

### L189　`RumorH1.ResiduePack.pow_two_mono`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:189)　公理依赖为 propext

```lean
private theorem pow_two_mono {d h : Nat} (hdh : d ≤ h) :
    2^d ∣ 2^h
```

### L192　`RumorH1.ResiduePack.slots_height`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:192)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slots_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * slots A (height k) ≤ 2^(height k)
```

### L261　`RumorH1.ResiduePack.capacity`

[公开 def](../全库检索.html#X3e81e9c72d3e:261)　随模块编译

```lean
def capacity (A h : Nat) : Nat
```

### L264　`RumorH1.ResiduePack.label`

[公开 def](../全库检索.html#X3e81e9c72d3e:264)　随模块编译

```lean
def label (A h t x : Nat) : Nat
```

### L268　`RumorH1.ResiduePack.posAt_eq_run_at`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:268)　公理依赖为 propext, Quot.sound

```lean
private theorem posAt_eq_run_at {A t x : Nat} (ht : t ≤ A) (h : Nat) :
    posAt (A + h) t x = run A (posAt A t x) h
```

### L276　`RumorH1.ResiduePack.posAt_le`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:276)　公理依赖为 propext, Quot.sound

```lean
private theorem posAt_le (A t x : Nat) (hxt : x ≤ t) (ht : t ≤ A) :
    posAt A t x ≤ A
```

### L282　`RumorH1.ResiduePack.label_div_eq`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:282)　公理依赖为 propext, Quot.sound

```lean
private theorem label_div_eq {A h t x : Nat} (_hh : 1 ≤ h) :
    label A h t x / slots A h = posAt (A + h) t x / 2^h
```

### L298　`RumorH1.ResiduePack.label_lt`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:298)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem label_lt {A h t x : Nat} (hh : 1 ≤ h)
    (ha : 2^h ∣ A + h) (ht : t ≤ A) (_hk : Kept t x) :
    label A h t x < capacity A h
```

### L337　`RumorH1.ResiduePack.label_inj`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:337)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem label_inj {A h t x u y : Nat} (hh : 1 ≤ h)
    (ht : t ≤ A) (hu : u ≤ A) (ht' : A+h ≤ 2*t) (hu' : A+h ≤ 2*u)
    (hx : Kept t x) (hy : Kept u y)
    (he : label A h t x = label A h u y) :
    t = u ∧ x = y
```

### L421　`RumorH1.ResiduePack.capacity_height`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:421)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem capacity_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * capacity A (height k) ≤ A + height k
```

### L449　`RumorH1.ResiduePack.height_pos`

[私有 theorem](../全库检索.html#X3e81e9c72d3e:449)　公理依赖为 propext, Quot.sound

```lean
private theorem height_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ height k
```

### L457　`RumorH1.ResiduePack.block_pack`

[公开 theorem](../全库检索.html#X3e81e9c72d3e:457)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem block_pack {k N : Nat} (hk : 1 ≤ k) (hn : 3*2^(height k) ≤ N) :
    ∃ (M : Nat) (f : Nat → Nat → Nat), 2^k * M ≤ 5*N ∧
      (∀ t x, N ≤ t → t < 2*N → Kept t x → f t x < M) ∧
      (∀ t x u y, N ≤ t → t < 2*N → N ≤ u → u < 2*N →
        Kept t x → Kept u y → f t x = f u y → t = u ∧ x = y)
```
