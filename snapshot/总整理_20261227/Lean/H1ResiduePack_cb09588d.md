# H1ResiduePack　余类容量与区块打包

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xcaff6cca1e80) · [源码文件](../../release_bundle/lean/H1ResiduePack.lean) · [原始审计输出](../核查/Lean日志/cb09588da9b369bf_H1ResiduePack.log)

本次归组为 发布。8 条公开定理，13 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `cb09588da9b369bf`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ExitSieve · 798be3](H1ExitSieve_798be397.md)

**直接引用本版**　[H1FirstHit · 3931d0](H1FirstHit_3931d067.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1ResiduePack · 10302c](H1ResiduePack_10302cc9.md)

## 版本出处

- [release_bundle/lean/H1ResiduePack.lean](../全库检索.html#Xcaff6cca1e80)

## 声明顺序与原签名


### L15　`RumorH1.ResiduePack.height`

[公开 def](../全库检索.html#Xcaff6cca1e80:15)　随模块编译

```lean
def height : Nat → Nat
```

### L19　`RumorH1.ResiduePack.slots`

[公开 def](../全库检索.html#Xcaff6cca1e80:19)　随模块编译

```lean
def slots (A : Nat) : Nat → Nat
```

### L23　`RumorH1.ResiduePack.code`

[公开 def](../全库检索.html#Xcaff6cca1e80:23)　随模块编译

```lean
def code (A x : Nat) : Nat → Nat
```

### L29　`RumorH1.ResiduePack.digit_binary_pack`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:29)　公理依赖为 propext

```lean
private theorem digit_binary_pack (A x n : Nat) :
    digit A x n = 0 ∨ digit A x n = 1
```

### L36　`RumorH1.ResiduePack.digit_le_one_pack`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:36)　公理依赖为 propext, Quot.sound

```lean
private theorem digit_le_one_pack (A x n : Nat) : digit A x n ≤ 1
```

### L39　`RumorH1.ResiduePack.run_step_sum`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:39)　公理依赖为 propext, Quot.sound

```lean
private theorem run_step_sum {A x i : Nat} (hx : x ≤ A) :
    2 * run A x i = run A x (i + 1) + digit A x i * (A + i + 1)
```

### L53　`RumorH1.ResiduePack.int_dvd_of_nat_mod_eq`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:53)　公理依赖为 propext

```lean
private theorem int_dvd_of_nat_mod_eq {a b p : Nat} (h : a % p = b % p) :
    ((p : Nat) : Int) ∣ ((a : Int) - (b : Int))
```

### L61　`RumorH1.ResiduePack.nat_mod_eq_of_int_dvd`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:61)　公理依赖为 propext

```lean
private theorem nat_mod_eq_of_int_dvd {a b p : Nat} (_hp : 0 < p)
    (hd : ((p : Nat) : Int) ∣ ((a : Int) - (b : Int))) :
    a % p = b % p
```

### L71　`RumorH1.ResiduePack.code_lt`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:71)　公理依赖为 propext, Quot.sound

```lean
theorem code_lt (A x n : Nat) : code A x n < slots A n
```

### L81　`RumorH1.ResiduePack.code_mod`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:81)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem code_mod {A x y n : Nat} (hx : x ≤ A) (hy : y ≤ A)
    (he : code A x n = code A y n) :
    run A x n % (2^n) = run A y n % (2^n)
```

### L154　`RumorH1.ResiduePack.slots_step_le`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:154)　公理依赖为 propext, Quot.sound

```lean
private theorem slots_step_le (A n : Nat) :
    slots A (n + 1) ≤ 2 * slots A n
```

### L161　`RumorH1.ResiduePack.slots_run_le`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:161)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem slots_run_le (A n d : Nat) :
    slots A (n + d) ≤ 2^d * slots A n
```

### L177　`RumorH1.ResiduePack.slots_growth`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:177)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slots_growth (A n m : Nat) (hnm : n ≤ m) :
    slots A m ≤ 2^(m - n) * slots A n
```

### L184　`RumorH1.ResiduePack.slots_step_eq_of_dvd`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:184)　公理依赖为 propext

```lean
private theorem slots_step_eq_of_dvd {A n : Nat}
    (hdiv : 2 ^ (n + 1) ∣ A + (n + 1)) :
    slots A (n + 1) = slots A n
```

### L189　`RumorH1.ResiduePack.pow_two_mono`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:189)　公理依赖为 propext

```lean
private theorem pow_two_mono {d h : Nat} (hdh : d ≤ h) :
    2^d ∣ 2^h
```

### L192　`RumorH1.ResiduePack.slots_height`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:192)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slots_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * slots A (height k) ≤ 2^(height k)
```

### L261　`RumorH1.ResiduePack.capacity`

[公开 def](../全库检索.html#Xcaff6cca1e80:261)　随模块编译

```lean
def capacity (A h : Nat) : Nat
```

### L264　`RumorH1.ResiduePack.label`

[公开 def](../全库检索.html#Xcaff6cca1e80:264)　随模块编译

```lean
def label (A h t x : Nat) : Nat
```

### L268　`RumorH1.ResiduePack.posAt_eq_run_at`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:268)　公理依赖为 propext, Quot.sound

```lean
private theorem posAt_eq_run_at {A t x : Nat} (ht : t ≤ A) (h : Nat) :
    posAt (A + h) t x = run A (posAt A t x) h
```

### L276　`RumorH1.ResiduePack.posAt_le`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:276)　公理依赖为 propext, Quot.sound

```lean
private theorem posAt_le (A t x : Nat) (hxt : x ≤ t) (ht : t ≤ A) :
    posAt A t x ≤ A
```

### L282　`RumorH1.ResiduePack.label_div_eq`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:282)　公理依赖为 propext, Quot.sound

```lean
private theorem label_div_eq {A h t x : Nat} (_hh : 1 ≤ h) :
    label A h t x / slots A h = posAt (A + h) t x / 2^h
```

### L298　`RumorH1.ResiduePack.label_lt`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:298)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem label_lt {A h t x : Nat} (hh : 1 ≤ h)
    (ha : 2^h ∣ A + h) (ht : t ≤ A) (_hk : Kept t x) :
    label A h t x < capacity A h
```

### L337　`RumorH1.ResiduePack.label_inj`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:337)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem label_inj {A h t x u y : Nat} (hh : 1 ≤ h)
    (ht : t ≤ A) (hu : u ≤ A) (ht' : A+h ≤ 2*t) (hu' : A+h ≤ 2*u)
    (hx : Kept t x) (hy : Kept u y)
    (he : label A h t x = label A h u y) :
    t = u ∧ x = y
```

### L421　`RumorH1.ResiduePack.capacity_height`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:421)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem capacity_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * capacity A (height k) ≤ A + height k
```

### L449　`RumorH1.ResiduePack.height_pos`

[私有 theorem](../全库检索.html#Xcaff6cca1e80:449)　公理依赖为 propext, Quot.sound

```lean
private theorem height_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ height k
```

### L457　`RumorH1.ResiduePack.block_pack`

[公开 theorem](../全库检索.html#Xcaff6cca1e80:457)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem block_pack {k N : Nat} (hk : 1 ≤ k) (hn : 3*2^(height k) ≤ N) :
    ∃ (M : Nat) (f : Nat → Nat → Nat), 2^k * M ≤ 5*N ∧
      (∀ t x, N ≤ t → t < 2*N → Kept t x → f t x < M) ∧
      (∀ t x u y, N ≤ t → t < 2*N → N ≤ u → u < 2*N →
        Kept t x → Kept u y → f t x = f u y → t = u ∧ x = y)
```
