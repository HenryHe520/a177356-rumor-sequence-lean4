# H1Squarefree　周期参照分母、平方自由分母与三分之一

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X721d0812af34) · [源码文件](../../release_bundle/lean/H1Squarefree.lean) · [原始审计输出](../核查/Lean日志/5cbd42434459796b_H1Squarefree.log)

本次归组为 发布。24 条公开定理，13 条私有定理，另有 10 条定义、类型或例子。复编通过，警告数 0。

版本键 `5cbd42434459796b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SecondDiff · 081790](H1SecondDiff_081790b0.md)

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · 6de182](Audit_6de182ff.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Squarefree.lean](../全库检索.html#X721d0812af34)

## 声明顺序与原签名


### L15　`RumorH1.Squarefree.IsPrime`

[公开 def](../全库检索.html#X721d0812af34:15)　随模块编译

```lean
def IsPrime (p : Nat) : Prop
```

### L18　`RumorH1.Squarefree.SquarefreeNat`

[公开 def](../全库检索.html#X721d0812af34:18)　随模块编译

```lean
def SquarefreeNat (Q : Nat) : Prop
```

### L21　`RumorH1.Squarefree.isPrime_two_le`

[公开 theorem](../全库检索.html#X721d0812af34:21)　无公理依赖

```lean
theorem isPrime_two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p
```

### L23　`RumorH1.Squarefree.isPrime_one_lt`

[公开 theorem](../全库检索.html#X721d0812af34:23)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_one_lt {p : Nat} (hp : IsPrime p) : 1 < p
```

### L27　`RumorH1.Squarefree.isPrime_pos`

[公开 theorem](../全库检索.html#X721d0812af34:27)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p
```

### L31　`RumorH1.Squarefree.isPrime_coprime_of_not_dvd`

[公开 theorem](../全库检索.html#X721d0812af34:31)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p)
    (hpa : ¬ p ∣ a) : Nat.Coprime p a
```

### L42　`RumorH1.Squarefree.isPrime_dvd_mul`

[公开 theorem](../全库检索.html#X721d0812af34:42)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b
```

### L48　`RumorH1.Squarefree.isPrime_dvd_pow`

[公开 theorem](../全库检索.html#X721d0812af34:48)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_dvd_pow {p a k : Nat} (hp : IsPrime p)
    (h : p ∣ a ^ k) : p ∣ a
```

### L61　`RumorH1.Squarefree.isPrime_not_dvd_one`

[公开 theorem](../全库检索.html#X721d0812af34:61)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ p ∣ 1
```

### L67　`RumorH1.Squarefree.exists_prime_dvd`

[公开 theorem](../全库检索.html#X721d0812af34:67)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n
```

### L92　`RumorH1.Squarefree.odd_of_dvd_odd`

[公开 theorem](../全库检索.html#X721d0812af34:92)　公理依赖为 propext, Quot.sound

```lean
theorem odd_of_dvd_odd {d m : Nat} (hm : m % 2 = 1) (hd : d ∣ m) :
    d % 2 = 1
```

### L102　`RumorH1.Squarefree.isPrime_ge_three_of_odd`

[公开 theorem](../全库检索.html#X721d0812af34:102)　公理依赖为 propext, Quot.sound

```lean
theorem isPrime_ge_three_of_odd {p : Nat} (hp : IsPrime p)
    (hodd : p % 2 = 1) : 3 ≤ p
```

### L109　`RumorH1.Squarefree.IsOrder`

[公开 def](../全库检索.html#X721d0812af34:109)　随模块编译

```lean
def IsOrder (B d : Nat) : Prop
```

### L113　`RumorH1.Squarefree.exists_order_of_odd`

[公开 theorem](../全库检索.html#X721d0812af34:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_order_of_odd {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, IsOrder B d
```

### L145　`RumorH1.Squarefree.dvd_pow_sub_one_of_dvd`

[私有 theorem](../全库检索.html#X721d0812af34:145)　公理依赖为 propext, Quot.sound

```lean
private theorem dvd_pow_sub_one_of_dvd {B a q : Nat} (hB : 1 < B)
    (ha1 : 1 ≤ a) (h : B ∣ a - 1) : B ∣ a ^ q - 1
```

### L160　`RumorH1.Squarefree.order_dvd_of_dvd`

[公开 theorem](../全库检索.html#X721d0812af34:160)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem order_dvd_of_dvd {B d p : Nat} (hB : 1 < B)
    (hord : IsOrder B d) (hpdiv : B ∣ 2 ^ p - 1) : d ∣ p
```

### L218　`RumorH1.Squarefree.geom`

[私有 def](../全库检索.html#X721d0812af34:218)　随模块编译

```lean
private def geom (a : Nat) : Nat → Nat
```

### L222　`RumorH1.Squarefree.geom_succ`

[私有 theorem](../全库检索.html#X721d0812af34:222)　无公理依赖

```lean
private theorem geom_succ (a n : Nat) :
    geom a (n + 1) = geom a n * a + 1
```

### L225　`RumorH1.Squarefree.geom_mul_sub`

[私有 theorem](../全库检索.html#X721d0812af34:225)　公理依赖为 propext, Quot.sound

```lean
private theorem geom_mul_sub (a n : Nat) (ha : 1 ≤ a) :
    (a - 1) * geom a n = a ^ n - 1
```

### L244　`RumorH1.Squarefree.geom_mod_one`

[私有 theorem](../全库检索.html#X721d0812af34:244)　公理依赖为 propext

```lean
private theorem geom_mod_one {a p : Nat} (hp : 1 < p) (ha : a % p = 1) :
    ∀ n, geom a n % p = n % p
```

### L254　`RumorH1.Squarefree.mod_eq_one_of_dvd_pred`

[私有 theorem](../全库检索.html#X721d0812af34:254)　公理依赖为 propext, Quot.sound

```lean
private theorem mod_eq_one_of_dvd_pred {a p : Nat} (ha : 1 ≤ a) (hp : 1 < p)
    (h : p ∣ a - 1) : a % p = 1
```

### L261　`RumorH1.Squarefree.prime_dvd_geom`

[公开 theorem](../全库检索.html#X721d0812af34:261)　公理依赖为 propext

```lean
theorem prime_dvd_geom {p a : Nat} (hp : 1 < p) (ha : a % p = 1) :
    p ∣ geom a p
```

### L266　`RumorH1.Squarefree.prime_power_lift`

[公开 theorem](../全库检索.html#X721d0812af34:266)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prime_power_lift {p r : Nat} (hp : IsPrime p) (_hr : 1 ≤ r)
    (hdiv : p ∣ 2 ^ r - 1) :
    ∀ f : Nat, p ^ (f + 1) ∣ 2 ^ (r * p ^ f) - 1
```

### L299　`RumorH1.Squarefree.primeExp`

[私有 def](../全库检索.html#X721d0812af34:299)　随模块编译

```lean
private def primeExp (p : Nat) (m : Nat) : Nat
```

### L305　`RumorH1.Squarefree.cancel_mul_dvd`

[私有 theorem](../全库检索.html#X721d0812af34:305)　公理依赖为 propext

```lean
private theorem cancel_mul_dvd {p a b : Nat} (hp : 0 < p)
    (h : p * a ∣ p * b) : a ∣ b
```

### L312　`RumorH1.Squarefree.primeExp_spec`

[私有 theorem](../全库检索.html#X721d0812af34:312)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem primeExp_spec (p : Nat) :
    ∀ m : Nat, 0 < m → 2 ≤ p →
      p ^ (primeExp p m) ∣ m ∧ ¬ p ^ (primeExp p m + 1) ∣ m
```

### L352　`RumorH1.Squarefree.exists_exponent_lt_prime`

[私有 theorem](../全库检索.html#X721d0812af34:352)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_exponent_lt_prime {ell : Nat} (hell : IsPrime ell) :
    ∀ m : Nat, 1 ≤ m → m % 2 = 1 →
      (∀ p, IsPrime p → p ∣ m → p < ell) →
      ∃ M : Nat, ¬ ell ∣ M ∧ m ∣ 2 ^ M - 1
```

### L471　`RumorH1.Squarefree.exists_largest_prime_dvd`

[私有 theorem](../全库检索.html#X721d0812af34:471)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_largest_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ ell, IsPrime ell ∧ ell ∣ n ∧
      ∀ p, IsPrime p → p ∣ n → p ≤ ell
```

### L543　`RumorH1.Squarefree.exists_largest_prime_power`

[公开 theorem](../全库检索.html#X721d0812af34:543)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exists_largest_prime_power {B : Nat} (hB : 3 ≤ B) :
    ∃ ell e, IsPrime ell ∧ 1 ≤ e ∧ ell ^ e ∣ B ∧ ¬ ell ^ (e + 1) ∣ B ∧
      ∀ p, IsPrime p → p ∣ B → p ≤ ell
```

### L558　`RumorH1.Squarefree.not_pow_dvd_of_order`

[公开 theorem](../全库检索.html#X721d0812af34:558)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem not_pow_dvd_of_order {B ell e d : Nat}
    (hB3 : 3 ≤ B) (hBodd : B % 2 = 1)
    (hell : IsPrime ell) (he : 1 ≤ e)
    (hpow : ell ^ e ∣ B) (hnotpow : ¬ ell ^ (e + 1) ∣ B)
    (hmax : ∀ p, IsPrime p → p ∣ B → p ≤ ell)
    (hord : IsOrder B d) : ¬ ell ^ e ∣ d
```

### L665　`RumorH1.Squarefree.pow_dvd_of_squarefree_mul`

[私有 theorem](../全库检索.html#X721d0812af34:665)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pow_dvd_of_squarefree_mul {p e Q N : Nat} (hp : IsPrime p)
    (he : 1 ≤ e) (hQsq : ¬ p * p ∣ Q) (hdiv : p ^ (e + e) ∣ Q * N) :
    p ^ e ∣ N
```

### L700　`RumorH1.Squarefree.periodic_denom_dvd`

[公开 theorem](../全库检索.html#X721d0812af34:700)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem periodic_denom_dvd {B d v T Q W ell e : Nat} {w : List Nat}
    (hB3 : 3 ≤ B) (hBodd : B % 2 = 1)
    (hell : IsPrime ell) (he : 1 ≤ e)
    (hpow : ell ^ e ∣ B) (hnotpow : ¬ ell ^ (e + 1) ∣ B)
    (hmax : ∀ p, IsPrime p → p ∣ B → p ≤ ell)
    (hdord : IsOrder B d) (_hw_len : w.length = d)
    (hvB : Nat.Coprime v B)
    (_hC : B * Cw w = hval d * v)
    (hQ : SquarefreeNat Q)
    (heq : B * hval d * W = Q * (B * (T * Cw w + Dw w) + d * v)) :
    False
```

### L757　`RumorH1.Squarefree.ScaledSeq`

[公开 def](../全库检索.html#X721d0812af34:757)　随模块编译

```lean
def ScaledSeq (Q u : Nat) (V b : Nat → Nat) : Prop
```

### L761　`RumorH1.Squarefree.Bits01`

[公开 def](../全库检索.html#X721d0812af34:761)　随模块编译

```lean
def Bits01 (w : List Nat) : Prop
```

### L763　`RumorH1.Squarefree.ScaledOrbit`

[公开 def](../全库检索.html#X721d0812af34:763)　随模块编译

```lean
def ScaledOrbit (Q u : Nat) (V b : Nat → Nat) : Prop
```

### L766　`RumorH1.Squarefree.firstBits`

[公开 def](../全库检索.html#X721d0812af34:766)　随模块编译

```lean
def firstBits (b : Nat → Nat) : Nat → List Nat
```

### L770　`RumorH1.Squarefree.scaledSeq_shift`

[私有 theorem](../全库检索.html#X721d0812af34:770)　公理依赖为 propext, Quot.sound

```lean
private theorem scaledSeq_shift {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) :
    ScaledSeq Q (u + 1) (fun j => V (j + 1)) (fun j => b (j + 1))
```

### L778　`RumorH1.Squarefree.firstBits_length`

[公开 theorem](../全库检索.html#X721d0812af34:778)　公理依赖为 propext

```lean
theorem firstBits_length (b : Nat → Nat) : ∀ k, (firstBits b k).length = k
```

### L784　`RumorH1.Squarefree.firstBits_binary`

[公开 theorem](../全库检索.html#X721d0812af34:784)　公理依赖为 propext, Quot.sound

```lean
theorem firstBits_binary {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) : ∀ k, Bits01 (firstBits b k)
```

### L799　`RumorH1.Squarefree.scaled_affine`

[公开 theorem](../全库检索.html#X721d0812af34:799)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem scaled_affine {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) : ∀ p : Nat,
    2 ^ p * V 0 = V p + Q * (u * Cw (firstBits b p) + Dw (firstBits b p))
```

### L824　`RumorH1.Squarefree.ewScaled`

[公开 def](../全库检索.html#X721d0812af34:824)　随模块编译

```lean
def ewScaled (Q : Nat) (w : List Nat) (u W : Nat) : Int
```

### L832　`RumorH1.Squarefree.ewScaled_repeat`

[私有 theorem](../全库检索.html#X721d0812af34:832)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem ewScaled_repeat (Q : Nat) (w : List Nat) (t u W : Nat) :
    (hval w.length : Int) ^ 2 * ewScaled Q (repeatWord w t) u W =
      (hval (t * w.length) : Int) ^ 2 * ewScaled Q w u W
```

### L842　`RumorH1.Squarefree.repeatWord_bits01`

[私有 theorem](../全库检索.html#X721d0812af34:842)　公理依赖为 propext

```lean
private theorem repeatWord_bits01 {w : List Nat} (hw : Bits01 w) :
    ∀ t q, q ∈ repeatWord w t → q = 0 ∨ q = 1
```

### L856　`RumorH1.Squarefree.ewScaled_ne_zero_of_word`

[公开 theorem](../全库检索.html#X721d0812af34:856)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ewScaled_ne_zero_of_word {Q u W : Nat} {w : List Nat}
    (hQ : SquarefreeNat Q) (hbits : Bits01 w) (hlen : 1 ≤ w.length)
    (hW1 : 1 ≤ W) (hWu : W ≤ Q * u) :
    ewScaled Q w u W ≠ 0
```

### L1112　`RumorH1.Squarefree.ew_ne_zero_squarefree`

[公开 theorem](../全库检索.html#X721d0812af34:1112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_ne_zero_squarefree {Q u : Nat} {V b : Nat → Nat}
    (hQ : SquarefreeNat Q) (horb : ScaledOrbit Q u V b)
    {p : Nat} (hp : 1 ≤ p) :
    (hval p : Int) * ((V p : Int) - (V 0 : Int)) -
      (Q : Int) * (p : Int) * (Cw (firstBits b p) : Int) ≠ 0
```

### L1139　`RumorH1.Squarefree.squarefree_three`

[公开 theorem](../全库检索.html#X721d0812af34:1139)　公理依赖为 propext, Quot.sound

```lean
theorem squarefree_three : SquarefreeNat 3
```

### L1149　`RumorH1.Squarefree.ew_ne_zero_one_third`

[公开 theorem](../全库检索.html#X721d0812af34:1149)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ew_ne_zero_one_third {u : Nat} {V b : Nat → Nat}
    (hu : 1 ≤ u) (hseq : ScaledSeq 3 u V b) (hW0 : V 0 = 1)
    {p : Nat} (hp : 1 ≤ p) :
    (hval p : Int) * ((V p : Int) - 1) -
      (3 : Int) * (p : Int) * (Cw (firstBits b p) : Int) ≠ 0
```
