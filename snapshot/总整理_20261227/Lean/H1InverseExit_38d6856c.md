# H1InverseExit　已知形状下的反向重构

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5db9ee79b673) · [源码文件](../../release_bundle/lean/H1InverseExit.lean) · [原始审计输出](../核查/Lean日志/38d6856c64496c58_H1InverseExit.log)

本次归组为 发布。5 条公开定理，11 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `38d6856c64496c58`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ExitTransition · ef4d78](H1ExitTransition_ef4d78ac.md)

**直接引用本版**　[H1ExitGraph · 86a552](H1ExitGraph_86a5523f.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1InverseExit · b769d6](H1InverseExit_b769d647.md)

## 版本出处

- [release_bundle/lean/H1InverseExit.lean](../全库检索.html#X5db9ee79b673)

## 声明顺序与原签名


### L13　`RumorH1.InverseExit.weight`

[公开 def](../全库检索.html#X5db9ee79b673:13)　随模块编译

```lean
def weight (t : Nat) (q : Nat → Nat) : Nat → Nat
```

### L17　`RumorH1.InverseExit.Covered`

[公开 def](../全库检索.html#X5db9ee79b673:17)　随模块编译

```lean
def Covered (q : Nat → Nat) (D s : Nat) : Prop
```

### L22　`RumorH1.InverseExit.Realizes`

[公开 def](../全库检索.html#X5db9ee79b673:22)　随模块编译

```lean
def Realizes (t D z : Nat) (q : Nat → Nat) (x : Nat) : Prop
```

### L26　`RumorH1.InverseExit.run_digit_step`

[私有 theorem](../全库检索.html#X5db9ee79b673:26)　公理依赖为 propext, Quot.sound

```lean
private theorem run_digit_step {t x i : Nat} (hx : x ≤ t) :
    run t x (i + 1) = 2 * run t x i - digit t x i * (t + i + 1)
```

### L34　`RumorH1.InverseExit.run_digit_step_int`

[私有 theorem](../全库检索.html#X5db9ee79b673:34)　公理依赖为 propext, Quot.sound

```lean
private theorem run_digit_step_int {t x i : Nat} (hx : x ≤ t) :
    (run t x (i + 1) : Int) =
      2 * (run t x i : Int) -
        (digit t x i : Int) * ((t + i + 1 : Nat) : Int)
```

### L49　`RumorH1.InverseExit.realizes_eq`

[公开 theorem](../全库检索.html#X5db9ee79b673:49)　公理依赖为 propext, Quot.sound

```lean
theorem realizes_eq {t D z x : Nat} {q : Nat → Nat}
    (h : Realizes t D z q x) :
    2^D * x = z + weight t q D
```

### L86　`RumorH1.InverseExit.realizes_weight`

[私有 theorem](../全库检索.html#X5db9ee79b673:86)　公理依赖为 propext, Quot.sound

```lean
private theorem realizes_weight {t D z x : Nat} {q : Nat → Nat}
    (h : Realizes t D z q x) {n : Nat} (hn : n ≤ D) :
    2^n * x = run t x n + weight t q n
```

### L118　`RumorH1.InverseExit.weight_step_ge`

[私有 theorem](../全库检索.html#X5db9ee79b673:118)　公理依赖为 propext, Quot.sound

```lean
private theorem weight_step_ge (t : Nat) (q : Nat → Nat) (n : Nat) :
    2 * weight t q n ≤ weight t q (n + 1)
```

### L123　`RumorH1.InverseExit.weight_ge_pow`

[私有 theorem](../全库检索.html#X5db9ee79b673:123)　公理依赖为 propext, Quot.sound

```lean
private theorem weight_ge_pow (t : Nat) (q : Nat → Nat) :
    ∀ n d, 2^d * weight t q n ≤ weight t q (n + d)
```

### L141　`RumorH1.InverseExit.quotient_bit_eq`

[私有 theorem](../全库检索.html#X5db9ee79b673:141)　公理依赖为 propext, Quot.sound

```lean
private theorem quotient_bit_eq {t n v vnext qv : Nat}
    (hvn : vnext < t + n + 1) (hq : qv ≤ 1)
    (hrec : 2 * v = vnext + qv * (t + n + 1)) :
    qv = bit (t + n) v
```

### L155　`RumorH1.InverseExit.exists_maximal_le`

[私有 theorem](../全库检索.html#X5db9ee79b673:155)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_maximal_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, k < t → t ≤ M → ¬ P t
```

### L182　`RumorH1.InverseExit.realizes_necessary`

[私有 theorem](../全库检索.html#X5db9ee79b673:182)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem realizes_necessary {t D z s : Nat} {q : Nat → Nat}
    (hs1 : 1 ≤ s) (hsD : s ≤ D)
    (h : ∃ x, Realizes t D z q x) :
    2^D ∣ (z + weight t q D) ∧
      z + weight t q D < 2^(D-s) * (t+s+weight t q s)
```

### L202　`RumorH1.InverseExit.criterion_sufficient`

[私有 theorem](../全库检索.html#X5db9ee79b673:202)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem criterion_sufficient {t D z s : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t + D) z) (htail : q (D + 1) = q D)
    (hc : Covered q D s)
    (hdiv : 2^D ∣ z + weight t q D)
    (hbound : z + weight t q D < 2^(D-s) * (t+s+weight t q s)) :
    ∃ x, Realizes t D z q x
```

### L459　`RumorH1.InverseExit.one_check_iff`

[公开 theorem](../全库检索.html#X5db9ee79b673:459)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem one_check_iff {t D z s : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t+D) z) (htail : q (D+1) = q D)
    (hc : Covered q D s) :
    (∃ x, Realizes t D z q x) ↔
    2^D ∣ (z + weight t q D) ∧
    z + weight t q D < 2^(D-s) * (t+s+weight t q s)
```

### L473　`RumorH1.InverseExit.changeBit`

[公开 def](../全库检索.html#X5db9ee79b673:473)　随模块编译

```lean
def changeBit (q : Nat → Nat) (n : Nat) : Nat
```

### L476　`RumorH1.InverseExit.changeBit_eq_zero_iff`

[私有 theorem](../全库检索.html#X5db9ee79b673:476)　公理依赖为 propext

```lean
private theorem changeBit_eq_zero_iff (q : Nat → Nat) (n : Nat) :
    changeBit q n = 0 ↔ q n = q (n + 1)
```

### L483　`RumorH1.InverseExit.QShape`

[公开 def](../全库检索.html#X5db9ee79b673:483)　随模块编译

```lean
def QShape (q : Nat → Nat) (D a m k : Nat) : Prop
```

### L492　`RumorH1.InverseExit.covered_of_shape`

[公开 theorem](../全库检索.html#X5db9ee79b673:492)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem covered_of_shape {q : Nat → Nat} {D a m k : Nat}
    (hshape : QShape q D a m k) (htail : q D = q (D + 1)) :
    Covered q D (1 + a)
```

### L590　`RumorH1.InverseExit.one_check_iff_of_shape`

[公开 theorem](../全库检索.html#X5db9ee79b673:590)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem one_check_iff_of_shape {t D z a m k : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t+D) z) (htail : q (D+1) = q D)
    (hshape : QShape q D a m k) :
    (∃ x, Realizes t D z q x) ↔
    2^D ∣ (z + weight t q D) ∧
    z + weight t q D < 2^(D-a-1) * (t+(a+1)+weight t q (a+1))
```

### L612　`RumorH1.InverseExit.flip_digit_shift`

[私有 theorem](../全库检索.html#X5db9ee79b673:612)　公理依赖为 propext, Quot.sound

```lean
private theorem flip_digit_shift (u x i n : Nat) :
    ExitTransition.flip u x (i + n) =
      changeBit (fun k => digit u x (i + k)) n
```

### L619　`RumorH1.InverseExit.qshape_of_shape`

[公开 theorem](../全库检索.html#X5db9ee79b673:619)　公理依赖为 propext, Quot.sound

```lean
theorem qshape_of_shape {u x i j a m k : Nat}
    (h : Shape u x i j a m k) :
    QShape (fun n => digit u x (i + n)) (j - i) a m k
```
