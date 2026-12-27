# BackwardRead　精确反向计数与低位依赖

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa2b7ee87a80b) · [源码文件](../../研究资料/全局研究/BackwardRead.lean) · [原始审计输出](../核查/Lean日志/66f45ba6e339be4e_BackwardRead.log)

本次归组为 全局。16 条公开定理，3 条私有定理，另有 9 条定义、类型或例子。复编通过，警告数 0。

版本键 `66f45ba6e339be4e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/BackwardRead.lean](../全库检索.html#Xa2b7ee87a80b)

## 声明顺序与原签名


### L6　`BackwardRead.product`

[公开 def](../全库检索.html#Xa2b7ee87a80b:6)　随模块编译

```lean
def product (f : Nat → Nat) : Nat → Nat
```

### L10　`BackwardRead.product_mono`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:10)　公理依赖为 propext, Quot.sound

```lean
theorem product_mono {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i ≤ g i) :
    product f k ≤ product g k
```

### L18　`BackwardRead.product_eq`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:18)　公理依赖为 propext, Quot.sound

```lean
theorem product_eq {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    product f k = product g k
```

### L23　`BackwardRead.four_mul`

[私有 theorem](../全库检索.html#Xa2b7ee87a80b:23)　公理依赖为 propext, Quot.sound

```lean
private theorem four_mul (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b)
```

### L37　`BackwardRead.squared`

[私有 theorem](../全库检索.html#Xa2b7ee87a80b:37)　公理依赖为 propext, Quot.sound

```lean
private theorem squared (f g : Nat → Nat) (k : Nat) :
    (2^k * product f k)*(2^k * product g k) ≤
      product (fun i => f i+g i) k * product (fun i => f i+g i) k
```

### L52　`BackwardRead.price`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:52)　公理依赖为 propext, Quot.sound

```lean
theorem price (f g : Nat → Nat) (k : Nat) (h : product f k ≤ product g k) :
    2^k * product f k ≤ product (fun i => f i+g i) k
```

### L59　`BackwardRead.hist`

[公开 def](../全库检索.html#Xa2b7ee87a80b:59)　随模块编译

```lean
def hist : Nat → Nat → Nat → Nat
```

### L65　`BackwardRead.branch`

[公开 def](../全库检索.html#Xa2b7ee87a80b:65)　随模块编译

```lean
def branch (m r b j : Nat)
```

### L68　`BackwardRead.score`

[公开 def](../全库检索.html#Xa2b7ee87a80b:68)　随模块编译

```lean
def score (K m r b : Nat)
```

### L69　`BackwardRead.potential`

[公开 def](../全库检索.html#Xa2b7ee87a80b:69)　随模块编译

```lean
def potential (K m r : Nat)
```

### L70　`BackwardRead.guess`

[公开 def](../全库检索.html#Xa2b7ee87a80b:70)　随模块编译

```lean
def guess (K m r : Nat)
```

### L71　`BackwardRead.miss`

[公开 def](../全库检索.html#Xa2b7ee87a80b:71)　随模块编译

```lean
def miss (K m r b : Nat)
```

### L73　`BackwardRead.hist_step`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:73)　公理依赖为 propext

```lean
theorem hist_step (j m r : Nat) : hist (j+1) m r = branch m r 0 j + branch m r 1 j
```

### L76　`BackwardRead.true_branch`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:76)　公理依赖为 propext, Quot.sound

```lean
theorem true_branch {m x r b : Nat} (he : 2*x=m*b+r) (j : Nat) :
    branch m r b j = hist j (m-1) x
```

### L81　`BackwardRead.hist_bound`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:81)　公理依赖为 propext, Quot.sound

```lean
theorem hist_bound (j m r : Nat) : hist j m r ≤ 2^j
```

### L90　`BackwardRead.branch_sum`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:90)　公理依赖为 propext

```lean
theorem branch_sum (K m r : Nat) :
    product (fun j => branch m r 0 j + branch m r 1 j) K =
    potential K m r * hist K m r
```

### L99　`BackwardRead.score_price`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:99)　公理依赖为 propext, Quot.sound

```lean
theorem score_price {K m r b : Nat} (hb : b ≤ 1) :
    (2^K)^miss K m r b * score K m r b ≤ potential K m r * hist K m r
```

### L121　`BackwardRead.step_price`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:121)　公理依赖为 propext, Quot.sound

```lean
theorem step_price {K m r b x : Nat} (hb : b ≤ 1) (he : 2*x=m*b+r) :
    (2^K)^miss K m r b * potential K (m-1) x ≤ potential K m r * hist K m r
```

### L129　`BackwardRead.Valid`

[公开 def](../全库检索.html#Xa2b7ee87a80b:129)　随模块编译

```lean
def Valid (start : Nat) (z b : Nat → Nat) : Prop
```

### L132　`BackwardRead.positive`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:132)　公理依赖为 propext, Quot.sound

```lean
theorem positive {t : Nat} {z b} (hv : Valid t z b) (m j : Nat) (hj : t+j ≤ m) :
    1 ≤ hist j m (z m)
```

### L147　`BackwardRead.errors`

[公开 def](../全库检索.html#Xa2b7ee87a80b:147)　随模块编译

```lean
def errors (K s : Nat) (z b : Nat → Nat) : Nat → Nat
```

### L151　`BackwardRead.telescope`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:151)　公理依赖为 propext, Quot.sound

```lean
theorem telescope {t : Nat} {z b} (hv : Valid t z b) {s K : Nat} (hs : t ≤ s)
    {M : Nat} {d : Nat} (cap : ∀ m, s < m → m ≤ s+d → hist K m (z m) ≤ M) :
    (2^K)^errors K s z b d * potential K s (z s) ≤
      M^d * potential K (s+d) (z (s+d))
```

### L174　`BackwardRead.mistake_bound`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:174)　公理依赖为 propext, Quot.sound

```lean
theorem mistake_bound {t : Nat} {z b} (hv : Valid t z b) {s K d : Nat}
    (hs : t+K ≤ s) (M : Nat → Nat)
    (cap : ∀ m, s ≤ m → m ≤ s+d → ∀ j, j ≤ K → hist j m (z m) ≤ M j) :
    2^(K*errors K s z b d) ≤ M K ^ d * product M K
```

### L195　`BackwardRead.branch_lift`

[私有 theorem](../全库检索.html#Xa2b7ee87a80b:195)　公理依赖为 propext, Quot.sound

```lean
private theorem branch_lift {j : Nat}
    (ih : ∀ m r a b, j ≤ m →
      hist j (m+2^j*a) (r+2^j*b) = hist j m r)
    (m r a b c : Nat) (hm : j+1 ≤ m) :
    branch (m+2^(j+1)*a) (r+2^(j+1)*b) c j = branch m r c j
```

### L211　`BackwardRead.hist_lift`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:211)　公理依赖为 propext, Quot.sound

```lean
theorem hist_lift (j m r a b : Nat) (hm : j ≤ m) :
    hist j (m+2^j*a) (r+2^j*b) = hist j m r
```

### L218　`BackwardRead.score_lift`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:218)　公理依赖为 propext, Quot.sound

```lean
theorem score_lift (K m r a b c : Nat) (hm : K ≤ m) :
    score K (m+2^K*a) (r+2^K*b) c = score K m r c
```

### L227　`BackwardRead.guess_lift`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:227)　公理依赖为 propext, Quot.sound

```lean
theorem guess_lift (K m r a b : Nat) (hm : K ≤ m) :
    guess K (m+2^K*a) (r+2^K*b) = guess K m r
```

### L232　`BackwardRead.low_only`

[公开 theorem](../全库检索.html#Xa2b7ee87a80b:232)　公理依赖为 propext, Quot.sound

```lean
theorem low_only (K m r : Nat) (hm : K ≤ m) :
    guess K m r = guess K (m%2^K+2^K) (r%2^K)
```
