# DirectedSeam　二次幂接缝两方向的靠边见证

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5ad181240c44) · [源码文件](../../研究资料/全局研究/DirectedSeam.lean) · [原始审计输出](../核查/Lean日志/f36e02e1c474e929_DirectedSeam.log)

本次归组为 全局。24 条公开定理，0 条私有定理，另有 15 条定义、类型或例子。复编通过，警告数 0。

版本键 `f36e02e1c474e929`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/DirectedSeam.lean](../全库检索.html#X5ad181240c44)

## 声明顺序与原签名


### L7　`DirectedSeam.Path`

[公开 structure](../全库检索.html#X5ad181240c44:7)　随模块编译

```lean
structure Path (S : Nat) (x b : Nat → Nat) : Prop
```

### L12　`DirectedSeam.readBits`

[公开 def](../全库检索.html#X5ad181240c44:12)　随模块编译

```lean
def readBits (b : Nat → Nat) (i : Nat) : Nat → Nat
```

### L18　`DirectedSeam.shift`

[公开 theorem](../全库检索.html#X5ad181240c44:18)　公理依赖为 propext, Quot.sound

```lean
theorem shift (b : Nat → Nat) (i k : Nat) :
    2*readBits b i k + b (i+k) =
      readBits b (i+1) k + 2^k*b i
```

### L28　`DirectedSeam.inv`

[公开 def](../全库检索.html#X5ad181240c44:28)　随模块编译

```lean
def inv (x : Nat → Nat) (S : Nat) (i : Nat)
```

### L29　`DirectedSeam.flip`

[公开 def](../全库检索.html#X5ad181240c44:29)　随模块编译

```lean
def flip (b : Nat → Nat) (i : Nat)
```

### L31　`DirectedSeam.mirror`

[公开 theorem](../全库检索.html#X5ad181240c44:31)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror (p : Path S x b) : Path S (inv x S) (flip b)
```

### L49　`DirectedSeam.sumWords`

[公开 theorem](../全库检索.html#X5ad181240c44:49)　公理依赖为 propext, Quot.sound

```lean
theorem sumWords (p : Path S x b) (i j : Nat) :
    readBits b i j + readBits (flip b) i j + 1 = 2^j
```

### L59　`DirectedSeam.lower`

[公开 theorem](../全库检索.html#X5ad181240c44:59)　公理依赖为 propext, Quot.sound

```lean
theorem lower (p : Path S x b) (i M : Nat) (hi : M ≤ S+i+1) (j : Nat) :
    M * readBits b i j + x (i+j) ≤ 2^j * x i
```

### L71　`DirectedSeam.positive`

[公开 theorem](../全库检索.html#X5ad181240c44:71)　公理依赖为 propext, Quot.sound

```lean
theorem positive (p : Path S x b) (i k : Nat) (hi : 2^k ≤ S+i+1) :
    readBits b i k < x i
```

### L81　`DirectedSeam.rangeOK`

[公开 def](../全库检索.html#X5ad181240c44:81)　随模块编译

```lean
def rangeOK (L i e : Nat) : Prop
```

### L84　`DirectedSeam.carry`

[公开 def](../全库检索.html#X5ad181240c44:84)　随模块编译

```lean
def carry (k L : Nat) (x b : Nat → Nat) (i e : Nat) : Prop
```

### L87　`DirectedSeam.nextEq`

[公开 theorem](../全库检索.html#X5ad181240c44:87)　公理依赖为 propext, Quot.sound

```lean
theorem nextEq (p : Path S x b) (hp : S+L=2^k) (i : Nat) :
    2*x i + L*b i + readBits b (i+1) k =
      x (i+1) + (i+1)*b i + 2*readBits b i k + b (i+k)
```

### L96　`DirectedSeam.bounded`

[公开 theorem](../全库检索.html#X5ad181240c44:96)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bounded (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L) (i : Nat) :
    ∃ e, carry k L x b i e ∧ rangeOK L i e
```

### L133　`DirectedSeam.Filter`

[公开 abbrev](../全库检索.html#X5ad181240c44:133)　随模块编译

```lean
abbrev Filter
```

### L135　`DirectedSeam.fits`

[公开 def](../全库检索.html#X5ad181240c44:135)　随模块编译

```lean
def fits (ok : Filter) (u : Nat → Nat) : Nat → Nat → Nat → Prop
```

### L139　`DirectedSeam.test`

[公开 def](../全库检索.html#X5ad181240c44:139)　随模块编译

```lean
def test (ok : Filter) (L : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
```

### L153　`DirectedSeam.check`

[公开 def](../全库检索.html#X5ad181240c44:153)　随模块编译

```lean
def check (ok : Filter) (L n : Nat) : Bool
```

### L156　`DirectedSeam.far`

[公开 def](../全库检索.html#X5ad181240c44:156)　随模块编译

```lean
def far (b : Nat → Nat) (k i : Nat)
```

### L158　`DirectedSeam.trace`

[公开 theorem](../全库检索.html#X5ad181240c44:158)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem trace (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L)
    (ok : Filter) (n i e a d : Nat) (he : carry k L x b i e)
    (ha : fits ok b n i a) (hd : fits ok (far b k) n i d) :
    test ok L n i e a d = true
```

### L193　`DirectedSeam.reject`

[公开 theorem](../全库检索.html#X5ad181240c44:193)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem reject (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L)
    {ok : Filter} {n : Nat} (empty : check ok L n = false)
    (ha : fits ok b n 0 0) (hd : fits ok (far b k) n 0 0) : False
```

### L206　`DirectedSeam.lexAux`

[公开 def](../全库检索.html#X5ad181240c44:206)　随模块编译

```lean
def lexAux (a : Nat) : Nat → Nat → Bool
```

### L210　`DirectedSeam.lexFilter`

[公开 def](../全库检索.html#X5ad181240c44:210)　随模块编译

```lean
def lexFilter (h c : Nat) : Filter
```

### L213　`DirectedSeam.isoFilter`

[公开 def](../全库检索.html#X5ad181240c44:213)　随模块编译

```lean
def isoFilter (c : Nat) : Filter
```

### L219　`DirectedSeam.lexSmall`

[公开 theorem](../全库检索.html#X5ad181240c44:219)　无公理依赖

```lean
theorem lexSmall : check (lexFilter 10 367) 2 21 = false
```

### L223　`DirectedSeam.lexFull`

[公开 theorem](../全库检索.html#X5ad181240c44:223)　无公理依赖

```lean
theorem lexFull : check (lexFilter 29 192411579) 2 37 = false
```

### L227　`DirectedSeam.isoZero`

[公开 theorem](../全库检索.html#X5ad181240c44:227)　无公理依赖

```lean
theorem isoZero : check (isoFilter 0) 7 19 = false
```

### L231　`DirectedSeam.isoOne`

[公开 theorem](../全库检索.html#X5ad181240c44:231)　无公理依赖

```lean
theorem isoOne : check (isoFilter 15) 7 19 = false
```

### L233　`DirectedSeam.physicalLex`

[公开 theorem](../全库检索.html#X5ad181240c44:233)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem physicalLex (p : Path S x b) (hp : S+2=2^k)
    (ha : fits (lexFilter 29 192411579) b 37 0 0)
    (hd : fits (lexFilter 29 192411579) (far b k) 37 0 0) : False
```

### L238　`DirectedSeam.physicalZero`

[公开 theorem](../全库检索.html#X5ad181240c44:238)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem physicalZero (p : Path S x b) (hp : S+7=2^k)
    (ha : fits (isoFilter 0) b 19 0 0) (hd : fits (isoFilter 0) (far b k) 19 0 0) : False
```

### L242　`DirectedSeam.physicalOne`

[公开 theorem](../全库检索.html#X5ad181240c44:242)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem physicalOne (p : Path S x b) (hp : S+7=2^k)
    (ha : fits (isoFilter 15) b 19 0 0) (hd : fits (isoFilter 15) (far b k) 19 0 0) : False
```

### L261　`DirectedSeam.upperDigit`

[公开 theorem](../全库检索.html#X5ad181240c44:261)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem upperDigit (p : Path S x b) (i j : Nat) :
    2^j*x i < (S+i)*(readBits b i j + 1) + 2^j*2
```

### L276　`DirectedSeam.cut`

[公开 theorem](../全库检索.html#X5ad181240c44:276)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cut (p : Path S x b) (i h c j : Nat) (hj : j ≤ h)
    (hbig : c*(S+i)+2^h*2 ≤ 2^h*x i) :
    c / 2^(h-j) ≤ readBits b i j
```

### L290　`DirectedSeam.splitWord`

[公开 theorem](../全库检索.html#X5ad181240c44:290)　公理依赖为 propext, Quot.sound

```lean
theorem splitWord (b : Nat → Nat) (i a t : Nat) :
    readBits b i (a+t) = readBits b (i+a) t + 2^t * readBits b i a
```

### L299　`DirectedSeam.tailWord`

[公开 theorem](../全库检索.html#X5ad181240c44:299)　公理依赖为 propext, Quot.sound

```lean
theorem tailWord (p : Path S x b) (u : Nat → Nat) (d n t : Nat)
    (eq : ∀ l, u l = b (l+d)) (ht : t ≤ n) :
    readBits u 0 n % 2^t = readBits b (n-t+d) t
```

### L313　`DirectedSeam.allSuffix`

[公开 theorem](../全库检索.html#X5ad181240c44:313)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allSuffix (p : Path S x b) (u : Nat → Nat) (d n h c : Nat)
    (eq : ∀ l, u l = b (l+d))
    (big : ∀ i < n, c*(S+(i+d))+2^h*2 ≤ 2^h*x (i+d))
    (t : Nat) (hn : t ≤ n) (hh : t ≤ h) :
    lexAux (readBits u 0 n) t (c/2^(h-t)) = true
```

### L329　`DirectedSeam.fitsBig`

[公开 theorem](../全库检索.html#X5ad181240c44:329)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem fitsBig (p : Path S x b) (u : Nat → Nat) (d h c : Nat)
    (eq : ∀ l, u l = b (l+d)) (n i : Nat)
    (big : ∀ a < i+n, c*(S+(a+d))+2^h*2 ≤ 2^h*x (a+d)) :
    fits (lexFilter h c) u n i (readBits u 0 i)
```

### L342　`DirectedSeam.low`

[公开 def](../全库检索.html#X5ad181240c44:342)　随模块编译

```lean
def low (S : Nat) (x : Nat → Nat) (i : Nat) : Prop
```

### L345　`DirectedSeam.directed`

[公开 theorem](../全库检索.html#X5ad181240c44:345)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem directed (p : Path S x b) (hp : S+2=2^k) :
    ∃ i < 37, low S x i ∨ low S x (i+k)
```

### L358　`DirectedSeam.both`

[公开 theorem](../全库检索.html#X5ad181240c44:358)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem both (p : Path S x b) (hp : S+2=2^k) :
    (∃ i < 37, low S x i ∨ low S x (i+k)) ∧
    (∃ i < 37, low S (inv x S) i ∨ low S (inv x S) (i+k))
```
