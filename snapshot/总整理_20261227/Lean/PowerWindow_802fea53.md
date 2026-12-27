# PowerWindow　二次幂窗口的带权回代和成对约束

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6ac5612c25ba) · [源码文件](../../研究资料/全局研究/PowerWindow.lean) · [原始审计输出](../核查/Lean日志/802fea5356fc573e_PowerWindow.log)

本次归组为 全局。13 条公开定理，0 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `802fea5356fc573e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[Seam · 948389](Seam_9483891d.md)

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/PowerWindow.lean](../全库检索.html#X6ac5612c25ba)

## 声明顺序与原签名


### L7　`PowerWindow.code`

[公开 def](../全库检索.html#X6ac5612c25ba:7)　随模块编译

```lean
def code (b : Nat → Nat) : Nat → Nat
```

### L11　`PowerWindow.weight`

[公开 def](../全库检索.html#X6ac5612c25ba:11)　随模块编译

```lean
def weight (b : Nat → Nat) : Nat → Nat
```

### L15　`PowerWindow.Path`

[公开 structure](../全库检索.html#X6ac5612c25ba:15)　随模块编译

```lean
structure Path (M n : Nat) (x b : Nat → Nat) : Prop
```

### L21　`PowerWindow.path_sum`

[公开 theorem](../全库检索.html#X6ac5612c25ba:21)　公理依赖为 propext, Quot.sound

```lean
theorem path_sum {M n} {x b} (p : Path M n x b) (j : Nat) (hj : j ≤ n) :
    2^j * x 0 = M * code b j + weight b j + x j
```

### L32　`PowerWindow.weight_le`

[公开 theorem](../全库检索.html#X6ac5612c25ba:32)　公理依赖为 propext, Quot.sound

```lean
theorem weight_le {M n} {x b} (p : Path M n x b) (j : Nat) (hj : j ≤ n) :
    weight b j + j + 2 ≤ 2^(j+1)
```

### L42　`PowerWindow.readout`

[公开 theorem](../全库检索.html#X6ac5612c25ba:42)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem readout {k M n : Nat} {x b} (hp : M = 2^(k+1)) (hk : k ≤ n)
    (p : Path M n x b) :
    x 0 = 2 * (code b k + 1) ∧ weight b k + x k = M
```

### L63　`PowerWindow.partition_code`

[公开 theorem](../全库检索.html#X6ac5612c25ba:63)　公理依赖为 propext, Quot.sound

```lean
theorem partition_code {b d f : Nat → Nat} (k : Nat)
    (h : ∀ i < k, b i + d i + f i = 1) :
    code b k + code d k + code f k + 1 = 2^k
```

### L74　`PowerWindow.no_three`

[公开 theorem](../全库检索.html#X6ac5612c25ba:74)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_three {k M n : Nat} {x y z b d f} (hp : M = 2^(k+1)) (hk : k ≤ n)
    (p : Path M n x b) (q : Path M n y d) (r : Path M n z f)
    (hs : x 0 + y 0 + z 0 = M+2)
    (h : ∀ i < k, b i + d i + f i = 1) : False
```

### L85　`PowerWindow.weight_pair`

[公开 theorem](../全库检索.html#X6ac5612c25ba:85)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem weight_pair {b d : Nat → Nat} (k : Nat)
    (h : ∀ i < k, b i + d i ≤ 1) :
    weight b k + weight d k + k + 2 = 2^(k+1) ∨
    weight b k + weight d k + 2*k + 2 ≤ 2^(k+1)
```

### L106　`PowerWindow.grow`

[公开 theorem](../全库检索.html#X6ac5612c25ba:106)　公理依赖为 propext, Quot.sound

```lean
theorem grow {M n : Nat} {x y b d} (p : Path M n x b) (q : Path M n y d)
    (h : ∀ i < n, b i + d i ≤ 1) (k l : Nat) (hk : k + l ≤ n)
    (ha : M + k + 2 + k ≤ x k + y k) :
    M + (k+l) + 2 + 2^l * k ≤ x (k+l) + y (k+l)
```

### L122　`PowerWindow.meet_ones`

[公开 theorem](../全库检索.html#X6ac5612c25ba:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem meet_ones {k l M : Nat} {x y b d} (hp : M = 2^(k+1))
    (p : Path M (k+l) x b) (q : Path M (k+l) y d)
    (hl : M + k + l < 2^l * k) :
    x k + y k = M + k + 2 ∨ ∃ i < k+l, b i = 1 ∧ d i = 1
```

### L144　`PowerWindow.opp`

[公开 def](../全库检索.html#X6ac5612c25ba:144)　随模块编译

```lean
def opp (M : Nat) (x : Nat → Nat) (i : Nat)
```

### L145　`PowerWindow.flip`

[公开 def](../全库检索.html#X6ac5612c25ba:145)　随模块编译

```lean
def flip (b : Nat → Nat) (i : Nat)
```

### L147　`PowerWindow.mirror_even`

[公开 theorem](../全库检索.html#X6ac5612c25ba:147)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_even {M n w : Nat} {x b} (hp : M = 2*w) (p : Path M n x b) :
    Path M n (opp M x) (flip b)
```

### L170　`PowerWindow.mirror`

[公开 theorem](../全库检索.html#X6ac5612c25ba:170)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror {M n k : Nat} {x b} (hp : M = 2^(k+1)) (p : Path M n x b) :
    Path M n (opp M x) (flip b)
```

### L177　`PowerWindow.lower_multiple`

[公开 theorem](../全库检索.html#X6ac5612c25ba:177)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem lower_multiple {M j : Nat} {x b : Nat → Nat}
    (hm : 2^(j+1) ∣ M) (he : ∃ q, x 0 = 2*q) (hx : 0 < x 0)
    (hs : 2^j * x 0 = M * code b j + weight b j + x j)
    (hw : weight b j + j + 2 ≤ 2^(j+1)) : j + 2 ≤ x j
```

### L207　`PowerWindow.inside_multiple`

[公开 theorem](../全库检索.html#X6ac5612c25ba:207)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem inside_multiple {M j : Nat} {x b} (p : Path M j x b)
    (hm : 2^(j+1) ∣ M) : j + 2 ≤ x j ∧ x j ≤ M
```

### L220　`PowerWindow.all_pairs`

[公开 theorem](../全库检索.html#X6ac5612c25ba:220)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_pairs {k l M : Nat} {x y b d} (hp : M = 2^(k+1))
    (p : Path M (k+l) x b) (q : Path M (k+l) y d)
    (hl : M + k + l < 2^l * k)
    (hne : x k ≠ y k) (hopp : x k + y k ≠ M + k + 2)
    (e f : Nat) (he : e ≤ 1) (hf : f ≤ 1) :
    ∃ i < k+l, b i = e ∧ d i = f
```
