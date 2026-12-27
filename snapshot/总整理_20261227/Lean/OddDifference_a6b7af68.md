# OddDifference　无奇数差改写的任意长商字

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb56062f71500) · [源码文件](../../研究资料/全局研究/OddDifference.lean) · [原始审计输出](../核查/Lean日志/a6b7af6859197758_OddDifference.log)

本次归组为 全局。14 条公开定理，0 条私有定理，另有 8 条定义、类型或例子。复编通过，警告数 0。

版本键 `a6b7af6859197758`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/OddDifference.lean](../全库检索.html#Xb56062f71500)

## 声明顺序与原签名


### L8　`OddDifference.jump`

[公开 def](../全库检索.html#Xb56062f71500:8)　随模块编译

```lean
def jump (n : Int) (b : Bool) : Int
```

### L10　`OddDifference.push`

[公开 def](../全库检索.html#Xb56062f71500:10)　随模块编译

```lean
def push (n : Int) (b : Bool) (D : List Int) : List Int
```

### L14　`OddDifference.run`

[公开 def](../全库检索.html#Xb56062f71500:14)　随模块编译

```lean
def run : Int → List Int → List Bool → List Int
```

### L18　`OddDifference.push_mem`

[公开 theorem](../全库检索.html#Xb56062f71500:18)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem push_mem (m x : Int) (q : Bool) (D : List Int) :
    x ∈ push m q D ↔
    (-m-1 ≤ x ∧ x ≤ m+1) ∧ ∃ y ∈ D, x = 2*y ∨ x = 2*y+jump m q
```

### L25　`OddDifference.run_append`

[公开 theorem](../全库检索.html#Xb56062f71500:25)　公理依赖为 propext, Quot.sound

```lean
theorem run_append (m : Int) (D : List Int) (u v : List Bool) :
    run m D (u++v) = run (m+u.length) (run m D u) v
```

### L33　`OddDifference.run_sub`

[公开 theorem](../全库检索.html#Xb56062f71500:33)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem run_sub {m : Int} {D E : List Int} (h : D ⊆ E) (w : List Bool) :
    run m D w ⊆ run m E w
```

### L45　`OddDifference.run_neg`

[公开 theorem](../全库检索.html#Xb56062f71500:45)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem run_neg {m : Int} {D E : List Int} (h : ∀ z ∈ D, -z ∈ E) (w : List Bool) :
    ∀ z ∈ run m D (w.map Bool.not), -z ∈ run m E w
```

### L58　`OddDifference.Can`

[公开 def](../全库检索.html#Xb56062f71500:58)　随模块编译

```lean
def Can (m : Int) (D : List Int) (k : Nat) : Prop
```

### L61　`OddDifference.prepend`

[公开 theorem](../全库检索.html#Xb56062f71500:61)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prepend {m : Int} {D E : List Int} {k : Nat}
    (u : List Bool) (h : run m D u ⊆ E)
    (hc : Can (m+u.length) E (k-u.length)) : Can m D k
```

### L69　`OddDifference.swap_pair`

[公开 theorem](../全库检索.html#Xb56062f71500:69)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem swap_pair {m a b : Int} {k : Nat}
    (h : Can m [-b,a] k) : Can m [-a,b] k
```

### L78　`OddDifference.far`

[公开 theorem](../全库检索.html#Xb56062f71500:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem far {m a b : Int} (ha : 0 < a) (hs : a+b=m) (hg : a+3 ≤ b) :
    run m [-a,b] [true] ⊆ [-(2*a),m+1-2*a]
```

### L86　`OddDifference.close`

[公开 theorem](../全库检索.html#Xb56062f71500:86)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem close {m a b : Int} (hm : 18 ≤ m) (hs : a+b=m)
    (ho : a ≤ b) (hg : b ≤ a+2) :
    run m [-a,b] [true,true,false] ⊆ [-(m+3-4*(b-a+1)),4*(b-a+1)]
```

### L95　`OddDifference.escape`

[公开 theorem](../全库检索.html#Xb56062f71500:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem escape (k : Nat) (m a b : Int) (hm : 18 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b=m) : Can m [-a,b] k
```

### L114　`OddDifference.D8`

[公开 def](../全库检索.html#Xb56062f71500:114)　随模块编译

```lean
def D8 : List Int
```

### L115　`OddDifference.start8`

[公开 def](../全库检索.html#Xb56062f71500:115)　随模块编译

```lean
def start8 : List Bool
```

### L119　`OddDifference.seed8`

[公开 theorem](../全库检索.html#Xb56062f71500:119)　公理依赖为 propext

```lean
theorem seed8 : run 8 D8 start8 ⊆ [-17,16]
```

### L121　`OddDifference.no_uniform_pair_8`

[公开 theorem](../全库检索.html#Xb56062f71500:121)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_uniform_pair_8 (k : Nat) : Can 8 D8 k
```

### L125　`OddDifference.cost`

[公开 def](../全库检索.html#Xb56062f71500:125)　随模块编译

```lean
def cost (n : Int) (b : Bool) : Int
```

### L126　`OddDifference.total`

[公开 def](../全库检索.html#Xb56062f71500:126)　随模块编译

```lean
def total : Int → List Bool → Int
```

### L130　`OddDifference.zero_stays`

[公开 theorem](../全库检索.html#Xb56062f71500:130)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem zero_stays {m : Int} {D : List Int} (hm : 0 ≤ m) (h : 0 ∈ D)
    (w : List Bool) : 0 ∈ run m D w
```

### L139　`OddDifference.back`

[公开 theorem](../全库检索.html#Xb56062f71500:139)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem back {m d : Int} (hm : 0 ≤ m) (w u : List Bool) (hl : w.length=u.length)
    (eq : d * 2^w.length + total m w - total m u = 0) :
    (-m-1 ≤ d ∧ d ≤ m+1) ∧ ∀ D : List Int, d ∈ D → 0 ∈ run m D w
```

### L172　`OddDifference.unpaired_word_8`

[公开 theorem](../全库检索.html#Xb56062f71500:172)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unpaired_word_8 (k : Nat) :
    ∃ w : List Bool, w.length = k ∧
      ∀ u : List Bool, u.length=k → ∀ d : Int, d%2=1 →
        d * 2^k + total 8 w - total 8 u ≠ 0
```
