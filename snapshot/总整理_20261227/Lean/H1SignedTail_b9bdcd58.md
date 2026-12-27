# H1SignedTail　有理比值与整数进位的双向条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd6a45308e19c) · [源码文件](../../研究资料/R31/H1SignedTail.lean) · [原始审计输出](../核查/Lean日志/b9bdcd58034d3432_H1SignedTail.log)

本次归组为 R25–35。7 条公开定理，1 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `b9bdcd58034d3432`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1TailResidues · 330623](H1TailResidues_330623e8.md)

**直接引用本版**　[H1CarryBounds · 62d8b6](H1CarryBounds_62d8b60d.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R31/H1SignedTail.lean](../全库检索.html#Xd6a45308e19c)

## 声明顺序与原签名


### L7　`RumorH1.SignedTail.digit`

[公开 def](../全库检索.html#Xd6a45308e19c:7)　随模块编译

```lean
def digit (s : Nat → Nat) (i : Nat)
```

### L9　`RumorH1.SignedTail.mass`

[公开 def](../全库检索.html#Xd6a45308e19c:9)　随模块编译

```lean
def mass (c : Nat → Nat) : Nat → Nat
```

### L14　`RumorH1.SignedTail.Ratio`

[公开 def](../全库检索.html#Xd6a45308e19c:14)　随模块编译

```lean
def Ratio (u q a b : Nat) : Prop
```

### L17　`RumorH1.SignedTail.Congruences`

[公开 def](../全库检索.html#Xd6a45308e19c:17)　随模块编译

```lean
def Congruences (c : Nat → Nat) (q a b : Nat) : Prop
```

### L20　`RumorH1.SignedTail.real_digit`

[公开 theorem](../全库检索.html#Xd6a45308e19c:20)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem real_digit {s} (hc : Chain s) (i : Nat) :
    digit s i = K0 (s i) (s (i+1)-s i)
```

### L26　`RumorH1.SignedTail.prefix_eq`

[公开 theorem](../全库检索.html#Xd6a45308e19c:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prefix_eq {s} (hr : Rows s) (n k : Nat) :
    total (s 0) (s n - s 0 + k) = mass (digit s) n + 2^n * total (s n) k
```

### L43　`RumorH1.SignedTail.prefix_mod`

[公开 theorem](../全库检索.html#Xd6a45308e19c:43)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prefix_mod {s} (hr : Rows s) (n q a k : Nat) (hk : s n-s 0 ≤ k) :
    (q*total (s 0) k+a) % (2^n) = (q*mass (digit s) n+a) % (2^n)
```

### L48　`RumorH1.SignedTail.ratio_iff`

[公开 theorem](../全库检索.html#Xd6a45308e19c:48)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ratio_iff {s} (hr : Rows s) (q a b : Nat) :
    Ratio (s 0) q a b ↔ Congruences (digit s) q a b
```

### L59　`RumorH1.SignedTail.Frequent`

[公开 def](../全库检索.html#Xd6a45308e19c:59)　随模块编译

```lean
def Frequent (c : Nat → Nat) : Prop
```

### L61　`RumorH1.SignedTail.frequent_of_often`

[公开 theorem](../全库检索.html#Xd6a45308e19c:61)　公理依赖为 propext, Quot.sound

```lean
theorem frequent_of_often {s} (hm : Often s) : Frequent (digit s)
```

### L69　`RumorH1.SignedTail.Carry`

[公开 def](../全库检索.html#Xd6a45308e19c:69)　随模块编译

```lean
def Carry (c : Nat → Nat) (q : Nat) (D : Nat → Nat) (N : Nat) : Prop
```

### L72　`RumorH1.SignedTail.large_mass`

[私有 theorem](../全库检索.html#Xd6a45308e19c:72)　公理依赖为 propext, Quot.sound

```lean
private theorem large_mass {c} (hc : Frequent c) (q a b : Nat) (hq : 1 ≤ q) :
    ∃ N, ∀ i, N ≤ i → b < q*mass c i+a
```

### L90　`RumorH1.SignedTail.carry_of_ratio`

[公开 theorem](../全库检索.html#Xd6a45308e19c:90)　公理依赖为 propext, Quot.sound

```lean
theorem carry_of_ratio {c q a b} (hc : Frequent c) (hq : 1 ≤ q)
    (hr : Congruences c q a b) :
    ∃ N D, Carry c q D N ∧ ∀ i, N ≤ i → q*mass c i+a = b+2^i*D i
```

### L118　`RumorH1.SignedTail.carry_suffices`

[公开 theorem](../全库检索.html#Xd6a45308e19c:118)　公理依赖为 propext, Quot.sound

```lean
theorem carry_suffices {c q D N} (hc : Carry c q D N) :
    Congruences c q (2^N*D N) (q*mass c N)
```
