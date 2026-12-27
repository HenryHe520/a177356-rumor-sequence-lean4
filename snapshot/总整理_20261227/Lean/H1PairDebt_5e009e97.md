# H1PairDebt　两位借位规则与同层配对

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X4af5ebb88e00) · [源码文件](../../研究资料/R36/H1PairDebt.lean) · [原始审计输出](../核查/Lean日志/5e009e97b9bdd9f2_H1PairDebt.log)

本次归组为 R36–40。6 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `5e009e97b9bdd9f2`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[H1PairRank · 0bb84d](H1PairRank_0bb84dfe.md) · [H1TailLift · 63c4cb](H1TailLift_63c4cb72.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R36/H1PairDebt.lean](../全库检索.html#X4af5ebb88e00)

## 声明顺序与原签名


### L6　`PairDebt.run`

[公开 def](../全库检索.html#X4af5ebb88e00:6)　随模块编译

```lean
def run (m x : Nat) : Nat → Nat
```

### L10　`PairDebt.bit`

[公开 def](../全库检索.html#X4af5ebb88e00:10)　随模块编译

```lean
def bit (m x : Nat) : Nat
```

### L12　`PairDebt.division`

[公开 theorem](../全库检索.html#X4af5ebb88e00:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem division {m x : Nat} (hx : x < m) :
    2*x = (m+1)*bit m x + 2*x%(m+1) ∧ bit m x ≤ 1
```

### L19　`PairDebt.restart`

[公开 theorem](../全库检索.html#X4af5ebb88e00:19)　公理依赖为 propext, Quot.sound

```lean
theorem restart (m x h : Nat) :
    run m x (h+1) = run (m+1) (2*x%(m+1)) h
```

### L28　`PairDebt.signed_pair`

[公开 theorem](../全库检索.html#X4af5ebb88e00:28)　公理依赖为 propext, Quot.sound

```lean
theorem signed_pair (j r : Nat) :
    8*r*(j+5) = 16*r+4*(2*r)*(j+3)
```

### L33　`PairDebt.preserve`

[公开 theorem](../全库检索.html#X4af5ebb88e00:33)　公理依赖为 propext, Quot.sound

```lean
theorem preserve {j r a b t : Nat} (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    32*r*(j+5)+4*(2*t)*(j+5) =
    16*(2*r)*(j+3)+32*(j+2)*a+16*(j+3)*b+8*t*(j+7)
```

### L39　`PairDebt.pair`

[公开 theorem](../全库检索.html#X4af5ebb88e00:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pair {j r : Nat} (hr : r < j+1) :
    ∃ a b t : Nat, a ≤ 1 ∧ b ≤ 1 ∧ t < j+3 ∧
      4*r=2*(j+2)*a+(j+3)*b+t ∧ run (j+1) r 2=t ∧
      32*r*(j+5)+4*(2*t)*(j+5) =
      16*(2*r)*(j+3)+32*(j+2)*a+16*(j+3)*b+8*t*(j+7)
```

### L56　`PairDebt.two_bit_shadow`

[公开 theorem](../全库检索.html#X4af5ebb88e00:56)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_bit_shadow {j r : Nat} (hr : r < j+1) :
    ∃ d : Nat, d ≤ 3 ∧
      4*r ≤ d*(j+3)+run (j+1) r 2 ∧ d*(j+3)+run (j+1) r 2 ≤ 4*r+2
```
