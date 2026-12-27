# H1PairRank　四种商位组合的下降指标

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6e3471d250ef) · [源码文件](../../研究资料/R36/H1PairRank.lean) · [原始审计输出](../核查/Lean日志/0bb84dfeaea77bdc_H1PairRank.log)

本次归组为 R36–40。6 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `0bb84dfeaea77bdc`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PairDebt · 5e009e](H1PairDebt_5e009e97.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R36/H1PairRank.lean](../全库检索.html#X6e3471d250ef)

## 声明顺序与原签名


### L5　`PairDebt.defect`

[公开 def](../全库检索.html#X6e3471d250ef:5)　随模块编译

```lean
def defect (j r a b : Nat) : Nat
```

### L9　`PairDebt.rank`

[公开 def](../全库检索.html#X6e3471d250ef:9)　随模块编译

```lean
def rank (j r a b : Nat)
```

### L13　`PairDebt.bounded`

[公开 theorem](../全库检索.html#X6e3471d250ef:13)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bounded {j r a b : Nat} (hr : r<j+1) (ha : a≤1) (hb : b≤1) :
    defect j r a b ≤ 9*(j+3) ∧ (0 < r → 0 < defect j r a b)
```

### L19　`PairDebt.expands`

[公开 theorem](../全库检索.html#X6e3471d250ef:19)　公理依赖为 propext, Quot.sound

```lean
theorem expands {j r a b t : Nat} (ha : a≤1) (hb : b≤1)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    defect (j+2) t a b = 4*defect j r a b
```

### L26　`PairDebt.drops`

[公开 theorem](../全库检索.html#X6e3471d250ef:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem drops {j r a b t : Nat} (hr : r<j+1) (hp : 0<r)
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    rank (j+2) t a b < rank j r a b
```

### L36　`PairDebt.paid_switch`

[公开 theorem](../全库检索.html#X6e3471d250ef:36)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem paid_switch {j r a b t : Nat} (hr : r<j+1) (hp : 0<r)
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) (c d : Nat) :
    rank (j+2) t c d + 1 ≤ rank j r a b +
      (rank (j+2) t c d - rank (j+2) t a b)
```

### L44　`PairDebt.active_floor`

[公开 theorem](../全库检索.html#X6e3471d250ef:44)　公理依赖为 propext, Quot.sound

```lean
theorem active_floor {j r a b t : Nat}
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    27*j+63 ≤ 4*rank j r a b
```

### L54　`PairDebt.cutoff`

[公开 theorem](../全库检索.html#X6e3471d250ef:54)　公理依赖为 propext, Quot.sound

```lean
theorem cutoff {i j r a b t : Nat}
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t)
    (hd : rank j r a b < rank i 1 0 0) : 3*j ≤ 4*i
```
