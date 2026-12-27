# H1ShiftCube　反推位移组合与终点间距

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X196d98b4badd) · [源码文件](../../研究资料/R38/H1ShiftCube.lean) · [原始审计输出](../核查/Lean日志/a32afc3e85f6c963_H1ShiftCube.log)

本次归组为 R36–40。6 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `a32afc3e85f6c963`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Isolation · 67dfd8](H1Isolation_67dfd8ef.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R38/H1ShiftCube.lean](../全库检索.html#X196d98b4badd)

## 声明顺序与原签名


### L6　`PairDebt.weight`

[公开 def](../全库检索.html#X196d98b4badd:6)　随模块编译

```lean
def weight (t : Nat) : List Nat → Nat
```

### L10　`PairDebt.Digits`

[公开 def](../全库检索.html#X196d98b4badd:10)　随模块编译

```lean
def Digits (v : List Nat)
```

### L12　`PairDebt.encode`

[公开 theorem](../全库检索.html#X196d98b4badd:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem encode {t x : Nat} (hu : x<t) (h : Nat) :
    ∃ v, v.length=h ∧ Digits v ∧ 2^h*x = weight t v + run t x h
```

### L27　`PairDebt.decode_aux`

[公开 theorem](../全库检索.html#X196d98b4badd:27)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem decode_aux {v : List Nat} {t x r C : Nat} (hc : 3≤C) (d : Digits v)
    (e : 2^v.length*x=weight t v+r) (hr : 0<r)
    (gap : r+C*2^v.length ≤ t+v.length+2) :
    0<x ∧ x+C ≤ t+2 ∧ run t x v.length=r
```

### L57　`PairDebt.decode`

[公开 theorem](../全库检索.html#X196d98b4badd:57)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem decode {v : List Nat} {t r : Nat} (d : Digits v)
    (e : 2^v.length ∣ weight t v+r) (hr : 0<r)
    (gap : r+3*2^v.length ≤ t+v.length+2) :
    ∃ x, 0<x ∧ x<t ∧ run t x v.length=r ∧ 2^v.length*x=weight t v+r
```

### L65　`PairDebt.bit_change`

[公开 theorem](../全库检索.html#X196d98b4badd:65)　公理依赖为 propext

```lean
theorem bit_change {t i h : Nat} (hi : i≤h) (ha : 2^i ∣ t+i) :
    2^h ∣ 2^(h-i)*(t+i)
```

### L71　`PairDebt.gap_step`

[公开 theorem](../全库检索.html#X196d98b4badd:71)　公理依赖为 propext, Quot.sound

```lean
theorem gap_step {m r : Nat} (hr : r<m) (lo : m+1≤2*r) :
    m+1+2-2*r%(m+1)=2*(m+2-r)
```

### L76　`PairDebt.last_zero`

[公开 theorem](../全库检索.html#X196d98b4badd:76)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem last_zero {t h x : Nat} (hu : x<t) (hp : 0<run t x (h+1))
    (ha : 2^(h+1) ∣ t+(h+1)) (ht : 6*2^h≤t) :
    ∃ v y, v.length=h ∧ Digits v ∧ 2*y=run t x (h+1) ∧ 0<y ∧
      y+3*2^h ≤ t+h+2 ∧ 2^h ∣ weight t v+y
```
