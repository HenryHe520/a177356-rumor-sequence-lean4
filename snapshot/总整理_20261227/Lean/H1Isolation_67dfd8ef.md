# H1Isolation　最小代表和镜像尾端的隔离

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd395182aba56) · [源码文件](../../研究资料/R38/H1Isolation.lean) · [原始审计输出](../核查/Lean日志/67dfd8ef893c5d00_H1Isolation.log)

本次归组为 R36–40。12 条公开定理，0 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `67dfd8ef893c5d00`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1CommonTail · 2bc125](H1CommonTail_2bc125b0.md)

**直接引用本版**　[H1ShiftCube · a32afc](H1ShiftCube_a32afc3e.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R38/H1Isolation.lean](../全库检索.html#Xd395182aba56)

## 声明顺序与原签名


### L5　`PairDebt.Earlier`

[公开 def](../全库检索.html#Xd395182aba56:5)　随模块编译

```lean
def Earlier (u x : Nat) : Prop
```

### L8　`PairDebt.Occupied`

[公开 def](../全库检索.html#Xd395182aba56:8)　随模块编译

```lean
def Occupied (u h r : Nat) : Prop
```

### L11　`PairDebt.Basin`

[公开 def](../全库检索.html#Xd395182aba56:11)　随模块编译

```lean
def Basin (u h x : Nat) : Prop
```

### L14　`PairDebt.Deadline`

[公开 def](../全库检索.html#Xd395182aba56:14)　随模块编译

```lean
def Deadline (u d : Nat) : Prop
```

### L17　`PairDebt.inside`

[公开 theorem](../全库检索.html#Xd395182aba56:17)　公理依赖为 propext, Quot.sound

```lean
theorem inside {u x : Nat} (hx : x<u) (n : Nat) : run u x n < u+n
```

### L22　`PairDebt.earlier_bound`

[公开 theorem](../全库检索.html#Xd395182aba56:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem earlier_bound {u x : Nat} (hx : Earlier u x) : 0<x ∧ x<u
```

### L27　`PairDebt.stays_zero`

[公开 theorem](../全库检索.html#Xd395182aba56:27)　公理依赖为 propext

```lean
theorem stays_zero {u x d : Nat} (hz : run u x d=0) {n : Nat} (hn : d≤n) :
    run u x n=0
```

### L35　`PairDebt.same_later`

[公开 theorem](../全库检索.html#Xd395182aba56:35)　公理依赖为 propext

```lean
theorem same_later {u x y i j : Nat} (h : run u x i = run u y i) (hi : i≤j) :
    run u x j = run u y j
```

### L40　`PairDebt.basin_hit`

[公开 theorem](../全库检索.html#Xd395182aba56:40)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem basin_hit {u d : Nat} (hp : 0<run u 1 d) :
    (∃ x, Earlier u x ∧ Basin u d x) ↔
    (∃ i, i≤d ∧ Occupied u i (run u 1 i))
```

### L49　`PairDebt.empty_after`

[公开 theorem](../全库检索.html#Xd395182aba56:49)　公理依赖为 propext, Quot.sound

```lean
theorem empty_after {u d : Nat} (hd : Deadline u d) {n : Nat} (h : d≤n)
    (r : Nat) : ¬Occupied u n r
```

### L55　`PairDebt.last_positive`

[公开 theorem](../全库检索.html#Xd395182aba56:55)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem last_positive {u x d : Nat} (hx : x<u)
    (hp : 0<run u x d) (hz : run u x (d+1)=0) :
    2*run u x d=u+d+1
```

### L66　`PairDebt.same_last`

[公开 theorem](../全库检索.html#Xd395182aba56:66)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_last {u x y d : Nat} (hx : x<u) (hy : y<u)
    (px : 0<run u x d) (py : 0<run u y d)
    (zx : run u x (d+1)=0) (zy : run u y (d+1)=0) :
    run u x d=run u y d
```

### L74　`PairDebt.record_isolated`

[公开 theorem](../全库检索.html#Xd395182aba56:74)　公理依赖为 propext, Quot.sound

```lean
theorem record_isolated {u d : Nat} (hd : Deadline u d) (hp : 0<run u 1 d)
    (n : Nat) : ¬Occupied u n (run u 1 n)
```

### L83　`PairDebt.old_last_slot`

[公开 theorem](../全库检索.html#Xd395182aba56:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem old_last_slot {u d r : Nat} (hd : Deadline u (d+1))
    (hr : Occupied u d r) : 2*r=u+d+1
```

### L89　`PairDebt.mirror_last`

[公开 theorem](../全库检索.html#Xd395182aba56:89)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_last {u d r : Nat} (hu : 1<u)
    (hd : Deadline u (d+1)) (hr : Occupied u d r) :
    run u 1 d+r=u+d+2 ↔ 2*run u 1 d=u+d+3 ∧ run u 1 (d+1)=2
```

### L106　`PairDebt.spare`

[公开 theorem](../全库检索.html#Xd395182aba56:106)　公理依赖为 propext, Quot.sound

```lean
theorem spare {u i d : Nat} (hd : Deadline u d) (hi : i≤d)
    (hp : 0<run u 1 d) (hu : 1<u)
    (cover : ∀ x, 0<x → x<u → 0<run u x d → run u x d=run u 1 d) :
    (∀ x, 0<x → x<u → 0<run u x d → Basin u d x) ∧
    (∃ r, 0<r ∧ r<u+i ∧ ¬Occupied u i r)
```
