# H1Double　八前驱双组、延迟与未命中条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X45a2f9ff7d1d) · [源码文件](../../研究资料/R40/H1Double.lean) · [原始审计输出](../核查/Lean日志/8b9ec24c0bded587_H1Double.log)

本次归组为 R36–40。9 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `8b9ec24c0bded587`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Gate · e05801](H1Gate_e058019a.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R40/H1Double.lean](../全库检索.html#X45a2f9ff7d1d)

## 声明顺序与原签名


### L6　`PairDebt.gate_lift`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:6)　公理依赖为 propext, Quot.sound

```lean
theorem gate_lift (n h m g u v y : Nat)
    (hm : n+h=m+2^h*u) (ht : h≤m)
    (eg : y+(g+2^h*v)=n+h+2) (hb : y+3*2^h≤n+h+2)
    (hg : gate h m g true=true) : Has n h y
```

### L31　`PairDebt.rich_table`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:31)　无公理依赖

```lean
theorem rich_table : ∀ i : Fin 128, i.val%4≤1 →
    gate 7 117 i.val true=true ∨ gate 7 117 (i.val+127) true=true ∨
    gate 7 117 (i.val+123) true=true ∨ gate 7 117 (i.val+250) true=true
```

### L36　`PairDebt.rich_seven`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:36)　公理依赖为 propext, Quot.sound

```lean
theorem rich_seven {n b z : Nat} (hn : n%128=110) (hb : b%128=127)
    (hz : z%4≤1) (hs : z+(4*b-1)+b+384≤n+9) :
    ∃ y, Box b z y ∧ Has n 7 y
```

### L51　`PairDebt.double_seven`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:51)　公理依赖为 propext, Quot.sound

```lean
theorem double_seven {n b x q r : Nat} (hn : n%128=110) (hb : b%128=127)
    (hq : q%4=2) (hs : x+q+(4*b-1)+b+384≤n+9)
    (hj : ∀ y, Box b x y ∨ Box b (x+q) y → run (n+7) y 11=r) :
    ∃ v, v<n ∧ ∀ k, run n v (18+k)=run (n+18) r k
```

### L67　`PairDebt.quiet_death`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:67)　公理依赖为 propext, Quot.sound

```lean
theorem quiet_death {m x j : Nat} (hx : 2≤x) (hj : 0<j)
    (he : 2^j*x=m+j) : run m x j=0 ∧ ∀ i, i<j → 0<run m x i
```

### L92　`PairDebt.short_table`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:92)　无公理依赖

```lean
theorem short_table : ∀ i : Fin 31, (i.val+1)%2=0 →
    gate (min 34 (11+i.val)) (249856+i.val) ((249857+i.val)/2+1) true=false
```

### L97　`PairDebt.no_last`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:97)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_last {t x k i : Nat} (hx : x<t) (hm : t+11=249856+34359738368*k)
    (hi : i<31) (hp : 0<run t x (11+i)) (hz : run t x (11+i+1)=0) : False
```

### L123　`PairDebt.delay32`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:123)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem delay32 {t x k : Nat} (hx : x<t) (hm : t+11=249856+34359738368*k)
    (hp : 0<run t x 11) (i : Nat) (hi : i<32) : 0<run t x (11+i)
```

### L130　`PairDebt.miss_eight`

[公开 theorem](../全库检索.html#X45a2f9ff7d1d:130)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem miss_eight {n x : Nat} (hx : x<n) (hn : (n+8)%256=245)
    (hy : let y := run n x 8 % 256
          y=21 ∨ y=20 ∨ y=16 ∨ y=15 ∨ y=143 ∨ y=142 ∨ y=138 ∨ y=137) :
    False
```
