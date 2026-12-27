# H1PeriodicDigits　周期位和互补状态

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb751df562214) · [源码文件](../../研究资料/R34/H1PeriodicDigits.lean) · [原始审计输出](../核查/Lean日志/86aa50e2615c85cd_H1PeriodicDigits.log)

本次归组为 R25–35。5 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `86aa50e2615c85cd`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1RareSpikes · 027fd3](H1RareSpikes_027fd354.md)

**直接引用本版**　[H1PeriodTest · 2eb939](H1PeriodTest_2eb939f9.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1PeriodicDigits.lean](../全库检索.html#Xb751df562214)

## 声明顺序与原签名


### L6　`RumorH1.PeriodicDigits.telescope`

[公开 theorem](../全库检索.html#Xb751df562214:6)　公理依赖为 propext, Quot.sound

```lean
theorem telescope {q r e N} (ht : Template q r e N) {i} (hi : N ≤ i) (k : Nat) :
    2^k*r (i+k) = r i + q*mass (fun j => e (i+j)) k
```

### L14　`RumorH1.PeriodicDigits.unique_rep`

[私有 theorem](../全库检索.html#Xb751df562214:14)　公理依赖为 propext, Quot.sound

```lean
private theorem unique_rep {q a b m n : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hua : a ≤ q) (hub : b ≤ q) (he : a+q*m=b+q*n) : a=b
```

### L23　`RumorH1.PeriodicDigits.state_period`

[公开 theorem](../全库检索.html#Xb751df562214:23)　公理依赖为 propext, Quot.sound

```lean
theorem state_period {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    {i} (hi : N ≤ i) : r (i+k)=r i
```

### L31　`RumorH1.PeriodicDigits.period`

[公开 theorem](../全库检索.html#Xb751df562214:31)　公理依赖为 propext, Quot.sound

```lean
theorem period {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    {i} (hi : N ≤ i) : e (i+k)=e i
```

### L39　`RumorH1.PeriodicDigits.complement_state`

[公开 theorem](../全库检索.html#Xb751df562214:39)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem complement_state {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k+1)
    {i} (hi : N ≤ i) (hs : r i < q) : r (i+k)+r i=q
```

### L61　`RumorH1.PeriodicDigits.complement`

[公开 theorem](../全库检索.html#Xb751df562214:61)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem complement {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k+1)
    (hs : ∀ j, N ≤ j → r j < q) {i} (hi : N ≤ i) : e i+e (i+k)=1
```
