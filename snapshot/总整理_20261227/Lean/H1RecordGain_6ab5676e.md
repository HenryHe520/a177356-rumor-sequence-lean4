# H1RecordGain　刷新时的单步增量

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb2d558e6e5c9) · [源码文件](../../研究资料/R30/H1RecordGain.lean) · [原始审计输出](../核查/Lean日志/6ab5676eeb8b292f_H1RecordGain.log)

本次归组为 R25–35。7 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `6ab5676eeb8b292f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1RecordChain · df763f](H1RecordChain_df763f3b.md)

**直接引用本版**　[H1TailResidues · 330623](H1TailResidues_330623e8.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R30/H1RecordGain.lean](../全库检索.html#Xb2d558e6e5c9)

## 声明顺序与原签名


### L10　`RumorH1.RecordGain.beat_prefix`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:10)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem beat_prefix {t x i k} (hx : x ≤ t) (hu : run t x (i+1) = 1)
    (hm : 0 < K0 (t+(i+1)) k) :
    ∃ v, Exact t x v ∧ v.length = i+1+k ∧
      ∀ w, Exact t x w → w.length ≤ i → Improves w v
```

### L36　`RumorH1.RecordGain.scale`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:36)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem scale {s : Nat → Nat} {n} (hp : 1 ≤ s 0)
    (hed : ∀ j, j ≤ n → Edge (s j) (s (j+1))) (k : Nat) :
    Low (s 0) (s (n+1)-s 0+k) = Low (s 0) (s (n+1)-s 0) +
      2^n * (Low (s (n+1)) k + K0 (s (n+1)) k)
```

### L64　`RumorH1.RecordGain.gain`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gain {s} (hc : Chain s) (n : Nat) :
    Low (s 0) (s (n+2)-s 0) = Low (s 0) (s (n+1)-s 0) +
      2^n * K0 (s (n+1)) (s (n+2)-s (n+1))
```

### L79　`RumorH1.RecordGain.mark_gain`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:79)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mark_gain {s} (hc : Chain s) {n} (hm : Mark s (n+1)) :
    Low (s 0) (s (n+1)-s 0) + 2^n ≤ Low (s 0) (s (n+2)-s 0) ∧
    ∃ v, Exact (s 0) 1 v ∧ v.length = s (n+2)-s 0 ∧
      ∀ w, Exact (s 0) 1 w → w.length < s (n+1)-s 0 → Improves w v
```

### L100　`RumorH1.RecordGain.first_positive`

[私有 theorem](../全库检索.html#Xb2d558e6e5c9:100)　公理依赖为 propext, Quot.sound

```lean
private theorem first_positive {u d} (h : 0 < K0 u d) :
    ∃ k, 1 ≤ k ∧ k ≤ d ∧ 0 < K0 u k ∧ K0 u (k-1) = 0
```

### L112　`RumorH1.RecordGain.Burst`

[公开 def](../全库检索.html#Xb2d558e6e5c9:112)　随模块编译

```lean
def Burst (u : Nat) : Prop
```

### L117　`RumorH1.RecordGain.burst_of_chain`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:117)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem burst_of_chain {s} (hc : Chain s) (ha : Everywhere HasWord) :
    Burst (s 0)
```

### L158　`RumorH1.RecordGain.burst_no_best`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:158)　无公理依赖

```lean
theorem burst_no_best {u} (hb : Burst u) : ¬ HasBest u 1
```

### L163　`RumorH1.RecordGain.all_iff_no_burst`

[公开 theorem](../全库检索.html#Xb2d558e6e5c9:163)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_iff_no_burst {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧ ∀ u, Eligible u → ¬ Burst u
```
