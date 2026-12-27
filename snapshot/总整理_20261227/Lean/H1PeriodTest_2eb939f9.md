# H1PeriodTest　周期窗口必要条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xaaff07be4536) · [源码文件](../../研究资料/R34/H1PeriodTest.lean) · [原始审计输出](../核查/Lean日志/2eb939f9c663b1a9_H1PeriodTest.log)

本次归组为 R25–35。5 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `2eb939f9c663b1a9`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PeriodicDigits · 86aa50](H1PeriodicDigits_86aa50e2.md)

**直接引用本版**　[H1SpikeBudget · d193ca](H1SpikeBudget_d193cab9.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1PeriodTest.lean](../全库检索.html#Xaaff07be4536)

## 声明顺序与原签名


### L7　`RumorH1.PeriodTest.mismatch`

[公开 def](../全库检索.html#Xaaff07be4536:7)　随模块编译

```lean
def mismatch (c : Nat → Nat) (k : Nat)
```

### L9　`RumorH1.PeriodTest.count_add`

[公开 theorem](../全库检索.html#Xaaff07be4536:9)　公理依赖为 propext

```lean
theorem count_add (c : Nat → Nat) (i a b : Nat) :
    count c i (a+b)=count c i a+count c (i+a) b
```

### L16　`RumorH1.PeriodTest.prefix_le`

[公开 theorem](../全库检索.html#Xaaff07be4536:16)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prefix_le (c : Nat → Nat) (i n k : Nat) :
    count c i n ≤ count c i (n+k) ∧ count c (i+k) n ≤ count c i (n+k)
```

### L23　`RumorH1.PeriodTest.local_bound`

[公开 theorem](../全库检索.html#Xaaff07be4536:23)　公理依赖为 propext, Quot.sound

```lean
theorem local_bound {c e : Nat → Nat} {i k : Nat}
    (hper : ∀ j, i ≤ j → e (j+k)=e j) (n : Nat) :
    count (mismatch c k) i n ≤ count (diff c e) i n + count (diff c e) (i+k) n
```

### L35　`RumorH1.PeriodTest.window`

[公开 theorem](../全库检索.html#Xaaff07be4536:35)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem window {c e : Nat → Nat} {i k : Nat}
    (hper : ∀ j, i ≤ j → e (j+k)=e j) (n : Nat) :
    count (mismatch c k) i n ≤ 2*count (diff c e) i (n+k)
```

### L42　`RumorH1.PeriodTest.necessary`

[公开 theorem](../全库检索.html#Xaaff07be4536:42)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem necessary {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hr : HasRatio (s 0) q) :
    ∃ N B, ∀ k, q ∣ 2^k-1 → ∀ n,
      2^count (mismatch (digit s) k) N n ≤ B*(bill q (digit s) N (n+k))^4
```
