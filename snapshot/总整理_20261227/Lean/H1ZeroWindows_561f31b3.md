# H1ZeroWindows　零串与刷新上界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xc4b2def98aa0) · [源码文件](../../研究资料/R32/H1ZeroWindows.lean) · [原始审计输出](../核查/Lean日志/561f31b386638fcf_H1ZeroWindows.log)

本次归组为 R25–35。6 条公开定理，1 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `561f31b386638fcf`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ReturnRatio · f89c2f](H1ReturnRatio_f89c2f26.md)

**直接引用本版**　[H1SparseRefresh · d08524](H1SparseRefresh_d0852470.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R32/H1ZeroWindows.lean](../全库检索.html#Xc4b2def98aa0)

## 声明顺序与原签名


### L8　`RumorH1.ZeroWindows.marks`

[公开 def](../全库检索.html#Xc4b2def98aa0:8)　随模块编译

```lean
def marks (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L13　`RumorH1.ZeroWindows.lead`

[公开 def](../全库检索.html#Xc4b2def98aa0:13)　随模块编译

```lean
def lead (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L17　`RumorH1.ZeroWindows.price`

[公开 def](../全库检索.html#Xc4b2def98aa0:17)　随模块编译

```lean
def price (c : Nat → Nat) (i : Nat) : Nat → Nat
```

### L21　`RumorH1.ZeroWindows.count_cons`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:21)　公理依赖为 propext, Quot.sound

```lean
theorem count_cons (c : Nat → Nat) (i n : Nat) :
    count c i (n+1) = c i + count c (i+1) n
```

### L28　`RumorH1.ZeroWindows.lead_bound`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:28)　公理依赖为 propext, Quot.sound

```lean
theorem lead_bound {c q D N} (hc : Carry c q D N) (n : Nat)
    {i} (hi : N ≤ i) : 2^(lead c i n) ≤ D i
```

### L43　`RumorH1.ZeroWindows.price_bound`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:43)　公理依赖为 propext, Quot.sound

```lean
theorem price_bound {c q D N} (hc : Carry c q D N) (n : Nat)
    {i} (hi : N ≤ i) :
    price c i n + 2*D (i+n) ≤ q*count c i n + 2*D i
```

### L55　`RumorH1.ZeroWindows.cap`

[私有 theorem](../全库检索.html#Xc4b2def98aa0:55)　公理依赖为 propext, Quot.sound

```lean
private theorem cap {c : Nat → Nat} (i n r : Nat) :
    2^r*n ≤ price c i n + 2^r*((r+1)*marks c i n + min r (lead c i n))
```

### L78　`RumorH1.ZeroWindows.price_floor`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:78)　公理依赖为 propext, Quot.sound

```lean
theorem price_floor (c : Nat → Nat) (i n r : Nat) :
    2^r*n ≤ price c i n + 2^r*((r+1)*(marks c i n+1))
```

### L84　`RumorH1.ZeroWindows.refresh_bound`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:84)　公理依赖为 propext, Quot.sound

```lean
theorem refresh_bound {c q D N} (hc : Carry c q D N) (n r : Nat)
    {i} (hi : N ≤ i) :
    2^r*n + 2*D (i+n) ≤ q*count c i n + 2*D i + 2^r*((r+1)*(marks c i n+1))
```

### L91　`RumorH1.ZeroWindows.real_budget`

[公开 theorem](../全库检索.html#Xc4b2def98aa0:91)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem real_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) :
    ∃ N, ∀ i, N ≤ i → ∃ b, ∀ n g, 2^(g+1) ≤ s i+2 →
      q*(s i+n+g*n) + g*price (digit s) i n ≤ q*s (i+n)+g*b
```
