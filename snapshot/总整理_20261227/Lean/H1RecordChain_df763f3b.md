# H1RecordChain　刷新链及无穷相容性

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X999aa04c3a4b) · [源码文件](../../研究资料/R30/H1RecordChain.lean) · [原始审计输出](../核查/Lean日志/df763f3b0647cb28_H1RecordChain.log)

本次归组为 R25–35。8 条公开定理，1 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `df763f3b0647cb28`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Adjacent · 9a3549](H1Adjacent_9a354942.md)

**直接引用本版**　[H1RecordGain · 6ab567](H1RecordGain_6ab5676e.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R30/H1RecordChain.lean](../全库检索.html#X999aa04c3a4b)

## 声明顺序与原签名


### L9　`RumorH1.RecordChain.Rows`

[公开 def](../全库检索.html#X999aa04c3a4b:9)　随模块编译

```lean
def Rows (s : Nat → Nat) : Prop
```

### L13　`RumorH1.RecordChain.Mark`

[公开 def](../全库检索.html#X999aa04c3a4b:13)　随模块编译

```lean
def Mark (s : Nat → Nat) (i : Nat) : Prop
```

### L16　`RumorH1.RecordChain.Often`

[公开 def](../全库检索.html#X999aa04c3a4b:16)　随模块编译

```lean
def Often (s : Nat → Nat) : Prop
```

### L18　`RumorH1.RecordChain.chain_rows`

[公开 theorem](../全库检索.html#X999aa04c3a4b:18)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_rows {s} (hc : Chain s) : Rows s
```

### L28　`RumorH1.RecordChain.rows_tail`

[公开 theorem](../全库检索.html#X999aa04c3a4b:28)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rows_tail {s} (hr : Rows s) : ¬ Dies (s 1) 1
```

### L50　`RumorH1.RecordChain.all_iff_rows`

[公开 theorem](../全库检索.html#X999aa04c3a4b:50)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_iff_rows :
    AllDie ↔ HasSmallWord ∧ ¬ ∃ s, Rows s
```

### L64　`RumorH1.RecordChain.exact_at`

[公开 theorem](../全库检索.html#X999aa04c3a4b:64)　公理依赖为 propext, Quot.sound

```lean
theorem exact_at {t x h} : 0 < col t x h 0 ↔ ∃ w, Exact t x w ∧ w.length=h
```

### L72　`RumorH1.RecordChain.monotone_col`

[公开 theorem](../全库检索.html#X999aa04c3a4b:72)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem monotone_col (t x h : Nat) : col t x h 0 ≤ col t x (h+1) 0
```

### L79　`RumorH1.RecordChain.monotone_le`

[公开 theorem](../全库检索.html#X999aa04c3a4b:79)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem monotone_le (t x : Nat) {h k} (hk : h ≤ k) : col t x h 0 ≤ col t x k 0
```

### L84　`RumorH1.RecordChain.vanishes`

[私有 theorem](../全库检索.html#X999aa04c3a4b:84)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem vanishes {s} (hc : Chain s) {b}
    (hm : ∀ i, b ≤ i → ¬ Mark s i) (n : Nat) :
    ∀ i, b ≤ i → Low (s i) n = 0 ∧ K0 (s i) n = 0
```

### L105　`RumorH1.RecordChain.often_of_words`

[公开 theorem](../全库检索.html#X999aa04c3a4b:105)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem often_of_words {s} (hc : Chain s) (ha : Everywhere HasWord) : Often s
```

### L116　`RumorH1.RecordChain.all_iff_often`

[公开 theorem](../全库检索.html#X999aa04c3a4b:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem all_iff_often {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧ ¬ ∃ s, Rows s ∧ Often s
```
