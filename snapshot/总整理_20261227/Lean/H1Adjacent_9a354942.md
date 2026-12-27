# H1Adjacent　两行相邻系数的相容性

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X92ede04a7670) · [源码文件](../../研究资料/R30/H1Adjacent.lean) · [原始审计输出](../核查/Lean日志/9a35494231b1b250_H1Adjacent.log)

本次归组为 R25–35。10 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `9a35494231b1b250`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1KernelSplit · 04fdab](H1KernelSplit_04fdab5e.md)

**直接引用本版**　[H1RecordChain · df763f](H1RecordChain_df763f3b.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R30/H1Adjacent.lean](../全库检索.html#X92ede04a7670)

## 声明顺序与原签名


### L7　`RumorH1.Adjacent.Edge`

[公开 def](../全库检索.html#X92ede04a7670:7)　随模块编译

```lean
def Edge (u v : Nat) : Prop
```

### L8　`RumorH1.Adjacent.MatchRows`

[公开 def](../全库检索.html#X92ede04a7670:8)　随模块编译

```lean
def MatchRows (u v w : Nat) : Prop
```

### L11　`RumorH1.Adjacent.edge_first`

[公开 theorem](../全库检索.html#X92ede04a7670:11)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_first {u v} (hu : 1 ≤ u) (e : Edge u v) :
    First u 1 (v-u) ∧ First u (u+1) (v-u)
```

### L19　`RumorH1.Adjacent.edge_unique`

[公开 theorem](../全库检索.html#X92ede04a7670:19)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_unique {u v w} (hu : 1 ≤ u) (e : Edge u v) (e' : Edge u w) : v=w
```

### L27　`RumorH1.Adjacent.shift_high`

[公开 theorem](../全库检索.html#X92ede04a7670:27)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shift_high {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    K0 u (v-u+k) = K0 u (v-u) + Low v k + K0 v k
```

### L34　`RumorH1.Adjacent.shift_low`

[公开 theorem](../全库检索.html#X92ede04a7670:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shift_low {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    Low u (v-u+k) = Low u (v-u) + Low v k + K0 v k
```

### L41　`RumorH1.Adjacent.shift_unit`

[公开 theorem](../全库检索.html#X92ede04a7670:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shift_unit {u v} (hu : 1 ≤ u) (e : Edge u v) {k} (hk : 1 ≤ k) :
    K1 u (v-u+k) = 2*K1 v k
```

### L48　`RumorH1.Adjacent.before_edge`

[公开 theorem](../全库检索.html#X92ede04a7670:48)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem before_edge {u v k} (hu : 1 ≤ u) (e : Edge u v) (hk : k ≤ v-u) :
    Low u k = hits u 1 k
```

### L62　`RumorH1.Adjacent.edge_link`

[公开 theorem](../全库检索.html#X92ede04a7670:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem edge_link {u v} (hu : 1 ≤ u) (e : Edge u v) :
    Link u v ↔ Low u (v-u) = 0
```

### L86　`RumorH1.Adjacent.link_edge`

[公开 theorem](../全库检索.html#X92ede04a7670:86)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem link_edge {u v} (hu : 1 ≤ u) (l : Link u v) : Edge u v
```

### L103　`RumorH1.Adjacent.adjacent_test`

[公开 theorem](../全库检索.html#X92ede04a7670:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem adjacent_test {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) :
    MatchRows u v w ↔ Link v w
```

### L113　`RumorH1.Adjacent.adjacent_parity`

[公开 theorem](../全库检索.html#X92ede04a7670:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem adjacent_parity {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) :
    MatchRows u v w ↔ ∀ k, k ≤ w-v →
      K0 u (v-u+k) % 2 = (K0 u (v-u) + K0 v k) % 2
```
