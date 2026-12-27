# H1Six　六段回返的合计限制

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5222a364e3bc) · [源码文件](../../release_bundle/lean/H1Six.lean) · [原始审计输出](../核查/Lean日志/e44bf68bf84cef54_H1Six.log)

本次归组为 发布。5 条公开定理，1 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `e44bf68bf84cef54`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ReturnTriple · c60955](H1ReturnTriple_c60955bf.md)

**直接引用本版**　[Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Six · 74b659](H1Six_74b65905.md)

## 版本出处

- [release_bundle/lean/H1Six.lean](../全库检索.html#X5222a364e3bc)

## 声明顺序与原签名


### L8　`RumorH1.Six.Visits`

[公开 def](../全库检索.html#X5222a364e3bc:8)　随模块编译

```lean
def Visits (A : Nat → Nat) : Prop
```

### L11　`RumorH1.Six.six_in_window`

[公开 theorem](../全库检索.html#X5222a364e3bc:11)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem six_in_window {A : Nat → Nat} {d H m q : Nat}
    (hv : Visits A) (w : Window (A 0) (6*H) d H m q) (hm : 2^m ≤ A 0) :
    ∃ i, i < 6 ∧ H < A (i+1)-A i
```

### L62　`RumorH1.Six.explicit_window`

[公开 theorem](../全库检索.html#X5222a364e3bc:62)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem explicit_window {N m a : Nat}
    (hn : 2^m ≤ N) (hn' : N < 2^(m+1)) (hm : 4096 ≤ m)
    (ha : 32*m ≤ 2^a) (hb : 2^a < 64*m) (hc : 2*a ≤ m) :
    Window N (6*(3*m-3*a)) (2*m-a) (3*m-3*a) m (2^(m-a-3))
```

### L117　`RumorH1.Six.six_log`

[公开 theorem](../全库检索.html#X5222a364e3bc:117)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem six_log {A : Nat → Nat} {m a : Nat}
    (hv : Visits A) (hn : 2^m ≤ A 0) (hn' : A 0 < 2^(m+1)) (hm : 4096 ≤ m)
    (ha : 32*m ≤ 2^a) (hb : 2^a < 64*m) (hc : 2*a ≤ m) :
    ∃ i, i < 6 ∧ 3*m-3*a < A (i+1)-A i
```

### L123　`RumorH1.Six.poly_pow`

[私有 theorem](../全库检索.html#X5222a364e3bc:123)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem poly_pow {m : Nat} (hm : 32 ≤ m) : (64*m)*(64*m) ≤ 2^m
```

### L138　`RumorH1.Six.cutoff`

[公开 def](../全库检索.html#X5222a364e3bc:138)　随模块编译

```lean
def cutoff (T : Nat) : Nat
```

### L140　`RumorH1.Six.six_returns`

[公开 theorem](../全库检索.html#X5222a364e3bc:140)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem six_returns {A : Nat → Nat} (hv : Visits A) (hn : 2^4096 ≤ A 0) :
    ∃ i, i < 6 ∧ cutoff (A 0) < A (i+1)-A i
```

### L161　`RumorH1.Six.chain_six`

[公开 theorem](../全库检索.html#X5222a364e3bc:161)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_six {s : Nat → Nat} (hc : Chain s) {k : Nat} (hk : 2^4096 ≤ s k) :
    ∃ i, i < 6 ∧ cutoff (s k) < s (k+i+1)-s (k+i)
```
