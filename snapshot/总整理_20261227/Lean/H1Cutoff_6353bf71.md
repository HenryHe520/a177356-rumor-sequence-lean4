# H1Cutoff　截断阈值和选择求和

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6080a9dbab0f) · [源码文件](../../release_bundle/lean/H1Cutoff.lean) · [原始审计输出](../核查/Lean日志/6353bf71fa44b830_H1Cutoff.log)

本次归组为 发布。5 条公开定理，1 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `6353bf71fa44b830`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Distinct · adcd4a](H1Distinct_adcd4a52.md)

**直接引用本版**　[H1BinaryCost · 0037d4](H1BinaryCost_0037d43f.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Cutoff.lean](../全库检索.html#X6080a9dbab0f)

## 声明顺序与原签名


### L11　`RumorH1.Cutoff.Internal`

[公开 def](../全库检索.html#X6080a9dbab0f:11)　随模块编译

```lean
def Internal (t x i D d : Nat) : Prop
```

### L14　`RumorH1.Cutoff.match_cut`

[公开 theorem](../全库检索.html#X6080a9dbab0f:14)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem match_cut (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hd : d ≤ J) (hrep : Internal t x i D d) : R d ≤ q
```

### L19　`RumorH1.Cutoff.small_dictionary`

[公开 theorem](../全库检索.html#X6080a9dbab0f:19)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem small_dictionary (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hd : d ≤ J) {xs : List (List Nat)} (hs : xs.length ≤ D)
    (hc : ∀ a ≤ D, word t x (i+a) d ∈ xs) : R d ≤ q
```

### L26　`RumorH1.Cutoff.gap_of_repeat`

[公开 theorem](../全库检索.html#X6080a9dbab0f:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gap_of_repeat (h : Scale t x N l H J D) {j : Nat}
    (hij : i < j) (hj : j < N) (hw : word t x i l = word t x j l)
    (hd : d ≤ J) (hrep : Internal t x i D d) : i+2^d ≤ j
```

### L34　`RumorH1.Cutoff.gap_of_unit`

[公开 theorem](../全库检索.html#X6080a9dbab0f:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gap_of_unit (h : Scale t x N l H J D) {j : Nat}
    (hij : i < j) (hj : j < N) (hw : word t x i l = word t x j l)
    (ha : a+1 < D) (hz : run t x (i+a) = 1) :
    i+(t+i+a)+1 < j
```

### L43　`RumorH1.Cutoff.cost`

[公开 def](../全库检索.html#X6080a9dbab0f:43)　随模块编译

```lean
def cost (N d : Nat) (dict : Nat → List (List Nat)) : Nat → Nat
```

### L48　`RumorH1.Cutoff.above`

[私有 theorem](../全库检索.html#X6080a9dbab0f:48)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem above {G : Nat → Prop} (h : Scale t x N l H J D) (hd : 1 ≤ d)
    (hcut : ∀ i, G i → ∀ p q, Match t x N l i p q → R d ≤ q)
    (dict : Nat → List (List Nat)) (hc : ∀ k ≤ l, ∀ i, G i → word t x i k ∈ dict k)
    (hr : 2*r+1 ≤ l) :
    Fits (fun i => G i ∧ ∃ p q, Match t x N l i p q ∧ q ≤ R r) (cost N d dict r)
```

### L95　`RumorH1.Cutoff.selected_cut`

[公开 theorem](../全库检索.html#X6080a9dbab0f:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem selected_cut {G : Nat → Prop} (h : Scale t x N l H J D)
    (hd : 1 ≤ d) (hcut : ∀ i, G i → ∀ p q, Match t x N l i p q → R d ≤ q)
    (dict : Nat → List (List Nat))
    (hc : ∀ k ≤ l, ∀ i, G i → word t x i k ∈ dict k)
    (hg : ∀ i, G i → i < N)
    (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    Fits G (cost N d dict r + (dict l).length)
```
