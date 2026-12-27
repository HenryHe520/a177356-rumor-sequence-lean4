# H1Support　真实轨道进入反向支撑的条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd77e6d982ab5) · [源码文件](../../release_bundle/lean/H1Support.lean) · [原始审计输出](../核查/Lean日志/cb00d412bce874a8_H1Support.log)

本次归组为 发布。6 条公开定理，2 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `cb00d412bce874a8`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Quarter · 94ce2d](H1Quarter_94ce2d5c.md) · [H1Fold · 080def](H1Fold_080def32.md)

**直接引用本版**　[H1LayerPack · 4c4c2a](H1LayerPack_4c4c2a4b.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Support · 8ebe5e](H1Support_8ebe5e04.md)

## 版本出处

- [release_bundle/lean/H1Support.lean](../全库检索.html#Xd77e6d982ab5)

## 声明顺序与原签名


### L10　`RumorH1.Support.allowed`

[公开 def](../全库检索.html#Xd77e6d982ab5:10)　随模块编译

```lean
def allowed (S h : Nat) : List Nat
```

### L13　`RumorH1.Support.range_pair`

[私有 theorem](../全库检索.html#Xd77e6d982ab5:13)　公理依赖为 propext, Quot.sound

```lean
private theorem range_pair (f : Nat → Bool) (n : Nat) :
    ((List.range (2*n)).filter f).length =
      ((List.range n).filter (fun i => f (0+2*i))).length +
      ((List.range n).filter (fun i => f (1+2*i))).length
```

### L27　`RumorH1.Support.tree_card`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:27)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem tree_card (S : Nat) (X : List Nat) (h : Nat) :
    tree live S X h =
    ((List.range (2^h)).filter (fun r => decide (0 < freq S X h r))).length
```

### L40　`RumorH1.Support.allowed_bound`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:40)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allowed_bound {S h B : Nat} (hs : h ≤ S) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    B * (allowed S h).length ≤ 2*2^h
```

### L47　`RumorH1.Support.mass_pos`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:47)　公理依赖为 propext, Quot.sound

```lean
theorem mass_pos {X : List Nat} {i r : Nat} :
    0 < mass X i r ↔ ∃ x ∈ X, (x+r)%2^i = 0
```

### L66　`RumorH1.Support.sum_embed`

[私有 theorem](../全库检索.html#Xd77e6d982ab5:66)　公理依赖为 propext, Quot.sound

```lean
private theorem sum_embed (ws : List Nat) (X Y : List Nat) (c : Nat)
    (he : ∀ x ∈ X, c+2*x ∈ Y) :
    ∀ z ∈ sums X ws, c+2*z ∈ sums Y (ws.map (2*·))
```

### L81　`RumorH1.Support.orbit_sum`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:81)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit_sum {t y : Nat} (hy : y ≤ t) (h : Nat) :
    ∃ z ∈ sums [0] (weights (t+h) h), z + run t y h = 2^h*y
```

### L105　`RumorH1.Support.orbit_mem`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:105)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem orbit_mem {t y : Nat} (hy : y ≤ t) (h : Nat) :
    run t y h % 2^h ∈ allowed (t+h) h
```

### L113　`RumorH1.Support.late_mem`

[公开 theorem](../全库检索.html#Xd77e6d982ab5:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem late_mem {t y h S : Nat} (hy : y ≤ t) (hs : t+h ≤ S) :
    run t y (S-t) % 2^h ∈ allowed S h
```
