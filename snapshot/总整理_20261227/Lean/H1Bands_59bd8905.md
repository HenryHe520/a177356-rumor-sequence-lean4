# H1Bands　按分母分带后的选择计数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xef3e5fc061a5) · [源码文件](../../release_bundle/lean/H1Bands.lean) · [原始审计输出](../核查/Lean日志/59bd8905929bc457_H1Bands.log)

本次归组为 发布。6 条公开定理，3 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `59bd8905929bc457`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Grid · 96483b](H1Grid_96483bf8.md)

**直接引用本版**　[H1Prices · 04b681](H1Prices_04b68179.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Bands · 8d940f](H1Bands_8d940f82.md)

## 版本出处

- [release_bundle/lean/H1Bands.lean](../全库检索.html#Xef3e5fc061a5)

## 声明顺序与原签名


### L8　`RumorH1.Bands.prefix_est`

[私有 theorem](../全库检索.html#Xef3e5fc061a5:8)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem prefix_est (hx : x ≤ t) (hq : 0 < q)
    (hb : -(H : Int) ≤ E t x i p q (d+k) ∧ E t x i p q (d+k) ≤ H) :
    -(H : Int) ≤ R k*E t x i p q d ∧ R k*E t x i p q d ≤ H+q*R k
```

### L19　`RumorH1.Bands.weighted`

[私有 theorem](../全库检索.html#Xef3e5fc061a5:19)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem weighted {A : Int} (he : -(H : Int) ≤ A ∧ A ≤ H+q*R k)
    (hv : 0 < v ∧ v ≤ H) :
    -((H : Int)*H) ≤ v*A ∧ v*A ≤ (H : Int)*H+v*(q*R k)
```

### L29　`RumorH1.Bands.cross`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:29)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cross (hx : x ≤ t) (hq : 0 < q ∧ q ≤ H) (hv : 0 < v ∧ v ≤ H)
    (hb : -(H : Int) ≤ E t x i p q (d+k) ∧ E t x i p q (d+k) ≤ H)
    (hc : -(H : Int) ≤ E t x a u v (d+k) ∧ E t x a u v (d+k) ≤ H)
    (hd : 2*(q*v) ≤ R d) (hl : 4*((H : Int)*H) < R (d+k))
    (he : word t x i d = word t x a d) : v*p = q*u
```

### L46　`RumorH1.Bands.Reduced`

[公开 def](../全库检索.html#Xef3e5fc061a5:46)　随模块编译

```lean
def Reduced (p q : Int) : Prop
```

### L49　`RumorH1.Bands.reduce`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:49)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem reduce {u v : Int} (hv : 0 < v) :
    ∃ p q : Int, Reduced p q ∧ q ≤ v ∧ q*u = v*p
```

### L76　`RumorH1.Bands.Match`

[公开 structure](../全库检索.html#Xef3e5fc061a5:76)　随模块编译

```lean
structure Match (t x N l i : Nat) (p q : Int) : Prop
```

### L81　`RumorH1.Bands.Scale`

[公开 structure](../全库检索.html#Xef3e5fc061a5:81)　随模块编译

```lean
structure Scale (t x N l H J D : Nat) : Prop
```

### L91　`RumorH1.Bands.match_bounds`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:91)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem match_bounds (h : Scale t x N l H J D) (m : Match t x N l i p q) :
    i < N ∧ 0 < q ∧ q ≤ N ∧ (D : Int) < 2*(q+1) ∧
      ∀ k ≤ l, -(H : Int) ≤ E t x i p q k ∧ E t x i p q k ≤ H
```

### L106　`RumorH1.Bands.spacing`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:106)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem spacing (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (n : Match t x N l a u v) (hia : i < a)
    (hd : d ≤ l) (hq : 2*(q*v) ≤ R d)
    (tag : E t x i p q J = 0 ↔ E t x a u v J = 0)
    (hw : word t x i d = word t x a d) :
    q ≤ dt i a
```

### L131　`RumorH1.Bands.Class`

[公开 def](../全库检索.html#Xef3e5fc061a5:131)　随模块编译

```lean
def Class (t x N l J P Q : Nat) (z : Prop) (i : Nat) : Prop
```

### L134　`RumorH1.Bands.one_class`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:134)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem one_class {P Q B : Nat} {G : Nat → Prop} {xs : List (List Nat)}
    (h : Scale t x N l H J D) (hp : 0 < P) (hn : N ≤ B*P)
    (hd : d ≤ l) (hq : 2*((Q : Int)*Q) ≤ R d)
    (hc : ∀ i, G i → word t x i d ∈ xs) (z : Prop) :
    Fits (fun i => G i ∧ Class t x N l J P Q z i) (B*xs.length)
```

### L155　`RumorH1.Bands.budget`

[公开 def](../全库检索.html#Xef3e5fc061a5:155)　随模块编译

```lean
def budget (N D : Nat) (dict : Nat → List (List Nat)) : Nat → Nat
```

### L160　`RumorH1.Bands.packed`

[私有 theorem](../全库检索.html#Xef3e5fc061a5:160)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem packed {G : Nat → Prop} (h : Scale t x N l H J D)
    (hD : 4 ≤ D) (dict : Nat → List (List Nat))
    (hc : ∀ d ≤ l, ∀ i, G i → word t x i d ∈ dict d)
    (r : Nat) (hr : 2*r+1 ≤ l) :
    Fits (fun i => G i ∧ ∃ p q, Match t x N l i p q ∧ q ≤ ((2^r : Nat) : Int))
      (budget N D dict r)
```

### L207　`RumorH1.Bands.selected`

[公开 theorem](../全库检索.html#Xef3e5fc061a5:207)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem selected {G : Nat → Prop} (h : Scale t x N l H J D)
    (hD : 4 ≤ D) (dict : Nat → List (List Nat))
    (hc : ∀ d ≤ l, ∀ i, G i → word t x i d ∈ dict d)
    (hg : ∀ i, G i → i < N)
    (r : Nat) (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    Fits G (budget N D dict r + (dict l).length)
```
