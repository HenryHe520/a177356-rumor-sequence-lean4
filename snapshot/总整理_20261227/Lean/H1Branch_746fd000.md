# H1Branch　分枝容量的等号与下降

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd66cda99d122) · [源码文件](../../release_bundle/lean/H1Branch.lean) · [原始审计输出](../核查/Lean日志/746fd00062d68a54_H1Branch.log)

本次归组为 发布。9 条公开定理，4 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `746fd00062d68a54`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1WeightLoss · 0cecc1](H1WeightLoss_0cecc14a.md)

**直接引用本版**　[H1Potential · f866ee](H1Potential_f866ee1a.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Branch.lean](../全库检索.html#Xd66cda99d122)
- [历史存档/归档包/A177356_H1_density.zip!/H1Branch.lean](../全库检索.html#X0a0588cb44a1)
- [历史存档/归档包/H1_331_Lean.zip!/H1Branch.lean](../全库检索.html#X38bb0e65ff1c)
- [历史存档/归档包/H1_351_Lean.zip!/H1Branch.lean](../全库检索.html#X029528830e42)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Branch.lean](../全库检索.html#Xda2855565104)

## 声明顺序与原签名


### L8　`RumorH1.Branch.halve`

[公开 def](../全库检索.html#Xd66cda99d122:8)　随模块编译

```lean
def halve (u : Nat) : List Nat → List Nat
```

### L12　`RumorH1.Branch.kid`

[公开 def](../全库检索.html#Xd66cda99d122:12)　随模块编译

```lean
def kid (S : Nat) (X : List Nat) (u : Nat)
```

### L14　`RumorH1.Branch.freq`

[公开 def](../全库检索.html#Xd66cda99d122:14)　随模块编译

```lean
def freq (S : Nat) (X : List Nat) (k r : Nat)
```

### L17　`RumorH1.Branch.tree`

[公开 def](../全库检索.html#Xd66cda99d122:17)　随模块编译

```lean
def tree (f : Nat → Nat) (S : Nat) (X : List Nat) : Nat → Nat
```

### L21　`RumorH1.Branch.halve_len`

[公开 theorem](../全库检索.html#Xd66cda99d122:21)　公理依赖为 propext, Quot.sound

```lean
theorem halve_len (l : List Nat) : (halve 0 l).length + (halve 1 l).length = l.length
```

### L28　`RumorH1.Branch.kids`

[公开 theorem](../全库检索.html#Xd66cda99d122:28)　公理依赖为 propext, Quot.sound

```lean
theorem kids (S : Nat) (X : List Nat) :
    (kid S X 0).length + (kid S X 1).length = 2*X.length
```

### L35　`RumorH1.Branch.halve_append`

[私有 theorem](../全库检索.html#Xd66cda99d122:35)　公理依赖为 propext

```lean
private theorem halve_append (u : Nat) (l h : List Nat) :
    halve u (l++h) = halve u l ++ halve u h
```

### L43　`RumorH1.Branch.halve_shift`

[私有 theorem](../全库检索.html#Xd66cda99d122:43)　公理依赖为 propext, Quot.sound

```lean
private theorem halve_shift (w u : Nat) (l : List Nat) :
    halve u (l.map (· + 2*w)) = (halve u l).map (· + w)
```

### L53　`RumorH1.Branch.halve_sums`

[私有 theorem](../全库检索.html#Xd66cda99d122:53)　公理依赖为 propext, Quot.sound

```lean
private theorem halve_sums (u : Nat) (l ws : List Nat) :
    halve u (sums l (ws.map (2*·))) = sums (halve u l) ws
```

### L61　`RumorH1.Branch.halve_mass`

[私有 theorem](../全库检索.html#Xd66cda99d122:61)　公理依赖为 propext, Quot.sound

```lean
private theorem halve_mass (l : List Nat) (k r u : Nat) :
    mass l (k+1) (u+2*r) = mass (halve u l) k r
```

### L81　`RumorH1.Branch.weights_succ`

[公开 theorem](../全库检索.html#Xd66cda99d122:81)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem weights_succ (S k : Nat) :
    weights S (k+1) = S :: (weights (S-1) k).map (2*·)
```

### L93　`RumorH1.Branch.freq_succ`

[公开 theorem](../全库检索.html#Xd66cda99d122:93)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem freq_succ (S : Nat) (X : List Nat) (k u r : Nat) :
    freq S X (k+1) (u+2*r) = freq (S-1) (kid S X u) k r
```

### L99　`RumorH1.Branch.tree_le`

[公开 theorem](../全库检索.html#Xd66cda99d122:99)　公理依赖为 propext, Quot.sound

```lean
theorem tree_le (f : Nat → Nat) (hf : ∀ a, f a ≤ a) (S : Nat) (X : List Nat) (k : Nat) :
    tree f S X k ≤ 2^k*X.length
```

### L107　`RumorH1.Branch.tree_const_bound`

[公开 theorem](../全库检索.html#Xd66cda99d122:107)　公理依赖为 propext

```lean
theorem tree_const_bound (f : Nat → Nat) {m : Nat} (hf : ∀ a, f a ≤ m)
    (S : Nat) (X : List Nat) (k : Nat) : tree f S X k ≤ 2^k*m
```

### L115　`RumorH1.Branch.cap`

[公开 def](../全库检索.html#Xd66cda99d122:115)　随模块编译

```lean
def cap (m n : Nat)
```

### L117　`RumorH1.Branch.cap_bound`

[公开 theorem](../全库检索.html#Xd66cda99d122:117)　公理依赖为 propext, Quot.sound

```lean
theorem cap_bound (m S : Nat) (X : List Nat) (k : Nat) :
    tree (cap m) S X k ≤ 2^k * cap m X.length
```

### L127　`RumorH1.Branch.cap_eq_flat`

[公开 theorem](../全库检索.html#Xd66cda99d122:127)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cap_eq_flat {S k m : Nat} {X : List Nat} (hx : X.length = m)
    (he : tree (cap m) S X k = 2^k*m) : ∀ r, freq S X k r = m
```

### L153　`RumorH1.Branch.cap_drop`

[公开 theorem](../全库检索.html#Xd66cda99d122:153)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cap_drop {S k m v : Nat} {X : List Nat} (hs : k ≤ S)
    (hk : 128*v+640 ≤ 43*k) (hm : ¬ 2^(v+1) ∣ m) (hx : X.length = m) :
    tree (cap m) S X k + 1 ≤ 2^k * m
```
