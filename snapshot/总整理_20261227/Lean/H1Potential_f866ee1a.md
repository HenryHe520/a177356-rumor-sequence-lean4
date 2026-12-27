# H1Potential　势函数对有限支撑集的控制

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd8613b5365a3) · [源码文件](../../release_bundle/lean/H1Potential.lean) · [原始审计输出](../核查/Lean日志/f866ee1ad9eb9a8c_H1Potential.log)

本次归组为 发布。8 条公开定理，1 条私有定理，另有 7 条定义、类型或例子。复编通过，警告数 0。

版本键 `f866ee1ad9eb9a8c`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Branch · 746fd0](H1Branch_746fd000.md)

**直接引用本版**　[H1Quarter · 94ce2d](H1Quarter_94ce2d5c.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Potential.lean](../全库检索.html#Xd8613b5365a3)
- [历史存档/归档包/A177356_H1_density.zip!/H1Potential.lean](../全库检索.html#X662cdc91b9b8)
- [历史存档/归档包/H1_331_Lean.zip!/H1Potential.lean](../全库检索.html#X7504fd260d34)
- [历史存档/归档包/H1_351_Lean.zip!/H1Potential.lean](../全库检索.html#X1bb0ec39d9fd)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Potential.lean](../全库检索.html#X53e37bb981d3)

## 声明顺序与原签名


### L7　`RumorH1.Potential.live`

[公开 def](../全库检索.html#Xd8613b5365a3:7)　随模块编译

```lean
def live (n : Nat)
```

### L9　`RumorH1.Potential.bank`

[公开 def](../全库检索.html#Xd8613b5365a3:9)　随模块编译

```lean
def bank (m S : Nat) (X : List Nat) : Nat → Nat
```

### L13　`RumorH1.Potential.account`

[公开 def](../全库检索.html#Xd8613b5365a3:13)　随模块编译

```lean
def account (m S : Nat) (X : List Nat) (k : Nat)
```

### L15　`RumorH1.Potential.bank_balance`

[公开 theorem](../全库检索.html#Xd8613b5365a3:15)　公理依赖为 propext, Quot.sound

```lean
theorem bank_balance (m S : Nat) (X : List Nat) (k : Nat) :
    bank m (S-1) (kid S X 0) k + bank m (S-1) (kid S X 1) k +
      2*(2^k * cap m X.length) =
    2 * bank m S X k + 2 * tree (cap m) S X k
```

### L25　`RumorH1.Potential.bank_bound`

[公开 theorem](../全库检索.html#Xd8613b5365a3:25)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bank_bound (m S : Nat) (X : List Nat) (k : Nat) :
    bank m S X k ≤ k * 2^k * X.length
```

### L34　`RumorH1.Potential.spend`

[公开 theorem](../全库检索.html#Xd8613b5365a3:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem spend {m S v k : Nat} (hs : 1 ≤ S) (X : List Nat)
    (hk : 128*v+640 ≤ 43*k) (hm : ¬ 2^(v+1) ∣ m) :
    account m (S-1) (kid S X 0) k + account m (S-1) (kid S X 1) k +
      2 * (if X.length = m then 1 else 0) ≤ 2 * account m S X k
```

### L53　`RumorH1.Potential.Schedule`

[公开 def](../全库检索.html#Xd8613b5365a3:53)　随模块编译

```lean
def Schedule (K : Nat → Nat) : Prop
```

### L56　`RumorH1.Potential.pot`

[公开 def](../全库检索.html#Xd8613b5365a3:56)　随模块编译

```lean
def pot (K : Nat → Nat) (S : Nat) (X : List Nat) : Nat → Nat
```

### L60　`RumorH1.Potential.cost`

[公开 def](../全库检索.html#Xd8613b5365a3:60)　随模块编译

```lean
def cost (K : Nat → Nat) : Nat → Nat
```

### L64　`RumorH1.Potential.pot_bound`

[公开 theorem](../全库检索.html#Xd8613b5365a3:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pot_bound (K : Nat → Nat) (S n : Nat) :
    pot K S [0] n ≤ cost K n
```

### L74　`RumorH1.Potential.small`

[公开 def](../全库检索.html#Xd8613b5365a3:74)　随模块编译

```lean
def small (n x : Nat)
```

### L76　`RumorH1.Potential.pot_spend`

[公开 theorem](../全库检索.html#Xd8613b5365a3:76)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pot_spend {K : Nat → Nat} (hw : Schedule K) {S : Nat} (hs : 1 ≤ S)
    (X : List Nat) (n : Nat) :
    pot K (S-1) (kid S X 0) n + pot K (S-1) (kid S X 1) n +
      2 * small n X.length ≤ 2 * pot K S X n
```

### L92　`RumorH1.Potential.support_bound`

[公开 theorem](../全库检索.html#Xd8613b5365a3:92)　公理依赖为 propext, Quot.sound

```lean
theorem support_bound (S : Nat) (X : List Nat) (h : Nat) :
    tree live S X h ≤ 2^h * live X.length
```

### L101　`RumorH1.Potential.one_level`

[私有 theorem](../全库检索.html#Xd8613b5365a3:101)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem one_level {K : Nat → Nat} (hw : Schedule K) {S : Nat} (hs : 1 ≤ S)
    (X : List Nat) (n : Nat) :
    (n+1) * (pot K (S-1) (kid S X 0) n + pot K (S-1) (kid S X 1) n) +
      2*((n+1)*live X.length) ≤
      2*X.length + 2*((n+1)*pot K S X n)
```

### L112　`RumorH1.Potential.support_cost`

[公开 theorem](../全库检索.html#Xd8613b5365a3:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem support_cost {K : Nat → Nat} (hw : Schedule K) (n : Nat)
    {S h : Nat} (hs : h ≤ S) (X : List Nat) :
    h*((n+1)*tree live S X h) ≤ 2^h*(h*X.length + (n+1)*pot K S X n)
```

### L126　`RumorH1.Potential.finite_bound`

[公开 theorem](../全库检索.html#Xd8613b5365a3:126)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem finite_bound {K : Nat → Nat} (hw : Schedule K) (n : Nat)
    {S h : Nat} (hs : h ≤ S) :
    h*((n+1)*tree live S [0] h) ≤ 2^h*(h + (n+1)*cost K n)
```
