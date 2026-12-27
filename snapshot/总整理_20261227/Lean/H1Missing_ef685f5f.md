# H1Missing　平坦分布、缺层与整除

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb385a79c0c83) · [源码文件](../../release_bundle/lean/H1Missing.lean) · [原始审计输出](../核查/Lean日志/ef685f5f020e9f83_H1Missing.log)

本次归组为 发布。10 条公开定理，4 条私有定理，另有 7 条定义、类型或例子。复编通过，警告数 0。

版本键 `ef685f5f020e9f83`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[H1WeightLoss · 0cecc1](H1WeightLoss_0cecc14a.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Missing.lean](../全库检索.html#Xb385a79c0c83)
- [历史存档/归档包/A177356_H1_density.zip!/H1Missing.lean](../全库检索.html#X43b769f4a37c)
- [历史存档/归档包/H1_331_Lean.zip!/H1Missing.lean](../全库检索.html#X58532e64d3f8)
- [历史存档/归档包/H1_351_Lean.zip!/H1Missing.lean](../全库检索.html#X423eabad7755)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Missing.lean](../全库检索.html#X4fe64546236c)

## 声明顺序与原签名


### L8　`RumorH1.Missing.mass`

[公开 def](../全库检索.html#Xb385a79c0c83:8)　随模块编译

```lean
def mass (X : List Nat) (i r : Nat) : Nat
```

### L13　`RumorH1.Missing.doubleList`

[公开 def](../全库检索.html#Xb385a79c0c83:13)　随模块编译

```lean
def doubleList (X : List Nat) (w : Nat) : List Nat
```

### L16　`RumorH1.Missing.sums`

[公开 def](../全库检索.html#Xb385a79c0c83:16)　随模块编译

```lean
def sums (X : List Nat) : List Nat → List Nat
```

### L20　`RumorH1.Missing.Balanced`

[公开 def](../全库检索.html#Xb385a79c0c83:20)　随模块编译

```lean
def Balanced (X : List Nat) (i : Nat) : Prop
```

### L23　`RumorH1.Missing.MissingAt`

[公开 def](../全库检索.html#Xb385a79c0c83:23)　随模块编译

```lean
def MissingAt (ws : List Nat) (i : Nat) : Prop
```

### L26　`RumorH1.Missing.Flat`

[公开 def](../全库检索.html#Xb385a79c0c83:26)　随模块编译

```lean
def Flat (X : List Nat) (k : Nat) : Prop
```

### L29　`RumorH1.Missing.mass_zero`

[公开 theorem](../全库检索.html#Xb385a79c0c83:29)　公理依赖为 propext

```lean
theorem mass_zero (X : List Nat) (r : Nat) : mass X 0 r = X.length
```

### L34　`RumorH1.Missing.period`

[公开 theorem](../全库检索.html#Xb385a79c0c83:34)　公理依赖为 propext

```lean
theorem period (X : List Nat) (i r : Nat) :
    mass X i (r+2^i) = mass X i r
```

### L41　`RumorH1.Missing.period_mul`

[公开 theorem](../全库检索.html#Xb385a79c0c83:41)　公理依赖为 propext

```lean
theorem period_mul (X : List Nat) (i r u : Nat) :
    mass X i (r+u*2^i) = mass X i r
```

### L48　`RumorH1.Missing.mod_split`

[私有 theorem](../全库检索.html#Xb385a79c0c83:48)　公理依赖为 propext, Quot.sound

```lean
private theorem mod_split (a M : Nat) (hm : 0 < M) :
    (if a % M = 0 then 1 else 0) =
    (if a % (M*2) = 0 then 1 else 0) +
    (if (a+M) % (M*2) = 0 then 1 else 0)
```

### L70　`RumorH1.Missing.split_mass`

[公开 theorem](../全库检索.html#Xb385a79c0c83:70)　公理依赖为 propext, Quot.sound

```lean
theorem split_mass (X : List Nat) (i r : Nat) :
    mass X i r = mass X (i+1) r + mass X (i+1) (r+2^i)
```

### L79　`RumorH1.Missing.mass_append`

[私有 theorem](../全库检索.html#Xb385a79c0c83:79)　公理依赖为 propext

```lean
private theorem mass_append (X Y : List Nat) (i r : Nat) :
    mass (X++Y) i r = mass X i r + mass Y i r
```

### L85　`RumorH1.Missing.double_mass`

[公开 theorem](../全库检索.html#Xb385a79c0c83:85)　公理依赖为 propext, Quot.sound

```lean
theorem double_mass (X : List Nat) (w i r : Nat) :
    mass (doubleList X w) i r = mass X i r + mass X i (r+w)
```

### L96　`RumorH1.Missing.shift_dichotomy`

[私有 theorem](../全库检索.html#Xb385a79c0c83:96)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem shift_dichotomy (i w : Nat) :
    w % 2^(i+1) ≠ 2^i →
    (2^(i+1) ∣ w) ∨ ∃ b c : Nat, 2*b*w = 2^i + c*2^(i+1)
```

### L149　`RumorH1.Missing.cancel_double`

[公开 theorem](../全库检索.html#Xb385a79c0c83:149)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cancel_double {X : List Nat} {w i : Nat}
    (hw : w % 2^(i+1) ≠ 2^i) (hb : Balanced (doubleList X w) i) :
    Balanced X i
```

### L180　`RumorH1.Missing.cancel_sums`

[公开 theorem](../全库检索.html#Xb385a79c0c83:180)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cancel_sums {ws X : List Nat} {i : Nat} (hm : MissingAt ws i)
    (hb : Balanced (sums X ws) i) : Balanced X i
```

### L189　`RumorH1.Missing.flat_down`

[公开 theorem](../全库检索.html#Xb385a79c0c83:189)　公理依赖为 propext, Quot.sound

```lean
theorem flat_down {X : List Nat} {k : Nat} (hf : Flat X (k+1)) :
    Flat X k ∧ Balanced X k
```

### L197　`RumorH1.Missing.flat_balanced`

[公开 theorem](../全库检索.html#Xb385a79c0c83:197)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem flat_balanced {X : List Nat} {k : Nat} (hf : Flat X k) :
    ∀ i, i < k → Balanced X i
```

### L209　`RumorH1.Missing.missing`

[公开 def](../全库检索.html#Xb385a79c0c83:209)　随模块编译

```lean
noncomputable def missing (ws : List Nat) : Nat → Nat
```

### L213　`RumorH1.Missing.balance_divides`

[私有 theorem](../全库检索.html#Xb385a79c0c83:213)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem balance_divides {X ws : List Nat} {k : Nat}
    (hb : ∀ i, i < k → MissingAt ws i → Balanced X i) :
    ∀ j, j ≤ k → ∀ r, 2^(missing ws k - missing ws j) ∣ mass X j r
```

### L257　`RumorH1.Missing.flat_dvd`

[公开 theorem](../全库检索.html#Xb385a79c0c83:257)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem flat_dvd {X ws : List Nat} {k : Nat} (hf : Flat (sums X ws) k) :
    2^missing ws k ∣ X.length
```
