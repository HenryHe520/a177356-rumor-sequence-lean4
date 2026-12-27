# H1Quarter　模像密度四分之一次幂的显式整数界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X9c1845b69842) · [源码文件](../../release_bundle/lean/H1Quarter.lean) · [原始审计输出](../核查/Lean日志/94ce2d5cdd90f038_H1Quarter.log)

本次归组为 发布。8 条公开定理，3 条私有定理，另有 4 条定义、类型或例子。复编通过，警告数 0。

版本键 `94ce2d5cdd90f038`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Potential · f866ee](H1Potential_f866ee1a.md)

**直接引用本版**　[H1Support · cb00d4](H1Support_cb00d412.md) · [Audit · 17d89f](Audit_17d89f59.md) · [H1Support · 8ebe5e](H1Support_8ebe5e04.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1Quarter.lean](../全库检索.html#X9c1845b69842)
- [历史存档/归档包/A177356_H1_density.zip!/H1Quarter.lean](../全库检索.html#X695427e2bf18)
- [历史存档/归档包/H1_331_Lean.zip!/H1Quarter.lean](../全库检索.html#X9ac40d413091)
- [历史存档/归档包/H1_351_Lean.zip!/H1Quarter.lean](../全库检索.html#X3b8236ee141f)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Quarter.lean](../全库检索.html#X9d3852954d57)

## 声明顺序与原签名


### L7　`RumorH1.Quarter.ord`

[公开 def](../全库检索.html#X9c1845b69842:7)　随模块编译

```lean
def ord (m : Nat) : Nat
```

### L12　`RumorH1.Quarter.block`

[公开 def](../全库检索.html#X9c1845b69842:12)　随模块编译

```lean
def block (v : Nat)
```

### L13　`RumorH1.Quarter.K`

[公开 def](../全库检索.html#X9c1845b69842:13)　随模块编译

```lean
def K (m : Nat)
```

### L15　`RumorH1.Quarter.ord_nd`

[公开 theorem](../全库检索.html#X9c1845b69842:15)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ord_nd {m : Nat} (hm : 0 < m) : ¬ 2^(ord m+1) ∣ m
```

### L32　`RumorH1.Quarter.valid_K`

[公开 theorem](../全库检索.html#X9c1845b69842:32)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem valid_K : Schedule K
```

### L38　`RumorH1.Quarter.linear_pow`

[私有 theorem](../全库检索.html#X9c1845b69842:38)　公理依赖为 propext, Quot.sound

```lean
private theorem linear_pow (a : Nat) : a+1 ≤ 2^a
```

### L45　`RumorH1.Quarter.block_bound`

[公开 theorem](../全库检索.html#X9c1845b69842:45)　公理依赖为 propext, Quot.sound

```lean
theorem block_bound (v : Nat) :
    block v * (2^(block v)+1) ≤ 2^24 * 2^(3*v)
```

### L62　`RumorH1.Quarter.energy`

[公开 def](../全库检索.html#X9c1845b69842:62)　随模块编译

```lean
def energy : Nat → Nat
```

### L66　`RumorH1.Quarter.cost_energy`

[公开 theorem](../全库检索.html#X9c1845b69842:66)　公理依赖为 propext, Quot.sound

```lean
theorem cost_energy (n : Nat) : cost K n ≤ 2^24 * energy n
```

### L73　`RumorH1.Quarter.odd_term`

[私有 theorem](../全库检索.html#X9c1845b69842:73)　公理依赖为 propext, Quot.sound

```lean
private theorem odd_term (n : Nat) : ord (2*n+1) = 0
```

### L77　`RumorH1.Quarter.even_term`

[私有 theorem](../全库检索.html#X9c1845b69842:77)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem even_term (n : Nat) :
    2^(3*ord (2*(n+1))) = 8*2^(3*ord (n+1))
```

### L86　`RumorH1.Quarter.energy_even`

[公开 theorem](../全库检索.html#X9c1845b69842:86)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem energy_even (n : Nat) : energy (2*n) = 8*energy n + n
```

### L96　`RumorH1.Quarter.energy_cube`

[公开 theorem](../全库检索.html#X9c1845b69842:96)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem energy_cube (n : Nat) : energy n + n ≤ 2*n*n*n
```

### L112　`RumorH1.Quarter.cost_cube`

[公开 theorem](../全库检索.html#X9c1845b69842:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cost_cube (n : Nat) : cost K n ≤ 2^25*n*n*n
```

### L121　`RumorH1.Quarter.support_quarter`

[公开 theorem](../全库检索.html#X9c1845b69842:121)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem support_quarter {S h B : Nat} (hs : h ≤ S) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    B * tree live S [0] h ≤ 2*2^h
```
