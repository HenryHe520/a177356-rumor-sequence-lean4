# H1PlateauProduct　平台乘积与端点读数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xd371d75b82fe) · [源码文件](../../研究资料/R34/H1PlateauProduct.lean) · [原始审计输出](../核查/Lean日志/af2f3f79edab80fb_H1PlateauProduct.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `af2f3f79edab80fb`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1TaggedColumn · 955a61](H1TaggedColumn_955a617d.md)

**直接引用本版**　[H1TaggedGrowth · 5ea3bf](H1TaggedGrowth_5ea3bf84.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1PlateauProduct.lean](../全库检索.html#Xd371d75b82fe)

## 声明顺序与原签名


### L7　`RumorH1.PlateauProduct.pair`

[公开 def](../全库检索.html#Xd371d75b82fe:7)　随模块编译

```lean
def pair (Y u h : Nat)
```

### L9　`RumorH1.PlateauProduct.factors`

[公开 def](../全库检索.html#Xd371d75b82fe:9)　随模块编译

```lean
def factors (Y : Nat) (c : Nat → Nat) : Nat → Nat
```

### L13　`RumorH1.PlateauProduct.split_return`

[公开 theorem](../全库检索.html#Xd371d75b82fe:13)　公理依赖为 propext, Quot.sound

```lean
theorem split_return {t z d} (ht : 4 ≤ t) (hz : 1 ≤ z) (hu : z ≤ t)
    (hf : FirstSmall t z d 1) (Y k : Nat) :
    tagged Y t z z (d+k) = Y^(mirrors t z d)*pair Y (t+d) k ∧
    tagged Y t z (t+2-z) (d+k) = (if z=1 then Y else 1)*pair Y (t+d) k
```

### L49　`RumorH1.PlateauProduct.link_product`

[公开 theorem](../全库检索.html#Xd371d75b82fe:49)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem link_product {u v} (ht : 16 ≤ u) (hl : Link u v) (Y k : Nat) :
    pair Y u (v-u+k) = (Y^(mirrors u 1 (v-u))+Y)*pair Y v k
```

### L57　`RumorH1.PlateauProduct.prefix_product`

[公开 theorem](../全库检索.html#Xd371d75b82fe:57)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem prefix_product {s} (hc : Chain s) (Y n k : Nat) :
    pair Y (s 0) (s n-s 0+k) = factors Y (digit s) n * pair Y (s n) k
```

### L68　`RumorH1.PlateauProduct.pair_one`

[公开 theorem](../全库检索.html#Xd371d75b82fe:68)　公理依赖为 propext, Quot.sound

```lean
theorem pair_one {u} (hu : 4 ≤ u) (Y : Nat) : pair Y u 1=1
```

### L74　`RumorH1.PlateauProduct.endpoint`

[公开 theorem](../全库检索.html#Xd371d75b82fe:74)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem endpoint {s} (hc : Chain s) (Y n : Nat) :
    pair Y (s 0) (s n-s 0+1) = factors Y (digit s) n
```

### L79　`RumorH1.PlateauProduct.readout_pair`

[公开 theorem](../全库检索.html#Xd371d75b82fe:79)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem readout_pair {u} (hu : 4 ≤ u) (ho : u%2=1) (h : Nat) :
    readout u h = pair 1 u h
```
