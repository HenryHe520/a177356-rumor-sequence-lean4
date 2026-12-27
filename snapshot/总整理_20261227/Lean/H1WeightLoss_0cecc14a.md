# H1WeightLoss　反向权重的线性缺层和非平坦性

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X55f5be76eaee) · [源码文件](../../release_bundle/lean/H1WeightLoss.lean) · [原始审计输出](../核查/Lean日志/0cecc14aef65b773_H1WeightLoss.log)

本次归组为 发布。7 条公开定理，9 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `0cecc14aef65b773`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Missing · ef685f](H1Missing_ef685f5f.md)

**直接引用本版**　[H1Branch · 746fd0](H1Branch_746fd000.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　无

## 版本出处

- [release_bundle/lean/H1WeightLoss.lean](../全库检索.html#X55f5be76eaee)
- [历史存档/归档包/A177356_H1_density.zip!/H1WeightLoss.lean](../全库检索.html#X250d5de45ec4)
- [历史存档/归档包/H1_331_Lean.zip!/H1WeightLoss.lean](../全库检索.html#Xb4d2c396bade)
- [历史存档/归档包/H1_351_Lean.zip!/H1WeightLoss.lean](../全库检索.html#X7e8245d70fd6)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1WeightLoss.lean](../全库检索.html#Xa27bb6aa5306)

## 声明顺序与原签名


### L8　`RumorH1.WeightLoss.weight`

[公开 def](../全库检索.html#X55f5be76eaee:8)　随模块编译

```lean
def weight (S j : Nat)
```

### L9　`RumorH1.WeightLoss.weights`

[公开 def](../全库检索.html#X55f5be76eaee:9)　随模块编译

```lean
def weights (S k : Nat)
```

### L10　`RumorH1.WeightLoss.Val`

[公开 def](../全库检索.html#X55f5be76eaee:10)　随模块编译

```lean
def Val (w i : Nat) : Prop
```

### L12　`RumorH1.WeightLoss.val_not_dvd`

[私有 theorem](../全库检索.html#X55f5be76eaee:12)　公理依赖为 propext, Quot.sound

```lean
private theorem val_not_dvd {w i : Nat} (h : Val w i) :
    ¬ 2^(i+1) ∣ w
```

### L20　`RumorH1.WeightLoss.val_dvd`

[私有 theorem](../全库检索.html#X55f5be76eaee:20)　公理依赖为 propext, Quot.sound

```lean
private theorem val_dvd {w i : Nat} (h : Val w i) : 2^i ∣ w
```

### L25　`RumorH1.WeightLoss.val_unique`

[公开 theorem](../全库检索.html#X55f5be76eaee:25)　公理依赖为 propext, Quot.sound

```lean
theorem val_unique {w i j : Nat} (hi : Val w i) (hj : Val w j) : i = j
```

### L31　`RumorH1.WeightLoss.weight_val`

[公开 theorem](../全库检索.html#X55f5be76eaee:31)　公理依赖为 propext

```lean
theorem weight_val {S j l : Nat} (h : Val (S-j) l) :
    Val (weight S j) (j+l)
```

### L36　`RumorH1.WeightLoss.skip`

[公开 def](../全库检索.html#X55f5be76eaee:36)　随模块编译

```lean
def skip (n : Nat) : Bool
```

### L39　`RumorH1.WeightLoss.relocate`

[私有 theorem](../全库检索.html#X55f5be76eaee:39)　公理依赖为 propext, Quot.sound

```lean
private theorem relocate {S k i j : Nat} (hs : k ≤ S) (hi : i < k)
    (hj : j < k) (hv : Val (weight S j) i) :
    ∃ u, u < k ∧ skip (S-u) = false ∧ Val (weight S u) i
```

### L63　`RumorH1.WeightLoss.tag`

[公开 def](../全库检索.html#X55f5be76eaee:63)　随模块编译

```lean
noncomputable def tag (w : Nat)
```

### L66　`RumorH1.WeightLoss.tag_val`

[公开 theorem](../全库检索.html#X55f5be76eaee:66)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem tag_val {w i : Nat} (h : Val w i) : tag w = i
```

### L75　`RumorH1.WeightLoss.present_len`

[私有 theorem](../全库检索.html#X55f5be76eaee:75)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem present_len (ws : List Nat) (k : Nat) :
    ((List.range k).filter (fun i => decide (¬ MissingAt ws i))).length +
      missing ws k = k
```

### L84　`RumorH1.WeightLoss.skip_le_missing`

[公开 theorem](../全库检索.html#X55f5be76eaee:84)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem skip_le_missing {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => skip (S-j)) ≤ missing (weights S k) k
```

### L125　`RumorH1.WeightLoss.count4`

[私有 theorem](../全库检索.html#X55f5be76eaee:125)　公理依赖为 propext, Quot.sound

```lean
private theorem count4 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%4 = 2)) +
    (S-k+2)/4 = (S+2)/4
```

### L136　`RumorH1.WeightLoss.count16`

[私有 theorem](../全库检索.html#X55f5be76eaee:136)　公理依赖为 propext, Quot.sound

```lean
private theorem count16 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%16 = 8)) +
    (S-k+8)/16 = (S+8)/16
```

### L147　`RumorH1.WeightLoss.count64`

[私有 theorem](../全库检索.html#X55f5be76eaee:147)　公理依赖为 propext, Quot.sound

```lean
private theorem count64 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%64 = 32)) +
    (S-k+32)/64 = (S+32)/64
```

### L158　`RumorH1.WeightLoss.count128`

[私有 theorem](../全库检索.html#X55f5be76eaee:158)　公理依赖为 propext, Quot.sound

```lean
private theorem count128 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%128 = 64)) +
    (S-k+64)/128 = (S+64)/128
```

### L169　`RumorH1.WeightLoss.count_add`

[私有 theorem](../全库检索.html#X55f5be76eaee:169)　公理依赖为 propext, Quot.sound

```lean
private theorem count_add (S : Nat) (l : List Nat) :
    l.countP (fun j => skip (S-j)) =
      l.countP (fun j => decide ((S-j)%4 = 2)) +
      l.countP (fun j => decide ((S-j)%16 = 8)) +
      l.countP (fun j => decide ((S-j)%64 = 32)) +
      l.countP (fun j => decide ((S-j)%128 = 64))
```

### L181　`RumorH1.WeightLoss.loss`

[公开 theorem](../全库检索.html#X55f5be76eaee:181)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem loss {S k : Nat} (hs : k ≤ S) :
    43*k ≤ 128*missing (weights S k) k + 512
```

### L199　`RumorH1.WeightLoss.flat_requires`

[公开 theorem](../全库检索.html#X55f5be76eaee:199)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem flat_requires {S k d : Nat} {X : List Nat} (hs : k ≤ S)
    (hd : 128*d+512 ≤ 43*k) (hf : Flat (sums X (weights S k)) k) :
    2^d ∣ X.length
```

### L206　`RumorH1.WeightLoss.nonflat`

[公开 theorem](../全库检索.html#X55f5be76eaee:206)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem nonflat {S k v : Nat} {X : List Nat} (hs : k ≤ S)
    (hk : 128*v+640 ≤ 43*k) (hv : ¬ 2^(v+1) ∣ X.length) :
    ¬ Flat (sums X (weights S k)) k
```
