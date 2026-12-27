# H1LayerPack　长历史终层的模标签和单射

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe74c91e313b3) · [源码文件](../../release_bundle/lean/H1LayerPack.lean) · [原始审计输出](../核查/Lean日志/4c4c2a4b604c0087_H1LayerPack.log)

本次归组为 发布。6 条公开定理，7 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `4c4c2a4b604c0087`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Support · cb00d4](H1Support_cb00d412.md)

**直接引用本版**　[H1Observe · 831df6](H1Observe_831df60f.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1LayerPack · b22c55](H1LayerPack_b22c5587.md)

## 版本出处

- [release_bundle/lean/H1LayerPack.lean](../全库检索.html#Xe74c91e313b3)

## 声明顺序与原签名


### L10　`RumorH1.LayerPack.double_mod`

[私有 theorem](../全库检索.html#Xe74c91e313b3:10)　公理依赖为 propext, Quot.sound

```lean
private theorem double_mod (P : Nat) (X : List Nat) (w : Nat) :
    (doubleList X w).map (·%P) = (X.map (·%P)) ++
      (X.map (·%P)).map (fun x => (x+w%P)%P)
```

### L16　`RumorH1.LayerPack.sums_mod`

[私有 theorem](../全库检索.html#Xe74c91e313b3:16)　公理依赖为 propext, Quot.sound

```lean
private theorem sums_mod (P : Nat) (X Y W V : List Nat)
    (hx : X.map (·%P) = Y.map (·%P)) (hw : W.map (·%P) = V.map (·%P)) :
    (sums X W).map (·%P) = (sums Y V).map (·%P)
```

### L32　`RumorH1.LayerPack.mass_mod`

[私有 theorem](../全库检索.html#Xe74c91e313b3:32)　公理依赖为 propext

```lean
private theorem mass_mod (h r : Nat) (X : List Nat) :
    mass (X.map (·%2^h)) h r = mass X h r
```

### L38　`RumorH1.LayerPack.allowed_shift`

[公开 theorem](../全库检索.html#Xe74c91e313b3:38)　公理依赖为 propext, Quot.sound

```lean
theorem allowed_shift {A h : Nat} (ha : h ≤ A) (q : Nat) :
    allowed (A+q*2^h) h = allowed A h
```

### L57　`RumorH1.LayerPack.Ticket`

[公开 structure](../全库检索.html#Xe74c91e313b3:57)　随模块编译

```lean
structure Ticket (h r : Nat)
```

### L68　`RumorH1.LayerPack.rank`

[公开 def](../全库检索.html#Xe74c91e313b3:68)　随模块编译

```lean
def rank {h r : Nat} (a : Ticket h r)
```

### L71　`RumorH1.LayerPack.key`

[公开 def](../全库检索.html#Xe74c91e313b3:71)　随模块编译

```lean
def key {h r : Nat} (a : Ticket h r)
```

### L73　`RumorH1.LayerPack.key_size`

[公开 theorem](../全库检索.html#Xe74c91e313b3:73)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem key_size {h r B : Nat} (a : Ticket h r) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    2*(key a).1 < 2^h ∧ B*(key a).2 < 2*2^h
```

### L83　`RumorH1.LayerPack.index_inj`

[私有 theorem](../全库检索.html#Xe74c91e313b3:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem index_inj {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l)
    (he : l.idxOf x = l.idxOf y) : x = y
```

### L90　`RumorH1.LayerPack.cop`

[私有 theorem](../全库检索.html#Xe74c91e313b3:90)　公理依赖为 propext, Quot.sound

```lean
private theorem cop {c : Nat} (h : c%2 = 1) (d : Nat) : Nat.Coprime (2^d) c
```

### L95　`RumorH1.LayerPack.ordered_collision`

[私有 theorem](../全库检索.html#Xe74c91e313b3:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem ordered_collision {h r : Nat} (a b : Ticket h r) (he : key a = key b)
    (hle : a.A ≤ b.A) : ∃ q, b.A = a.A + q * 2^(h+h)
```

### L137　`RumorH1.LayerPack.key_injective_mod`

[公开 theorem](../全库检索.html#Xe74c91e313b3:137)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem key_injective_mod {h r : Nat} {a b : Ticket h r} (he : key a = key b) :
    (a.A+h)%2^(h+h) = (b.A+h)%2^(h+h)
```

### L146　`RumorH1.LayerPack.last_odd`

[私有 theorem](../全库检索.html#Xe74c91e313b3:146)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem last_odd {A x h : Nat} (hh : 1 ≤ h) (hv : 0 < run A x (h-1))
    (hr : run A x h ≤ 1) : Cw (bits A x h) % 2 = 1
```

### L163　`RumorH1.LayerPack.ticket_of_hit`

[公开 theorem](../全库检索.html#Xe74c91e313b3:163)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ticket_of_hit {t y S h r : Nat} (hy : y ≤ t) (hh : 1 ≤ h)
    (hs : t+h+h ≤ S) (hr : r ≤ 1)
    (hp : 0 < run t y (S-t-1)) (hv : run t y (S-t) = r) :
    ∃ a : Ticket h r, a.A+h = S
```

### L189　`RumorH1.LayerPack.LongUnit`

[公开 def](../全库检索.html#Xe74c91e313b3:189)　随模块编译

```lean
def LongUnit (S : Nat) : Prop
```

### L192　`RumorH1.LayerPack.long_ticket`

[公开 theorem](../全库检索.html#Xe74c91e313b3:192)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem long_ticket {S h : Nat} (hu : LongUnit S) (hh : 1 ≤ h) (hs : 4*h ≤ S) :
    ∃ a : Ticket h 1, a.A+h = S
```

### L204　`RumorH1.LayerPack.LongUnitDies`

[公开 def](../全库检索.html#Xe74c91e313b3:204)　随模块编译

```lean
def LongUnitDies : Prop
```

### L206　`RumorH1.LayerPack.h1_iff_kept_long`

[公开 theorem](../全库检索.html#Xe74c91e313b3:206)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_kept_long : AllDie ↔ KeptWord ∧ LongUnitDies
```
