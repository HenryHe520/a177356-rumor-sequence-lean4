# H1LayerPack　长历史终层的模标签和单射

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5917b9106d5b) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/b22c5587f1cfe535_H1LayerPack.log)

本次归组为 压缩包版本。6 条公开定理，7 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `b22c5587f1cfe535`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Support · 8ebe5e](H1Support_8ebe5e04.md)

**直接引用本版**　[Audit · 490af2](Audit_490af2ba.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1LayerPack · 4c4c2a](H1LayerPack_4c4c2a4b.md)

## 版本出处

- [历史存档/归档包/A177356_H1_density.zip!/H1LayerPack.lean](../全库检索.html#X321414b617aa)
- [历史存档/归档包/H1_331_Lean.zip!/H1LayerPack.lean](../全库检索.html#X5917b9106d5b)
- [历史存档/归档包/H1_351_Lean.zip!/H1LayerPack.lean](../全库检索.html#Xc3303a7750bd)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1LayerPack.lean](../全库检索.html#Xef69e6a45450)

## 声明顺序与原签名


### L10　`RumorH1.LayerPack.double_mod`

[私有 theorem](../全库检索.html#X5917b9106d5b:10)　公理依赖为 propext, Quot.sound

```lean
private theorem double_mod (P : Nat) (X : List Nat) (w : Nat) :
    (doubleList X w).map (·%P) = (X.map (·%P)) ++
      (X.map (·%P)).map (fun x => (x+w%P)%P)
```

### L16　`RumorH1.LayerPack.sums_mod`

[私有 theorem](../全库检索.html#X5917b9106d5b:16)　公理依赖为 propext, Quot.sound

```lean
private theorem sums_mod (P : Nat) (X Y W V : List Nat)
    (hx : X.map (·%P) = Y.map (·%P)) (hw : W.map (·%P) = V.map (·%P)) :
    (sums X W).map (·%P) = (sums Y V).map (·%P)
```

### L32　`RumorH1.LayerPack.mass_mod`

[私有 theorem](../全库检索.html#X5917b9106d5b:32)　公理依赖为 propext

```lean
private theorem mass_mod (h r : Nat) (X : List Nat) :
    mass (X.map (·%2^h)) h r = mass X h r
```

### L38　`RumorH1.LayerPack.allowed_shift`

[公开 theorem](../全库检索.html#X5917b9106d5b:38)　公理依赖为 propext, Quot.sound

```lean
theorem allowed_shift {A h : Nat} (ha : h ≤ A) (q : Nat) :
    allowed (A+q*2^h) h = allowed A h
```

### L57　`RumorH1.LayerPack.Ticket`

[公开 structure](../全库检索.html#X5917b9106d5b:57)　随模块编译

```lean
structure Ticket (h r : Nat)
```

### L68　`RumorH1.LayerPack.rank`

[公开 def](../全库检索.html#X5917b9106d5b:68)　随模块编译

```lean
def rank {h r : Nat} (a : Ticket h r)
```

### L71　`RumorH1.LayerPack.key`

[公开 def](../全库检索.html#X5917b9106d5b:71)　随模块编译

```lean
def key {h r : Nat} (a : Ticket h r)
```

### L73　`RumorH1.LayerPack.key_size`

[公开 theorem](../全库检索.html#X5917b9106d5b:73)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem key_size {h r B : Nat} (a : Ticket h r) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    2*(key a).1 < 2^h ∧ B*(key a).2 < 2*2^h
```

### L83　`RumorH1.LayerPack.index_inj`

[私有 theorem](../全库检索.html#X5917b9106d5b:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem index_inj {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l)
    (he : l.idxOf x = l.idxOf y) : x = y
```

### L90　`RumorH1.LayerPack.cop`

[私有 theorem](../全库检索.html#X5917b9106d5b:90)　公理依赖为 propext, Quot.sound

```lean
private theorem cop {c : Nat} (h : c%2 = 1) (d : Nat) : Nat.Coprime (2^d) c
```

### L95　`RumorH1.LayerPack.ordered_collision`

[私有 theorem](../全库检索.html#X5917b9106d5b:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem ordered_collision {h r : Nat} (a b : Ticket h r) (he : key a = key b)
    (hle : a.A ≤ b.A) : ∃ q, b.A = a.A + q * 2^(h+h)
```

### L137　`RumorH1.LayerPack.key_injective_mod`

[公开 theorem](../全库检索.html#X5917b9106d5b:137)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem key_injective_mod {h r : Nat} {a b : Ticket h r} (he : key a = key b) :
    (a.A+h)%2^(h+h) = (b.A+h)%2^(h+h)
```

### L146　`RumorH1.LayerPack.last_odd`

[私有 theorem](../全库检索.html#X5917b9106d5b:146)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem last_odd {A x h : Nat} (hh : 1 ≤ h) (hv : 0 < run A x (h-1))
    (hr : run A x h ≤ 1) : Cw (bits A x h) % 2 = 1
```

### L163　`RumorH1.LayerPack.ticket_of_hit`

[公开 theorem](../全库检索.html#X5917b9106d5b:163)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem ticket_of_hit {t y S h r : Nat} (hy : y ≤ t) (hh : 1 ≤ h)
    (hs : t+h+h ≤ S) (hr : r ≤ 1)
    (hp : 0 < run t y (S-t-1)) (hv : run t y (S-t) = r) :
    ∃ a : Ticket h r, a.A+h = S
```

### L189　`RumorH1.LayerPack.LongUnit`

[公开 def](../全库检索.html#X5917b9106d5b:189)　随模块编译

```lean
def LongUnit (S : Nat) : Prop
```

### L192　`RumorH1.LayerPack.long_ticket`

[公开 theorem](../全库检索.html#X5917b9106d5b:192)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem long_ticket {S h : Nat} (hu : LongUnit S) (hh : 1 ≤ h) (hs : 4*h ≤ S) :
    ∃ a : Ticket h 1, a.A+h = S
```

### L204　`RumorH1.LayerPack.LongUnitDies`

[公开 def](../全库检索.html#X5917b9106d5b:204)　随模块编译

```lean
def LongUnitDies : Prop
```

### L206　`RumorH1.LayerPack.h1_iff_kept_long`

[公开 theorem](../全库检索.html#X5917b9106d5b:206)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_kept_long : AllDie ↔ KeptWord ∧ LongUnitDies
```
