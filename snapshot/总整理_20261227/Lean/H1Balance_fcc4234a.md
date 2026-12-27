# H1Balance　中心平衡与单位首零的端点关系

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xefd277f0156e) · [源码文件](../../研究资料/R27/H1Balance.lean) · [原始审计输出](../核查/Lean日志/fcc4234af9775f00_H1Balance.log)

本次归组为 R25–35。16 条公开定理，5 条私有定理，另有 8 条定义、类型或例子。复编通过，警告数 0。

版本键 `fcc4234af9775f00`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PrefixCount · 26da16](H1PrefixCount_26da16c4.md)

**直接引用本版**　[H1Columns · fa811f](H1Columns_fa811f61.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R27/H1Balance.lean](../全库检索.html#Xefd277f0156e)

## 声明顺序与原签名


### L25　`RumorH1.Balance.posValidWord`

[公开 def](../全库检索.html#Xefd277f0156e:25)　随模块编译

```lean
def posValidWord (T r : Nat) (w : List Nat) : Bool
```

### L30　`RumorH1.Balance.posMh`

[公开 def](../全库检索.html#Xefd277f0156e:30)　随模块编译

```lean
def posMh (T r h : Nat) : Nat
```

### L34　`RumorH1.Balance.topUnits`

[公开 def](../全库检索.html#Xefd277f0156e:34)　随模块编译

```lean
def topUnits (T r : Nat) : Nat → Nat
```

### L39　`RumorH1.Balance.runUnits`

[公开 def](../全库检索.html#Xefd277f0156e:39)　随模块编译

```lean
def runUnits (T r : Nat) : Nat → Nat
```

### L43　`RumorH1.Balance.Mh_split_pos_zero_list`

[私有 theorem](../全库检索.html#Xefd277f0156e:43)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem Mh_split_pos_zero_list (T r h : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    ws.countP (validWord T r) =
      ws.countP (posValidWord T r) +
      ws.countP (fun w => decide (weight T w = 2 ^ h * r))
```

### L85　`RumorH1.Balance.Mh_eq_posMh_add_polyCoeff`

[公开 theorem](../全库检索.html#Xefd277f0156e:85)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_eq_posMh_add_polyCoeff (T r h : Nat) :
    Mh T r h = posMh T r h + polyCoeff T h (2 ^ h * r)
```

### L91　`RumorH1.Balance.pos_child_zero`

[私有 theorem](../全库检索.html#Xefd277f0156e:91)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pos_child_zero {T r : Nat} {w : List Nat} :
    posValidWord T r (w ++ [0]) = true ↔
      posValidWord T r w = true ∧
      2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2
```

### L101　`RumorH1.Balance.pos_child_one`

[私有 theorem](../全库检索.html#Xefd277f0156e:101)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem pos_child_one {T r : Nat} {w : List Nat} :
    posValidWord T r (w ++ [1]) = true ↔
      posValidWord T r w = true ∧
      T + w.length + 2 ≤ 2 * (2 ^ w.length * r - weight T w)
```

### L111　`RumorH1.Balance.posValid_forces_midpoint_iff_top_one`

[私有 theorem](../全库检索.html#Xefd277f0156e:111)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem posValid_forces_midpoint_iff_top_one {T r h : Nat}
    (hr1 : 1 ≤ r) (hrT : r ≤ T) {w : List Nat}
    (hbw : Binary w) (hlw : w.length = h) (hpv : posValidWord T r w = true) :
    2 * (2 ^ w.length * r - weight T w) = T + w.length + 2 ↔
      top T r (h + 1) = 1
```

### L138　`RumorH1.Balance.countP_extend_posValid`

[私有 theorem](../全库检索.html#Xefd277f0156e:138)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem countP_extend_posValid {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (ws : List (List Nat)) (hws : ∀ w ∈ ws, Binary w ∧ w.length = h) :
    (extendWords ws).countP (posValidWord T r) =
      (if top T r (h + 1) = 1 then 2 else 1) * ws.countP (posValidWord T r)
```

### L189　`RumorH1.Balance.posMh_eq_two_pow`

[公开 theorem](../全库检索.html#Xefd277f0156e:189)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem posMh_eq_two_pow {T r : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) (h : Nat) :
    posMh T r h = 2 ^ topUnits T r h
```

### L213　`RumorH1.Balance.Mh_closed_form`

[公开 theorem](../全库检索.html#Xefd277f0156e:213)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_closed_form {T r : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) (h : Nat) :
    Mh T r h = 2 ^ topUnits T r h + polyCoeff T h (2 ^ h * r)
```

### L217　`RumorH1.Balance.topUnits_eq_runUnits_of_alive`

[公开 theorem](../全库检索.html#Xefd277f0156e:217)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem topUnits_eq_runUnits_of_alive {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (halive : 1 ≤ run T r h) : topUnits T r h = runUnits T r h
```

### L236　`RumorH1.Balance.two_pow_runUnits_le_Mh`

[公开 theorem](../全库检索.html#Xefd277f0156e:236)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_pow_runUnits_le_Mh {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (halive : 1 ≤ run T r h) :
    2 ^ runUnits T r h ≤ Mh T r h
```

### L245　`RumorH1.Balance.balAt`

[公开 def](../全库检索.html#Xefd277f0156e:245)　随模块编译

```lean
def balAt (m z : Nat) : Int
```

### L249　`RumorH1.Balance.bal`

[公开 def](../全库检索.html#Xefd277f0156e:249)　随模块编译

```lean
def bal (T r k : Nat) : Int
```

### L253　`RumorH1.Balance.sgnBit`

[公开 def](../全库检索.html#Xefd277f0156e:253)　随模块编译

```lean
def sgnBit (m z : Nat) : Int
```

### L257　`RumorH1.Balance.signedSum`

[公开 def](../全库检索.html#Xefd277f0156e:257)　随模块编译

```lean
def signedSum : Nat → List Nat → Int
```

### L264　`RumorH1.Balance.balAt_parity`

[公开 theorem](../全库检索.html#Xefd277f0156e:264)　公理依赖为 propext, Quot.sound

```lean
theorem balAt_parity (m z : Nat) :
    ∃ q : Int, balAt m z - ((m : Nat) : Int) = 2 * q
```

### L271　`RumorH1.Balance.balAt_mirror`

[公开 theorem](../全库检索.html#Xefd277f0156e:271)　公理依赖为 propext, Quot.sound

```lean
theorem balAt_mirror {m z : Nat} (hz : z ≤ m + 2) :
    balAt m (m + 2 - z) = - balAt m z
```

### L277　`RumorH1.Balance.bal_center_trichotomy`

[公开 theorem](../全库检索.html#Xefd277f0156e:277)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bal_center_trichotomy {m z : Nat} (_hm : 2 ≤ m) (hz1 : 1 ≤ z) (hzm : z ≤ m) :
    (balAt m z = 1 ↔ (2 * z) % (m + 1) = 0) ∧
    (balAt m z = 0 ↔ (2 * z) % (m + 1) = 1) ∧
    (balAt m z = -1 ↔ m + 1 ≤ 2 * z ∧ (2 * z) % (m + 1) = 2)
```

### L294　`RumorH1.Balance.bal_step`

[公开 theorem](../全库检索.html#Xefd277f0156e:294)　公理依赖为 propext, Quot.sound

```lean
theorem bal_step {T r k : Nat} (hrT : r ≤ T)
    (_hpos : 1 ≤ run T r k) (halive : bal T r k ≠ 1) :
    (2 ≤ bal T r k → sgnBit (T + k) (run T r k) = -1) ∧
    (bal T r k ≤ 0 → sgnBit (T + k) (run T r k) = 1) ∧
    bal T r (k + 1) =
      2 * bal T r k + sgnBit (T + k) (run T r k) * ((T + k + 1 : Nat) : Int)
```

### L319　`RumorH1.Balance.natAbs_bal_step`

[公开 theorem](../全库检索.html#Xefd277f0156e:319)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem natAbs_bal_step {T r k : Nat} (hrT : r ≤ T)
    (hpos : 1 ≤ run T r k) (halive : bal T r k ≠ 1) :
    (bal T r (k + 1)).natAbs =
      (2 * ((bal T r k).natAbs : Int) - ((T + k + 1 : Nat) : Int)).natAbs
```

### L331　`RumorH1.Balance.signedSum_eq_weight`

[公开 theorem](../全库检索.html#Xefd277f0156e:331)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem signedSum_eq_weight (T : Nat) (w : List Nat) :
    signedSum T w =
      2 * ((weight T w : Nat) : Int) -
      (((T + 2 : Nat) : Int) * ((2 ^ w.length : Nat) : Int) -
        ((T + w.length + 2 : Nat) : Int))
```

### L353　`RumorH1.Balance.bal_eq_signedSum`

[公开 theorem](../全库检索.html#Xefd277f0156e:353)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bal_eq_signedSum {T r : Nat} (hrT : r ≤ T) (h : Nat) :
    bal T r h =
      ((2 ^ h : Nat) : Int) * bal T r 0 + signedSum T (bits T r h)
```

### L373　`RumorH1.Balance.unit_segment_signedSum`

[公开 theorem](../全库检索.html#Xefd277f0156e:373)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_segment_signedSum {s : Nat} (hs : 1 ≤ s) (k : Nat) :
    signedSum (s - 1) (1 :: bits s 1 k) = bal s 1 k
```

### L383　`RumorH1.Balance.unit_return_balance_iff`

[公开 theorem](../全库检索.html#Xefd277f0156e:383)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_return_balance_iff {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h) :
    run s 1 h = 1 ↔
      signedSum (s - 1) (1 :: bits s 1 (h - 1)) = 0
```

### L405　`RumorH1.Balance.unit_zero_balance_iff`

[公开 theorem](../全库检索.html#Xefd277f0156e:405)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_zero_balance_iff {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hpos : 1 ≤ run s 1 (h - 1)) :
    run s 1 h = 0 ↔
      signedSum (s - 1) (1 :: bits s 1 (h - 1)) = 1
```

### L423　`RumorH1.Balance.unit_first_zero_endpoints_pos`

[公开 theorem](../全库检索.html#Xefd277f0156e:423)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_first_zero_endpoints_pos {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hpos : 1 ≤ run s 1 (h - 1)) (hz : run s 1 h = 0)
    (hno_unit : ∀ j, 1 ≤ j → j < h → run s 1 j ≠ 1) :
    0 < bal s 1 0 ∧ 0 < bal s 1 (h - 1) ∧
      ∀ k, k + 1 < h → bal s 1 k ≠ 0
```
