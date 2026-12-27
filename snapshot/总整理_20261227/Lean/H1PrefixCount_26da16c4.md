# H1PrefixCount　可延续前缀重数及多项式窗口

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X69ea84f88118) · [源码文件](../../研究资料/R27/H1PrefixCount.lean) · [原始审计输出](../核查/Lean日志/26da16c4db8ed51e_H1PrefixCount.log)

本次归组为 R25–35。18 条公开定理，18 条私有定理，另有 8 条定义、类型或例子。复编通过，警告数 0。

版本键 `26da16c4db8ed51e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Observe · 831df6](H1Observe_831df60f.md)

**直接引用本版**　[H1Balance · fcc423](H1Balance_fcc4234a.md) · [H1ThirdLock · f8773f](H1ThirdLock_f8773f91.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R27/H1PrefixCount.lean](../全库检索.html#X69ea84f88118)

## 声明顺序与原签名


### L22　`RumorH1.PrefixCount.weight`

[公开 def](../全库检索.html#X69ea84f88118:22)　随模块编译

```lean
def weight (T : Nat) (w : List Nat) : Nat
```

### L26　`RumorH1.PrefixCount.validWord`

[公开 def](../全库检索.html#X69ea84f88118:26)　随模块编译

```lean
def validWord (T r : Nat) (w : List Nat) : Bool
```

### L31　`RumorH1.PrefixCount.extendWords`

[公开 def](../全库检索.html#X69ea84f88118:31)　随模块编译

```lean
def extendWords : List (List Nat) → List (List Nat)
```

### L36　`RumorH1.PrefixCount.words`

[公开 def](../全库检索.html#X69ea84f88118:36)　随模块编译

```lean
def words : Nat → List (List Nat)
```

### L41　`RumorH1.PrefixCount.Mh`

[公开 def](../全库检索.html#X69ea84f88118:41)　随模块编译

```lean
def Mh (T r h : Nat) : Nat
```

### L46　`RumorH1.PrefixCount.polyCoeff`

[公开 def](../全库检索.html#X69ea84f88118:46)　随模块编译

```lean
def polyCoeff (T : Nat) : Nat → Nat → Nat
```

### L54　`RumorH1.PrefixCount.polyWindow`

[公开 def](../全库检索.html#X69ea84f88118:54)　随模块编译

```lean
def polyWindow (T h target : Nat) : Nat
```

### L60　`RumorH1.PrefixCount.weight_append_bit`

[公开 theorem](../全库检索.html#X69ea84f88118:60)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem weight_append_bit (T : Nat) (w : List Nat) (b : Nat) :
    weight T (w ++ [b]) = 2 * weight T w + b * (T + w.length + 1)
```

### L67　`RumorH1.PrefixCount.weight_max_bound`

[公开 theorem](../全库检索.html#X69ea84f88118:67)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem weight_max_bound (T : Nat) : ∀ {w : List Nat}, Binary w →
    weight T w + (T + w.length + 2) ≤ (T + 2) * 2 ^ w.length
```

### L77　`RumorH1.PrefixCount.extendWords_length`

[私有 theorem](../全库检索.html#X69ea84f88118:77)　公理依赖为 propext, Quot.sound

```lean
private theorem extendWords_length (ws : List (List Nat)) :
    (extendWords ws).length = 2 * ws.length
```

### L85　`RumorH1.PrefixCount.words_length`

[公开 theorem](../全库检索.html#X69ea84f88118:85)　公理依赖为 propext, Quot.sound

```lean
theorem words_length (h : Nat) : (words h).length = 2 ^ h
```

### L92　`RumorH1.PrefixCount.mem_extendWords`

[私有 theorem](../全库检索.html#X69ea84f88118:92)　公理依赖为 propext, Quot.sound

```lean
private theorem mem_extendWords {u : List Nat} {ws : List (List Nat)} :
    u ∈ extendWords ws ↔ ∃ w ∈ ws, u = w ++ [0] ∨ u = w ++ [1]
```

### L109　`RumorH1.PrefixCount.split_last`

[私有 theorem](../全库检索.html#X69ea84f88118:109)　公理依赖为 propext

```lean
private theorem split_last (u : List Nat) (h : 0 < u.length) :
    ∃ w b, u = w ++ [b]
```

### L120　`RumorH1.PrefixCount.append_singleton_inj`

[私有 theorem](../全库检索.html#X69ea84f88118:120)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem append_singleton_inj {w1 w2 : List Nat} {b1 b2 : Nat}
    (h : w1 ++ [b1] = w2 ++ [b2]) : w1 = w2 ∧ b1 = b2
```

### L139　`RumorH1.PrefixCount.mem_words`

[公开 theorem](../全库检索.html#X69ea84f88118:139)　公理依赖为 propext, Quot.sound

```lean
theorem mem_words (h : Nat) (u : List Nat) :
    u ∈ words h ↔ Binary u ∧ u.length = h
```

### L175　`RumorH1.PrefixCount.extendWords_nodup`

[私有 theorem](../全库检索.html#X69ea84f88118:175)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem extendWords_nodup {ws : List (List Nat)} (hnd : ws.Nodup) :
    (extendWords ws).Nodup
```

### L196　`RumorH1.PrefixCount.words_nodup`

[公开 theorem](../全库检索.html#X69ea84f88118:196)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem words_nodup (h : Nat) : (words h).Nodup
```

### L205　`RumorH1.PrefixCount.valid_parent`

[公开 theorem](../全库检索.html#X69ea84f88118:205)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem valid_parent {T r : Nat} {w : List Nat} {b : Nat} (hb : b = 0 ∨ b = 1)
    (hv : validWord T r (w ++ [b]) = true) : validWord T r w = true
```

### L212　`RumorH1.PrefixCount.child_valid_zero`

[私有 theorem](../全库检索.html#X69ea84f88118:212)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem child_valid_zero {T r : Nat} {w : List Nat} :
    validWord T r (w ++ [0]) = true ↔
      validWord T r w = true ∧
      2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2
```

### L222　`RumorH1.PrefixCount.child_valid_one`

[私有 theorem](../全库检索.html#X69ea84f88118:222)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem child_valid_one {T r : Nat} {w : List Nat} :
    validWord T r (w ++ [1]) = true ↔
      validWord T r w = true ∧
      T + w.length + 1 ≤ 2 * (2 ^ w.length * r - weight T w)
```

### L233　`RumorH1.PrefixCount.splitsWord`

[公开 def](../全库检索.html#X69ea84f88118:233)　随模块编译

```lean
def splitsWord (T r : Nat) (w : List Nat) : Bool
```

### L238　`RumorH1.PrefixCount.countP_extendWords`

[私有 theorem](../全库检索.html#X69ea84f88118:238)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem countP_extendWords (T r : Nat) (ws : List (List Nat)) :
    (extendWords ws).countP (validWord T r) =
      ws.countP (validWord T r) + ws.countP (splitsWord T r)
```

### L299　`RumorH1.PrefixCount.Mh_succ`

[公开 theorem](../全库检索.html#X69ea84f88118:299)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_succ (T r h : Nat) :
    Mh T r (h + 1) = Mh T r h + (words h).countP (splitsWord T r)
```

### L305　`RumorH1.PrefixCount.countP_splits_le`

[私有 theorem](../全库检索.html#X69ea84f88118:305)　公理依赖为 propext, Quot.sound

```lean
private theorem countP_splits_le (T r : Nat) (ws : List (List Nat)) :
    ws.countP (splitsWord T r) ≤ ws.countP (validWord T r)
```

### L323　`RumorH1.PrefixCount.Mh_step_bounds`

[公开 theorem](../全库检索.html#X69ea84f88118:323)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_step_bounds (T r h : Nat) :
    Mh T r h ≤ Mh T r (h + 1) ∧ Mh T r (h + 1) ≤ 2 * Mh T r h
```

### L330　`RumorH1.PrefixCount.Mh_mono`

[公开 theorem](../全库检索.html#X69ea84f88118:330)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_mono (T r : Nat) {h1 h2 : Nat} (hle : h1 ≤ h2) :
    Mh T r h1 ≤ Mh T r h2
```

### L342　`RumorH1.PrefixCount.Mh_zero`

[公开 theorem](../全库检索.html#X69ea84f88118:342)　公理依赖为 propext

```lean
theorem Mh_zero {T r : Nat} (hr : r ≤ T + 1) : Mh T r 0 = 1
```

### L350　`RumorH1.PrefixCount.Mh_pos`

[公开 theorem](../全库检索.html#X69ea84f88118:350)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_pos {T r : Nat} (hr : r ≤ T) (h : Nat) : 1 ≤ Mh T r h
```

### L357　`RumorH1.PrefixCount.greedy_valid`

[私有 theorem](../全库检索.html#X69ea84f88118:357)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem greedy_valid {T r : Nat} (hr : r ≤ T) (k : Nat) :
    validWord T r (bits T r k) = true ∧
      2 ^ k * r - weight T (bits T r k) = run T r k
```

### L372　`RumorH1.PrefixCount.unique_valid_before_small`

[私有 theorem](../全库检索.html#X69ea84f88118:372)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem unique_valid_before_small {T r : Nat} (hr : r ≤ T) :
    ∀ k : Nat, (∀ j, 1 ≤ j → j ≤ k → 2 ≤ run T r j) →
      ∀ w ∈ words k, (validWord T r w = true ↔ w = bits T r k)
```

### L433　`RumorH1.PrefixCount.countP_eq_one_of_unique`

[私有 theorem](../全库检索.html#X69ea84f88118:433)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem countP_eq_one_of_unique {α : Type} {xs : List α} {p : α → Bool} {a : α}
    (hnd : xs.Nodup) (hmem : a ∈ xs) (huniq : ∀ x ∈ xs, p x = true ↔ x = a) :
    xs.countP p = 1
```

### L462　`RumorH1.PrefixCount.Mh_eq_one_of_clear`

[公开 theorem](../全库检索.html#X69ea84f88118:462)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_eq_one_of_clear {T r h : Nat} (hr : r ≤ T)
    (hclear : ∀ j, 1 ≤ j → j ≤ h → 2 ≤ run T r j) :
    Mh T r h = 1
```

### L472　`RumorH1.PrefixCount.non_greedy_misses_window`

[公开 theorem](../全库检索.html#X69ea84f88118:472)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem non_greedy_misses_window {T r h : Nat} (hr : r ≤ T)
    (hclear : ∀ j, 1 ≤ j → j ≤ h → 2 ≤ run T r j)
    {w : List Nat} (hw : Binary w) (hlen : w.length = h) (hne : w ≠ bits T r h) :
    2 ^ h * r < weight T w ∨ weight T w + (T + h + 2) ≤ 2 ^ h * r
```

### L484　`RumorH1.PrefixCount.first_small_from_exists`

[私有 theorem](../全库检索.html#X69ea84f88118:484)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_small_from_exists {T r h : Nat}
    (hex : ∃ j, 1 ≤ j ∧ j ≤ h ∧ run T r j ≤ 1) :
    ∃ k, k < h ∧ (∀ i, 1 ≤ i → i ≤ k → 2 ≤ run T r i) ∧ run T r (k + 1) ≤ 1
```

### L503　`RumorH1.PrefixCount.two_le_Mh_iff_small`

[公开 theorem](../全库检索.html#X69ea84f88118:503)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_le_Mh_iff_small {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) :
    2 ≤ Mh T r h ↔ ∃ j, 1 ≤ j ∧ j ≤ h ∧ run T r j ≤ 1
```

### L558　`RumorH1.PrefixCount.obsWord_iff_Mh`

[公开 theorem](../全库检索.html#X69ea84f88118:558)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem obsWord_iff_Mh :
    ObsWord ↔ ∀ N r, Dyadic N → 2 ≤ N → K N r → ∃ h, 1 ≤ h ∧ 2 ≤ Mh (2 * N) r h
```

### L586　`RumorH1.PrefixCount.countP_extend_weight`

[私有 theorem](../全库检索.html#X69ea84f88118:586)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem countP_extend_weight (T h m : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    (extendWords ws).countP (fun w => decide (weight T w = m)) =
      (if m % 2 = 0 then ws.countP (fun w => decide (weight T w = m / 2)) else 0) +
      (if T + h + 1 ≤ m ∧ (m - (T + h + 1)) % 2 = 0 then
        ws.countP (fun w => decide (weight T w = (m - (T + h + 1)) / 2)) else 0)
```

### L660　`RumorH1.PrefixCount.polyCoeff_eq_countP`

[公开 theorem](../全库检索.html#X69ea84f88118:660)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem polyCoeff_eq_countP (T h m : Nat) :
    polyCoeff T h m = (words h).countP (fun w => decide (weight T w = m))
```

### L675　`RumorH1.PrefixCount.range_indicator_sum`

[私有 theorem](../全库检索.html#X69ea84f88118:675)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem range_indicator_sum (W S target : Nat) :
    ((List.range W).map (fun a =>
      if a ≤ target then (if S = target - a then 1 else 0) else 0)).sum =
    if S ≤ target ∧ target < S + W then 1 else 0
```

### L710　`RumorH1.PrefixCount.sum_zero_map`

[私有 theorem](../全库检索.html#X69ea84f88118:710)　公理依赖为 propext

```lean
private theorem sum_zero_map (L : List Nat) (f : Nat → Nat) (hf : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0
```

### L718　`RumorH1.PrefixCount.countP_window_list`

[私有 theorem](../全库检索.html#X69ea84f88118:718)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem countP_window_list (T h target : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    ws.countP (fun w => decide (weight T w ≤ target ∧ target ≤ weight T w + (T + h + 1))) =
      ((List.range (T + h + 2)).map (fun a =>
        if a ≤ target then ws.countP (fun w => decide (weight T w = target - a)) else 0)).sum
```

### L764　`RumorH1.PrefixCount.Mh_eq_polyWindow`

[公开 theorem](../全库检索.html#X69ea84f88118:764)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Mh_eq_polyWindow (T r h : Nat) :
    Mh T r h = polyWindow T h (2 ^ h * r)
```

### L792　`RumorH1.PrefixCount.sum_interval_hits`

[私有 theorem](../全库检索.html#X69ea84f88118:792)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem sum_interval_hits (S W M : Nat) (hfit : S + W ≤ M) :
    ((List.range M).map (fun t => if S ≤ t ∧ t < S + W then 1 else 0)).sum = W
```

### L838　`RumorH1.PrefixCount.total_window_mass`

[公开 theorem](../全库检索.html#X69ea84f88118:838)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem total_window_mass (T h : Nat) :
    ((List.range ((T + 2) * 2 ^ h)).map (fun m => polyWindow T h m)).sum =
      (T + h + 2) * 2 ^ h
```
