# H1Universal　预定任意商字和单位历史

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X27f446908e22) · [源码文件](../../release_bundle/lean/H1Universal.lean) · [原始审计输出](../核查/Lean日志/9f1e1dba0bfd2fec_H1Universal.log)

本次归组为 发布。6 条公开定理，5 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `9f1e1dba0bfd2fec`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Strict · cfd33a](H1Strict_cfd33a3a.md)

**直接引用本版**　[H1Excursion · 9d7390](H1Excursion_9d7390c9.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Universal · 8a4ea0](H1Universal_8a4ea0c4.md)

## 版本出处

- [release_bundle/lean/H1Universal.lean](../全库检索.html#X27f446908e22)

## 声明顺序与原签名


### L8　`RumorH1.Universal.drift`

[公开 theorem](../全库检索.html#X27f446908e22:8)　公理依赖为 propext, Quot.sound

```lean
theorem drift (w : List Nat) (hw : ∀ b ∈ w, b = 0 ∨ b = 1) :
    Dw w + w.length + 2 ≤ 2*2^w.length
```

### L20　`RumorH1.Universal.realize`

[公开 theorem](../全库检索.html#X27f446908e22:20)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realize {T X : Nat} {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (hx : X ≤ T) (hlo : Cw w*T+2*2^w.length ≤ 2^w.length*X)
    (hhi : 2^w.length*X < Cw w*T+T) :
    bits T X w.length = w ∧ w.length+2 ≤ run T X w.length
```

### L41　`RumorH1.Universal.advance`

[私有 theorem](../全库检索.html#X27f446908e22:41)　公理依赖为 propext, Quot.sound

```lean
private theorem advance {T m : Nat} (h : 2^m ≤ T) :
    run T 1 m = 2^m
```

### L49　`RumorH1.Universal.offset`

[私有 theorem](../全库检索.html#X27f446908e22:49)　公理依赖为 propext, Quot.sound

```lean
private theorem offset (a B r : Nat) (hb : 1 ≤ B) (hr : r < B) :
    ∃ e, e < B ∧ (a+e)%B = r
```

### L60　`RumorH1.Universal.choose_layer`

[私有 theorem](../全库检索.html#X27f446908e22:60)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem choose_layer {P C X m B r : Nat}
    (hc : 1 ≤ C) (hp : C < P) (hb : 1 ≤ B) (hr : r < B)
    (hx : P*(m+B+4) ≤ X) :
    ∃ t, X ≤ t ∧ t%B = r ∧ C*(t+m)+2*P ≤ P*X ∧ P*X < C*(t+m)+(t+m)
```

### L90　`RumorH1.Universal.power_size`

[私有 theorem](../全库检索.html#X27f446908e22:90)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem power_size {m : Nat} (hm : 4 ≤ m) : m*m ≤ 2^m
```

### L103　`RumorH1.Universal.unit_word_general`

[公开 theorem](../全库检索.html#X27f446908e22:103)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_word_general {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    {B r m : Nat} (hb : 1 ≤ B) (hr : r < B)
    (hm : 2^(w.length+1)*(m+B+4) ≤ 2^m) :
    ∃ t, 2^m ≤ t ∧ t%B = r ∧ run t 1 m = 2^m ∧
      bits (t+m) (run t 1 m) (w.length+1) = 1::w ∧
      word t 1 (m+1) w.length = w ∧ w.length+3 ≤ run t 1 (m+(w.length+1))
```

### L132　`RumorH1.Universal.free_double`

[私有 theorem](../全库检索.html#X27f446908e22:132)　公理依赖为 propext, Quot.sound

```lean
private theorem free_double {T x h : Nat} (hx : 2^h*x ≤ T) :
    run T x h = 2^h*x
```

### L140　`RumorH1.Universal.unit_history`

[公开 theorem](../全库检索.html#X27f446908e22:140)　公理依赖为 propext, Quot.sound

```lean
theorem unit_history {t h : Nat} (ht : 2*h+3 ≤ t)
    (hr : t % 2^(h+1) = 2^(h+1)-1) :
    ∃ y, 1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1
```

### L157　`RumorH1.Universal.unit_word`

[公开 theorem](../全库检索.html#X27f446908e22:157)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    {B r m : Nat} (hb : 1 ≤ B) (hr : r < B)
    (hm : 2*(w.length+1)+B+4 ≤ m) :
    ∃ t, 2^m ≤ t ∧ t%B = r ∧ run t 1 m = 2^m ∧
      bits (t+m) (run t 1 m) (w.length+1) = 1::w ∧
      word t 1 (m+1) w.length = w ∧ w.length+3 ≤ run t 1 (m+(w.length+1))
```

### L175　`RumorH1.Universal.history_and_word`

[公开 theorem](../全库检索.html#X27f446908e22:175)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem history_and_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (h m : Nat) (hm : h+2*w.length+8 ≤ m) :
    ∃ t y, 2^m ≤ t ∧ t%2^(h+1) = 2^(h+1)-1 ∧
      1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 ∧
      run t 1 m = 2^m ∧ word t 1 (m+1) w.length = w ∧
      w.length+3 ≤ run t 1 (m+(w.length+1))
```
