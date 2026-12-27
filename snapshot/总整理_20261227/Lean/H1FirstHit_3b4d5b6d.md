# H1FirstHit　限长首次命中、平移和汇合归约

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe2b650a5f68e) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/3b4d5b6dd179cd8d_H1FirstHit.log)

本次归组为 压缩包版本。6 条公开定理，11 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `3b4d5b6dd179cd8d`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ResiduePack · 10302c](H1ResiduePack_10302cc9.md)

**直接引用本版**　[H1SmallHit · 6f27d1](H1SmallHit_6f27d14b.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1FirstHit · 3931d0](H1FirstHit_3931d067.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1FirstHit.lean](../全库检索.html#X6c8991c9b11b)
- [历史存档/归档包/A177356_H1_density.zip!/H1FirstHit.lean](../全库检索.html#Xb1cabc17ec78)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1FirstHit.lean](../全库检索.html#Xf7990e5513ca)
- [历史存档/归档包/H1_331_Lean.zip!/H1FirstHit.lean](../全库检索.html#Xe2b650a5f68e)
- [历史存档/归档包/H1_351_Lean.zip!/H1FirstHit.lean](../全库检索.html#X065a76e9c270)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1FirstHit.lean](../全库检索.html#Xcf7252d87ad8)

## 声明顺序与原签名


### L14　`RumorH1.FirstHit.Binary`

[公开 def](../全库检索.html#Xe2b650a5f68e:14)　随模块编译

```lean
def Binary (w : List Nat) : Prop
```

### L16　`RumorH1.FirstHit.dw_bound`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:16)　公理依赖为 propext, Quot.sound

```lean
theorem dw_bound {w : List Nat} (hw : Binary w) :
    Dw w + w.length + 2 ≤ 2 * 2^w.length
```

### L39　`RumorH1.FirstHit.binary_tail`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:39)　公理依赖为 propext

```lean
private theorem binary_tail {b : Nat} {u : List Nat} (hw : Binary (b :: u)) :
    Binary u
```

### L44　`RumorH1.FirstHit.realize_zero_word`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:44)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem realize_zero_word {w : List Nat} {A y : Nat}
    (hw : Binary w) (hy : y ≤ A) (hP : 2^w.length ≤ A)
    (he : 2^w.length * y = A * Cw w + Dw w) :
    bits A y w.length = w ∧ run A y w.length = 0
```

### L162　`RumorH1.FirstHit.FirstZero`

[公开 def](../全库检索.html#Xe2b650a5f68e:162)　随模块编译

```lean
def FirstZero (A y h : Nat) : Prop
```

### L165　`RumorH1.FirstHit.approxQ`

[公开 def](../全库检索.html#Xe2b650a5f68e:165)　随模块编译

```lean
def approxQ (A y h : Nat) : Nat
```

### L167　`RumorH1.FirstHit.oddCode`

[公开 def](../全库检索.html#Xe2b650a5f68e:167)　随模块编译

```lean
def oddCode (m : Nat) : Nat
```

### L169　`RumorH1.FirstHit.Hit`

[公开 def](../全库检索.html#Xe2b650a5f68e:169)　随模块编译

```lean
def Hit (A y h : Nat) : Prop
```

### L174　`RumorH1.FirstHit.bit_binary`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:174)　公理依赖为 propext

```lean
private theorem bit_binary (t x : Nat) : bit t x = 0 ∨ bit t x = 1
```

### L180　`RumorH1.FirstHit.pow_two_even`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:180)　公理依赖为 propext, Quot.sound

```lean
private theorem pow_two_even {h : Nat} (hh : 1 ≤ h) :
    (2^h) % 2 = 0
```

### L190　`RumorH1.FirstHit.bits_last_decomp`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:190)　公理依赖为 propext, Quot.sound

```lean
private theorem bits_last_decomp (A y h : Nat) (hh : 1 ≤ h) :
    ∃ pre lb, bits A y h = pre ++ [lb] ∧
      lb = bit (A + (h-1)) (run A y (h-1))
```

### L205　`RumorH1.FirstHit.oddCode_odd`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:205)　公理依赖为 propext, Quot.sound

```lean
private theorem oddCode_odd {m : Nat} (hm : 0 < m) : (oddCode m) % 2 = 1
```

### L220　`RumorH1.FirstHit.oddCode_pos`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:220)　公理依赖为 propext, Quot.sound

```lean
private theorem oddCode_pos {m : Nat} (hm : 0 < m) : 0 < oddCode m
```

### L234　`RumorH1.FirstHit.first_zero_of_hit`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:234)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_zero_of_hit {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hHit : Hit A y h) : FirstZero A y h
```

### L319　`RumorH1.FirstHit.even_succ_of_odd`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:319)　公理依赖为 propext, Quot.sound

```lean
private theorem even_succ_of_odd {c : Nat} (h : c % 2 = 1) :
    (c+1) % 2 = 0
```

### L327　`RumorH1.FirstHit.hit_of_first_zero`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:327)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem hit_of_first_zero {A y h : Nat}
    (_hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hF : FirstZero A y h) : Hit A y h
```

### L444　`RumorH1.FirstHit.first_zero_iff_hit`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:444)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_zero_iff_hit {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A) :
    FirstZero A y h ↔ Hit A y h
```

### L451　`RumorH1.FirstHit.exists_minimal_le`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:451)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_minimal_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False
```

### L469　`RumorH1.FirstHit.exists_local_window`

[私有 theorem](../全库检索.html#Xe2b650a5f68e:469)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem exists_local_window {t d : Nat} (ht : 10 ≤ t) (htd : t < d) :
    ∃ j h, j + h = d ∧ 1 ≤ j ∧ 1 ≤ h ∧
      2^h ≤ t+j ∧ t+j ≤ 2^(h+1)
```

### L505　`RumorH1.FirstHit.MeetsTarget`

[公开 def](../全库检索.html#Xe2b650a5f68e:505)　随模块编译

```lean
def MeetsTarget (t x : Nat) : Prop
```

### L509　`RumorH1.FirstHit.kept_dies_iff_meets`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:509)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem kept_dies_iff_meets {t x : Nat} (hk : Kept t x) :
    Dies t x ↔ MeetsTarget t x
```

### L581　`RumorH1.FirstHit.h1_iff_meets`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:581)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_meets :
    AllDie ↔ ∀ t x, Kept t x → MeetsTarget t x
```

### L595　`RumorH1.FirstHit.hit_shift`

[公开 theorem](../全库检索.html#Xe2b650a5f68e:595)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hit_shift {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hHit : Hit A y h) :
    let P
```
