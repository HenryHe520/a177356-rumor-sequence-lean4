# H1ReturnGap　相邻回返与链的间隔下界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X4dcbbe579cee) · [压缩包](../../历史存档/归档包/H1_331_Lean.zip) · [原始审计输出](../核查/Lean日志/c2d47d61eb15e964_H1ReturnGap.log)

本次归组为 压缩包版本。6 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `c2d47d61eb15e964`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1UnitChain · eb4bb7](H1UnitChain_eb4bb7c2.md)

**直接引用本版**　[H1ReturnTriple · 6eb32a](H1ReturnTriple_6eb32aa2.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [H1Slope · 2dd81e](H1Slope_2dd81e15.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1ReturnGap · d7d9f7](H1ReturnGap_d7d9f785.md)

## 版本出处

- [历史存档/归档包/A177356_H1_density.zip!/H1ReturnGap.lean](../全库检索.html#Xc3be486662e3)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1ReturnGap.lean](../全库检索.html#X1be22a147b3c)
- [历史存档/归档包/H1_331_Lean.zip!/H1ReturnGap.lean](../全库检索.html#X4dcbbe579cee)
- [历史存档/归档包/H1_351_Lean.zip!/H1ReturnGap.lean](../全库检索.html#Xffb5ab464945)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1ReturnGap.lean](../全库检索.html#X9e2bbe6db55c)

## 声明顺序与原签名


### L8　`RumorH1.ReturnGap.weight_sandwich`

[公开 theorem](../全库检索.html#X4dcbbe579cee:8)　公理依赖为 propext, Quot.sound

```lean
theorem weight_sandwich (w : List Nat) :
    Cw w ≤ Dw w ∧ Dw w ≤ w.length * Cw w
```

### L20　`RumorH1.ReturnGap.grid`

[公开 theorem](../全库检索.html#X4dcbbe579cee:20)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem grid {T h H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hle : h ≤ H)
    (hr : run T 1 h = 1) :
    ∃ a : Nat, 0 < a ∧ (T+1)*a < 2^H ∧ 2^H ≤ (T+h+1)*a
```

### L55　`RumorH1.ReturnGap.gap_size`

[公开 theorem](../全库检索.html#X4dcbbe579cee:55)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gap_size {T h : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h)
    (hr : run T 1 h = 1) : T+h+1 ≤ 2^h
```

### L77　`RumorH1.ReturnGap.separated`

[公开 theorem](../全库检索.html#X4dcbbe579cee:77)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem separated {T U h k H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hu : T+h ≤ U) (hhH : h ≤ H) (hkH : k ≤ H)
    (hr : run T 1 h = 1) (hs : run U 1 k = 1) :
    (T+1)*(U+1) < (U+k-T)*2^H
```

### L97　`RumorH1.ReturnGap.consecutive`

[公开 theorem](../全库检索.html#X4dcbbe579cee:97)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem consecutive {T h k : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hr : run T 1 h = 1) (hs : run (T+h) 1 k = 1) :
    (T+1)*(T+h+1) < (h+k)*2^(max h k)
```

### L104　`RumorH1.ReturnGap.chain_bound`

[公开 theorem](../全库检索.html#X4dcbbe579cee:104)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_bound {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    (s i+1)*(s (i+1)+1) < (s (i+2)-s i) *
      2^(max (s (i+1)-s i) (s (i+2)-s (i+1)))
```
