# H1ReturnGap　相邻回返与链的间隔下界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa71f9515c3ca) · [源码文件](../../release_bundle/lean/H1ReturnGap.lean) · [原始审计输出](../核查/Lean日志/d7d9f78524cc3de1_H1ReturnGap.log)

本次归组为 发布。6 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `d7d9f78524cc3de1`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1UnitChain · 3d00b3](H1UnitChain_3d00b3f7.md)

**直接引用本版**　[H1Slope · 450d99](H1Slope_450d9946.md) · [H1ReturnTriple · c60955](H1ReturnTriple_c60955bf.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1ReturnGap · c2d47d](H1ReturnGap_c2d47d61.md)

## 版本出处

- [release_bundle/lean/H1ReturnGap.lean](../全库检索.html#Xa71f9515c3ca)

## 声明顺序与原签名


### L8　`RumorH1.ReturnGap.weight_sandwich`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:8)　公理依赖为 propext, Quot.sound

```lean
theorem weight_sandwich (w : List Nat) :
    Cw w ≤ Dw w ∧ Dw w ≤ w.length * Cw w
```

### L20　`RumorH1.ReturnGap.grid`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:20)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem grid {T h H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hle : h ≤ H)
    (hr : run T 1 h = 1) :
    ∃ a : Nat, 0 < a ∧ (T+1)*a < 2^H ∧ 2^H ≤ (T+h+1)*a
```

### L55　`RumorH1.ReturnGap.gap_size`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:55)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gap_size {T h : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h)
    (hr : run T 1 h = 1) : T+h+1 ≤ 2^h
```

### L77　`RumorH1.ReturnGap.separated`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:77)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem separated {T U h k H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hu : T+h ≤ U) (hhH : h ≤ H) (hkH : k ≤ H)
    (hr : run T 1 h = 1) (hs : run U 1 k = 1) :
    (T+1)*(U+1) < (U+k-T)*2^H
```

### L97　`RumorH1.ReturnGap.consecutive`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:97)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem consecutive {T h k : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hr : run T 1 h = 1) (hs : run (T+h) 1 k = 1) :
    (T+1)*(T+h+1) < (h+k)*2^(max h k)
```

### L104　`RumorH1.ReturnGap.chain_bound`

[公开 theorem](../全库检索.html#Xa71f9515c3ca:104)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem chain_bound {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    (s i+1)*(s (i+1)+1) < (s (i+2)-s i) *
      2^(max (s (i+1)-s i) (s (i+2)-s (i+1)))
```
