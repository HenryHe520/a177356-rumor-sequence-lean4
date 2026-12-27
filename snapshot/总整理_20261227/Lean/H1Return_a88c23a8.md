# H1Return　三步返回和窗口条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe9cd1efb50e4) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/a88c23a860318007_H1Return.log)

本次归组为 压缩包版本。5 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `a88c23a860318007`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Window · 83e63a](H1Window_83e63a48.md)

**直接引用本版**　[H1Block · 8b82cd](H1Block_8b82cd15.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Return · 52feba](H1Return_52feba2b.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Return.lean](../全库检索.html#X964aec03c825)
- [历史存档/归档包/A177356_H1_density.zip!/H1Return.lean](../全库检索.html#X0f8f7d7c9732)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Return.lean](../全库检索.html#X247cd5856ad8)
- [历史存档/归档包/H1_331_Lean.zip!/H1Return.lean](../全库检索.html#Xec72782e554a)
- [历史存档/归档包/H1_351_Lean.zip!/H1Return.lean](../全库检索.html#X295bb22b606a)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Return.lean](../全库检索.html#Xee837c133cc6)
- [历史存档/归档包/H1_Gemini.zip!/H1Return.lean](../全库检索.html#Xe9cd1efb50e4)

## 声明顺序与原签名


### L22　`RumorH1.Return.WindowState`

[公开 def](../全库检索.html#Xe9cd1efb50e4:22)　随模块编译

```lean
def WindowState (K t x : Nat) : Prop
```

### L27　`RumorH1.Return.three_step_window`

[公开 theorem](../全库检索.html#Xe9cd1efb50e4:27)　公理依赖为 propext, Quot.sound

```lean
theorem three_step_window {K t x : Nat} (h : WindowState K t x) :
    run t x 3 = 8*x - (t+3)
```

### L46　`RumorH1.Return.NarrowR`

[公开 def](../全库检索.html#Xe9cd1efb50e4:46)　随模块编译

```lean
def NarrowR (K : Nat) : Prop
```

### L52　`RumorH1.Return.windowState_of_R_data`

[公开 theorem](../全库检索.html#Xe9cd1efb50e4:52)　公理依赖为 propext, Quot.sound

```lean
theorem windowState_of_R_data {K m r : Nat}
    (hm : max (K+3) 4 ≤ m) (hr : r < m-2) (hd : 8 ∣ (m+r)) :
    WindowState K (m-3) ((m+r)/8) ∧
      run (m-3) ((m+r)/8) 3 = r ∧
      8 * ((m+r)/8) = m+r
```

### L78　`RumorH1.Return.narrow_iff_R`

[公开 theorem](../全库检索.html#Xe9cd1efb50e4:78)　公理依赖为 propext, Quot.sound

```lean
theorem narrow_iff_R (K : Nat) : Narrow K ↔ NarrowR K
```

### L105　`RumorH1.Return.endpoint_r_zero`

[公开 theorem](../全库检索.html#Xe9cd1efb50e4:105)　公理依赖为 propext, Quot.sound

```lean
theorem endpoint_r_zero {K m : Nat}
    (hm : max (K+3) 4 ≤ m) (h8 : 8 ∣ m) :
    WindowState K (m-3) (m/8) ∧ run (m-3) (m/8) 3 = 0
```

### L116　`RumorH1.Return.h1_iff_window_R`

[公开 theorem](../全库检索.html#Xe9cd1efb50e4:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_window_R (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ NarrowR K
```
