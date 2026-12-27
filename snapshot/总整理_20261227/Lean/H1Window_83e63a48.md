# H1Window　窄窗口与全称归零的等价关系

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X209756f72b7d) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/83e63a48aa69bf2d_H1Window.log)

本次归组为 压缩包版本。9 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `83e63a48aa69bf2d`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Core · 0f86c9](H1Core_0f86c914.md)

**直接引用本版**　[H1Return · a88c23](H1Return_a88c23a8.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Window · eab0f4](H1Window_eab0f48d.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Window.lean](../全库检索.html#Xdbdf47cc5fa0)
- [历史存档/归档包/A177356_H1_density.zip!/H1Window.lean](../全库检索.html#Xac7fe5e02d43)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Window.lean](../全库检索.html#X4e8640940fa9)
- [历史存档/归档包/H1_331_Lean.zip!/H1Window.lean](../全库检索.html#X8b0c21060fd5)
- [历史存档/归档包/H1_351_Lean.zip!/H1Window.lean](../全库检索.html#X0430560825e0)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Window.lean](../全库检索.html#Xa51c97839703)
- [历史存档/归档包/H1_Gemini.zip!/H1Window.lean](../全库检索.html#X209756f72b7d)

## 声明顺序与原签名


### L10　`RumorH1.Window.Bad`

[公开 def](../全库检索.html#X209756f72b7d:10)　随模块编译

```lean
def Bad (t x : Nat) : Prop
```

### L12　`RumorH1.Window.forward`

[公开 theorem](../全库检索.html#X209756f72b7d:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem forward {t x : Nat} (h : Bad t x) :
    Bad (t+1) (2*x % (t+1))
```

### L22　`RumorH1.Window.step_cases`

[公开 theorem](../全库检索.html#X209756f72b7d:22)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem step_cases {t x : Nat} (h : Bad t x) :
    (2*x < t+1 ∧ Bad (t+1) (2*x)) ∨
    (t+1 < 2*x ∧ Bad (t+1) (2*x-(t+1)))
```

### L36　`RumorH1.Window.Narrow`

[公开 def](../全库检索.html#X209756f72b7d:36)　随模块编译

```lean
def Narrow (K : Nat) : Prop
```

### L43　`RumorH1.Window.lower`

[公开 theorem](../全库检索.html#X209756f72b7d:43)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem lower (H : Narrow K) {t x : Nat} (ht : K ≤ t) (b : Bad t x) :
    t+2 ≤ 4*x
```

### L64　`RumorH1.Window.mirror`

[公开 theorem](../全库检索.html#X209756f72b7d:64)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) : Bad t (t+2-x)
```

### L93　`RumorH1.Window.upper`

[公开 theorem](../全库检索.html#X209756f72b7d:93)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem upper (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) : 4*x ≤ 3*t+6
```

### L98　`RumorH1.Window.high_low`

[公开 theorem](../全库检索.html#X209756f72b7d:98)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem high_low (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (hi : t+1 < 2*x) :
    2*(2*x-(t+1)) < t+2
```

### L109　`RumorH1.Window.two`

[公开 theorem](../全库检索.html#X209756f72b7d:109)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (lo : 2*x < t+1) :
    ∃ z, Bad (t+2) z ∧ 2*z < t+3 ∧ z+(t+2) = 4*x
```

### L122　`RumorH1.Window.no_low`

[公开 theorem](../全库检索.html#X209756f72b7d:122)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_low (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (lo : 2*x < t+1) : False
```

### L139　`RumorH1.Window.h1_iff_narrow`

[公开 theorem](../全库检索.html#X209756f72b7d:139)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_narrow (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ Narrow K
```
