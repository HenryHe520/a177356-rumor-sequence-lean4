# H1Return　三步返回和窗口条件

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X61fa0348353c) · [源码文件](../../release_bundle/lean/H1Return.lean) · [原始审计输出](../核查/Lean日志/52feba2b2eb27421_H1Return.log)

本次归组为 发布。5 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `52feba2b2eb27421`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Window · eab0f4](H1Window_eab0f48d.md)

**直接引用本版**　[H1Block · 32e513](H1Block_32e513fc.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Return · a88c23](H1Return_a88c23a8.md)

## 版本出处

- [release_bundle/lean/H1Return.lean](../全库检索.html#X61fa0348353c)

## 声明顺序与原签名


### L22　`RumorH1.Return.WindowState`

[公开 def](../全库检索.html#X61fa0348353c:22)　随模块编译

```lean
def WindowState (K t x : Nat) : Prop
```

### L27　`RumorH1.Return.three_step_window`

[公开 theorem](../全库检索.html#X61fa0348353c:27)　公理依赖为 propext, Quot.sound

```lean
theorem three_step_window {K t x : Nat} (h : WindowState K t x) :
    run t x 3 = 8*x - (t+3)
```

### L46　`RumorH1.Return.NarrowR`

[公开 def](../全库检索.html#X61fa0348353c:46)　随模块编译

```lean
def NarrowR (K : Nat) : Prop
```

### L52　`RumorH1.Return.windowState_of_R_data`

[公开 theorem](../全库检索.html#X61fa0348353c:52)　公理依赖为 propext, Quot.sound

```lean
theorem windowState_of_R_data {K m r : Nat}
    (hm : max (K+3) 4 ≤ m) (hr : r < m-2) (hd : 8 ∣ (m+r)) :
    WindowState K (m-3) ((m+r)/8) ∧
      run (m-3) ((m+r)/8) 3 = r ∧
      8 * ((m+r)/8) = m+r
```

### L78　`RumorH1.Return.narrow_iff_R`

[公开 theorem](../全库检索.html#X61fa0348353c:78)　公理依赖为 propext, Quot.sound

```lean
theorem narrow_iff_R (K : Nat) : Narrow K ↔ NarrowR K
```

### L105　`RumorH1.Return.endpoint_r_zero`

[公开 theorem](../全库检索.html#X61fa0348353c:105)　公理依赖为 propext, Quot.sound

```lean
theorem endpoint_r_zero {K m : Nat}
    (hm : max (K+3) 4 ≤ m) (h8 : 8 ∣ m) :
    WindowState K (m-3) (m/8) ∧ run (m-3) (m/8) 3 = 0
```

### L116　`RumorH1.Return.h1_iff_window_R`

[公开 theorem](../全库检索.html#X61fa0348353c:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1_iff_window_R (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ NarrowR K
```
