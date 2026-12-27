# H1Columns　相邻两列系数的边界与递推

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X3f4e4c962d0c) · [源码文件](../../研究资料/R29/H1Columns.lean) · [原始审计输出](../核查/Lean日志/fa811f61e73d082e_H1Columns.log)

本次归组为 R25–35。8 条公开定理，4 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `fa811f61e73d082e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Balance · fcc423](H1Balance_fcc4234a.md) · [H1Excursion · b318da](H1Excursion_b318da39.md)

**直接引用本版**　[H1Renewal · 23a13e](H1Renewal_23a13e43.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R29/H1Columns.lean](../全库检索.html#X3f4e4c962d0c)

## 声明顺序与原签名


### L9　`RumorH1.Columns.col`

[公开 def](../全库检索.html#X3f4e4c962d0c:9)　随模块编译

```lean
def col (t x h a : Nat) : Nat
```

### L12　`RumorH1.Columns.col_poly`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem col_poly (t x h a : Nat) :
    col t x h a = if a ≤ 2^h*x then polyCoeff t h (2^h*x-a) else 0
```

### L26　`RumorH1.Columns.col_pos`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:26)　公理依赖为 propext, Quot.sound

```lean
theorem col_pos {t x h a : Nat} : 0 < col t x h a ↔ Rep t x h a
```

### L31　`RumorH1.Columns.extend_append`

[私有 theorem](../全库检索.html#X3f4e4c962d0c:31)　公理依赖为 propext

```lean
private theorem extend_append (u v : List (List Nat)) :
    extendWords (u++v) = extendWords u ++ extendWords v
```

### L37　`RumorH1.Columns.extend_map`

[私有 theorem](../全库检索.html#X3f4e4c962d0c:37)　公理依赖为 propext

```lean
private theorem extend_map (b : Nat) (u : List (List Nat)) :
    extendWords (u.map (List.cons b)) = (extendWords u).map (List.cons b)
```

### L43　`RumorH1.Columns.words_head`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:43)　公理依赖为 propext

```lean
theorem words_head (h : Nat) :
    words (h+1) = (words h).map (List.cons 0) ++ (words h).map (List.cons 1)
```

### L51　`RumorH1.Columns.head_calc`

[私有 theorem](../全库检索.html#X3f4e4c962d0c:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem head_calc (t x h a b : Nat) (w : List Nat) (hl : w.length = h) :
    2^(h+1)*x = weight t (b::w) + a ↔
    b*(t+1) ≤ 2*x ∧ 2^h*wnext t x b = weight (t+1) w + a
```

### L70　`RumorH1.Columns.head_count`

[私有 theorem](../全库检索.html#X3f4e4c962d0c:70)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem head_count (t x h a b : Nat) :
    ((words h).map (List.cons b)).countP
      (fun w => decide (2^(h+1)*x = weight t w + a)) =
    if b*(t+1) ≤ 2*x then col (t+1) (wnext t x b) h a else 0
```

### L87　`RumorH1.Columns.col_head`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:87)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem col_head (t x h a : Nat) :
    col t x (h+1) a = col (t+1) (2*x) h a +
      if t+1 ≤ 2*x then col (t+1) (2*x-(t+1)) h a else 0
```

### L93　`RumorH1.Columns.col_nil`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:93)　公理依赖为 propext, Quot.sound

```lean
theorem col_nil (t x a : Nat) : col t x 0 a = if x = a then 1 else 0
```

### L96　`RumorH1.Columns.col_zero`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:96)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem col_zero (t h a : Nat) : col t 0 h a = if a = 0 then 1 else 0
```

### L101　`RumorH1.Columns.col_outside`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:101)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem col_outside {t x a : Nat} (hx : t+2 ≤ x) (ha : a ≤ 1) (h : Nat) :
    col t x h a = 0
```

### L113　`RumorH1.Columns.col_step`

[公开 theorem](../全库检索.html#X3f4e4c962d0c:113)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem col_step {t x a : Nat} (_hp : 1 ≤ x) (_ht : x ≤ t) (ha : a ≤ 1) (h : Nat) :
    col t x (h+1) a = col (t+1) (topStep (t+1) x) h a +
      (if 2*x=t+1 ∧ a=0 then 1 else 0) +
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0)
```
