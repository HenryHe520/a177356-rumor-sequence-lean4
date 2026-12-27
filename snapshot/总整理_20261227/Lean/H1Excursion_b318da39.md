# H1Excursion　混合回返探测和原题的等价归约

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xf018726011dc) · [源码文件](../../研究资料/R28/H1Excursion.lean) · [原始审计输出](../核查/Lean日志/b318da39c881854f_H1Excursion.log)

本次归组为 R25–35。2 条公开定理，1 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `b318da39c881854f`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1SparseLex · c89530](H1SparseLex_c895306c.md)

**直接引用本版**　[H1Columns · fa811f](H1Columns_fa811f61.md)

**同名其他版本**　[H1Excursion · 9d7390](H1Excursion_9d7390c9.md) · [H1Excursion · 24f152](H1Excursion_24f152a2.md)

## 版本出处

- [研究资料/R28/H1Excursion.lean](../全库检索.html#Xf018726011dc)

## 声明顺序与原签名


### L8　`RumorH1.Excursion.TwoFirst`

[公开 def](../全库检索.html#Xf018726011dc:8)　随模块编译

```lean
def TwoFirst (u : Nat) : Prop
```

### L12　`RumorH1.Excursion.Probe`

[公开 def](../全库检索.html#Xf018726011dc:12)　随模块编译

```lean
def Probe (f : Nat → Nat) (u : Nat) : Prop
```

### L16　`RumorH1.Excursion.Grows`

[公开 def](../全库检索.html#Xf018726011dc:16)　随模块编译

```lean
def Grows (f : Nat → Nat) : Prop
```

### L18　`RumorH1.Excursion.earliest`

[私有 theorem](../全库检索.html#Xf018726011dc:18)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem earliest {P : Nat → Prop} {n} (h : P n) :
    ∃ d, d ≤ n ∧ P d ∧ ∀ i, i < d → ¬ P i
```

### L29　`RumorH1.Excursion.probe_of_mixed`

[公开 theorem](../全库检索.html#Xf018726011dc:29)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem probe_of_mixed {t x f} (hf : Grows f) (hx : x ≤ t) (hm : Mixed t x)
    (B : Nat) : ∃ u, B ≤ u ∧ Probe f u ∧ ¬ Dies u 1
```

### L76　`RumorH1.Excursion.allDie_iff_word_probe`

[公开 theorem](../全库检索.html#Xf018726011dc:76)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_word_probe {S f} (hs : UnboundedDyadic S) (hf : Grows f) (B : Nat) :
    AllDie ↔ OnK S HasWord ∧ ∀ u, B ≤ u → Probe f u → Dies u 1
```
