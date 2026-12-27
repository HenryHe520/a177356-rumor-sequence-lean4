# H1EndpointChoice　终层方向的最终唯一性及两列选择

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa53502444f7b) · [源码文件](../../研究资料/R33/H1EndpointChoice.lean) · [原始审计输出](../核查/Lean日志/9495a85356834319_H1EndpointChoice.log)

本次归组为 R25–35。7 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `9495a85356834319`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1EndpointFork · be48df](H1EndpointFork_be48df0c.md)

**直接引用本版**　[H1LongFork · 0cf128](H1LongFork_0cf12888.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1EndpointChoice.lean](../全库检索.html#Xa53502444f7b)

## 声明顺序与原签名


### L8　`RumorH1.EndpointChoice.shorten`

[公开 theorem](../全库检索.html#Xa53502444f7b:8)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shorten {t h r} (hs : Slot t (h+1) r) : Slot (t+1) h r
```

### L16　`RumorH1.EndpointChoice.suffix`

[公开 theorem](../全库检索.html#Xa53502444f7b:16)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem suffix {t h r} (hs : Slot t h r) (j : Nat) (hj : j ≤ h) :
    Slot (t+j) (h-j) r
```

### L25　`RumorH1.EndpointChoice.arrived`

[公开 theorem](../全库检索.html#Xa53502444f7b:25)　公理依赖为 propext, Quot.sound

```lean
theorem arrived {t x h} (_ht : 4 ≤ t) (hx : x ≤ t)
    (ha : run t x (h+1)=2) :
    run t x h=1 ∨ 2*run t x h=t+h+3
```

### L34　`RumorH1.EndpointChoice.readings`

[公开 theorem](../全库检索.html#Xa53502444f7b:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem readings {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (ha : run t x (h+1)=2) :
    (run t x h=1 ∧ Slot t h 1) ∨
    (2*run t x h=t+h+3 ∧ Slot t h ((t+h+1)/2))
```

### L47　`RumorH1.EndpointChoice.choice`

[公开 theorem](../全库检索.html#Xa53502444f7b:47)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem choice {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (ho : (t+h)%2=1) (ha : run t x (h+1)=2) (hf : ¬ Fork t h) :
    (run t x h=1 ↔ Slot t h 1) ∧
    (2*run t x h=t+h+3 ↔ Slot t h ((t+h+1)/2))
```

### L59　`RumorH1.EndpointChoice.eventually_unique`

[公开 theorem](../全库检索.html#Xa53502444f7b:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem eventually_unique {t} (ht : 4 ≤ t) :
    ∃ N, ∀ h, N ≤ h → (t+h)%2=1 → ∀ x, 1 ≤ x → x ≤ t →
    run t x (h+1)=2 →
    (run t x h=1 ↔ Slot t h 1) ∧
    (2*run t x h=t+h+3 ↔ Slot t h ((t+h+1)/2))
```

### L67　`RumorH1.EndpointChoice.two_column`

[公开 theorem](../全库检索.html#Xa53502444f7b:67)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_column {t x h} (_ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hl : run t x (h+1) ≠ 0) :
    0 < col t x (h+1) 2 ↔ run t x (h+1)=2
```
