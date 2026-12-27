# H1TaggedGrowth　标记求值的上下界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X2c2e626a1def) · [源码文件](../../研究资料/R34/H1TaggedGrowth.lean) · [原始审计输出](../核查/Lean日志/5ea3bf8461f7a7a9_H1TaggedGrowth.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `5ea3bf8461f7a7a9`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PlateauProduct · af2f3f](H1PlateauProduct_af2f3f79.md)

**直接引用本版**　[H1CarryTemplate · a3d278](H1CarryTemplate_a3d27831.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1TaggedGrowth.lean](../全库检索.html#X2c2e626a1def)

## 声明顺序与原签名


### L8　`RumorH1.TaggedGrowth.one_lower`

[公开 theorem](../全库检索.html#X2c2e626a1def:8)　公理依赖为 propext, Quot.sound

```lean
theorem one_lower (m : Nat) : 3*4^m ≤ (2^m+2)*3^m
```

### L20　`RumorH1.TaggedGrowth.one_upper`

[公开 theorem](../全库检索.html#X2c2e626a1def:20)　公理依赖为 propext, Quot.sound

```lean
theorem one_upper (m : Nat) : 2^m+2 ≤ 3*2^m
```

### L24　`RumorH1.TaggedGrowth.one_marks`

[公开 theorem](../全库检索.html#X2c2e626a1def:24)　公理依赖为 propext, Quot.sound

```lean
theorem one_marks (m : Nat) : 2^m+2 ≤ 3*2^(m-(if m=0 then 0 else 1)) +
    2^(m-(if m=0 then 0 else 1))
```

### L33　`RumorH1.TaggedGrowth.lower`

[公开 theorem](../全库检索.html#X2c2e626a1def:33)　公理依赖为 propext, Quot.sound

```lean
theorem lower (c : Nat → Nat) (n : Nat) :
    3^n*4^count c 0 n ≤ factors 2 c n * 3^count c 0 n
```

### L42　`RumorH1.TaggedGrowth.upper`

[公开 theorem](../全库检索.html#X2c2e626a1def:42)　公理依赖为 propext, Quot.sound

```lean
theorem upper (c : Nat → Nat) (n : Nat) :
    factors 2 c n ≤ 3^n*2^count c 0 n
```

### L50　`RumorH1.TaggedGrowth.bounds`

[公开 theorem](../全库检索.html#X2c2e626a1def:50)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bounds {s} (hc : Chain s) (n : Nat) :
    let C
```
