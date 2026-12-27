# H1ParityTest　奇偶性不相容与 H1

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X55784833d0c3) · [源码文件](../../研究资料/R29/H1ParityTest.lean) · [原始审计输出](../核查/Lean日志/36b5e6c59c475fa9_H1ParityTest.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `36b5e6c59c475fa9`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Renewal · 23a13e](H1Renewal_23a13e43.md)

**直接引用本版**　[H1SquareBand · 5329f8](H1SquareBand_5329f8a9.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R29/H1ParityTest.lean](../全库检索.html#X55784833d0c3)

## 声明顺序与原签名


### L8　`RumorH1.ParityTest.Compatible`

[公开 def](../全库检索.html#X55784833d0c3:8)　随模块编译

```lean
def Compatible (t x h : Nat) : Prop
```

### L14　`RumorH1.ParityTest.lower`

[公开 theorem](../全库检索.html#X55784833d0c3:14)　公理依赖为 propext, Quot.sound

```lean
theorem lower {t k a} (ha : a ≤ 1) {d e : Nat → Nat}
    (he : ∀ i, 1 ≤ i → i < k → d i = e i) :
    conv t k a d = conv t k a e
```

### L27　`RumorH1.ParityTest.forced`

[公开 theorem](../全库检索.html#X55784833d0c3:27)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem forced {t x h} (hp : 1 ≤ x) (ht : x ≤ t) {d : Nat → Nat}
    (hd : ∀ k, 1 ≤ k → k ≤ h →
      d k ≤ 1 ∧ col t x k 1 % 2 = (conv t k 1 d + d k) % 2) :
    ∀ k, 1 ≤ k → k ≤ h → d k = unitBit t x k
```

### L41　`RumorH1.ParityTest.hits_eq_zero`

[公开 theorem](../全库检索.html#X55784833d0c3:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hits_eq_zero {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    hits t x h = 0 ↔ run t x h ≠ 0
```

### L58　`RumorH1.ParityTest.compatible_iff`

[公开 theorem](../全库检索.html#X55784833d0c3:58)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem compatible_iff {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    Compatible t x h ↔ run t x h ≠ 0
```

### L83　`RumorH1.ParityTest.inconsistent_best`

[公开 theorem](../全库检索.html#X55784833d0c3:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem inconsistent_best {t x h} (hp : 1 ≤ x) (ht : x ≤ t)
    (hn : ¬ Compatible t x h) : Best t x (RumorH1.Bits.bits t x h)
```

### L87　`RumorH1.ParityTest.allDie_iff_inconsistent`

[公开 theorem](../全库检索.html#X55784833d0c3:87)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_inconsistent {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S (fun t x => ∃ h, ¬ Compatible t x h)
```
