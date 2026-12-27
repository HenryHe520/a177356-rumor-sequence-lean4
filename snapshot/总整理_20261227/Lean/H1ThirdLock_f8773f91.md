# H1ThirdLock　三分之一轨道的奇偶和模 3 障碍

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X154940c65b62) · [源码文件](../../研究资料/R27/H1ThirdLock.lean) · [原始审计输出](../核查/Lean日志/f8773f91ce0b6726_H1ThirdLock.log)

本次归组为 R25–35。9 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `f8773f91ce0b6726`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PrefixCount · 26da16](H1PrefixCount_26da16c4.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R27/H1ThirdLock.lean](../全库检索.html#X154940c65b62)

## 声明顺序与原签名


### L26　`RumorH1.ThirdLock.run3`

[公开 def](../全库检索.html#X154940c65b62:26)　随模块编译

```lean
def run3 (u w0 : Nat) : Nat → Nat
```

### L31　`RumorH1.ThirdLock.bit3`

[公开 def](../全库检索.html#X154940c65b62:31)　随模块编译

```lean
def bit3 (m w : Nat) : Nat
```

### L35　`RumorH1.ThirdLock.bits3`

[公开 def](../全库检索.html#X154940c65b62:35)　随模块编译

```lean
def bits3 (u w0 : Nat) : Nat → List Nat
```

### L39　`RumorH1.ThirdLock.run3_restart`

[公开 theorem](../全库检索.html#X154940c65b62:39)　公理依赖为 propext, Quot.sound

```lean
theorem run3_restart (u w0 k : Nat) :
    run3 u w0 (k + 1) = run3 (u + 1) ((2 * w0) % (3 * (u + 1))) k
```

### L48　`RumorH1.ThirdLock.run3_add`

[公开 theorem](../全库检索.html#X154940c65b62:48)　公理依赖为 propext, Quot.sound

```lean
theorem run3_add (u w0 a b : Nat) :
    run3 u w0 (a + b) = run3 (u + a) (run3 u w0 a) b
```

### L56　`RumorH1.ThirdLock.run3_le`

[公开 theorem](../全库检索.html#X154940c65b62:56)　公理依赖为 propext, Quot.sound

```lean
theorem run3_le (u w0 : Nat) (hw : w0 ≤ 3 * u) (k : Nat) :
    run3 u w0 k ≤ 3 * (u + k)
```

### L66　`RumorH1.ThirdLock.run3_mod3`

[公开 theorem](../全库检索.html#X154940c65b62:66)　公理依赖为 propext, Quot.sound

```lean
theorem run3_mod3 {u w0 : Nat} (hw3 : w0 % 3 = 1) (k : Nat) :
    run3 u w0 k % 3 = if k % 2 = 0 then 1 else 2
```

### L90　`RumorH1.ThirdLock.run3_ge_four_forever`

[公开 theorem](../全库检索.html#X154940c65b62:90)　公理依赖为 propext, Quot.sound

```lean
theorem run3_ge_four_forever {u w0 : Nat} (hueven : u % 2 = 0)
    (hw3 : w0 % 3 = 1) (hw4 : 4 ≤ w0) (hwu : w0 ≤ 3 * u) (k : Nat) :
    4 ≤ run3 u w0 k
```

### L120　`RumorH1.ThirdLock.one_third_ge_four_from_step_two`

[公开 theorem](../全库检索.html#X154940c65b62:120)　公理依赖为 propext, Quot.sound

```lean
theorem one_third_ge_four_from_step_two {u : Nat} (hu4 : 4 ≤ u) (hueven : u % 2 = 0) :
    run3 u 1 1 = 2 ∧ run3 u 1 2 = 4 ∧ ∀ k, 2 ≤ k → 4 ≤ run3 u 1 k
```

### L143　`RumorH1.ThirdLock.no_formal_word_in_unit_interval`

[公开 theorem](../全库检索.html#X154940c65b62:143)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_formal_word_in_unit_interval {T W : Nat} (hTeven : T % 2 = 0)
    (hW3 : W % 3 = 1) (hW4 : 4 ≤ W) :
    ∀ {w : List Nat} {R : Nat}, Binary w → 1 ≤ w.length → R ≤ 3 →
      2 ^ w.length * W ≠ 3 * weight T w + R
```

### L222　`RumorH1.ThirdLock.bits3_affine`

[公开 theorem](../全库检索.html#X154940c65b62:222)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem bits3_affine (u w0 : Nat) (hw : w0 ≤ 3 * u) (k : Nat) :
    run3 u w0 k + 3 * weight u (bits3 u w0 k) = 2 ^ k * w0 ∧
      Binary (bits3 u w0 k) ∧ (bits3 u w0 k).length = k
```

### L265　`RumorH1.ThirdLock.third_visits_below_two_and_splits`

[公开 theorem](../全库检索.html#X154940c65b62:265)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem third_visits_below_two_and_splits :
    run3 18 4 215 = 5 ∧
    ∃ w1 w2 : List Nat,
      Binary w1 ∧ Binary w2 ∧ w1.length = 217 ∧ w2.length = 217 ∧ w1 ≠ w2 ∧
      3 * weight 18 w1 ≤ 2 ^ 217 * 4 ∧
      2 ^ 217 * 4 ≤ 3 * weight 18 w1 + 3 * (18 + 217 + 1) ∧
      3 * weight 18 w2 ≤ 2 ^ 217 * 4 ∧
      2 ^ 217 * 4 ≤ 3 * weight 18 w2 + 3 * (18 + 217 + 1)
```
