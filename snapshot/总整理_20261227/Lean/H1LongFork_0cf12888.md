# H1LongFork　长段上的两份历史

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe939755e7e70) · [源码文件](../../研究资料/R33/H1LongFork.lean) · [原始审计输出](../核查/Lean日志/0cf128889ac38fc8_H1LongFork.log)

本次归组为 R25–35。2 条公开定理，1 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `0cf128889ac38fc8`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1EndpointChoice · 9495a8](H1EndpointChoice_9495a853.md)

**直接引用本版**　[H1EndpointMass · c7ba59](H1EndpointMass_c7ba59cb.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1LongFork.lean](../全库检索.html#Xe939755e7e70)

## 声明顺序与原签名


### L6　`RumorH1.LongFork.first_steps`

[私有 theorem](../全库检索.html#Xe939755e7e70:6)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem first_steps {t h a} (ha : 4 ≤ a) (ht : t+h+1=2*(2^h*a))
    {j} (hj : j < h) :
    run t (2*a) j = 2*(2^j*a) ∧
    run t (t+2-a) j = t+j+2-2^j*a ∧
    2 < run t (2*a) j ∧ 2 < run t (t+2-a) j
```

### L34　`RumorH1.LongFork.two_histories`

[公开 theorem](../全库检索.html#Xe939755e7e70:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_histories {t h a} (ha : 4 ≤ a) (hh : 1 ≤ h) (ht : t+h+1=2*(2^h*a)) :
    4 ≤ t ∧ 2*a ≤ t ∧ 1 ≤ t+2-a ∧ t+2-a ≤ t ∧
    (∀ j, j < h → 2 < run t (2*a) j ∧ 2 < run t (t+2-a) j) ∧
    run t (2*a) h=1 ∧ 2*run t (t+2-a) h=t+h+3 ∧
    run t (2*a) (h+1)=2 ∧ run t (t+2-a) (h+1)=2
```

### L58　`RumorH1.LongFork.long_fork`

[公开 theorem](../全库检索.html#Xe939755e7e70:58)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem long_fork {t h a} (ha : 4 ≤ a) (hh : 1 ≤ h) (ht : t+h+1=2*(2^h*a)) :
    Fork t h
```
