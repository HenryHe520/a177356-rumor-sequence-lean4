# H1ContactSieve　镜像接触筛选与相邻 V 间距

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe46955b7d240) · [源码文件](../../研究资料/R35/H1ContactSieve.lean) · [原始审计输出](../核查/Lean日志/ee42312ddb148aa4_H1ContactSieve.log)

本次归组为 R25–35。5 条公开定理，1 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `ee42312ddb148aa4`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1BlockBudget · 5ed902](H1BlockBudget_5ed90294.md)

**直接引用本版**　[H1RunProduct · a270b5](H1RunProduct_a270b59f.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R35/H1ContactSieve.lean](../全库检索.html#Xe46955b7d240)

## 声明顺序与原签名


### L6　`RumorH1.ContactSieve.unitOK`

[公开 def](../全库检索.html#Xe46955b7d240:6)　随模块编译

```lean
def unitOK (M : Nat) : Prop
```

### L7　`RumorH1.ContactSieve.mirrorOK`

[公开 def](../全库检索.html#Xe46955b7d240:7)　随模块编译

```lean
def mirrorOK (M : Nat) : Prop
```

### L9　`RumorH1.ContactSieve.reverse4`

[私有 theorem](../全库检索.html#Xe46955b7d240:9)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem reverse4 {t r} (hs : Slot t 4 r) :
    ∃ a b c d : Nat, (2*a=r ∨ 2*a=t+4+r) ∧
      (2*b=a ∨ 2*b=t+3+a) ∧ (2*c=b ∨ 2*c=t+2+b) ∧
      (2*d=c ∨ 2*d=t+1+c)
```

### L19　`RumorH1.ContactSieve.unit_four`

[公开 theorem](../全库检索.html#Xe46955b7d240:19)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unit_four {t} (he : (t+5)%2=0) (hs : Slot t 4 1) : unitOK (t+5)
```

### L24　`RumorH1.ContactSieve.mirror_four`

[公开 theorem](../全库检索.html#Xe46955b7d240:24)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_four {t} (he : (t+5)%2=0) (hs : Slot t 4 ((t+5)/2)) :
    mirrorOK (t+5)
```

### L30　`RumorH1.ContactSieve.actual`

[公开 theorem](../全库检索.html#Xe46955b7d240:30)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem actual {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hh : 4 ≤ h) (he : (t+h+1)%2=0) (hr : run t x (h+1)=2) :
    (run t x h=1 ∧ unitOK (t+h+1)) ∨
    (2*run t x h=t+h+3 ∧ mirrorOK (t+h+1))
```

### L43　`RumorH1.ContactSieve.ambiguous`

[公开 theorem](../全库检索.html#Xe46955b7d240:43)　公理依赖为 propext, Quot.sound

```lean
theorem ambiguous {M} (hu : unitOK M) (hv : mirrorOK M) : M%32=0
```

### L46　`RumorH1.ContactSieve.vv_gap`

[公开 theorem](../全库检索.html#Xe46955b7d240:46)　公理依赖为 propext, Quot.sound

```lean
theorem vv_gap {M L} (h1 : mirrorOK M) (h2 : mirrorOK (M+L)) : L%8 ≠ 4
```
