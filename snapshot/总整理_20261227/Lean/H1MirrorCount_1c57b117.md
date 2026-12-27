# H1MirrorCount　镜像数与进位位数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X5211974c4be6) · [源码文件](../../研究资料/R31/H1MirrorCount.lean) · [原始审计输出](../核查/Lean日志/1c57b1173e6ef1b2_H1MirrorCount.log)

本次归组为 R25–35。2 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `1c57b1173e6ef1b2`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1LayerCost · 3af7f9](H1LayerCost_3af7f92b.md)

**直接引用本版**　[H1ReturnRatio · f89c2f](H1ReturnRatio_f89c2f26.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R31/H1MirrorCount.lean](../全库检索.html#X5211974c4be6)

## 声明顺序与原签名


### L8　`RumorH1.MirrorCount.mirrors`

[公开 def](../全库检索.html#X5211974c4be6:8)　随模块编译

```lean
def mirrors (t x : Nat) : Nat → Nat
```

### L12　`RumorH1.MirrorCount.count_before`

[私有 theorem](../全库检索.html#X5211974c4be6:12)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem count_before {t x d} (ht : 2 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hf : FirstSmall t x d 1) :
    col t (t+2-x) d 0 = mirrors t x d
```

### L59　`RumorH1.MirrorCount.link_count`

[公开 theorem](../全库检索.html#X5211974c4be6:59)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem link_count {u v} (hu : 2 ≤ u) (he : Link u v) :
    K0 u (v-u) = mirrors u 1 (v-u)
```

### L68　`RumorH1.MirrorCount.digit_mirrors`

[公开 theorem](../全库检索.html#X5211974c4be6:68)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem digit_mirrors {s} (hc : Chain s) (i : Nat) :
    digit s i = mirrors (s i) 1 (s (i+1)-s i)
```
