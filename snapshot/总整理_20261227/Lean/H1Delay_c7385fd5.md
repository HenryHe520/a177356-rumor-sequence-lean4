# H1Delay　延迟归约和首次归零窗口

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X71fb2b42149e) · [源码文件](../../研究资料/R39/H1Delay.lean) · [原始审计输出](../核查/Lean日志/c7385fd5e16f49af_H1Delay.log)

本次归组为 R36–40。2 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `c7385fd5e16f49af`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Gate · e05801](H1Gate_e058019a.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R39/H1Delay.lean](../全库检索.html#X71fb2b42149e)

## 声明顺序与原签名


### L5　`PairDebt.track`

[公开 theorem](../全库检索.html#X71fb2b42149e:5)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem track {m x : Nat} (h : Nat) (hx : x<m) :
    ∃ c d : Nat, 2^h*x=m*c+d+run m x h ∧ d+h+2≤2^(h+1) ∧ (d=0 → c=0)
```

### L23　`PairDebt.delay`

[公开 theorem](../全库检索.html#X71fb2b42149e:23)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem delay {m x h : Nat} (hx : x<m) (hp : 0<x)
    (he : 2 ∣ x) (hm : 2^(h+1) ∣ m) : 0<run m x h
```
