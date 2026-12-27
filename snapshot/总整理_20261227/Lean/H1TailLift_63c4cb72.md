# H1TailLift　整段后缀的接入与下降

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe46b28db2f9b) · [源码文件](../../研究资料/R36/H1TailLift.lean) · [原始审计输出](../核查/Lean日志/63c4cb7204d10ce1_H1TailLift.log)

本次归组为 R36–40。5 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `63c4cb7204d10ce1`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1PairDebt · 5e009e](H1PairDebt_5e009e97.md)

**直接引用本版**　[H1CommonTail · 2bc125](H1CommonTail_2bc125b0.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R36/H1TailLift.lean](../全库检索.html#Xe46b28db2f9b)

## 声明顺序与原签名


### L6　`PairDebt.Path`

[公开 inductive](../全库检索.html#Xe46b28db2f9b:6)　随模块编译

```lean
inductive Path : Nat → Nat → List Nat → Prop
```

### L12　`PairDebt.code`

[公开 def](../全库检索.html#Xe46b28db2f9b:12)　随模块编译

```lean
def code : List Nat → Nat
```

### L16　`PairDebt.dies`

[公开 theorem](../全库检索.html#Xe46b28db2f9b:16)　公理依赖为 propext, Quot.sound

```lean
theorem dies {m x w} (p : Path m x w) : run m x w.length=0
```

### L25　`PairDebt.code_small`

[公开 theorem](../全库检索.html#Xe46b28db2f9b:25)　公理依赖为 propext, Quot.sound

```lean
theorem code_small {m x w} (p : Path m x w) : code w < 2^w.length
```

### L33　`PairDebt.transport`

[公开 theorem](../全库检索.html#Xe46b28db2f9b:33)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem transport {m x w} (p : Path m x w) {D e : Nat} (hd : 0<D)
    (he : 2^w.length*e=D*code w) : Path (m+D) (x+e) w
```

### L64　`PairDebt.quiet`

[公开 theorem](../全库检索.html#Xe46b28db2f9b:64)　公理依赖为 propext, Quot.sound

```lean
theorem quiet {m x k : Nat} (hx : 0<x) (h : 2^k*x < m+k)
    {w} (hp : Path (m+k) (2^k*x) w) :
    Path m x (List.replicate k 0 ++ w)
```

### L78　`PairDebt.lift`

[公开 theorem](../全库检索.html#Xe46b28db2f9b:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem lift {m w k D} (p : Path m 1 w) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hd : 0 < D) (he : 2^w.length*(2^k-1)=D*code w) :
    k<D ∧ Path (m+D-k) 1 (List.replicate k 0 ++ w)
```
