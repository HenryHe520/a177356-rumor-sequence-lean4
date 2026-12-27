# H1CommonTail　不同前缀接入公共后缀

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X9027cc5f3003) · [源码文件](../../研究资料/R37/H1CommonTail.lean) · [原始审计输出](../核查/Lean日志/2bc125b0d49c593d_H1CommonTail.log)

本次归组为 R36–40。9 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `2bc125b0d49c593d`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1TailLift · 63c4cb](H1TailLift_63c4cb72.md)

**直接引用本版**　[H1Isolation · 67dfd8](H1Isolation_67dfd8ef.md) · [H1Four · 338505](H1Four_33850567.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R37/H1CommonTail.lean](../全库检索.html#X9027cc5f3003)

## 声明顺序与原签名


### L5　`PairDebt.compose`

[公开 theorem](../全库检索.html#X9027cc5f3003:5)　无公理依赖

```lean
theorem compose (t x i j : Nat) :
    run t x (i+j) = run (t+i) (run t x i) j
```

### L12　`PairDebt.join_at`

[公开 theorem](../全库检索.html#X9027cc5f3003:12)　无公理依赖

```lean
theorem join_at {T U a b : Nat} (ha : T+a=U+b)
    (hz : run T 1 a=run U 1 b) (k : Nat) :
    run U 1 (b+k)=run T 1 (a+k)
```

### L17　`PairDebt.transfer`

[公开 theorem](../全库检索.html#X9027cc5f3003:17)　无公理依赖

```lean
theorem transfer {T U a b : Nat} (ha : T+a=U+b)
    (hz : run T 1 a=run U 1 b) (ht : ∃ k, run T 1 k=0) :
    ∃ k, run U 1 k=0
```

### L27　`PairDebt.odd_tail`

[公开 theorem](../全库检索.html#X9027cc5f3003:27)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem odd_tail {m x w} (p : Path m x w) (hx : 0<x) :
    code w % 2=1
```

### L48　`PairDebt.offset`

[公开 theorem](../全库检索.html#X9027cc5f3003:48)　公理依赖为 propext, Quot.sound

```lean
theorem offset {m x w} (p : Path m x w) {D y}
    (q : Path (m+D) y w) :
    2^w.length*y=2^w.length*x+D*code w
```

### L65　`PairDebt.translate_iff`

[公开 theorem](../全库检索.html#X9027cc5f3003:65)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem translate_iff {m x w} (p : Path m x w) (hx : 0<x) (D y : Nat) :
    Path (m+D) y w ↔ ∃ q, D=q*2^w.length ∧ y=x+q*code w
```

### L88　`PairDebt.shifted_death`

[公开 theorem](../全库检索.html#X9027cc5f3003:88)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem shifted_death {T U a b q : Nat} {w : List Nat}
    (p : Path (T+a) (run T 1 a) w) (hx : 0<run T 1 a)
    (ha : U+b=T+a+q*2^w.length) (hy : run U 1 b=run T 1 a+q*code w) :
    run U 1 (b+w.length)=0
```

### L95　`PairDebt.pack`

[公开 theorem](../全库检索.html#X9027cc5f3003:95)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pack {m x w} (p : Path m x w) (hx : 0<x) {D y k : Nat}
    (z : Path (m+D) y w) (hm : x % 2^k = y % 2^k) :
    2^(w.length+k) ∣ D
```

### L112　`PairDebt.unique_entry`

[公开 theorem](../全库检索.html#X9027cc5f3003:112)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem unique_entry {m x w} (p : Path m x w) (hx : 0<x) {D y k : Nat}
    (z : Path (m+D) y w) (hm : x % 2^k = y % 2^k)
    (bound : D < 2^(w.length+k)) : D=0 ∧ x=y
```
