# H1Sharp　重叠估计的锐性与逼近系数 2 的例子

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X58c8317f4ea4) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/b25e56adee461857_H1Sharp.log)

本次归组为 压缩包版本。5 条公开定理，0 条私有定理，另有 2 条定义、类型或例子。复编通过，警告数 0。

版本键 `b25e56adee461857`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Dyadic · f77591](H1Dyadic_f775916f.md)

**直接引用本版**　[H1MatchBounds · 58d871](H1MatchBounds_58d871a7.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1Sharp · 328f95](H1Sharp_328f9547.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1Sharp.lean](../全库检索.html#Xd14efa45d78a)
- [历史存档/归档包/A177356_H1_density.zip!/H1Sharp.lean](../全库检索.html#X46b8cb7430b8)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1Sharp.lean](../全库检索.html#X9ba5c81b7e4f)
- [历史存档/归档包/H1_331_Lean.zip!/H1Sharp.lean](../全库检索.html#X209af50fa34e)
- [历史存档/归档包/H1_351_Lean.zip!/H1Sharp.lean](../全库检索.html#X8fef57e72d9b)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1Sharp.lean](../全库检索.html#Xc197f4ca7238)
- [历史存档/归档包/H1_Gemini.zip!/H1Sharp.lean](../全库检索.html#X58c8317f4ea4)

## 声明顺序与原签名


### L10　`RumorH1.Sharp.start`

[公开 def](../全库检索.html#X58c8317f4ea4:10)　随模块编译

```lean
def start (p : Nat)
```

### L12　`RumorH1.Sharp.zeros`

[公开 theorem](../全库检索.html#X58c8317f4ea4:12)　公理依赖为 propext, Quot.sound

```lean
theorem zeros (t x k : Nat) (h : 2^k * x ≤ t) :
    bits t x k = List.replicate k 0 ∧ run t x k = 2^k * x
```

### L25　`RumorH1.Sharp.block`

[公开 theorem](../全库检索.html#X58c8317f4ea4:25)　公理依赖为 propext, Quot.sound

```lean
theorem block (t x p : Nat) (hp : 2 ≤ p)
    (h : 2^(p-1)*x ≤ t) (hw : t+p ≤ 2^p*x) :
    bits t x p = List.replicate (p-1) 0 ++ [1] ∧
    run t x p = 2^p*x - (t+p)
```

### L48　`RumorH1.Sharp.MatchAt`

[公开 def](../全库检索.html#X58c8317f4ea4:48)　随模块编译

```lean
def MatchAt (u x p l : Nat) : Prop
```

### L51　`RumorH1.Sharp.exact_match`

[公开 theorem](../全库检索.html#X58c8317f4ea4:51)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exact_match (p : Nat) (hp : 2 ≤ p) :
    let u
```

### L99　`RumorH1.Sharp.stronger_bound_fails`

[公开 theorem](../全库检索.html#X58c8317f4ea4:99)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem stronger_bound_fails (a : Nat) (ha : 5 ≤ a) :
    let p
```

### L137　`RumorH1.Sharp.approach_two`

[公开 theorem](../全库检索.html#X58c8317f4ea4:137)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem approach_two (k : Nat) (hk : 1 ≤ k) :
    ∃ a : Nat, 5 ≤ a ∧
      (let p := 2^a
       let u := start p
       let L := 2*p-1
       let h := p+a+2
       let H := u+p+L
       2*p ≤ u ∧ MatchAt u (2*p) p L ∧ ¬ MatchAt u (2*p) p (L+1) ∧
         0 < run u (2*p) (p+(p+p)) ∧
         2^(h-1) = H+1 ∧ H+1 < 2^h ∧ k*(2*h-L) < h)
```
