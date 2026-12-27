# H1TripleLag　三倍二次幂位移的匹配限制

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa789d36cef42) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/f43e7ad99a80ca7a_H1TripleLag.log)

本次归组为 压缩包版本。6 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `f43e7ad99a80ca7a`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1MatchBounds · 58d871](H1MatchBounds_58d871a7.md)

**直接引用本版**　[Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1TripleLag · 786936](H1TripleLag_786936c8.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1TripleLag.lean](../全库检索.html#Xdb48318242ee)
- [历史存档/归档包/A177356_H1_density.zip!/H1TripleLag.lean](../全库检索.html#X07962d1a4044)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1TripleLag.lean](../全库检索.html#Xa2159fcf5c49)
- [历史存档/归档包/H1_331_Lean.zip!/H1TripleLag.lean](../全库检索.html#X52d1f4f28942)
- [历史存档/归档包/H1_351_Lean.zip!/H1TripleLag.lean](../全库检索.html#Xcc391b5f84b2)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1TripleLag.lean](../全库检索.html#Xa11363db00a0)
- [历史存档/归档包/H1_Gemini.zip!/H1TripleLag.lean](../全库检索.html#Xa789d36cef42)

## 声明顺序与原签名


### L9　`RumorH1.TripleLag.err`

[公开 def](../全库检索.html#Xa789d36cef42:9)　随模块编译

```lean
def err (t x : Nat) (j : Int) : Int
```

### L15　`RumorH1.TripleLag.mapped`

[公开 theorem](../全库检索.html#Xa789d36cef42:15)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mapped {t x : Nat} {j : Int} (hx : x ≤ t)
    (hl : 0 ≤ 2*j-3*(bit t x : Int)) (hu : 2*j-3*(bit t x : Int) ≤ 3) :
    0 ≤ j ∧ j ≤ 3 ∧
    err (t+1) (2*x%(t+1)) (2*j-3*(bit t x : Int)) = 2*err t x j
```

### L33　`RumorH1.TripleLag.middle`

[公开 theorem](../全库检索.html#Xa789d36cef42:33)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem middle (m t x : Nat) (j : Int) (hx : x ≤ t)
    (hr : 0 ≤ ((2^m:Nat):Int)*j - 3*(Cw (bits t x m):Int) ∧
      ((2^m:Nat):Int)*j - 3*(Cw (bits t x m):Int) ≤ 3) :
    0 ≤ j ∧ j ≤ 3 ∧
    -(9*((t:Int)+m+2)) ≤ ((2^m:Nat):Int)*err t x j ∧
    ((2^m:Nat):Int)*err t x j ≤ 9*((t:Int)+m+2)
```

### L63　`RumorH1.TripleLag.tail_range`

[公开 theorem](../全库检索.html#Xa789d36cef42:63)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem tail_range {T x y d r : Nat} {j : Int}
    (hx : x ≤ T) (hy : y ≤ T+3*d)
    (he : bits T x r = bits (T+3*d) y r)
    (hd : (y:Int)-x = (d:Int)*j) (hdp : 0 < d)
    (hs : T+3*d+r < d*2^r) : 0 ≤ j ∧ j ≤ 3
```

### L104　`RumorH1.TripleLag.after_prefix`

[公开 theorem](../全库检索.html#Xa789d36cef42:104)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem after_prefix {T x y d r m : Nat} {j : Int}
    (hx : x ≤ T) (hy : y ≤ T+3*d) (hp : 0 < x)
    (he : bits T x (m+r) = bits (T+3*d) y (m+r))
    (hd : (y:Int)-x = (d:Int)*j) (hdp : 0 < d)
    (hs : T+3*d+m+r < d*2^r) (hb : 9*(T+m+2) < 2^m) : False
```

### L138　`RumorH1.TripleLag.no_long_match`

[公开 theorem](../全库检索.html#Xa789d36cef42:138)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_long_match {u x y a h : Nat} (hx : x ≤ u)
    (hy : y ≤ u+3*2^a) (hp : 0 < run u x a)
    (size : u+3*2^a+(2*h+4)+1 < 2^h) :
    bits u x (2*h+4) ≠ bits (u+3*2^a) y (2*h+4)
```

### L165　`RumorH1.TripleLag.same_orbit_b3`

[公开 theorem](../全库检索.html#Xa789d36cef42:165)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_b3 {u x a h L : Nat} (hx : x ≤ u)
    (hp : 0 < run u x (3*2^a))
    (e : bits u x L = bits (u+3*2^a) (run u x (3*2^a)) L)
    (size : u+3*2^a+L+1 < 2^h) : L ≤ 2*h+3
```
