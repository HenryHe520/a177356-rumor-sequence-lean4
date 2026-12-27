# H1MatchBounds　同轨商字匹配长度上界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X05ea8ec1cf8d) · [压缩包](../../历史存档/归档包/H1_Gemini.zip) · [原始审计输出](../核查/Lean日志/58d871a75582e042_H1MatchBounds.log)

本次归组为 压缩包版本。4 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `58d871a75582e042`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Sharp · b25e56](H1Sharp_b25e56ad.md)

**直接引用本版**　[H1SmallResidue · 00bacb](H1SmallResidue_00bacb6d.md) · [H1TripleLag · f43e7a](H1TripleLag_f43e7ad9.md) · [Audit · 1bfddd](Audit_1bfddd0d.md) · [Audit · 490af2](Audit_490af2ba.md) · [Audit · bcc767](Audit_bcc7679d.md) · [Audit · 6a3240](Audit_6a3240b5.md) · [Audit · 0e6d0d](Audit_0e6d0d72.md) · [Audit · 630c4a](Audit_630c4aca.md)

**同名其他版本**　[H1MatchBounds · 4e60fc](H1MatchBounds_4e60fc29.md)

## 版本出处

- [历史存档/归档包/A177356_H1_archive_R01-R23.zip!/A177356_H1/H1MatchBounds.lean](../全库检索.html#Xc5e5dd271114)
- [历史存档/归档包/A177356_H1_density.zip!/H1MatchBounds.lean](../全库检索.html#X22c42125909e)
- [历史存档/归档包/A177356_H1_R24_Lean.zip!/H1MatchBounds.lean](../全库检索.html#Xd05085421c6a)
- [历史存档/归档包/H1_331_Lean.zip!/H1MatchBounds.lean](../全库检索.html#X039c7d913faa)
- [历史存档/归档包/H1_351_Lean.zip!/H1MatchBounds.lean](../全库检索.html#Xaab39da8b0cd)
- [历史存档/归档包/H1_complexity_Lean.zip!/H1MatchBounds.lean](../全库检索.html#X884dc5c85647)
- [历史存档/归档包/H1_Gemini.zip!/H1MatchBounds.lean](../全库检索.html#X05ea8ec1cf8d)

## 声明顺序与原签名


### L14　`RumorH1.MatchBounds.le_two_pow`

[公开 theorem](../全库检索.html#X05ea8ec1cf8d:14)　公理依赖为 propext, Quot.sound

```lean
theorem le_two_pow : ∀ a : Nat, a ≤ 2^a
```

### L26　`RumorH1.MatchBounds.same_orbit_no_two_h`

[公开 theorem](../全库检索.html#X05ea8ec1cf8d:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_no_two_h {u x p a h : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p)
    (hh : 0 < h) (hbound : u + p + 2*h + 1 < 2^h) :
    bits u x (2*h) ≠ bits (u+p) (run u x p) (2*h)
```

### L58　`RumorH1.MatchBounds.same_orbit_length_upper`

[公开 theorem](../全库检索.html#X05ea8ec1cf8d:58)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_length_upper {u x p a h L : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p) (hh : 0 < h)
    (hmatch : bits u x L = bits (u+p) (run u x p) L)
    (hsize : u + p + L + 1 < 2^h) :
    L < 2*h
```

### L79　`RumorH1.MatchBounds.sharp_match_bounds`

[公开 theorem](../全库检索.html#X05ea8ec1cf8d:79)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem sharp_match_bounds :
    (∀ (u x p a h L : Nat), p = 2^a → 0 < x → x ≤ u →
      0 < run u x p → 0 < h →
      bits u x L = bits (u+p) (run u x p) L →
      u + p + L + 1 < 2^h → L < 2*h) ∧
    (∀ k : Nat, 1 ≤ k → ∃ a : Nat, 5 ≤ a ∧
      (let p := 2^a
       let u := start p
       let L := 2*p-1
       let h := p+a+2
       let H := u+p+L
       2*p ≤ u ∧ MatchAt u (2*p) p L ∧ ¬ MatchAt u (2*p) p (L+1) ∧
         0 < run u (2*p) (p+(p+p)) ∧
         2^(h-1) = H+1 ∧ H+1 < 2^h ∧ k*(2*h-L) < h))
```
