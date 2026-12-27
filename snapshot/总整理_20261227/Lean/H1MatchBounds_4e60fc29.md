# H1MatchBounds　同轨商字匹配长度上界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X6cc46e40a618) · [源码文件](../../release_bundle/lean/H1MatchBounds.lean) · [原始审计输出](../核查/Lean日志/4e60fc29cad4d0e9_H1MatchBounds.log)

本次归组为 发布。4 条公开定理，0 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `4e60fc29cad4d0e9`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Sharp · 328f95](H1Sharp_328f9547.md)

**直接引用本版**　[H1SmallResidue · df7303](H1SmallResidue_df730385.md) · [H1TripleLag · 786936](H1TripleLag_786936c8.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1MatchBounds · 58d871](H1MatchBounds_58d871a7.md)

## 版本出处

- [release_bundle/lean/H1MatchBounds.lean](../全库检索.html#X6cc46e40a618)

## 声明顺序与原签名


### L14　`RumorH1.MatchBounds.le_two_pow`

[公开 theorem](../全库检索.html#X6cc46e40a618:14)　公理依赖为 propext, Quot.sound

```lean
theorem le_two_pow : ∀ a : Nat, a ≤ 2^a
```

### L26　`RumorH1.MatchBounds.same_orbit_no_two_h`

[公开 theorem](../全库检索.html#X6cc46e40a618:26)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_no_two_h {u x p a h : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p)
    (hh : 0 < h) (hbound : u + p + 2*h + 1 < 2^h) :
    bits u x (2*h) ≠ bits (u+p) (run u x p) (2*h)
```

### L58　`RumorH1.MatchBounds.same_orbit_length_upper`

[公开 theorem](../全库检索.html#X6cc46e40a618:58)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_orbit_length_upper {u x p a h L : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p) (hh : 0 < h)
    (hmatch : bits u x L = bits (u+p) (run u x p) L)
    (hsize : u + p + L + 1 < 2^h) :
    L < 2*h
```

### L79　`RumorH1.MatchBounds.sharp_match_bounds`

[公开 theorem](../全库检索.html#X6cc46e40a618:79)　公理依赖为 propext, Classical.choice, Quot.sound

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
