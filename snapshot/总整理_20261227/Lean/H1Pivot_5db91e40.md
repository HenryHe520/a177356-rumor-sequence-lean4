# H1Pivot　两个对齐位置的覆盖，第一次失败与回到 2

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xabbfe24e6a89) · [源码文件](../../研究资料/R25/H1Pivot.lean) · [原始审计输出](../核查/Lean日志/5db91e402f07c218_H1Pivot.log)

本次归组为 R25–35。10 条公开定理，13 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `5db91e402f07c218`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Core · b866a9](H1Core_b866a93a.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R25/H1Pivot.lean](../全库检索.html#Xabbfe24e6a89)

## 声明顺序与原签名


### L6　`RumorH1.Pivot.bounds`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:6)　公理依赖为 propext, Quot.sound

```lean
private theorem bounds {n x : Nat} (hx : x ≤ n) (k : Nat) :
    run n x k ≤ n+k
```

### L12　`RumorH1.Pivot.cases_step`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:12)　公理依赖为 propext, Quot.sound

```lean
private theorem cases_step {n x : Nat} (hx : x ≤ n) (k : Nat) :
    2 * run n x k = run n x (k+1) ∨
    2 * run n x k = run n x (k+1) + (n+k+1)
```

### L23　`RumorH1.Pivot.up`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:23)　公理依赖为 propext, Quot.sound

```lean
private theorem up {n x q : Nat} (hx : x ≤ n) (k : Nat)
    (h : run n x k + 2^k*q + 2*2^k < n+k+2) :
    x+q < n ∧ run n (x+q) k = run n x k + 2^k*q
```

### L41　`RumorH1.Pivot.down`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem down {n x q : Nat} (hx : x ≤ n) (k : Nat)
    (h : 2^k*q ≤ run n x k) :
    q ≤ x ∧ run n (x-q) k + 2^k*q = run n x k
```

### L60　`RumorH1.Pivot.drop_last`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:60)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem drop_last {n x k q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hb : 2 * run n x k = run n x (k+1) + (n+k+1)) :
    Eset n (k+1) (run n x (k+1))
```

### L73　`RumorH1.Pivot.upper_band`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:73)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem upper_band {n x k q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    n+(k+1)+2 ≤ run n x (k+1) + 2*2^(k+1)
```

### L91　`RumorH1.Pivot.up_exact`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:91)　公理依赖为 propext, Quot.sound

```lean
private theorem up_exact {n x q : Nat} (hev : n%2 = 0) (hoe : (x+q)%2 = 0) (hx : x ≤ n) (k : Nat)
    (large : 2*2^k ≤ n+k+1)
    (h : run n x k + 2^k*q ≤ n+k) :
    (x+q < n ∧ run n (x+q) k = run n x k + 2^k*q) ∨
    ∃ d ≤ k, (n+k-d)%2 = 0 ∧ run n x k + 2^k*q + 2*2^d = n+k+2
```

### L136　`RumorH1.Pivot.exact_band`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:136)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem exact_band {n x k q : Nat} (he : n%2 = 0) (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    ∃ d, 1 ≤ d ∧ d ≤ k+1 ∧ (n+(k+1)-d)%2 = 0 ∧
      run n x (k+1) + 2*2^d = n+(k+1)+2
```

### L157　`RumorH1.Pivot.propagate`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:157)　公理依赖为 propext, Quot.sound

```lean
private theorem propagate {n x i : Nat} (hx : x ≤ n)
    (hi : n+i+2 ≤ run n x i + 2*2^i) {j : Nat} (hij : i ≤ j) :
    n+j+2 ≤ run n x j + 2*2^j
```

### L173　`RumorH1.Pivot.two_pivots`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:173)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_pivots {n x i j p q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1) (hl : 3 ≤ q)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    Eset n (j+1) (run n x (j+1))
```

### L188　`RumorH1.Pivot.small_propagate`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:188)　公理依赖为 propext, Quot.sound

```lean
private theorem small_propagate {n x i : Nat} (hx : x ≤ n)
    (hi : n+i+2 ≤ run n x i + 2^i) {j : Nat} (hij : i ≤ j) :
    n+j+2 ≤ run n x j + 2^j
```

### L203　`RumorH1.Pivot.size_back`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:203)　公理依赖为 propext, Quot.sound

```lean
private theorem size_back {n j : Nat} (he : n+j+1 = 2^(j+1)) {k : Nat} (hk : k ≤ j) :
    2*2^k ≤ n+k+1
```

### L216　`RumorH1.Pivot.exact_propagate`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:216)　公理依赖为 propext, Quot.sound

```lean
private theorem exact_propagate {n x i j : Nat} (hx : x ≤ n)
    (he : n+j+1 = 2^(j+1)) (hi : n+i+2 = run n x i + 2*2^i)
    {l : Nat} (hil : i ≤ l) (hl : l ≤ j) :
    n+l+2 = run n x l + 2*2^l
```

### L233　`RumorH1.Pivot.two_at_power`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:233)　公理依赖为 propext, Quot.sound

```lean
private theorem two_at_power {n j : Nat} (h4 : 4 ≤ n) (he : n+j+1 = 2^(j+1)) :
    run n 2 (j+1) = 2
```

### L254　`RumorH1.Pivot.odd_cover_any`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:254)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem odd_cover_any {n x i j p q : Nat} (hne : n%2 = 0) (h4 : 4 ≤ n)
    (hx : x ≤ n) (ho : x%2 = 1)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    Eset n (j+1) (run n x (j+1))
```

### L286　`RumorH1.Pivot.full_cover`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:286)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem full_cover {n i j p q : Nat} (hn : n%2 = 0) (h4 : 4 ≤ n)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    MLe n (j+1)
```

### L310　`RumorH1.Pivot.same_deadline`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:310)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem same_deadline {n i j p q A : Nat} (hn : n%2 = 0) (h4 : 4 ≤ n)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q)
    (ha : n+j+1 ≤ A) : DeadBy n A ↔ DeadBy (n-1) A
```

### L323　`RumorH1.Pivot.mirror_shift`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:323)　公理依赖为 propext, Quot.sound

```lean
private theorem mirror_shift {n x q : Nat} (hx : x ≤ n)
    (hq : 1 ≤ q) (_hl : 2 < x+q) (k : Nat)
    (lt : run n x k + 2^k*q ≤ n+k+1)
    (pos : 1 ≤ run n x k) :
    run n (n+2-(x+q)) k + run n x k + 2^k*q = n+k+2
```

### L341　`RumorH1.Pivot.mirror_cover`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:341)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_cover {n x k q : Nat} (h4 : 4 ≤ n) (he : n%2 = 0) (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    ∃ y, y < n ∧ y%2 = 0 ∧ run n y (k+1) + run n x (k+1) = n+(k+1)+2
```

### L410　`RumorH1.Pivot.forced_two`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:410)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem forced_two {n x y : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hs : ¬ Dies n x) (i : Nat)
    (hm : run n x i + run n y i = n+i+2)
    (k : Nat) (hk : run n y (i+k) = 0) :
    ∃ l, i ≤ l ∧ l < i+k ∧ 2*run n x l = n+l+3 ∧
      run n x (l+1) = 2 ∧ run n y (l+1) = 0
```

### L436　`RumorH1.Pivot.first_bad_hits_two`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:436)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_bad_hits_two {n x k q A : Nat} (h4 : 4 ≤ n) (he : n%2 = 0)
    (hx : x ≤ n) (ho : x%2 = 1) (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hs : ¬ Dies n x) (ht : n+k+1 ≤ A) (hd : DeadBy (n-1) A) :
    ∃ y l, y < n ∧ y%2 = 0 ∧ k+1 ≤ l ∧ n+l+1 ≤ A ∧
      2*run n x l = n+l+3 ∧ run n x (l+1) = 2 ∧ run n y (l+1) = 0
```

### L459　`RumorH1.Pivot.four_case`

[私有 theorem](../全库检索.html#Xabbfe24e6a89:459)　公理依赖为 propext, Quot.sound

```lean
private theorem four_case {n y : Nat} (hn : 26 ≤ n)
    (hy : (n%32 = 2 ∧ 16*y = 9*n-18) ∨
          (n%32 = 10 ∧ 16*y = 5*n-18) ∨
          (n%32 = 18 ∧ 16*y = 13*n-10) ∨
          (n%32 = 26 ∧ 16*y = n-26)) :
    y < n ∧ y%2 = 0 ∧ run n y 4 = n-26
```

### L480　`RumorH1.Pivot.four_cover`

[公开 theorem](../全库检索.html#Xabbfe24e6a89:480)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem four_cover {n : Nat} (hn : 26 ≤ n) (hm : n%8 = 2) : MLe n 4
```
