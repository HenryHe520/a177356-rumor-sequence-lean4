# H1Barrier　奇偶编码与无跨奇偶合流族

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xf8cbdafc0279) · [源码文件](../../研究资料/R26/H1Barrier.lean) · [原始审计输出](../核查/Lean日志/7b7ebaae40e23c98_H1Barrier.log)

本次归组为 R25–35。7 条公开定理，2 条私有定理，另有 0 条定义、类型或例子。复编通过，警告数 0。

版本键 `7b7ebaae40e23c98`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Core · b866a9](H1Core_b866a93a.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R26/H1Barrier.lean](../全库检索.html#Xf8cbdafc0279)

## 声明顺序与原签名


### L6　`RumorH1.Barrier.cases_step`

[私有 theorem](../全库检索.html#Xf8cbdafc0279:6)　公理依赖为 propext, Quot.sound

```lean
private theorem cases_step {n x : Nat} (hx : x ≤ n) (k : Nat) :
    2*run n x k = run n x (k+1) ∨
    2*run n x k = run n x (k+1)+(n+k+1)
```

### L20　`RumorH1.Barrier.centered`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:20)　公理依赖为 propext, Quot.sound

```lean
theorem centered {n x : Nat} (hx : x ≤ n) (k : Nat) :
    ∃ c e : Nat, k+1 ≤ e ∧ e ≤ 2^(k+1) ∧
      run n x (k+1) + (n+2)*c + 2^k = 2^(k+1)*x + e
```

### L41　`RumorH1.Barrier.close_mod`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:41)　公理依赖为 propext, Quot.sound

```lean
theorem close_mod {n x y h q : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hh : 1 ≤ h) (hd : 2^h*q ∣ n+2)
    (h1 : run n x h < run n y h + h) (h2 : run n y h < run n x h + h) :
    x%q = y%q
```

### L69　`RumorH1.Barrier.separate`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:69)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem separate {n x y h : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hh : 1 ≤ h) (hd : 2^(h+1) ∣ n+2) (hp : x%2 ≠ y%2) :
    run n x h + h ≤ run n y h ∨ run n y h + h ≤ run n x h
```

### L77　`RumorH1.Barrier.no_merge`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:77)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_merge {n h : Nat} (hn : 2 ≤ n) (hh : 1 ≤ h) (hd : 2^(h+1) ∣ n+2) :
    ¬ MLe n h
```

### L85　`RumorH1.Barrier.witness`

[私有 theorem](../全库检索.html#Xf8cbdafc0279:85)　公理依赖为 propext, Quot.sound

```lean
private theorem witness {n x y k : Nat} (hn : 2^(k+2) = n+2)
    (hx : 2*x = n) (hy : 2*y = n+2) (l : Nat) (hl : l ≤ k) :
    run n x (l+1) + 3*2^l = n+(l+1)+2 ∧ run n y (l+1) = 2^l
```

### L110　`RumorH1.Barrier.attain`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:110)　公理依赖为 propext, Quot.sound

```lean
theorem attain {n k : Nat} (hk : 1 ≤ k) (hn : 2^(k+2) = n+2) :
    ∃ x y, x+1=y ∧ y<n ∧ x%2=1 ∧ y%2=0 ∧
      run n x (k+1) = run n y (k+1) + (k+1)
```

### L121　`RumorH1.Barrier.barrier_family`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:121)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem barrier_family {n t : Nat} (ht : 3 ≤ t) (hn : n+2=2^t) :
    (∀ i, 1 ≤ i → ∀ q, q%2=1 → n+i ≠ 2^i*q) ∧
    (∀ h, 1 ≤ h → h < t → ¬ MLe n h)
```

### L157　`RumorH1.Barrier.parity_code`

[公开 theorem](../全库检索.html#Xf8cbdafc0279:157)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem parity_code {n x k : Nat} (hk : 1 ≤ k) (he : n+2 = 2^(k+2)) (hx : x ≤ n) :
    (x%2=0 ↔ ((n+(k+1)+1 ≤ 2*run n x (k+1)) ↔
                (n+(k+2)+1 ≤ 2*run n x (k+2))))
```
