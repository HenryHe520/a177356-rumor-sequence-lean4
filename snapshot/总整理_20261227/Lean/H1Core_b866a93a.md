# H1Core　递推、吸收态、同层归零与一步接管

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xed6d848895f2) · [源码文件](../../release_bundle/lean/H1Core.lean) · [原始审计输出](../核查/Lean日志/b866a93a0265da08_H1Core.log)

本次归组为 发布。28 条公开定理，0 条私有定理，另有 10 条定义、类型或例子。复编通过，警告数 0。

版本键 `b866a93a0265da08`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　[H1Window · eab0f4](H1Window_eab0f48d.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md) · [H1Pivot · 5db91e](H1Pivot_5db91e40.md) · [Check · 003740](Check_00374039.md) · [H1Barrier · 7b7eba](H1Barrier_7b7ebaae.md) · [H1Joint · 87e070](H1Joint_87e07036.md) · [H1SharpJoint · 391328](H1SharpJoint_391328db.md) · [H1Periodic · 5a0923](H1Periodic_5a0923ab.md)

**同名其他版本**　[H1Core · 0f86c9](H1Core_0f86c914.md)

## 版本出处

- [release_bundle/lean/H1Core.lean](../全库检索.html#Xed6d848895f2)

## 声明顺序与原签名


### L6　`RumorH1.run`

[公开 def](../全库检索.html#Xed6d848895f2:6)　随模块编译

```lean
def run (n x : Nat) : Nat → Nat
```

### L11　`RumorH1.tail_eq`

[公开 theorem](../全库检索.html#Xed6d848895f2:11)　无公理依赖

```lean
theorem tail_eq (n x y d : Nat) (h : run n x d = run n y d)
    (s : Nat) : run n x (d + s) = run n y (d + s)
```

### L22　`RumorH1.restart`

[公开 theorem](../全库检索.html#Xed6d848895f2:22)　公理依赖为 propext, Quot.sound

```lean
theorem restart (n u k : Nat) :
    run n u (k + 1) = run (n + 1) (2 * u % (n + 1)) k
```

### L32　`example@32`

[匿名 example](../全库检索.html#Xed6d848895f2:32)　随模块编译

```lean
example : run 56 17 10 = 38 ∧ run 56 52 10 = 38
```

### L37　`RumorH1.Dies`

[公开 def](../全库检索.html#Xed6d848895f2:37)　随模块编译

```lean
def Dies (n x : Nat) : Prop
```

### L40　`RumorH1.zero_stays`

[公开 theorem](../全库检索.html#Xed6d848895f2:40)　公理依赖为 propext

```lean
theorem zero_stays (n x t s : Nat) (h : run n x t = 0) :
    run n x (t + s) = 0
```

### L49　`RumorH1.run_zero`

[公开 theorem](../全库检索.html#Xed6d848895f2:49)　公理依赖为 propext

```lean
theorem run_zero (n k : Nat) : run n 0 k = 0
```

### L53　`RumorH1.zero_at_of_dies_of_le`

[公开 theorem](../全库检索.html#Xed6d848895f2:53)　公理依赖为 propext, Quot.sound

```lean
theorem zero_at_of_dies_of_le {n y t d : Nat} (ht : run n y t = 0) (h : t ≤ d) :
    run n y d = 0
```

### L61　`RumorH1.dies_of_merge`

[公开 theorem](../全库检索.html#Xed6d848895f2:61)　公理依赖为 propext, Quot.sound

```lean
theorem dies_of_merge {n x y d : Nat} (h : run n x d = run n y d) (hy : Dies n y) :
    Dies n x
```

### L77　`RumorH1.dies_of_merge_zero`

[公开 theorem](../全库检索.html#Xed6d848895f2:77)　无公理依赖

```lean
theorem dies_of_merge_zero {n x d : Nat} (h : run n x d = 0) : Dies n x
```

### L84　`RumorH1.dies_of_predecessor`

[公开 theorem](../全库检索.html#Xed6d848895f2:84)　公理依赖为 propext, Quot.sound

```lean
theorem dies_of_predecessor {n u x : Nat} (hn : 1 ≤ n) (hx : x = 2 * u % n)
    (hu : Dies (n - 1) u) : Dies n x
```

### L110　`RumorH1.dies_odd_even_seed`

[公开 theorem](../全库检索.html#Xed6d848895f2:110)　公理依赖为 propext, Quot.sound

```lean
theorem dies_odd_even_seed {n x : Nat} (hn : n % 2 = 1) (_hx0 : 0 < x) (hxn : x < n)
    (hxe : x % 2 = 0) (ih : Dies (n - 1) (x / 2)) : Dies n x
```

### L119　`RumorH1.dies_odd_odd_seed`

[公开 theorem](../全库检索.html#Xed6d848895f2:119)　公理依赖为 propext, Quot.sound

```lean
theorem dies_odd_odd_seed {n x : Nat} (hn : n % 2 = 1) (_hx0 : 0 < x) (hxn : x < n)
    (hxo : x % 2 = 1) (ih : Dies (n - 1) ((n + x) / 2)) : Dies n x
```

### L135　`RumorH1.run_one`

[公开 theorem](../全库检索.html#Xed6d848895f2:135)　无公理依赖

```lean
theorem run_one (n x : Nat) : run n x 1 = (2 * x) % (n + 1)
```

### L138　`RumorH1.run_two`

[公开 theorem](../全库检索.html#Xed6d848895f2:138)　无公理依赖

```lean
theorem run_two (n x : Nat) :
    run n x 2 = (2 * ((2 * x) % (n + 1))) % (n + 2)
```

### L142　`RumorH1.add_mod_eq_of_lt`

[公开 theorem](../全库检索.html#Xed6d848895f2:142)　公理依赖为 propext

```lean
theorem add_mod_eq_of_lt {a b : Nat} (h : a < b) : (a + b) % b = a
```

### L147　`RumorH1.two_mul_mod_succ`

[公开 theorem](../全库检索.html#Xed6d848895f2:147)　公理依赖为 propext, Quot.sound

```lean
theorem two_mul_mod_succ {n : Nat} (hn : 1 ≤ n) : (2 * n) % (n + 1) = n - 1
```

### L153　`RumorH1.two_mul_pred_mod`

[公开 theorem](../全库检索.html#Xed6d848895f2:153)　公理依赖为 propext, Quot.sound

```lean
theorem two_mul_pred_mod {n : Nat} (hn : 4 ≤ n) :
    (2 * (n - 1)) % (n + 2) = n - 4
```

### L163　`RumorH1.dies_odd_layer`

[公开 theorem](../全库检索.html#Xed6d848895f2:163)　公理依赖为 propext, Quot.sound

```lean
theorem dies_odd_layer (n : Nat) (hn : n % 2 = 1) (hn3 : 3 ≤ n)
    (ih : ∀ u, 0 < u → u ≤ n - 1 → Dies (n - 1) u) :
    ∀ x, 0 < x → x ≤ n → Dies n x
```

### L200　`RumorH1.boundaryPartner`

[公开 def](../全库检索.html#Xed6d848895f2:200)　随模块编译

```lean
def boundaryPartner (n : Nat) : Nat
```

### L205　`RumorH1.boundaryPartner_step1`

[公开 theorem](../全库检索.html#Xed6d848895f2:205)　公理依赖为 propext, Quot.sound

```lean
theorem boundaryPartner_step1 {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n (boundaryPartner n) 1 = (n - 4) / 2
```

### L222　`RumorH1.boundaryPartner_lt`

[公开 theorem](../全库检索.html#Xed6d848895f2:222)　公理依赖为 propext, Quot.sound

```lean
theorem boundaryPartner_lt {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    boundaryPartner n < n
```

### L229　`RumorH1.boundary_self_two`

[公开 theorem](../全库检索.html#Xed6d848895f2:229)　公理依赖为 propext, Quot.sound

```lean
theorem boundary_self_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n n 2 = n - 4
```

### L237　`RumorH1.boundaryPartner_two`

[公开 theorem](../全库检索.html#Xed6d848895f2:237)　公理依赖为 propext, Quot.sound

```lean
theorem boundaryPartner_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n (boundaryPartner n) 2 = n - 4
```

### L248　`RumorH1.boundary_merge_two`

[公开 theorem](../全库检索.html#Xed6d848895f2:248)　公理依赖为 propext, Quot.sound

```lean
theorem boundary_merge_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    boundaryPartner n < n ∧ run n n 2 = run n (boundaryPartner n) 2
```

### L257　`RumorH1.dies_even_of_prev`

[公开 theorem](../全库检索.html#Xed6d848895f2:257)　公理依赖为 propext, Quot.sound

```lean
theorem dies_even_of_prev {n x : Nat} (hx0 : 0 < x) (hxn : x < n)
    (hxe : x % 2 = 0) (ih : Dies (n - 1) (x / 2)) : Dies n x
```

### L273　`RumorH1.h1_of_base_and_merge`

[公开 theorem](../全库检索.html#Xed6d848895f2:273)　公理依赖为 propext, Quot.sound

```lean
theorem h1_of_base_and_merge
    (hbase : ∀ n x, n ≤ 54 → 0 < x → x ≤ n → Dies n x)
    (hmerge : ∀ n, 54 < n → n % 2 = 0 → ∀ x, 1 ≤ x → x < n → x % 2 = 1 →
      ∃ d y, 1 ≤ d ∧ y < n ∧ (2 ∣ y ∨ y < x) ∧ run n x d = run n y d)
    : ∀ n x, 0 < x → x ≤ n → Dies n x
```

### L343　`RumorH1.Aset`

[公开 def](../全库检索.html#Xed6d848895f2:343)　随模块编译

```lean
def Aset (n s v : Nat) : Prop
```

### L347　`RumorH1.Eset`

[公开 def](../全库检索.html#Xed6d848895f2:347)　随模块编译

```lean
def Eset (n s v : Nat) : Prop
```

### L351　`RumorH1.Fresh`

[公开 def](../全库检索.html#Xed6d848895f2:351)　随模块编译

```lean
def Fresh (n x : Nat) : Prop
```

### L356　`RumorH1.Earlier`

[公开 def](../全库检索.html#Xed6d848895f2:356)　随模块编译

```lean
def Earlier (n y x : Nat) : Prop
```

### L361　`RumorH1.MLe`

[公开 def](../全库检索.html#Xed6d848895f2:361)　随模块编译

```lean
def MLe (n s : Nat) : Prop
```

### L367　`RumorH1.Aset_eq_Eset_iff_MLe`

[公开 theorem](../全库检索.html#Xed6d848895f2:367)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem Aset_eq_Eset_iff_MLe (n s : Nat) :
    (∀ v, Aset n s v ↔ Eset n s v) ↔ MLe n s
```

### L424　`RumorH1.run_eq_prev_of_mod`

[公开 theorem](../全库检索.html#Xed6d848895f2:424)　公理依赖为 propext, Quot.sound

```lean
theorem run_eq_prev_of_mod {n u x k : Nat} (hn : 1 ≤ n) (hx : x = 2 * u % n) :
    run n x k = run (n - 1) u (k + 1)
```

### L434　`RumorH1.DeadBy`

[公开 def](../全库检索.html#Xed6d848895f2:434)　随模块编译

```lean
def DeadBy (n A : Nat) : Prop
```

### L440　`RumorH1.deadBy_odd`

[公开 theorem](../全库检索.html#Xed6d848895f2:440)　公理依赖为 propext, Quot.sound

```lean
theorem deadBy_odd {n A : Nat} (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A
```

### L517　`RumorH1.deadBy_even`

[公开 theorem](../全库检索.html#Xed6d848895f2:517)　公理依赖为 propext, Quot.sound

```lean
theorem deadBy_even {n A : Nat} (hn : n % 2 = 0) (hn2 : 2 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A ∧ MLe n (A - n)
```

### L609　`RumorH1.deadBy_even_image_sets`

[公开 theorem](../全库检索.html#Xed6d848895f2:609)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem deadBy_even_image_sets {n A : Nat} (hn : n % 2 = 0) (hn2 : 2 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A ∧
      (∀ v, Aset n (A - n) v ↔ Eset n (A - n) v)
```
