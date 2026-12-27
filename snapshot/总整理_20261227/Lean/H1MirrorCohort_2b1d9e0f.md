# H1MirrorCohort　镜像三分法、整层下降和稀疏 R5 判据

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb14239e1d14c) · [源码文件](../../研究资料/R27/H1MirrorCohort.lean) · [原始审计输出](../核查/Lean日志/2b1d9e0f839c9caf_H1MirrorCohort.log)

本次归组为 R25–35。12 条公开定理，8 条私有定理，另有 8 条定义、类型或例子。复编通过，警告数 0。

版本键 `2b1d9e0f839c9caf`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Observe · 831df6](H1Observe_831df60f.md)

**直接引用本版**　[H1SquareBand · 5329f8](H1SquareBand_5329f8a9.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R27/H1MirrorCohort.lean](../全库检索.html#Xb14239e1d14c)

## 声明顺序与原签名


### L29　`RumorH1.MirrorCohort.MirrorAt`

[公开 def](../全库检索.html#Xb14239e1d14c:29)　随模块编译

```lean
def MirrorAt (n z k : Nat) : Prop
```

### L33　`RumorH1.MirrorCohort.OddUnitsDie`

[公开 def](../全库检索.html#Xb14239e1d14c:33)　随模块编译

```lean
def OddUnitsDie : Prop
```

### L37　`RumorH1.MirrorCohort.OddUnitsFiveMod16`

[公开 def](../全库检索.html#Xb14239e1d14c:37)　随模块编译

```lean
def OddUnitsFiveMod16 : Prop
```

### L43　`RumorH1.MirrorCohort.EvenCheckpointsBreak`

[公开 def](../全库检索.html#Xb14239e1d14c:43)　随模块编译

```lean
def EvenCheckpointsBreak : Prop
```

### L48　`RumorH1.MirrorCohort.SparseMirrorBreakOn`

[公开 def](../全库检索.html#Xb14239e1d14c:48)　随模块编译

```lean
def SparseMirrorBreakOn (S : Nat → Prop) : Prop
```

### L52　`RumorH1.MirrorCohort.mirrorAt_zero`

[公开 theorem](../全库检索.html#Xb14239e1d14c:52)　公理依赖为 propext, Quot.sound

```lean
theorem mirrorAt_zero {n z : Nat} (hz : z ≤ n + 2) : MirrorAt n z 0
```

### L58　`RumorH1.MirrorCohort.mirror_step_trichotomy`

[公开 theorem](../全库检索.html#Xb14239e1d14c:58)　公理依赖为 propext, Quot.sound

```lean
theorem mirror_step_trichotomy {n z k : Nat} (hn : 2 ≤ n)
    (hz2 : 2 ≤ z) (hzn : z ≤ n) (hm : MirrorAt n z k) :
    MirrorAt n z (k + 1) ∨
    ((n + k + 1) % 2 = 1 ∧
      run n z (k + 1) = 1 ∧ run n (n + 2 - z) (k + 1) = 1) ∨
    ((n + k + 1) % 2 = 0 ∧
      ((2 * run n (n + 2 - z) k = (n + k + 1) + 2 ∧
        run n z (k + 1) = 0 ∧ run n (n + 2 - z) (k + 1) = 2) ∨
       (2 * run n z k = (n + k + 1) + 2 ∧
        run n z (k + 1) = 2 ∧ run n (n + 2 - z) (k + 1) = 0)))
```

### L116　`RumorH1.MirrorCohort.first_mirror_break`

[公开 theorem](../全库检索.html#Xb14239e1d14c:116)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem first_mirror_break {n z K : Nat} (hn : 2 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n)
    (hbreak : ¬ MirrorAt n z K) :
    ∃ k, k < K ∧ MirrorAt n z k ∧
      (((n + k + 1) % 2 = 1 ∧
        run n z (k + 1) = 1 ∧ run n (n + 2 - z) (k + 1) = 1) ∨
       ((n + k + 1) % 2 = 0 ∧
        ((2 * run n (n + 2 - z) k = (n + k + 1) + 2 ∧
          run n z (k + 1) = 0 ∧ run n (n + 2 - z) (k + 1) = 2) ∨
         (2 * run n z k = (n + k + 1) + 2 ∧
          run n z (k + 1) = 2 ∧ run n (n + 2 - z) (k + 1) = 0))))
```

### L140　`RumorH1.MirrorCohort.mirror_pair_collapse`

[公开 theorem](../全库检索.html#Xb14239e1d14c:140)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_pair_collapse {n z K : Nat} (hn : 2 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n)
    (hbreak : ¬ MirrorAt n z K) :
    run n z K = 0 ∨ run n (n + 2 - z) K = 0 ∨
      run n z K = run n (n + 2 - z) K
```

### L158　`RumorH1.MirrorCohort.two_bits_mod8`

[私有 theorem](../全库检索.html#Xb14239e1d14c:158)　公理依赖为 propext, Quot.sound

```lean
private theorem two_bits_mod8 {a b r : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hr : r < 8)
    (hdiv : 8 ∣ (4 * a + 2 * b + 1) * r + (4 * a + 4 * b + 5)) :
    (r + 2) % 8 = 5 ∨ (r + 2) % 8 = 7
```

### L172　`RumorH1.MirrorCohort.mirror_zero_pred_mod8`

[公开 theorem](../全库检索.html#Xb14239e1d14c:172)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mirror_zero_pred_mod8 {A y h : Nat} (hy : y ≤ A) (hh : 3 ≤ h)
    (hmz : 2 * run A y (h - 1) = A + h + 2) :
    (A + h - 1) % 8 = 5 ∨ (A + h - 1) % 8 = 7
```

### L219　`RumorH1.MirrorCohort.dedup`

[公开 def](../全库检索.html#Xb14239e1d14c:219)　随模块编译

```lean
def dedup : List Nat → List Nat
```

### L223　`RumorH1.MirrorCohort.mem_dedup`

[公开 theorem](../全库检索.html#Xb14239e1d14c:223)　公理依赖为 propext, Quot.sound

```lean
theorem mem_dedup (x : Nat) (L : List Nat) : x ∈ dedup L ↔ x ∈ L
```

### L236　`RumorH1.MirrorCohort.dedup_nodup`

[公开 theorem](../全库检索.html#Xb14239e1d14c:236)　公理依赖为 propext, Quot.sound

```lean
theorem dedup_nodup (L : List Nat) : (dedup L).Nodup
```

### L245　`RumorH1.MirrorCohort.removeOne`

[私有 def](../全库检索.html#Xb14239e1d14c:245)　随模块编译

```lean
private def removeOne (a : Nat) : List Nat → List Nat
```

### L249　`RumorH1.MirrorCohort.removeOne_len`

[私有 theorem](../全库检索.html#Xb14239e1d14c:249)　公理依赖为 propext

```lean
private theorem removeOne_len {a : Nat} {L : List Nat} (ha : a ∈ L) :
    (removeOne a L).length + 1 = L.length
```

### L261　`RumorH1.MirrorCohort.mem_removeOne_of_ne`

[私有 theorem](../全库检索.html#Xb14239e1d14c:261)　公理依赖为 propext

```lean
private theorem mem_removeOne_of_ne {a y : Nat} {L : List Nat}
    (hy : y ∈ L) (hne : y ≠ a) : y ∈ removeOne a L
```

### L277　`RumorH1.MirrorCohort.nodup_subset_len`

[私有 theorem](../全库检索.html#Xb14239e1d14c:277)　公理依赖为 propext, Quot.sound

```lean
private theorem nodup_subset_len {L1 L2 : List Nat} (hnd : L1.Nodup)
    (hsub : ∀ x ∈ L1, x ∈ L2) : L1.length ≤ L2.length
```

### L292　`RumorH1.MirrorCohort.cohortCard`

[公开 def](../全库检索.html#Xb14239e1d14c:292)　随模块编译

```lean
def cohortCard (L : List Nat) : Nat
```

### L299　`RumorH1.MirrorCohort.cohort_card_drop_of_mirror_break`

[公开 theorem](../全库检索.html#Xb14239e1d14c:299)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem cohort_card_drop_of_mirror_break {A z K : Nat} {L : List Nat}
    (hA : 2 ≤ A) (hz2 : 2 ≤ z) (hzlt : 2 * z < A + 2)
    (hzL : z ∈ L) (hmL : A + 2 - z ∈ L) (hbreak : ¬ MirrorAt A z K) :
    cohortCard ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))) + 1 ≤
      cohortCard L
```

### L359　`RumorH1.MirrorCohort.dyadic_cohort_drop_of_mirror_break`

[公开 theorem](../全库检索.html#Xb14239e1d14c:359)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem dyadic_cohort_drop_of_mirror_break {N j j' z : Nat}
    (hN : 2 ≤ N) (hjj' : j < j') (hz2 : 2 ≤ z)
    (hzlt : 2 * z < 2 ^ (j + 1) * N + 2)
    (hzD : z ∈ D N j) (hmD : 2 ^ (j + 1) * N + 2 - z ∈ D N j)
    (hbreak : ¬ MirrorAt (2 ^ (j + 1) * N) z (2 ^ (j' + 1) * N - 2 ^ (j + 1) * N)) :
    cohortCard (D N j') + 1 ≤ cohortCard (D N j)
```

### L406　`RumorH1.MirrorCohort.dies_two_of_prev_unit`

[私有 theorem](../全库检索.html#Xb14239e1d14c:406)　公理依赖为 propext, Quot.sound

```lean
private theorem dies_two_of_prev_unit {M : Nat} (hM4 : 4 ≤ M)
    (hprev : Dies (M - 1) 1) : Dies M 2
```

### L412　`RumorH1.MirrorCohort.dies_two_of_odd_unit`

[私有 theorem](../全库检索.html#Xb14239e1d14c:412)　公理依赖为 propext, Quot.sound

```lean
private theorem dies_two_of_odd_unit {M : Nat} (hM4 : 4 ≤ M) (hMeven : M % 2 = 0)
    (hOdd : OddUnitsDie) : Dies M 2
```

### L416　`RumorH1.MirrorCohort.dies_from_mirror_break`

[私有 theorem](../全库检索.html#Xb14239e1d14c:416)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem dies_from_mirror_break {n z K : Nat} (hn4 : 4 ≤ n) (hneven : n % 2 = 0)
    (hz2 : 2 ≤ z) (hzn : z ≤ n) (hbreak : ¬ MirrorAt n z K) (hOdd : OddUnitsDie) :
    Dies n z ∧ Dies n (n + 2 - z)
```

### L431　`RumorH1.MirrorCohort.even_mod_of_double_mod_even`

[私有 theorem](../全库检索.html#Xb14239e1d14c:431)　公理依赖为 propext, Quot.sound

```lean
private theorem even_mod_of_double_mod_even {w n : Nat} (hn : n % 2 = 0) :
    ((2 * w) % n) % 2 = 0
```

### L444　`RumorH1.MirrorCohort.allDie_iff_r5`

[公开 theorem](../全库检索.html#Xb14239e1d14c:444)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_r5 :
    AllDie ↔ OddUnitsDie ∧ EvenCheckpointsBreak
```

### L517　`RumorH1.MirrorCohort.allDie_iff_sparse_r5`

[公开 theorem](../全库检索.html#Xb14239e1d14c:517)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_sparse_r5 (S : Nat → Prop) (hS : UnboundedDyadic S) :
    AllDie ↔ OddUnitsDie ∧ SparseMirrorBreakOn S
```

### L593　`RumorH1.MirrorCohort.allDie_iff_sparse_r5_five_mod16`

[公开 theorem](../全库检索.html#Xb14239e1d14c:593)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem allDie_iff_sparse_r5_five_mod16 (S : Nat → Prop) (hS : UnboundedDyadic S) :
    AllDie ↔ OddUnitsFiveMod16 ∧ SparseMirrorBreakOn S
```
