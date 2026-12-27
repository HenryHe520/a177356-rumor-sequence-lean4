# H1Periodic　周期构造、14 步族与翻转位数

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X2c4735b674b3) · [源码文件](../../研究资料/R26/H1Periodic.lean) · [原始审计输出](../核查/Lean日志/5a0923ab436b8c5e_H1Periodic.log)

本次归组为 R25–35。16 条公开定理，7 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `5a0923ab436b8c5e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Core · b866a9](H1Core_b866a93a.md)

**直接引用本版**　[H1NoPivot · af9b84](H1NoPivot_af9b845b.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R26/H1Periodic.lean](../全库检索.html#X2c4735b674b3)

## 声明顺序与原签名


### L6　`RumorH1.Periodic.reach`

[公开 def](../全库检索.html#X2c4735b674b3:6)　随模块编译

```lean
def reach (n : Nat) (evenOnly : Bool) : Nat → Nat → Bool
```

### L13　`RumorH1.Periodic.strict`

[私有 theorem](../全库检索.html#X2c4735b674b3:13)　公理依赖为 propext, Quot.sound

```lean
private theorem strict {n x : Nat} (hx : x < n) (k : Nat) :
    run n x k < n+k
```

### L19　`RumorH1.Periodic.reach_iff`

[公开 theorem](../全库检索.html#X2c4735b674b3:19)　公理依赖为 propext, Quot.sound

```lean
theorem reach_iff {n k r : Nat} {e : Bool} :
    reach n e k r = true ↔
      ∃ x, x < n ∧ (e = false ∨ x%2=0) ∧ run n x k = r
```

### L44　`RumorH1.Periodic.check`

[公开 def](../全库检索.html#X2c4735b674b3:44)　随模块编译

```lean
def check (n k : Nat)
```

### L47　`RumorH1.Periodic.check_spec`

[公开 theorem](../全库检索.html#X2c4735b674b3:47)　公理依赖为 propext, Quot.sound

```lean
theorem check_spec {n k : Nat} : check n k = true ↔
    ∀ r, r < n+k → reach n false k r = true → reach n true k r = true
```

### L55　`RumorH1.Periodic.check_iff`

[公开 theorem](../全库检索.html#X2c4735b674b3:55)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem check_iff {n k : Nat} (hn : n%2=0) (h4 : 4 ≤ n) (hk : 2 ≤ k) :
    check n k = true ↔ MLe n k
```

### L75　`RumorH1.Periodic.div_step`

[私有 theorem](../全库检索.html#X2c4735b674b3:75)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem div_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a/2%p = b/2%p
```

### L79　`RumorH1.Periodic.par_step`

[私有 theorem](../全库检索.html#X2c4735b674b3:79)　公理依赖为 propext

```lean
private theorem par_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a%2 = b%2
```

### L84　`RumorH1.Periodic.add_step`

[私有 theorem](../全库检索.html#X2c4735b674b3:84)　公理依赖为 propext

```lean
private theorem add_step {a b c d p : Nat} (h : a%p=b%p) (h' : c%p=d%p) :
    (a+c)%p=(b+d)%p
```

### L89　`RumorH1.Periodic.Same`

[公开 def](../全库检索.html#X2c4735b674b3:89)　随模块编译

```lean
def Same (n m k r s : Nat) : Prop
```

### L93　`RumorH1.Periodic.reach_transport`

[公开 theorem](../全库检索.html#X2c4735b674b3:93)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem reach_transport {n m k r s : Nat} (e : Bool)
    (hn : 2*2^k ≤ n+k) (hm : 2*2^k ≤ m+k)
    (hc : n%(2*2^k)=m%(2*2^k)) (hs : Same n m k r s) :
    reach n e k r = reach m e k s
```

### L126　`RumorH1.Periodic.cancel_mod`

[私有 theorem](../全库检索.html#X2c4735b674b3:126)　公理依赖为 propext, Quot.sound

```lean
private theorem cancel_mod {a b c p : Nat} (h : (a+c)%p = (b+c)%p) :
    a%p=b%p
```

### L131　`RumorH1.Periodic.representative`

[私有 theorem](../全库检索.html#X2c4735b674b3:131)　公理依赖为 propext, Quot.sound

```lean
private theorem representative {n m k r : Nat}
    (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (hr : r < n+k) :
    ∃ s, s < m+k ∧ Same n m k r s
```

### L153　`RumorH1.Periodic.check_transfer`

[公开 theorem](../全库检索.html#X2c4735b674b3:153)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem check_transfer {n m k : Nat}
    (hn : 2*2^k ≤ n+k) (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (h : check m k = true) :
    check n k = true
```

### L166　`RumorH1.Periodic.periodic`

[公开 theorem](../全库检索.html#X2c4735b674b3:166)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem periodic {n m k : Nat} (hen : n%2=0) (hem : m%2=0) (hn4 : 4 ≤ n)
    (hm4 : 4 ≤ m) (hk : 2 ≤ k) (hn : 2*(2*2^k) ≤ n+k+2)
    (hm : 2*(2*2^k) ≤ m+k+2) (hc : n%(2*2^k)=m%(2*2^k)) :
    MLe n k ↔ MLe m k
```

### L174　`RumorH1.Periodic.family_20`

[公开 theorem](../全库检索.html#X2c4735b674b3:174)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem family_20 {n : Nat} (hn : 28 ≤ n) (hc : n%32=20) : MLe n 4
```

### L181　`RumorH1.Periodic.family_24`

[公开 theorem](../全库检索.html#X2c4735b674b3:181)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem family_24 {n : Nat} (hn : 504 ≤ n) (hc : n%512=24) : MLe n 8
```

### L188　`RumorH1.Periodic.more8`

[公开 theorem](../全库检索.html#X2c4735b674b3:188)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem more8 {n : Nat} (hn : 504 ≤ n)
    (hc : n%512=184 ∨ n%512=312 ∨ n%512=376) : MLe n 8
```

### L199　`RumorH1.Periodic.exceptOne`

[公开 def](../全库检索.html#X2c4735b674b3:199)　随模块编译

```lean
def exceptOne (n k g : Nat)
```

### L203　`RumorH1.Periodic.except_spec`

[公开 theorem](../全库检索.html#X2c4735b674b3:203)　公理依赖为 propext, Quot.sound

```lean
theorem except_spec {n k g : Nat} : exceptOne n k g = true ↔
    ∀ r, r < n+k → reach n false k r = true →
      reach n true k r = true ∨ r+g=n+k+2
```

### L212　`RumorH1.Periodic.except_transfer`

[公开 theorem](../全库检索.html#X2c4735b674b3:212)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem except_transfer {n m k g : Nat}
    (hn : 2*2^k ≤ n+k) (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (hg : g ≤ 2*2^k)
    (h : exceptOne m k g = true) : exceptOne n k g = true
```

### L228　`RumorH1.Periodic.gate8`

[公开 theorem](../全库检索.html#X2c4735b674b3:228)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem gate8 {n : Nat} (hn : 504 ≤ n)
    (hc : n%512=360 ∨ n%512=488) : exceptOne n 8 512 = true
```

### L236　`RumorH1.Periodic.accept14`

[私有 def](../全库检索.html#X2c4735b674b3:236)　随模块编译

```lean
private def accept14 (u : Nat) : Bool
```

### L240　`RumorH1.Periodic.test14`

[私有 theorem](../全库检索.html#X2c4735b674b3:240)　无公理依赖

```lean
private theorem test14 :
    (List.range 64).all (fun i => accept14 (512*i+360) && accept14 (512*i+488)) = true
```

### L244　`RumorH1.Periodic.recover14`

[公开 theorem](../全库检索.html#X2c4735b674b3:244)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem recover14 {n r : Nat} (hn : 32752 ≤ n)
    (hc : n%512=360 ∨ n%512=488) (he : r+32768 = n+16) :
    reach n true 14 r = true
```

### L271　`RumorH1.Periodic.gap_step`

[公开 theorem](../全库检索.html#X2c4735b674b3:271)　公理依赖为 propext, Quot.sound

```lean
theorem gap_step {n x k g : Nat}
    (hh : run n x k + g = n+k+2) (hg : 2 < g) (hl : 2*g ≤ n+(k+1)+2) :
    run n x (k+1) + 2*g = n+(k+1)+2
```

### L277　`RumorH1.Periodic.gap14`

[公开 theorem](../全库检索.html#X2c4735b674b3:277)　公理依赖为 propext, Quot.sound

```lean
theorem gap14 {n x : Nat} (hn : 32752 ≤ n)
    (hh : run n x 8 + 512 = n+8+2) :
    run n x 14 + 32768 = n+16
```

### L287　`RumorH1.Periodic.family14`

[公开 theorem](../全库检索.html#X2c4735b674b3:287)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem family14 {n : Nat} (hn : 32752 ≤ n)
    (hc : n%512=360 ∨ n%512=488) : MLe n 14
```
