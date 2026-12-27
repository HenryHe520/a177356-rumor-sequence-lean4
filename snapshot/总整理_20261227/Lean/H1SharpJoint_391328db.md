# H1SharpJoint　联合商位平移及锐例

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xed24bd09a583) · [源码文件](../../研究资料/R26/H1SharpJoint.lean) · [原始审计输出](../核查/Lean日志/391328dbec8437c6_H1SharpJoint.log)

本次归组为 R25–35。3 条公开定理，7 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `391328dbec8437c6`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Core · b866a9](H1Core_b866a93a.md)

**直接引用本版**　[H1NoPivot · af9b84](H1NoPivot_af9b845b.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R26/H1SharpJoint.lean](../全库检索.html#Xed24bd09a583)

## 声明顺序与原签名


### L7　`RumorH1.Eight.code`

[公开 def](../全库检索.html#Xed24bd09a583:7)　随模块编译

```lean
def code (n x : Nat) : Nat → List Bool
```

### L11　`RumorH1.Eight.words`

[公开 def](../全库检索.html#Xed24bd09a583:11)　随模块编译

```lean
def words (n : Nat) (even : Bool) : Nat → Nat → List (List Bool)
```

### L20　`RumorH1.Eight.strict`

[私有 theorem](../全库检索.html#Xed24bd09a583:20)　公理依赖为 propext, Quot.sound

```lean
private theorem strict {n x : Nat} (hx : x < n) (k : Nat) :
    run n x k < n+k
```

### L26　`RumorH1.Eight.step`

[私有 theorem](../全库检索.html#Xed24bd09a583:26)　公理依赖为 propext, Quot.sound

```lean
private theorem step {n k r : Nat} {e : Bool} {w : List Bool} :
    w ∈ words n e (k+1) r ↔ r < n+k+1 ∧
    ((r%2=0 ∧ ∃ t ∈ words n e k (r/2), false::t = w) ∨
    ((r+(n+k+1))%2=0 ∧ ∃ t ∈ words n e k ((r+(n+k+1))/2), true::t = w))
```

### L35　`RumorH1.Eight.mem_iff`

[公开 theorem](../全库检索.html#Xed24bd09a583:35)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem mem_iff {n k r : Nat} {e : Bool} {w : List Bool} :
    w ∈ words n e k r ↔
    ∃ x, x < n ∧ decide (x%2=0) = e ∧ run n x k = r ∧ code n x k = w
```

### L71　`RumorH1.Eight.div_step`

[私有 theorem](../全库检索.html#Xed24bd09a583:71)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem div_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a/2%p = b/2%p
```

### L75　`RumorH1.Eight.par_step`

[私有 theorem](../全库检索.html#Xed24bd09a583:75)　公理依赖为 propext

```lean
private theorem par_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a%2 = b%2
```

### L80　`RumorH1.Eight.add_step`

[私有 theorem](../全库检索.html#Xed24bd09a583:80)　公理依赖为 propext

```lean
private theorem add_step {a b c d p : Nat} (h : a%p=b%p) (h' : c%p=d%p) :
    (a+c)%p=(b+d)%p
```

### L85　`RumorH1.Eight.Same`

[公开 def](../全库检索.html#Xed24bd09a583:85)　随模块编译

```lean
def Same (n m k r s : Nat) : Prop
```

### L89　`RumorH1.Eight.words_transport`

[公开 theorem](../全库检索.html#Xed24bd09a583:89)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem words_transport {n m k r s : Nat} (e : Bool)
    (hn : 2*2^k ≤ n+k) (hm : 2*2^k ≤ m+k)
    (hc : n%(2*2^k)=m%(2*2^k)) (hs : Same n m k r s) :
    words n e k r = words m e k s
```

### L122　`RumorH1.Eight.distance`

[公开 def](../全库检索.html#Xed24bd09a583:122)　随模块编译

```lean
def distance : List Bool → List Bool → Nat
```

### L127　`RumorH1.Eight.source`

[公开 def](../全库检索.html#Xed24bd09a583:127)　随模块编译

```lean
def source
```

### L129　`RumorH1.Eight.base_source`

[私有 theorem](../全库检索.html#Xed24bd09a583:129)　公理依赖为 propext

```lean
private theorem base_source : source ∈ words 33128 false 14 376
```

### L130　`RumorH1.Eight.base_even`

[私有 theorem](../全库检索.html#Xed24bd09a583:130)　无公理依赖

```lean
private theorem base_even : (words 33128 true 14 376).length = 2 ∧
    (words 33128 true 14 376).all
    (fun w => decide (distance source w = 8 ∧ w.head? = some false)) = true
```

### L135　`RumorH1.Eight.sharp`

[公开 theorem](../全库检索.html#Xed24bd09a583:135)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem sharp {n : Nat} (hn : 33128 ≤ n) (hc : n%32768=360) :
    ∃ x, x < n ∧ x%2 = 1 ∧ code n x 14 = source ∧
      run n x 14 = n-32752 ∧
      (∃ y, y < n ∧ y%2 = 0 ∧ run n x 14 = run n y 14) ∧
      ∀ y, y < n → y%2 = 0 → run n x 14 = run n y 14 →
        distance (code n x 14) (code n y 14) = 8 ∧
        ∀ j < 14, run n x j ≠ run n y j
```
