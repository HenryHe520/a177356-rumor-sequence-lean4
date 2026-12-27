# TwoEnds　双端路径、贪心内部、命中和有向符号递推

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xe05a4bc15510) · [源码文件](../../研究资料/全局研究/TwoEnds.lean) · [原始审计输出](../核查/Lean日志/8fea1906e3fcd8bc_TwoEnds.log)

本次归组为 全局。12 条公开定理，0 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `8fea1906e3fcd8bc`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/TwoEnds.lean](../全库检索.html#Xe05a4bc15510)

## 声明顺序与原签名


### L7　`TwoEnds.Step`

[公开 def](../全库检索.html#Xe05a4bc15510:7)　随模块编译

```lean
def Step (n x y : Nat) : Prop
```

### L9　`TwoEnds.Interior`

[公开 def](../全库检索.html#Xe05a4bc15510:9)　随模块编译

```lean
def Interior (t : Nat) (v : Nat → Nat) : Prop
```

### L12　`TwoEnds.Hit`

[公开 def](../全库检索.html#Xe05a4bc15510:12)　随模块编译

```lean
def Hit (c : Nat) : Prop
```

### L17　`TwoEnds.Visits`

[公开 def](../全库检索.html#Xe05a4bc15510:17)　随模块编译

```lean
def Visits (c : Nat) : Prop
```

### L21　`TwoEnds.mod_step`

[公开 theorem](../全库检索.html#Xe05a4bc15510:21)　公理依赖为 propext, Quot.sound

```lean
theorem mod_step {n x : Nat} (h : x < n) : Step n x ((2*x)%n)
```

### L29　`TwoEnds.inside_greedy`

[公开 theorem](../全库检索.html#Xe05a4bc15510:29)　公理依赖为 propext, Quot.sound

```lean
theorem inside_greedy {n x y : Nat} (s : Step n x y) (hy : y < n) :
    y = (2*x)%n
```

### L36　`TwoEnds.hit_iff_visits`

[公开 theorem](../全库检索.html#Xe05a4bc15510:36)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hit_iff_visits (c : Nat) : Hit c ↔ Visits c
```

### L72　`TwoEnds.complement`

[公开 theorem](../全库检索.html#Xe05a4bc15510:72)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem complement {t : Nat} {v : Nat → Nat} (h : Interior t v) :
    Interior t (fun m => m+2-v m)
```

### L81　`TwoEnds.folded`

[公开 theorem](../全库检索.html#Xe05a4bc15510:81)　公理依赖为 propext, Quot.sound

```lean
theorem folded {t : Nat} {v : Nat → Nat} (h : Interior t v) (m : Nat) (hm : t ≤ m) :
    let d
```

### L90　`TwoEnds.two_interior`

[公开 theorem](../全库检索.html#Xe05a4bc15510:90)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_interior {m x : Nat} :
    (0 < 2*x ∧ 2*x ≤ m+1 ∧ 0 < 2*x-m ∧ 2*x-m ≤ m+1) ↔ 2*x = m+1
```

### L94　`TwoEnds.two_closed`

[公开 theorem](../全库检索.html#Xe05a4bc15510:94)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem two_closed {m x : Nat} :
    (2*x ≤ m+2 ∧ m ≤ 2*x ∧ 2*x-m ≤ m+2) ↔
    (2*x=m ∨ 2*x=m+1 ∨ 2*x=m+2)
```

### L99　`TwoEnds.h1`

[公开 theorem](../全库检索.html#Xe05a4bc15510:99)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem h1 : Hit 0 ↔ Visits 0
```

### L100　`TwoEnds.small`

[公开 theorem](../全库检索.html#Xe05a4bc15510:100)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem small : Hit 2 ↔ Visits 2
```

### L105　`TwoEnds.SignCorrect`

[公开 def](../全库检索.html#Xe05a4bc15510:105)　随模块编译

```lean
def SignCorrect (D U E : Int) : Prop
```

### L109　`TwoEnds.no_wrap`

[公开 theorem](../全库检索.html#Xe05a4bc15510:109)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem no_wrap {D U E V F b : Int} (s : SignCorrect D U E)
    (s' : SignCorrect D V F) (h : V = 2*U-b*D) (hb : b = 0 ∨ b = 1) :
    -D < 2*E+2*U-F-2*(b*D) ∧ 2*E+2*U-F-2*(b*D) < D
```

### L115　`TwoEnds.only_zero`

[公开 theorem](../全库检索.html#Xe05a4bc15510:115)　公理依赖为 propext, Quot.sound

```lean
theorem only_zero {D a : Int} (hD : 0 < D) (l : -D < a*D) (r : a*D < D) :
    a = 0
```

### L131　`TwoEnds.sign_recurrence`

[公开 theorem](../全库检索.html#Xe05a4bc15510:131)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem sign_recurrence {D U E V F b m x y : Int} (hD : 0 < D)
    (s : SignCorrect D U E) (s' : SignCorrect D V F)
    (h : V = 2*U-b*D) (hb : b = 0 ∨ b = 1)
    (hx : x*D = (m+2)*U-E) (hy : y*D = (m+3)*V-F) :
    y+(m+1)*b = 2*x
```
