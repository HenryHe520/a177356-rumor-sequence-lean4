# Boundary　偶层边界与单位命中的合取归约

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X589e7a16e18c) · [源码文件](../../研究资料/全局研究/Boundary.lean) · [原始审计输出](../核查/Lean日志/9361171b5307c00e_Boundary.log)

本次归组为 全局。12 条公开定理，0 条私有定理，另有 7 条定义、类型或例子。复编通过，警告数 0。

版本键 `9361171b5307c00e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/Boundary.lean](../全库检索.html#X589e7a16e18c)

## 声明顺序与原签名


### L7　`Boundary.next`

[公开 def](../全库检索.html#X589e7a16e18c:7)　随模块编译

```lean
def next (m x : Nat)
```

### L9　`Boundary.value`

[公开 def](../全库检索.html#X589e7a16e18c:9)　随模块编译

```lean
def value (m x : Nat) : Nat → Nat
```

### L13　`Boundary.D`

[公开 def](../全库检索.html#X589e7a16e18c:13)　随模块编译

```lean
def D (m x : Nat)
```

### L14　`Boundary.Hit`

[公开 def](../全库检索.html#X589e7a16e18c:14)　随模块编译

```lean
def Hit (c : Nat)
```

### L15　`Boundary.H1`

[公开 def](../全库检索.html#X589e7a16e18c:15)　随模块编译

```lean
def H1
```

### L16　`Boundary.BE`

[公开 def](../全库检索.html#X589e7a16e18c:16)　随模块编译

```lean
def BE
```

### L18　`Boundary.val_split`

[公开 theorem](../全库检索.html#X589e7a16e18c:18)　公理依赖为 propext, Quot.sound

```lean
theorem val_split (m x k j : Nat) :
    value m x (k+j) = value (m+k) (value m x k) j
```

### L25　`Boundary.next_lt`

[公开 theorem](../全库检索.html#X589e7a16e18c:25)　公理依赖为 propext, Quot.sound

```lean
theorem next_lt (m x : Nat) : next m x < m+1
```

### L28　`Boundary.val_le`

[公开 theorem](../全库检索.html#X589e7a16e18c:28)　公理依赖为 propext, Quot.sound

```lean
theorem val_le {m x : Nat} (h : x ≤ m) (k : Nat) : value m x k ≤ m+k
```

### L35　`Boundary.survives`

[公开 theorem](../全库检索.html#X589e7a16e18c:35)　公理依赖为 propext, Quot.sound

```lean
theorem survives {m x : Nat} (h : ¬D m x) (k : Nat) :
    0 < value m x k ∧ ¬D (m+k) (value m x k)
```

### L41　`Boundary.dies_next`

[公开 theorem](../全库检索.html#X589e7a16e18c:41)　无公理依赖

```lean
theorem dies_next {m x : Nat} (h : D m x) (hx : 0 < x) :
    D (m+1) (next m x)
```

### L47　`Boundary.next_form`

[公开 theorem](../全库检索.html#X589e7a16e18c:47)　公理依赖为 propext, Quot.sound

```lean
theorem next_form {m x : Nat} (hx : x ≤ m) :
    next m x = 2*x ∨ next m x + (m+1) = 2*x
```

### L57　`Boundary.pair`

[公开 theorem](../全库检索.html#X589e7a16e18c:57)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pair {m x y : Nat} (hm : 4 ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (hs : x+y = m+2) :
    (next m x = 0 ∧ next m y = 2 ∧ (m+1)%2 = 0) ∨
    (next m x = 1 ∧ next m y = 1 ∧ (m+1)%2 = 1) ∨
    (next m x = 2 ∧ next m y = 0 ∧ (m+1)%2 = 0) ∨
    (2 < next m x ∧ 2 < next m y ∧ next m x + next m y = m+3)
```

### L69　`Boundary.Safe`

[公开 def](../全库检索.html#X589e7a16e18c:69)　随模块编译

```lean
def Safe (m x : Nat)
```

### L71　`Boundary.safe_next`

[公开 theorem](../全库检索.html#X589e7a16e18c:71)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem safe_next (b : BE) {m x : Nat} (h : Safe m x) :
    Safe (m+1) (next m x)
```

### L89　`Boundary.safe_forever`

[公开 theorem](../全库检索.html#X589e7a16e18c:89)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem safe_forever (b : BE) {m x : Nat} (h : Safe m x) (k : Nat) :
    Safe (m+k) (value m x k)
```

### L97　`Boundary.after_two`

[公开 theorem](../全库检索.html#X589e7a16e18c:97)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem after_two (b : BE) {m : Nat} (hm : 4 ≤ m) (he : m%2 = 0)
    (ha : ¬D m 2) (k : Nat) : 2 ≤ value m 2 k
```

### L102　`Boundary.unit_after_hit`

[公开 theorem](../全库检索.html#X589e7a16e18c:102)　公理依赖为 propext, Quot.sound

```lean
theorem unit_after_hit {m x : Nat} (hx : x ≤ m) (hm : 3 ≤ m)
    (h : next m x = 1) : (m+1)%2 = 1 ∧ next (m+1) 1 = 2
```

### L108　`Boundary.reduction`

[公开 theorem](../全库检索.html#X589e7a16e18c:108)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem reduction : H1 ↔ Hit 1 ∧ BE
```
