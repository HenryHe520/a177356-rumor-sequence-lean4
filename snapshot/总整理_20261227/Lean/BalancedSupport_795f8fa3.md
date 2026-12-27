# BalancedSupport　平衡二叉树的支撑下界

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X966a6f0ea6d2) · [源码文件](../../研究资料/全局研究/BalancedSupport.lean) · [原始审计输出](../核查/Lean日志/795f8fa356a0384c_BalancedSupport.log)

本次归组为 全局。9 条公开定理，0 条私有定理，另有 6 条定义、类型或例子。复编通过，警告数 0。

版本键 `795f8fa356a0384c`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/全局研究/BalancedSupport.lean](../全库检索.html#X966a6f0ea6d2)

## 声明顺序与原签名


### L9　`BalancedSupport.Tree`

[公开 inductive](../全库检索.html#X966a6f0ea6d2:9)　随模块编译

```lean
inductive Tree
```

### L15　`BalancedSupport.total`

[公开 def](../全库检索.html#X966a6f0ea6d2:15)　随模块编译

```lean
def total : Tree → Nat
```

### L19　`BalancedSupport.valid`

[公开 def](../全库检索.html#X966a6f0ea6d2:19)　随模块编译

```lean
def valid : Tree → List Bool → Prop
```

### L27　`BalancedSupport.coeff`

[公开 def](../全库检索.html#X966a6f0ea6d2:27)　随模块编译

```lean
def coeff : Tree → Nat → Bool
```

### L33　`BalancedSupport.First`

[公开 def](../全库检索.html#X966a6f0ea6d2:33)　随模块编译

```lean
def First (a : Tree) (j : Nat) : Prop
```

### L38　`BalancedSupport.covered`

[公开 def](../全库检索.html#X966a6f0ea6d2:38)　随模块编译

```lean
def covered : List Bool → Nat → Nat
```

### L42　`BalancedSupport.even_coeff`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:42)　公理依赖为 propext, Quot.sound

```lean
theorem even_coeff (a b : Tree) (j : Nat) :
    coeff (node a b) (2*j) = xor (coeff a j) (coeff b j)
```

### L46　`BalancedSupport.odd_coeff`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:46)　公理依赖为 propext, Quot.sound

```lean
theorem odd_coeff (a b : Tree) (j : Nat) :
    coeff (node a b) (2*j+1) = coeff b j
```

### L50　`BalancedSupport.xor_zero`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:50)　公理依赖为 propext

```lean
theorem xor_zero {a b : Bool} (h : xor a b = false) : a = b
```

### L53　`BalancedSupport.xor_one`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:53)　公理依赖为 propext

```lean
theorem xor_one {a b : Bool} (h : xor a b = true) : a = true ∨ b = true
```

### L56　`BalancedSupport.lower_vanish`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:56)　公理依赖为 propext, Quot.sound

```lean
theorem lower_vanish {a b : Tree} {j : Nat} (h : First (node a b) j) :
    (∀ l < j/2, coeff a l = false) ∧ (∀ l < j/2, coeff b l = false)
```

### L68　`BalancedSupport.even_first`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:68)　公理依赖为 propext, Quot.sound

```lean
theorem even_first {a b : Tree} {j : Nat} (h : First (node a b) j)
    (hj : j%2=0) : First a (j/2) ∨ First b (j/2)
```

### L77　`BalancedSupport.odd_first`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:77)　公理依赖为 propext, Quot.sound

```lean
theorem odd_first {a b : Tree} {j : Nat} (h : First (node a b) j)
    (hj : j%2=1) : First a (j/2) ∧ First b (j/2)
```

### L86　`BalancedSupport.first_range`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:86)　公理依赖为 propext, Quot.sound

```lean
theorem first_range {a : Tree} {d : List Bool} {j : Nat}
    (v : valid a d) (h : First a j) : j < 2^d.length
```

### L111　`BalancedSupport.support_with_balance`

[公开 theorem](../全库检索.html#X966a6f0ea6d2:111)　公理依赖为 propext, Quot.sound

```lean
theorem support_with_balance {a : Tree} {d : List Bool} {j : Nat}
    (v : valid a d) (h : First a j) : 2^covered d j ≤ total a
```
