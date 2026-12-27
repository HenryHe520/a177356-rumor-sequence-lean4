# Reflection　互补关系破裂与命中等价

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xb4d90f6af093) · [源码文件](../../研究资料/专题调研/Reflection.lean) · [原始审计输出](../核查/Lean日志/bfb2e9c804d9b4eb_Reflection.log)

本次归组为 专题。5 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `bfb2e9c804d9b4eb`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　Std

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/专题调研/Reflection.lean](../全库检索.html#Xb4d90f6af093)

## 声明顺序与原签名


### L4　`ReflectionSurvey.orbit`

[公开 def](../全库检索.html#Xb4d90f6af093:4)　随模块编译

```lean
def orbit (t x : Nat) : Nat → Nat
```

### L8　`ReflectionSurvey.Hit`

[公开 def](../全库检索.html#Xb4d90f6af093:8)　随模块编译

```lean
def Hit : Prop
```

### L10　`ReflectionSurvey.Break`

[公开 def](../全库检索.html#Xb4d90f6af093:10)　随模块编译

```lean
def Break : Prop
```

### L15　`ReflectionSurvey.after`

[公开 theorem](../全库检索.html#Xb4d90f6af093:15)　公理依赖为 propext, Quot.sound

```lean
theorem after (t x k : Nat) : orbit t x (k+1) < t+k+1
```

### L19　`ReflectionSurvey.shift`

[公开 theorem](../全库检索.html#Xb4d90f6af093:19)　无公理依赖

```lean
theorem shift (t x i k : Nat) :
    orbit (t+i) (orbit t x i) k = orbit t x (i+k)
```

### L25　`ReflectionSurvey.step`

[公开 theorem](../全库检索.html#Xb4d90f6af093:25)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem step {m a b : Nat} (ha : a<m) (hb : b<m) (he : a+b=m+2) :
    (2*a%(m+1)+2*b%(m+1)≠m+3 ↔ 2*a%(m+1)≤2)
```

### L35　`ReflectionSurvey.preserve`

[公开 theorem](../全库检索.html#Xb4d90f6af093:35)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem preserve {n x : Nat} (hx : x<n) (h : ∀ k, 2 < orbit n x k) (k : Nat) :
    orbit n x k + orbit n (n+2-x) k = n+k+2
```

### L52　`ReflectionSurvey.hit_iff_break`

[公开 theorem](../全库检索.html#Xb4d90f6af093:52)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem hit_iff_break : Hit ↔ Break
```
