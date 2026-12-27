# H1RunProduct　连续段乘积及筛选

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xbcd1d3c0abb1) · [源码文件](../../研究资料/R35/H1RunProduct.lean) · [原始审计输出](../核查/Lean日志/a270b59f208580ba_H1RunProduct.log)

本次归组为 R25–35。6 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `a270b59f208580ba`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ContactSieve · ee4231](H1ContactSieve_ee42312d.md)

**直接引用本版**　本次未发现

**同名其他版本**　无

## 版本出处

- [研究资料/R35/H1RunProduct.lean](../全库检索.html#Xbcd1d3c0abb1)

## 声明顺序与原签名


### L7　`RumorH1.RunProduct.prod`

[公开 def](../全库检索.html#Xbcd1d3c0abb1:7)　随模块编译

```lean
def prod (x : Nat) : List Bool → Nat
```

### L12　`RumorH1.RunProduct.bridge`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:12)　公理依赖为 propext, Quot.sound

```lean
theorem bridge (x y : Nat) : fee (x+1+y) ≤ 3 * (fee x * fee y)
```

### L21　`RumorH1.RunProduct.merge`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:21)　公理依赖为 propext, Quot.sound

```lean
theorem merge (x y : Nat) (w : List Bool) :
    prod (x+1+y) w ≤ 3 * (fee x * prod y w)
```

### L35　`RumorH1.RunProduct.Thin`

[公开 inductive](../全库检索.html#Xbcd1d3c0abb1:35)　随模块编译

```lean
inductive Thin : List Bool → List Bool → Nat → Prop
```

### L40　`RumorH1.RunProduct.upper`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:40)　公理依赖为 propext, Quot.sound

```lean
theorem upper {u v n} (h : Thin u v n) (x : Nat) : prod x u ≤ 3^n * prod x v
```

### L55　`RumorH1.RunProduct.word`

[公开 def](../全库检索.html#Xbcd1d3c0abb1:55)　随模块编译

```lean
def word (c : Nat → Nat) (i : Nat) : Nat → List Bool
```

### L59　`RumorH1.RunProduct.copies`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:59)　公理依赖为 propext, Quot.sound

```lean
theorem copies (x j : Nat) (w : List Bool) :
    prod x (List.replicate j true ++ w)=prod (x+j) w
```

### L66　`RumorH1.RunProduct.read`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:66)　公理依赖为 propext, Quot.sound

```lean
theorem read (c : Nat → Nat) (i n x : Nat) :
    prod x (word c i n) = fee x * cost c i n
```

### L74　`RumorH1.RunProduct.sieve`

[公开 theorem](../全库检索.html#Xbcd1d3c0abb1:74)　公理依赖为 propext, Quot.sound

```lean
theorem sieve {c i n v a} (h : Thin (word c i n) v a) :
    cost c i n ≤ 3^a * prod 0 v
```
