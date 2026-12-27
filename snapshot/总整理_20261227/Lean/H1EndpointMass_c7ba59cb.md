# H1EndpointMass　终层质量和存活路径

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X87c8d9cb08fe) · [源码文件](../../研究资料/R33/H1EndpointMass.lean) · [原始审计输出](../核查/Lean日志/c7ba59cb622bf26b_H1EndpointMass.log)

本次归组为 R25–35。6 条公开定理，1 条私有定理，另有 5 条定义、类型或例子。复编通过，警告数 0。

版本键 `c7ba59cb622bf26b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1LongFork · 0cf128](H1LongFork_0cf12888.md)

**直接引用本版**　[H1TwoColumn · 8186b6](H1TwoColumn_8186b600.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1EndpointMass.lean](../全库检索.html#X87c8d9cb08fe)

## 声明顺序与原签名


### L6　`RumorH1.EndpointMass.seeds`

[公开 def](../全库检索.html#X87c8d9cb08fe:6)　随模块编译

```lean
def seeds (t : Nat)
```

### L8　`RumorH1.EndpointMass.path`

[公开 def](../全库检索.html#X87c8d9cb08fe:8)　随模块编译

```lean
def path (t x h : Nat)
```

### L10　`RumorH1.EndpointMass.units`

[公开 def](../全库检索.html#X87c8d9cb08fe:10)　随模块编译

```lean
def units (t x : Nat) : Nat → Nat
```

### L14　`RumorH1.EndpointMass.part`

[公开 def](../全库检索.html#X87c8d9cb08fe:14)　随模块编译

```lean
def part (t h r x : Nat)
```

### L16　`RumorH1.EndpointMass.load`

[公开 def](../全库检索.html#X87c8d9cb08fe:16)　随模块编译

```lean
def load (t h r : Nat)
```

### L18　`RumorH1.EndpointMass.path_step`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:18)　无公理依赖

```lean
theorem path_step (t x h : Nat) :
    path t x (h+1) = turn (t+h) (path t x h)
```

### L21　`RumorH1.EndpointMass.path_in`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:21)　公理依赖为 propext, Quot.sound

```lean
theorem path_in {t x} (hx : x ∈ seeds t) (h : Nat) :
    path t x h ∈ pool t h
```

### L34　`RumorH1.EndpointMass.stable_size`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:34)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem stable_size (t : Nat) :
    ∃ N, ∀ h, N ≤ h → (pool t (h+1)).length = (pool t h).length
```

### L60　`RumorH1.EndpointMass.mul_sum`

[私有 theorem](../全库检索.html#X87c8d9cb08fe:60)　公理依赖为 propext

```lean
private theorem mul_sum {L : List Nat} {f g : Nat → Nat} {b : Nat}
    (he : ∀ x ∈ L, f x = b*g x) : (L.map f).sum = b*(L.map g).sum
```

### L68　`RumorH1.EndpointMass.transfer`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:68)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem transfer {t x h} (hx : x ∈ seeds t)
    (he : (pool t (h+1)).length = (pool t h).length) :
    load t (h+1) (path t x (h+1)) =
       (if path t x (h+1)=1 then 2 else 1) * load t h (path t x h)
```

### L89　`RumorH1.EndpointMass.growth`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:89)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem growth {t x N} (hx : x ∈ seeds t)
    (he : ∀ h, N ≤ h → (pool t (h+1)).length = (pool t h).length)
    {j} (hj : N ≤ j) :
    load t j (path t x j) =
      2^(units t x j - units t x N) * load t N (path t x N)
```

### L109　`RumorH1.EndpointMass.living_path`

[公开 theorem](../全库检索.html#X87c8d9cb08fe:109)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem living_path {t x h} (hp : 1 ≤ x) (hx : x ≤ t) (hl : run t x h ≠ 0) :
    path t x h = low (t+h) (run t x h)
```
