# H1EndpointSupport　两种端点的相容性检验

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xa907ae0f6c37) · [源码文件](../../研究资料/R33/H1EndpointSupport.lean) · [原始审计输出](../核查/Lean日志/f515a097d62253bf_H1EndpointSupport.log)

本次归组为 R25–35。7 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `f515a097d62253bf`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Cells · e63e1e](H1Cells_e63e1e59.md)

**直接引用本版**　[H1EndpointFork · be48df](H1EndpointFork_be48df0c.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R33/H1EndpointSupport.lean](../全库检索.html#Xa907ae0f6c37)

## 声明顺序与原签名


### L8　`RumorH1.EndpointSupport.Slot`

[公开 def](../全库检索.html#Xa907ae0f6c37:8)　随模块编译

```lean
def Slot (t h r : Nat) : Prop
```

### L11　`RumorH1.EndpointSupport.turn`

[公开 def](../全库检索.html#Xa907ae0f6c37:11)　随模块编译

```lean
def turn (m d : Nat)
```

### L13　`RumorH1.EndpointSupport.pool`

[公开 def](../全库检索.html#Xa907ae0f6c37:13)　随模块编译

```lean
def pool (t : Nat) : Nat → List Nat
```

### L17　`RumorH1.EndpointSupport.slot_rep`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:17)　公理依赖为 propext

```lean
theorem slot_rep (t h r : Nat) : Slot t h r ↔ ∃ x, Rep t x h r
```

### L25　`RumorH1.EndpointSupport.slot_step`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:25)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slot_step (t h r : Nat) : Slot t (h+1) r ↔
    ∃ v, Slot t h v ∧ (2*v=r ∨ 2*v=t+h+1+r)
```

### L36　`RumorH1.EndpointSupport.pool_bounds`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:36)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pool_bounds {t h d} (hd : d ∈ pool t h) : 1 ≤ d ∧ 2*d ≤ t+h+2
```

### L48　`RumorH1.EndpointSupport.slot_pool`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:48)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slot_pool {t h r} (hp : 1 ≤ r) (hr : r ≤ t+h+1) :
    Slot t h r ↔ low (t+h) r ∈ pool t h
```

### L78　`RumorH1.EndpointSupport.slot_reflect`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:78)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem slot_reflect {t h r} (hp : 1 ≤ r) (hr : r ≤ t+h+1) :
    Slot t h r ↔ Slot t h (t+h+2-r)
```

### L83　`RumorH1.EndpointSupport.pair_test`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:83)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem pair_test {t h} (ht : 4 ≤ t) (ho : (t+h)%2=1) :
    Slot t (h+1) 2 ↔ Slot t h 1 ∨ Slot t h ((t+h+1)/2)
```

### L96　`RumorH1.EndpointSupport.actual_slot`

[公开 theorem](../全库检索.html#Xa907ae0f6c37:96)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem actual_slot {t x h} (hx : 1 ≤ x) (hu : x ≤ t) (hp : run t x h ≠ 0) :
    Slot t h (run t x h)
```
