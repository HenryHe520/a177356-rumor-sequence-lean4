# H1TaggedColumn　带标记变量的列递推

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#X709a16e17a8c) · [源码文件](../../研究资料/R34/H1TaggedColumn.lean) · [原始审计输出](../核查/Lean日志/955a617d4d4d035b_H1TaggedColumn.log)

本次归组为 R25–35。5 条公开定理，0 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `955a617d4d4d035b`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ResetReadout · 3775c6](H1ResetReadout_3775c648.md)

**直接引用本版**　[H1PlateauProduct · af2f3f](H1PlateauProduct_af2f3f79.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R34/H1TaggedColumn.lean](../全库检索.html#X709a16e17a8c)

## 声明顺序与原签名


### L8　`RumorH1.TaggedColumn.tagged`

[公开 def](../全库检索.html#X709a16e17a8c:8)　随模块编译

```lean
def tagged (Y t z x : Nat) : Nat → Nat
```

### L15　`RumorH1.TaggedColumn.plain`

[公开 theorem](../全库检索.html#X709a16e17a8c:15)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem plain (t z x h : Nat) : tagged 1 t z x h = col t x h 2
```

### L20　`RumorH1.TaggedColumn.dead`

[公开 theorem](../全库检索.html#X709a16e17a8c:20)　公理依赖为 propext

```lean
theorem dead (Y t z h : Nat) : tagged Y t z 0 h = 0
```

### L25　`RumorH1.TaggedColumn.outside`

[公开 theorem](../全库检索.html#X709a16e17a8c:25)　公理依赖为 propext, Quot.sound

```lean
theorem outside {t x} (ht : 1 ≤ t) (hx : t+2 ≤ x) (Y z h : Nat) :
    tagged Y t z x h = 0
```

### L33　`RumorH1.TaggedColumn.center`

[公开 theorem](../全库检索.html#X709a16e17a8c:33)　公理依赖为 propext, Quot.sound

```lean
theorem center {t z} (ht : 4 ≤ t) (hc : 2*z=t+2) (Y h : Nat) :
    tagged Y t z z (h+1) =
    tagged Y (t+1) 1 1 h + tagged Y (t+1) 1 (t+2) h
```

### L41　`RumorH1.TaggedColumn.continue_pair`

[公开 theorem](../全库检索.html#X709a16e17a8c:41)　公理依赖为 propext, Quot.sound

```lean
theorem continue_pair {t z v} (ht : 4 ≤ t) (_hz : 1 ≤ z) (hu : z ≤ t)
    (he : v=2*z%(t+1)) (hv : 2 ≤ v) (Y h : Nat) :
    tagged Y t z z (h+1) =
      (if 2*z=t+3 then Y else 1)*tagged Y (t+1) v v h ∧
    tagged Y t z (t+2-z) (h+1) =
      (if z=1 then Y else 1)*tagged Y (t+1) v (t+3-v) h
```
