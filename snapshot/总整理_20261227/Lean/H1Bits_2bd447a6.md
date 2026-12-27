# H1Bits　商字的二进权和及仿射回代

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xc1771eb798ec) · [源码文件](../../release_bundle/lean/H1Bits.lean) · [原始审计输出](../核查/Lean日志/2bd447a6a551133e_H1Bits.log)

本次归组为 发布。3 条公开定理，0 条私有定理，另有 3 条定义、类型或例子。复编通过，警告数 0。

版本键 `2bd447a6a551133e`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1Four · 8a82ea](H1Four_8a82ea93.md)

**直接引用本版**　[H1Dyadic · aec43d](H1Dyadic_aec43dee.md) · [Audit · 17d89f](Audit_17d89f59.md) · [Audit · 0509a0](Audit_0509a047.md)

**同名其他版本**　[H1Bits · 6d5457](H1Bits_6d5457b7.md)

## 版本出处

- [release_bundle/lean/H1Bits.lean](../全库检索.html#Xc1771eb798ec)

## 声明顺序与原签名


### L8　`RumorH1.Bits.bit`

[公开 def](../全库检索.html#Xc1771eb798ec:8)　随模块编译

```lean
def bit (t x : Nat) : Nat
```

### L10　`RumorH1.Bits.bits`

[公开 def](../全库检索.html#Xc1771eb798ec:10)　随模块编译

```lean
def bits (t x : Nat) : Nat → List Nat
```

### L14　`RumorH1.Bits.step`

[公开 theorem](../全库检索.html#Xc1771eb798ec:14)　公理依赖为 propext, Quot.sound

```lean
theorem step (t x : Nat) (hx : x ≤ t) :
    bit t x * (t+1) ≤ 2*x ∧
    wnext t x (bit t x) = 2*x % (t+1)
```

### L27　`RumorH1.Bits.bridge`

[公开 theorem](../全库检索.html#Xc1771eb798ec:27)　公理依赖为 propext, Quot.sound

```lean
theorem bridge (k : Nat) : ∀ t x, x ≤ t →
    (bits t x k).length = k ∧
    (∀ q ∈ bits t x k, q = 0 ∨ q = 1) ∧
    WValid t x (bits t x k) ∧
    wfollow t x (bits t x k) = run t x k
```

### L49　`RumorH1.Bits.run_affine`

[公开 theorem](../全库检索.html#Xc1771eb798ec:49)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem run_affine (t x k : Nat) (hx : x ≤ t) :
    run t x k + Cw (bits t x k)*t + Dw (bits t x k) = 2^k*x
```

### L55　`example@55`

[匿名 example](../全库检索.html#Xc1771eb798ec:55)　随模块编译

```lean
example : bits 12 2 5 = [0,0,1,0,0]
```
