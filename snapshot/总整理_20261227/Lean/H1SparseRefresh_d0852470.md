# H1SparseRefresh　稀疏刷新和总预算

[Lean 总目](../04_Lean总目.md) · [打开原稿](../全库检索.html#Xeb77815319db) · [源码文件](../../研究资料/R32/H1SparseRefresh.lean) · [原始审计输出](../核查/Lean日志/d0852470177a54a4_H1SparseRefresh.log)

本次归组为 R25–35。2 条公开定理，1 条私有定理，另有 1 条定义、类型或例子。复编通过，警告数 0。

版本键 `d0852470177a54a4`。它同时考虑模块名、规范化源码、实际使用的依赖版本。

**直接导入**　[H1ZeroWindows · 561f31](H1ZeroWindows_561f31b3.md)

**直接引用本版**　[H1Cells · e63e1e](H1Cells_e63e1e59.md)

**同名其他版本**　无

## 版本出处

- [研究资料/R32/H1SparseRefresh.lean](../全库检索.html#Xeb77815319db)

## 声明顺序与原签名


### L7　`RumorH1.SparseRefresh.Rare`

[公开 def](../全库检索.html#Xeb77815319db:7)　随模块编译

```lean
def Rare (c : Nat → Nat) : Prop
```

### L10　`RumorH1.SparseRefresh.suffix`

[私有 theorem](../全库检索.html#Xeb77815319db:10)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
private theorem suffix {c : Nat → Nat} (i n : Nat) :
    marks c i n ≤ marks c 0 (i+n) ∧ count c i n ≤ count c 0 (i+n)
```

### L24　`RumorH1.SparseRefresh.eventual_budget`

[公开 theorem](../全库检索.html#Xeb77815319db:24)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem eventual_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) (r : Nat) :
    ∃ b, ∀ n, 2^r*n ≤ q*count (digit s) 0 n + b +
        2^r*((r+1)*(marks (digit s) 0 n+1))
```

### L41　`RumorH1.SparseRefresh.rare_irrational`

[公开 theorem](../全库检索.html#Xeb77815319db:41)　公理依赖为 propext, Classical.choice, Quot.sound

```lean
theorem rare_irrational {s} (hc : Chain s) (hm : Often s) (hs : Rare (digit s)) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q
```
