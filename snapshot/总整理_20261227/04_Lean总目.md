# Lean 证明源码与版本总目

[总入口](README.md) · [按名称搜索](全库检索.html#mode-lean) · [逐条声明表](资料表/现有Lean声明.tsv) · [全部来源](资料表/Lean全部来源.tsv) · [核查明细](核查/Lean审计.json)

## 计数与复编口径

现有证明源码取发布目录、R25–40、专题调研及全局研究的实际 .lean 文件。保留研究版同名模块。含 Audit、Check 的文件在本表中指文件名恰为这两个词的审计或检查入口，单列。早期归档里的源码按快照保留，不与工作区重复累加。

每个文件名通往一张模块卡。卡上逐条列出声明原签名、行号、公开或私有、编译日志与定理公理依赖。匿名 example 以行号定位，结构体、归纳类型和定义的自动生成辅助常量不另作人工定理统计。

| 来源 | 源文件数 | 公开 theorem | 私有 theorem | 其他声明或例子 |
|---|---:|---:|---:|---:|
| 发布 | 52 | 417 | 188 | 179 |
| R25–35 | 49 | 323 | 105 | 131 |
| R36–40 | 10 | 71 | 0 | 15 |
| 专题 | 2 | 9 | 0 | 4 |
| 全局 | 8 | 106 | 3 | 67 |
| 合计 | 121 | 926 | 296 | 396 |

### 同名文件怎样选择

- [发布版 H1Excursion](../release_bundle/lean/H1Excursion.lean) 承接预定商字。[R28 版](../研究资料/R28/H1Excursion.lean) 处理最大元和混合回返。R29 的 H1Columns 延续 R28 版本。
- [发布版 H1Four](../release_bundle/lean/H1Four.lean) 记录四步分支。[R39 版](../研究资料/R39/H1Four.lean) 处理模 2048 的四前驱。R39 的 H1Gate 和 R40 的 H1Double 延续后一套依赖。

### 复编与信任边界

工具链为 `Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`。只在临时目录编译，拷贝先规范换行与 BOM，在正文末尾为每条具名 theorem 追加 `#print axioms` 查询。为核对私有声明，查询与源码处在同一模块。原件、原日志和已有 .olean 均未覆盖。各 ZIP 优先且只用本包依赖，R25–35 与 R36–40 分开处理，早期目录外的 Audit 和 Check 按所导入的发布文件核对。

逐条检查返回名与声明名，并检查公理集合包含于 propext、Classical.choice、Quot.sound。源码扫描会先去除注释和字符串，再查 sorry、admit、axiom、native_decide 等词。声明数取显式源码，未把自动生成的递归方程算作新定理。编译只证明精确陈述在所列前提下成立，不检查纸笔推导、数学解释、程序运行或 H1 本身。

工作区和快照合计 347 个路径条目，规范化后 154 份不同文本。按源码及整条依赖链共 172 个编译单元，其中 172 个通过，共 0 条编译警告。重复文本在不同依赖环境中可能各编译一次。

| 本次现有源码定理所用公理 | 条数 |
|---|---:|
| propext, Classical.choice, Quot.sound | 707 |
| propext, Quot.sound | 404 |
| propext | 79 |
| 无公理依赖 | 32 |

[全部版本及依赖](资料表/Lean版本.tsv) · [直接导入关系](资料表/Lean依赖边.tsv) · [含存档声明表](资料表/Lean各版声明.tsv) · [运行日志](核查/重编译过程.log) · [复核工具](工具/lean_audit.py)

下表每行按一个编译单元列出。若同一版本出现在多处，进入模块卡查看完整来源。审计入口有 #print 或 #check 查询，相关次数与定理条数分开。历史版功能简介按同名模块定位，具体差异看每版签名与原文。

## 发布

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [H1Bands](Lean/H1Bands_59bd8905.md) | 发布版 | 按分母分带后的选择计数 | 6 / 3 | 通过 |
| [H1BinaryCost](Lean/H1BinaryCost_0037d43f.md) | 发布版 | 二进计数代价的总量与下界 | 8 / 1 | 通过 |
| [H1Bits](Lean/H1Bits_2bd447a6.md) | 发布版 | 商字的二进权和及仿射回代 | 3 / 0 | 通过 |
| [H1Block](Lean/H1Block_32e513fc.md) | 发布版 | 连续返回的秩下降与退出判据 | 6 / 0 | 通过 |
| [H1Branch](Lean/H1Branch_746fd000.md) | 发布版 | 分枝容量的等号与下降 | 9 / 4 | 通过 |
| [H1Coalesce27](Lean/H1Coalesce27_4dede076.md) | 发布版 | 分母 27 的修正例子，正性与永不合流 | 10 / 0 | 通过 |
| [H1CoalesceCounterexample](Lean/H1CoalesceCounterexample_30980901.md) | 发布版 | 分母 49 的缩放反例，周期性与不合流 | 7 / 0 | 通过 |
| [H1Complexity](Lean/H1Complexity_500d821e.md) | 发布版 | 商字字典与复杂度计数界 | 12 / 4 | 通过 |
| [H1Core](Lean/H1Core_b866a93a.md) | 发布版 | 递推、吸收态、同层归零与一步接管 | 28 / 0 | 通过 |
| [H1Cutoff](Lean/H1Cutoff_6353bf71.md) | 发布版 | 截断阈值和选择求和 | 5 / 1 | 通过 |
| [H1Distinct](Lean/H1Distinct_adcd4a52.md) | 发布版 | 短段互异与奇部界 | 3 / 1 | 通过 |
| [H1Dyadic](Lean/H1Dyadic_aec43dee.md) | 发布版 | 二次幂位移的整数目标与乘法界 | 24 / 0 | 通过 |
| [H1Entropy](Lean/H1Entropy_3fbce020.md) | 发布版 | 低复杂度、稀疏性与归零判据 | 5 / 5 | 通过 |
| [H1Excursion](Lean/H1Excursion_9d7390c9.md) | 发布版 | 预定商字时避开形式小命中 | 2 / 1 | 通过 |
| [H1ExitGraph](Lean/H1ExitGraph_86a5523f.md) | 发布版 | 退出图的边证书和间距 | 5 / 8 | 通过 |
| [H1ExitRecurrence](Lean/H1ExitRecurrence_ecdfe793.md) | 发布版 | 归零或退出，最终无退出的等价条件 | 4 / 5 | 通过 |
| [H1ExitSieve](Lean/H1ExitSieve_798be397.md) | 发布版 | 退出候选的范围和单射 | 7 / 5 | 通过 |
| [H1ExitTransition](Lean/H1ExitTransition_ef4d78ac.md) | 发布版 | 相邻退出的形状、步数和闭式 | 6 / 29 | 通过 |
| [H1FirstHit](Lean/H1FirstHit_3931d067.md) | 发布版 | 限长首次命中、平移和汇合归约 | 6 / 11 | 通过 |
| [H1Fold](Lean/H1Fold_080def32.md) | 发布版 | 正代表、互补、折叠和反复到达边界 | 19 / 2 | 通过 |
| [H1Four](Lean/H1Four_8a82ea93.md) | 发布版 | 四步分支、整除和商字系数 | 11 / 0 | 通过 |
| [H1Grid](Lean/H1Grid_96483bf8.md) | 发布版 | 同斜率截距唯一性与分母下界 | 8 / 0 | 通过 |
| [H1Half](Lean/H1Half_6c39c14c.md) | 发布版 | 平方阈值判别终止 | 4 / 8 | 通过 |
| [H1InverseExit](Lean/H1InverseExit_38d6856c.md) | 发布版 | 已知形状下的反向重构 | 5 / 11 | 通过 |
| [H1LayerPack](Lean/H1LayerPack_4c4c2a4b.md) | 发布版 | 长历史终层的模标签和单射 | 6 / 7 | 通过 |
| [H1MatchBounds](Lean/H1MatchBounds_4e60fc29.md) | 发布版 | 同轨商字匹配长度上界 | 4 / 0 | 通过 |
| [H1Missing](Lean/H1Missing_ef685f5f.md) | 发布版 | 平坦分布、缺层与整除 | 10 / 4 | 通过 |
| [H1Observe](Lean/H1Observe_831df60f.md) | 发布版 | 稀疏观测、无界二次幂子列与固定整层消失 | 8 / 3 | 通过 |
| [H1Potential](Lean/H1Potential_f866ee1a.md) | 发布版 | 势函数对有限支撑集的控制 | 8 / 1 | 通过 |
| [H1Prices](Lean/H1Prices_04b68179.md) | 发布版 | 峰值、局部与标记代价 | 4 / 1 | 通过 |
| [H1Quarter](Lean/H1Quarter_94ce2d5c.md) | 发布版 | 模像密度四分之一次幂的显式整数界 | 8 / 3 | 通过 |
| [H1ResiduePack](Lean/H1ResiduePack_cb09588d.md) | 发布版 | 余类容量与区块打包 | 8 / 13 | 通过 |
| [H1Return](Lean/H1Return_52feba2b.md) | 发布版 | 三步返回和窗口条件 | 5 / 0 | 通过 |
| [H1ReturnGap](Lean/H1ReturnGap_d7d9f785.md) | 发布版 | 相邻回返与链的间隔下界 | 6 / 0 | 通过 |
| [H1ReturnTriple](Lean/H1ReturnTriple_c60955bf.md) | 发布版 | 相邻回返中的短段排除 | 8 / 3 | 通过 |
| [H1Rounding](Lean/H1Rounding_fd44cae9.md) | 发布版 | 离散舍入与单位间隙 | 8 / 1 | 通过 |
| [H1SecondDiff](Lean/H1SecondDiff_081790b0.md) | 发布版 | 二阶差分非零和任意位移上界 | 24 / 7 | 通过 |
| [H1Sharp](Lean/H1Sharp_328f9547.md) | 发布版 | 重叠估计的锐性与逼近系数 2 的例子 | 5 / 0 | 通过 |
| [H1Six](Lean/H1Six_e44bf68b.md) | 发布版 | 六段回返的合计限制 | 5 / 1 | 通过 |
| [H1Slope](Lean/H1Slope_450d9946.md) | 发布版 | 有理斜率、两尺度与缩放计数 | 7 / 3 | 通过 |
| [H1SmallHit](Lean/H1SmallHit_ac5aece5.md) | 发布版 | 形式小命中到真实小命中，单位层的模限制 | 7 / 5 | 通过 |
| [H1SmallResidue](Lean/H1SmallResidue_df730385.md) | 发布版 | 小余数二分法与两尺度匹配 | 8 / 1 | 通过 |
| [H1Spacing](Lean/H1Spacing_d034c8bb.md) | 发布版 | 起点分离、分母分带和例外 | 7 / 2 | 通过 |
| [H1Squarefree](Lean/H1Squarefree_5cbd4243.md) | 发布版 | 周期参照分母、平方自由分母与三分之一 | 24 / 13 | 通过 |
| [H1Strict](Lean/H1Strict_cfd33a3a.md) | 发布版 | 非终止整数轨道的严格半熵不等式 | 1 / 4 | 通过 |
| [H1Support](Lean/H1Support_cb00d412.md) | 发布版 | 真实轨道进入反向支撑的条件 | 6 / 2 | 通过 |
| [H1Synthesis](Lean/H1Synthesis_d80430f4.md) | 发布版 | 把保留候选与单位归零合并成等价命题 | 2 / 0 | 通过 |
| [H1TripleLag](Lean/H1TripleLag_786936c8.md) | 发布版 | 三倍二次幂位移的匹配限制 | 6 / 0 | 通过 |
| [H1UnitChain](Lean/H1UnitChain_3d00b3f7.md) | 发布版 | 单位首返图与无无限链 | 7 / 1 | 通过 |
| [H1Universal](Lean/H1Universal_9f1e1dba.md) | 发布版 | 预定任意商字和单位历史 | 6 / 5 | 通过 |
| [H1WeightLoss](Lean/H1WeightLoss_0cecc14a.md) | 发布版 | 反向权重的线性缺层和非平坦性 | 7 / 9 | 通过 |
| [H1Window](Lean/H1Window_eab0f48d.md) | 发布版 | 窄窗口与全称归零的等价关系 | 9 / 0 | 通过 |

## R25–35

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [H1Pivot](Lean/H1Pivot_5db91e40.md) | R25 | 两个对齐位置的覆盖，第一次失败与回到 2 | 10 / 13 | 通过 |
| [H1Barrier](Lean/H1Barrier_7b7ebaae.md) | R26 | 奇偶编码与无跨奇偶合流族 | 7 / 2 | 通过 |
| [H1Joint](Lean/H1Joint_87e07036.md) | R26 | 多个位置的联合翻转和末位条件 | 6 / 8 | 通过 |
| [H1NoPivot](Lean/H1NoPivot_af9b845b.md) | R26 | 没有单点对齐的例子与精确 14 步 | 2 / 2 | 通过 |
| [H1Periodic](Lean/H1Periodic_5a0923ab.md) | R26 | 周期构造、14 步族与翻转位数 | 16 / 7 | 通过 |
| [H1SharpJoint](Lean/H1SharpJoint_391328db.md) | R26 | 联合商位平移及锐例 | 3 / 7 | 通过 |
| [H1Balance](Lean/H1Balance_fcc4234a.md) | R27 | 中心平衡与单位首零的端点关系 | 16 / 5 | 通过 |
| [H1MirrorCohort](Lean/H1MirrorCohort_2b1d9e0f.md) | R27 | 镜像三分法、整层下降和稀疏 R5 判据 | 12 / 8 | 通过 |
| [H1PrefixCount](Lean/H1PrefixCount_26da16c4.md) | R27 | 可延续前缀重数及多项式窗口 | 18 / 18 | 通过 |
| [H1ThirdLock](Lean/H1ThirdLock_f8773f91.md) | R27 | 三分之一轨道的奇偶和模 3 障碍 | 9 / 0 | 通过 |
| [H1Excursion](Lean/H1Excursion_b318da39.md) | R28 | 混合回返探测和原题的等价归约 | 2 / 1 | 通过 |
| [H1Lex](Lean/H1Lex_6f48a075.md) | R28 | 有限表示的字典序最大元与终止 | 9 / 1 | 通过 |
| [H1SparseLex](Lean/H1SparseLex_c895306c.md) | R28 | 稀疏观测上的最大元和混合条件 | 10 / 0 | 通过 |
| [H1Columns](Lean/H1Columns_fa811f61.md) | R29 | 相邻两列系数的边界与递推 | 8 / 4 | 通过 |
| [H1ParityTest](Lean/H1ParityTest_36b5e6c5.md) | R29 | 奇偶性不相容与 H1 | 6 / 0 | 通过 |
| [H1Renewal](Lean/H1Renewal_23a13e43.md) | R29 | 按首段分解，重构最大元信号 | 9 / 2 | 通过 |
| [H1SquareBand](Lean/H1SquareBand_5329f8a9.md) | R29 | 平方根历史的排除检验 | 5 / 1 | 通过 |
| [H1Adjacent](Lean/H1Adjacent_9a354942.md) | R30 | 两行相邻系数的相容性 | 10 / 0 | 通过 |
| [H1KernelSplit](Lean/H1KernelSplit_04fdab5e.md) | R30 | 按首次切点分解及奇数条件 | 5 / 1 | 通过 |
| [H1RecordChain](Lean/H1RecordChain_df763f3b.md) | R30 | 刷新链及无穷相容性 | 8 / 1 | 通过 |
| [H1RecordGain](Lean/H1RecordGain_6ab5676e.md) | R30 | 刷新时的单步增量 | 7 / 1 | 通过 |
| [H1TailResidues](Lean/H1TailResidues_330623e8.md) | R30 | 高次模数下的尾部余类 | 8 / 1 | 通过 |
| [H1CarryBounds](Lean/H1CarryBounds_62d8b60d.md) | R31 | 进位限制与稀疏情形的无理性 | 8 / 1 | 通过 |
| [H1LayerCost](Lean/H1LayerCost_3af7f92b.md) | R31 | 真实层距的块代价 | 4 / 0 | 通过 |
| [H1MirrorCount](Lean/H1MirrorCount_1c57b117.md) | R31 | 镜像数与进位位数 | 2 / 1 | 通过 |
| [H1MixedWindow](Lean/H1MixedWindow_b884ece7.md) | R31 | 混合回返段的短窗口排除 | 7 / 4 | 通过 |
| [H1SignedTail](Lean/H1SignedTail_b9bdcd58.md) | R31 | 有理比值与整数进位的双向条件 | 7 / 1 | 通过 |
| [H1Cells](Lean/H1Cells_e63e1e59.md) | R32 | 各小区间容量与超额计数 | 3 / 1 | 通过 |
| [H1ReturnRatio](Lean/H1ReturnRatio_f89c2f26.md) | R32 | 回返比例与长段条件下的无理性 | 5 / 1 | 通过 |
| [H1SparseRefresh](Lean/H1SparseRefresh_d0852470.md) | R32 | 稀疏刷新和总预算 | 2 / 1 | 通过 |
| [H1ZeroWindows](Lean/H1ZeroWindows_561f31b3.md) | R32 | 零串与刷新上界 | 6 / 1 | 通过 |
| [H1EndpointChoice](Lean/H1EndpointChoice_9495a853.md) | R33 | 终层方向的最终唯一性及两列选择 | 7 / 0 | 通过 |
| [H1EndpointFork](Lean/H1EndpointFork_be48df0c.md) | R33 | 同一终层的有限分叉 | 7 / 0 | 通过 |
| [H1EndpointMass](Lean/H1EndpointMass_c7ba59cb.md) | R33 | 终层质量和存活路径 | 6 / 1 | 通过 |
| [H1EndpointSupport](Lean/H1EndpointSupport_f515a097.md) | R33 | 两种端点的相容性检验 | 7 / 0 | 通过 |
| [H1LongFork](Lean/H1LongFork_0cf12888.md) | R33 | 长段上的两份历史 | 2 / 1 | 通过 |
| [H1ResetReadout](Lean/H1ResetReadout_3775c648.md) | R33 | 重设后分段取值 | 4 / 2 | 通过 |
| [H1TwoColumn](Lean/H1TwoColumn_8186b600.md) | R33 | 两列与单列读数 | 2 / 5 | 通过 |
| [H1CarryTemplate](Lean/H1CarryTemplate_a3d27831.md) | R34 | 进位模板的精确代价和偏差 | 6 / 0 | 通过 |
| [H1PeriodTest](Lean/H1PeriodTest_2eb939f9.md) | R34 | 周期窗口必要条件 | 5 / 0 | 通过 |
| [H1PeriodicDigits](Lean/H1PeriodicDigits_86aa50e2.md) | R34 | 周期位和互补状态 | 5 / 1 | 通过 |
| [H1PlateauProduct](Lean/H1PlateauProduct_af2f3f79.md) | R34 | 平台乘积与端点读数 | 6 / 0 | 通过 |
| [H1RareSpikes](Lean/H1RareSpikes_027fd354.md) | R34 | 大重复的代价和不符位置 | 3 / 0 | 通过 |
| [H1TaggedColumn](Lean/H1TaggedColumn_955a617d.md) | R34 | 带标记变量的列递推 | 5 / 0 | 通过 |
| [H1TaggedGrowth](Lean/H1TaggedGrowth_5ea3bf84.md) | R34 | 标记求值的上下界 | 6 / 0 | 通过 |
| [H1BlockBudget](Lean/H1BlockBudget_5ed90294.md) | R35 | 周期块的对数预算 | 6 / 0 | 通过 |
| [H1ContactSieve](Lean/H1ContactSieve_ee42312d.md) | R35 | 镜像接触筛选与相邻 V 间距 | 5 / 1 | 通过 |
| [H1RunProduct](Lean/H1RunProduct_a270b59f.md) | R35 | 连续段乘积及筛选 | 6 / 0 | 通过 |
| [H1SpikeBudget](Lean/H1SpikeBudget_d193cab9.md) | R35 | 异常重复所占预算与干净区块 | 5 / 0 | 通过 |

## R36–40

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [H1PairDebt](Lean/H1PairDebt_5e009e97.md) | R36 | 两位借位规则与同层配对 | 6 / 0 | 通过 |
| [H1PairRank](Lean/H1PairRank_0bb84dfe.md) | R36 | 四种商位组合的下降指标 | 6 / 0 | 通过 |
| [H1TailLift](Lean/H1TailLift_63c4cb72.md) | R36 | 整段后缀的接入与下降 | 5 / 0 | 通过 |
| [H1CommonTail](Lean/H1CommonTail_2bc125b0.md) | R37 | 不同前缀接入公共后缀 | 9 / 0 | 通过 |
| [H1Isolation](Lean/H1Isolation_67dfd8ef.md) | R38 | 最小代表和镜像尾端的隔离 | 12 / 0 | 通过 |
| [H1ShiftCube](Lean/H1ShiftCube_a32afc3e.md) | R38 | 反推位移组合与终点间距 | 6 / 0 | 通过 |
| [H1Delay](Lean/H1Delay_c7385fd5.md) | R39 | 延迟归约和首次归零窗口 | 2 / 0 | 通过 |
| [H1Four](Lean/H1Four_33850567.md) | R39 | 模 2048 特殊层的四前驱与直接归零 | 11 / 0 | 通过 |
| [H1Gate](Lean/H1Gate_e058019a.md) | R39 | 特殊同余子族的入口条件 | 5 / 0 | 通过 |
| [H1Double](Lean/H1Double_8b9ec24c.md) | R40 | 八前驱双组、延迟与未命中条件 | 9 / 0 | 通过 |

## 专题

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [CostBarrier](Lean/CostBarrier_373c1767.md) | 专题调研 | 附给定替换规则的正整数代价函数不可能存在 | 4 / 0 | 通过 |
| [Reflection](Lean/Reflection_bfb2e9c8.md) | 专题调研 | 互补关系破裂与命中等价 | 5 / 0 | 通过 |

## 全局

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [BackwardRead](Lean/BackwardRead_66f45ba6.md) | 全局研究 | 精确反向计数与低位依赖 | 16 / 3 | 通过 |
| [BalancedSupport](Lean/BalancedSupport_795f8fa3.md) | 全局研究 | 平衡二叉树的支撑下界 | 9 / 0 | 通过 |
| [Boundary](Lean/Boundary_9361171b.md) | 全局研究 | 偶层边界与单位命中的合取归约 | 12 / 0 | 通过 |
| [DirectedSeam](Lean/DirectedSeam_f36e02e1.md) | 全局研究 | 二次幂接缝两方向的靠边见证 | 24 / 0 | 通过 |
| [OddDifference](Lean/OddDifference_a6b7af68.md) | 全局研究 | 无奇数差改写的任意长商字 | 14 / 0 | 通过 |
| [PowerWindow](Lean/PowerWindow_802fea53.md) | 全局研究 | 二次幂窗口的带权回代和成对约束 | 13 / 0 | 通过 |
| [Seam](Lean/Seam_9483891d.md) | 全局研究 | 反序读字与接缝的有限禁止情形 | 6 / 0 | 通过 |
| [TwoEnds](Lean/TwoEnds_8fea1906.md) | 全局研究 | 双端路径、贪心内部、命中和有向符号递推 | 12 / 0 | 通过 |

## 核查入口

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [Audit](Lean/Audit_17d89f59.md) | Audit.lean | 公理清单复验 | 0 / 0 | 通过 |
| [Audit](Lean/Audit_0509a047.md) | Audit.lean | 公理清单复验 | 0 / 0 | 通过 |
| [Audit](Lean/Audit_f44a8db1.md) | Audit.lean | 公理清单复验 | 0 / 0 | 通过 |
| [Audit](Lean/Audit_6de182ff.md) | Audit.lean | 公理清单复验 | 0 / 0 | 通过 |
| [Check](Lean/Check_00374039.md) | Check.lean | 环境名称检查 | 0 / 0 | 通过 |

## 压缩包版本

| 模块与逐条签名 | 所在阶段或来源 | 研究用途 | 公开 / 私有 | 复编 |
|---|---|---|---:|---|
| [Audit](Lean/Audit_bcc7679d.md) | A177356_H1_R24_Lean.zip | 公理清单复验 | 0 / 0 | 通过 |
| [Audit](Lean/Audit_1bfddd0d.md) | A177356_H1_archive_R01-R23.zip | 公理清单复验 | 0 / 0 | 通过 |
| [Audit](Lean/Audit_490af2ba.md) | A177356_H1_density.zip | 公理清单复验 | 0 / 0 | 通过 |
| [H1CoalesceCounterexample](Lean/H1CoalesceCounterexample_d0c457eb.md) | H1_331_Lean.zip | 分母 49 的缩放反例，周期性与不合流 | 7 / 0 | 通过 |
| [H1Complexity](Lean/H1Complexity_6466a81b.md) | H1_331_Lean.zip | 商字字典与复杂度计数界 | 12 / 4 | 通过 |
| [H1Entropy](Lean/H1Entropy_042cb501.md) | H1_331_Lean.zip | 低复杂度、稀疏性与归零判据 | 5 / 5 | 通过 |
| [H1ExitGraph](Lean/H1ExitGraph_3029ffea.md) | H1_331_Lean.zip | 退出图的边证书和间距 | 5 / 8 | 通过 |
| [H1ExitRecurrence](Lean/H1ExitRecurrence_73e28fdc.md) | H1_331_Lean.zip | 归零或退出，最终无退出的等价条件 | 4 / 5 | 通过 |
| [H1ExitSieve](Lean/H1ExitSieve_a681381d.md) | H1_331_Lean.zip | 退出候选的范围和单射 | 7 / 5 | 通过 |
| [H1ExitTransition](Lean/H1ExitTransition_c2f77e3f.md) | H1_331_Lean.zip | 相邻退出的形状、步数和闭式 | 6 / 29 | 通过 |
| [H1FirstHit](Lean/H1FirstHit_3b4d5b6d.md) | H1_331_Lean.zip | 限长首次命中、平移和汇合归约 | 6 / 11 | 通过 |
| [H1Fold](Lean/H1Fold_79197e6a.md) | H1_331_Lean.zip | 正代表、互补、折叠和反复到达边界 | 19 / 2 | 通过 |
| [H1Half](Lean/H1Half_ee9f2fa9.md) | H1_331_Lean.zip | 平方阈值判别终止 | 4 / 8 | 通过 |
| [H1InverseExit](Lean/H1InverseExit_b769d647.md) | H1_331_Lean.zip | 已知形状下的反向重构 | 5 / 11 | 通过 |
| [H1LayerPack](Lean/H1LayerPack_b22c5587.md) | H1_331_Lean.zip | 长历史终层的模标签和单射 | 6 / 7 | 通过 |
| [H1ResiduePack](Lean/H1ResiduePack_10302cc9.md) | H1_331_Lean.zip | 余类容量与区块打包 | 8 / 13 | 通过 |
| [H1ReturnGap](Lean/H1ReturnGap_c2d47d61.md) | H1_331_Lean.zip | 相邻回返与链的间隔下界 | 6 / 0 | 通过 |
| [H1ReturnTriple](Lean/H1ReturnTriple_6eb32aa2.md) | H1_331_Lean.zip | 相邻回返中的短段排除 | 8 / 3 | 通过 |
| [H1SecondDiff](Lean/H1SecondDiff_6a5c533b.md) | H1_331_Lean.zip | 二阶差分非零和任意位移上界 | 24 / 7 | 通过 |
| [H1Six](Lean/H1Six_74b65905.md) | H1_331_Lean.zip | 六段回返的合计限制 | 5 / 1 | 通过 |
| [H1Slope](Lean/H1Slope_2dd81e15.md) | H1_331_Lean.zip | 有理斜率、两尺度与缩放计数 | 7 / 3 | 通过 |
| [H1SmallHit](Lean/H1SmallHit_6f27d14b.md) | H1_331_Lean.zip | 形式小命中到真实小命中，单位层的模限制 | 7 / 5 | 通过 |
| [H1SmallResidue](Lean/H1SmallResidue_00bacb6d.md) | H1_331_Lean.zip | 小余数二分法与两尺度匹配 | 8 / 1 | 通过 |
| [H1Spacing](Lean/H1Spacing_4cf4a188.md) | H1_331_Lean.zip | 起点分离、分母分带和例外 | 7 / 2 | 通过 |
| [H1Strict](Lean/H1Strict_fcfab38a.md) | H1_331_Lean.zip | 非终止整数轨道的严格半熵不等式 | 1 / 4 | 通过 |
| [H1Support](Lean/H1Support_8ebe5e04.md) | H1_331_Lean.zip | 真实轨道进入反向支撑的条件 | 6 / 2 | 通过 |
| [H1Synthesis](Lean/H1Synthesis_72670594.md) | H1_331_Lean.zip | 把保留候选与单位归零合并成等价命题 | 2 / 0 | 通过 |
| [H1UnitChain](Lean/H1UnitChain_eb4bb7c2.md) | H1_331_Lean.zip | 单位首返图与无无限链 | 7 / 1 | 通过 |
| [H1Universal](Lean/H1Universal_8a4ea0c4.md) | H1_331_Lean.zip | 预定任意商字和单位历史 | 6 / 5 | 通过 |
| [Audit](Lean/Audit_6a3240b5.md) | H1_331_Lean.zip | 公理清单复验 | 0 / 0 | 通过 |
| [H1Bands](Lean/H1Bands_8d940f82.md) | H1_351_Lean.zip | 按分母分带后的选择计数 | 6 / 3 | 通过 |
| [H1Excursion](Lean/H1Excursion_24f152a2.md) | H1_351_Lean.zip | 预定商字时避开形式小命中 | 2 / 1 | 通过 |
| [H1Grid](Lean/H1Grid_69b43101.md) | H1_351_Lean.zip | 同斜率截距唯一性与分母下界 | 8 / 0 | 通过 |
| [H1Prices](Lean/H1Prices_24a18f4f.md) | H1_351_Lean.zip | 峰值、局部与标记代价 | 4 / 1 | 通过 |
| [Audit](Lean/Audit_0e6d0d72.md) | H1_351_Lean.zip | 公理清单复验 | 0 / 0 | 通过 |
| [H1Bits](Lean/H1Bits_6d5457b7.md) | H1_Gemini.zip | 商字的二进权和及仿射回代 | 3 / 0 | 通过 |
| [H1Block](Lean/H1Block_8b82cd15.md) | H1_Gemini.zip | 连续返回的秩下降与退出判据 | 6 / 0 | 通过 |
| [H1Core](Lean/H1Core_0f86c914.md) | H1_Gemini.zip | 递推、吸收态、同层归零与一步接管 | 28 / 0 | 通过 |
| [H1Dyadic](Lean/H1Dyadic_f775916f.md) | H1_Gemini.zip | 二次幂位移的整数目标与乘法界 | 24 / 0 | 通过 |
| [H1Four](Lean/H1Four_35cbb748.md) | H1_Gemini.zip | 四步分支、整除和商字系数 | 11 / 0 | 通过 |
| [H1MatchBounds](Lean/H1MatchBounds_58d871a7.md) | H1_Gemini.zip | 同轨商字匹配长度上界 | 4 / 0 | 通过 |
| [H1Return](Lean/H1Return_a88c23a8.md) | H1_Gemini.zip | 三步返回和窗口条件 | 5 / 0 | 通过 |
| [H1Sharp](Lean/H1Sharp_b25e56ad.md) | H1_Gemini.zip | 重叠估计的锐性与逼近系数 2 的例子 | 5 / 0 | 通过 |
| [H1TripleLag](Lean/H1TripleLag_f43e7ad9.md) | H1_Gemini.zip | 三倍二次幂位移的匹配限制 | 6 / 0 | 通过 |
| [H1Window](Lean/H1Window_83e63a48.md) | H1_Gemini.zip | 窄窗口与全称归零的等价关系 | 9 / 0 | 通过 |
| [Audit](Lean/Audit_630c4aca.md) | H1_complexity_Lean.zip | 公理清单复验 | 0 / 0 | 通过 |
