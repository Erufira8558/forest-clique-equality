# 森林上的团极小不等式与等号分类

[修订版论文（PDF）](paper/forest-clique-equality.pdf) · [LaTeX 源文件](paper/forest-clique-equality.tex)

设 \(H\) 为对称逐项非负矩阵且恰有一个正特征值。论文证明，森林的配分函数至少等于逐顶点二次型因子之积，后者至少等于原团下界。论文还给出逐项正颜色权重下的完整首尾等号分类。

修订稿补充了与 Lee–Seo 已有结论的比较，并采用对偶因子的几何插值和删叶归纳证明森林下界。

## Lean 核验范围

| 定理 | 核验内容 |
| --- | --- |
| [`gram_defect_nonneg`、`gram_eq_iff`](ForestCliqueEquality/Core.lean) | 二次型的秩一控制与取等 |
| [`admissible_geom`、`leaf_objective_ge`](ForestCliqueEquality/Core.lean) | 对偶可行集的几何插值与删叶比较 |
| [`forest_dual_bound`](ForestCliqueEquality/DualBound.lean) | 对偶因子形式的森林下界 |
| [`forest_primal_bound`](ForestCliqueEquality/Primal.lean) | 二次型因子形式的森林下界 |
| [`single_edge_eq_iff`](ForestCliqueEquality/Edge.lean) | 单边等号等价于矩阵作用后的向量成比例 |
| [`singular_example_images`、`samplePath_partition`](ForestCliqueEquality/Edge.lean) | 奇异矩阵的单边例子和三顶点路径的配分函数 |

Lean 用 `LeafForest` 表示按孤立点和叶插入顺序编码的森林。二次型假设写为 `NonposOnOrthogonal`，即任一正向量的正交补上二次型非正。正权重下的森林下界使用已删去全零行列的活跃颜色集。度数至少为 2 时，`primalFactor` 取闭单位球上的上确界，论文的单位球面最大值与它由齐次性一致。

形式化尚待补全的部分包括与 Mathlib 的 `SimpleGraph` 和矩阵特征值接口之间的桥接、团侧不等式与严格性，以及一般森林的完整等号分类。修订稿包含这些结论的数学证明。

## 复现

用 Elan 从 `lean-toolchain` 加载 Lean 4.28.0。Mathlib 和传递依赖固定在 `lake-manifest.json`。

```sh
lake exe cache get Mathlib.Analysis.MeanInequalities Mathlib.LinearAlgebra.Matrix.BilinearForm Mathlib.Algebra.QuadraticDiscriminant Mathlib.Tactic
lake build
lake env lean Audit.lean
```

`Audit.lean` 打印关键定理的公理依赖。PDF 可用 XeLaTeX 编译两遍，或用 Tectonic 编译一次。TeX 源稿使用宋体和微软雅黑。
