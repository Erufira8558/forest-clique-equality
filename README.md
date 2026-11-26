# 森林上的团极小不等式与等号分类

[修订版论文（PDF）](paper/forest-clique-equality.pdf) · [LaTeX 源文件](paper/forest-clique-equality.tex)

设 \(H\) 为有限阶实对称逐项非负矩阵，恰有一个正特征值（按重数计）。论文证明森林的配分函数至少等于逐顶点二次型因子之积，后者至少等于逐顶点团因子之积。对逐项正的顶点颜色权重，首尾取等当且仅当 \(H\) 的秩为一，或森林由孤立点和单边组成且每条边两端的权重经 \(H\) 作用后成正比例。

## Lean 核验

| Lean 定理 | 对应结论 |
| --- | --- |
| [`graph_original_results`](ForestCliqueEquality/Theorems.lean) | 任意有限无环简单图上的二次型乘积下界和完整的首尾等号分类。支持奇异矩阵和全零行列。 |
| [`graph_inequality_chain`](ForestCliqueEquality/Theorems.lean) | 逐项正颜色权重下的完整不等式链。 |
| [`graph_inequality_chain_nonnegative`](ForestCliqueEquality/Continuity.lean) | 两个不等式延拓至逐项非负颜色权重。 |
| [`primalFactor_attains_on_sphere`](ForestCliqueEquality/Theorems.lean)、[`primalFactor_eq_dual`](ForestCliqueEquality/PrimalDual.lean) | 单位球面的最优值和活跃颜色集上的对偶最小值。 |
| [`graphPartition_eq_coloring_sum`、`degree_le_one_iff_components`](ForestCliqueEquality/Theorems.lean) | 与论文的配分函数和连通分量条件对应。 |
| [`Clique.strict_of_not_ones`](ForestCliqueEquality/CliqueStrict.lean)、[`forest_clique_eq_iff`](ForestCliqueEquality/ForestEquality.lean) | 团侧严格性与删叶归纳得到的森林等号条件。 |
| [`samplePath_strict_comparison`](ForestCliqueEquality/Examples.lean)、[`singular_example_images`](ForestCliqueEquality/Edge.lean) | 核验三顶点路径的精确不等式，以及奇异矩阵例子里两端权重的像。 |

主定理直接使用 Mathlib 的 `SimpleGraph.IsAcyclic`、`Matrix.IsHermitian`、特征值和矩阵秩。证明将有限无环图重新编号为删叶编码，并证明重新编号保持配分函数、度数和边条件。含全零行列时，孤立顶点仍使用所有颜色的权重总和。度数至少为二时，`primalFactor` 使用闭球上的上确界，`primalFactor_attains_on_sphere` 证明逐项正权重下的同一数值在球面取得。

## 复现

用 Elan 从 `lean-toolchain` 加载 Lean 4.28.0。Mathlib 和传递依赖固定在 `lake-manifest.json`。

```sh
lake exe cache get Mathlib.Analysis.Matrix.Spectrum Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Analysis.Convex.StdSimplex Mathlib.Analysis.MeanInequalities Mathlib.Data.Finset.Sym Mathlib.Algebra.QuadraticDiscriminant Mathlib.Tactic
lake build
lake env lean Audit.lean
```

`Audit.lean` 打印关键定理的公理依赖。PDF 可用 XeLaTeX 编译两遍，或用 Tectonic 编译一次。TeX 源稿使用宋体和微软雅黑。
