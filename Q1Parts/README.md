# MO404462 Q1 的六个子问题

设 $K$ 是题面 24 次多项式的根域，$M$ 是六次全实固定域，$T$ 是循环四次扩张 $K/M$ 的二次中间域。目标是证明 $K$ 的 Dedekind ζ 函数在 $s=1/2$ 的解析阶恰为 2。[官方 Lean 题面](../statement/mo-404462.lean) · [MathOverflow 原题](https://mathoverflow.net/questions/404462/double-zero-at-1-2-of-zeta-function-of-number-field)

| 子问题 | 已证明的结论 | 证明与主要依据 |
|---|---|---|
| 1. 数域算术 | 定义多项式不可约，$K$ 的签名为 $(0,12)$，绝对判别式为 $163^{16}$。对 $p=2,3$，理想 $(p)$ 各分解为八个范数 $p^3$ 的互异素理想。 | [Arithmetic.lean](Arithmetic.lean) · [判别式证书](../MO404462TargetDiscriminant.lean) · [素理想分解](../MO404462TargetSplitting.lean) |
| 2. ζ 的解析延拓 | 给定数域 $F$，构造在 1 以外解析、在右半平面等于非零整理想级数的延拓。最后分别取 $F=K$ 和 $F=T$。 | [Continuation.lean](Continuation.lean) · [去极点的完成 ζ](../MO404462FLTContinuation.lean) |
| 3. 中心阶上界 | 对 $K$ 的任意上述延拓，中心阶只能是 0 或 2。五阶证书与 Hadamard–Euler 展开给出阶数小于 4，函数方程给出偶性。 | [OrderBound.lean](OrderBound.lean) · [Hadamard 展开](../MO404462FLTHadamardJet.lean) · [Euler 展开](../MO404462FLTEulerJet.lean) |
| 4. 四次特征的下降 | $M$ 上的具体四次 idèle 特征连续、酉，且在所有主 idèle 上取值 1，可以用于 Tate 函数方程。 | [Reciprocity.lean](Reciprocity.lean) · [有限不分歧互反律](../MO404462UnramifiedQ1.lean) |
| 5. 负根数与中心消失 | 完成四次 Euler 乘积得到整函数 $\Lambda$，其函数方程的根数为 $-1$。代入 $s=1/2$ 得 $\Lambda(1/2)=0$。 | [SignedEquation.lean](SignedEquation.lean) · [全局根数计算](../MO404462FLTQuarticRoot.lean) · [Tate 特化](../MO404462FLTTate.lean) |
| 6. Artin 平方分解 | 存在整函数 $L$，在右半平面等于四次 Euler 乘积，且 $L(1/2)=0$。对题面的延拓，在 $s\ne1$ 有 $\zeta_K(s)=L(s)^2\zeta_T(s)$。 | [Factorization.lean](Factorization.lean) · [平方分解的延拓](../MO404462FLTArtinCenter.lean) |

子问题 1 提供子问题 3 所需的判别式、签名及小素数数据。子问题 4、5 和 6 依次给出中心消失。合成证明取子问题 2 的两个延拓，用子问题 6 推出 $\zeta_K(1/2)=0$，在子问题 3 的两个可能阶数中排除 0，最后从阶数 2 读出原题的三个导数条件。[合成证明](Assemble.lean)

## 分别复编

先执行[根目录的复编命令](../README.md#复编)，生成官方题面及项目依赖。在仓库根目录运行下列命令，第一条只核验子问题 1；第二条按依赖顺序核验六题与合成定理。

```powershell
./Check-Q1Parts.ps1 -FLTObjects ../mo404462-flt-objects -Part Arithmetic
./Check-Q1Parts.ps1 -FLTObjects ../mo404462-flt-objects -Part Assemble
```

`-Part` 也接受 `Continuation`、`OrderBound`、`Reciprocity`、`SignedEquation` 或 `Factorization`。每个子问题复用表中链接的本仓库引理。完整运行逐项审计六题的定理、精确中心阶以及 `OMA.solution`，并检查合成证明实际引用了六题的结论。[依赖检查源码](DependencyAudit.lean) · [编译与公理审计记录](verification.log)
