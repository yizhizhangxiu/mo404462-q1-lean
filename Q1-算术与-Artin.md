## MO404462 Q1 的算术、互反律与中心阶

2026-12-11，Lean 4.33.1 已在原始题面上通过完整 Q1 的公理审计。项目采用下面的循环四次扩张路线，最终解析阶为 2。[完整入口](MO404462FLTQ1.lean) · [官方题面审计](q1-unramified-official.log)

### 不可约性与签名

令 \(P\) 为题面多项式。Lean 内核在 \(\mathbb Q[X]/(P)\) 精确检查了三次多项式
\(c=X^3-11X^2-14X-1\) 和八次多项式
\(h=X^8+9X^6+23X^4+14X^2+1\) 各有一根。因而 \(P\) 的每个不可约因子的根域都含有这两个根。

\(c\) 模 2 无根。写 \(h(X)=q(X^2)\)，其中 \(q=X^4+9X^3+23X^2+14X+1\)。模 5 无根排除 \(q\) 的一次因子，模 2 的 \(1+3\) 型分解排除两个二次因子。若 \(h\) 有四次不可约因子，其根 \(\alpha\) 满足 \(\mathbb Q(\alpha)=\mathbb Q(\alpha^2)\)。\(q\) 在 \((-1,-1/2)\) 有一个实根，故该等式会给出 \(h\) 的实根。\(h\) 的偶次系数和正的常数项排除了实根。每个 \(P\) 的不可约因子的次数因此同时被 3 和 8 整除，只能等于 24。同一个无实根论证给出目标域签名 \((0,12)\)。

### 素数 2 与 3

在 \(K=\mathbb Q[X]/(P)\) 中取上述根 \(a,b\)，并令
\[
t=(b^7+1)/2+4b^5+8b^3+b.
\]
`Check-Arithmetic.gp` 精确检查 \(t\) 是
\(g=X^8-4X^7+16X^6-34X^5+54X^4-56X^3+36X^2-13X+2\) 的根。
由于 \(b\) 的最小多项式不可约，\([\mathbb Q(b):\mathbb Q]=8\)。
要确认 \(t\) 仍生成同一个八次域，脚本验证了 \(a^i t^j\) 的 24 个乘积在 \(K\) 的整基下的坐标矩阵行列式非零。对 \(a^ib^j\) 也做了同样的核对。两种基中 \(0\le i<3\)、\(0\le j<8\)。

用 \(u=t\) 处理 \(p=2\)，用 \(u=b\) 处理 \(p=3\)。这两个 \(u\) 都整，且秩 24 的乘积序 \(\mathbb Z[a,u]\) 在 \(\mathcal O_K\) 的指数分别是 \(3^3\,163^6\) 和 \(2^{12}\,163^6\)。各指数与对应的 \(p\) 互素，故约化给出
\[
\mathcal O_K/p\mathcal O_K
 \simeq \mathbb F_p[Y]/(\bar c)\otimes_{\mathbb F_p}\mathbb F_p[X]/(\bar h_p).
\]
这里 \(h_2=g\)，\(h_3=h\)。等式右侧的呈示来自两个整首一关系和 24 个乘积基向量。模 \(p\) 的 \(\bar c\) 都是不可约三次式。每个 \(\bar h_p\) 都有两个互异的一次因子和两个互异的不可约三次因子，所以在 \(\mathbb F_{p^3}\) 上有八个互异的根。中国剩余定理给出 \(\mathcal O_K/p\mathcal O_K\simeq (\mathbb F_{p^3})^8\)。八个坐标核正是 \(p\) 上方的素理想，剩余次数为 3。商环是域的直积，没有非零幂零元，所以所有分歧指数均为 1。

Lean 已证明目标域的两个剩余环同构和对应的素理想分解。证明在两生成元序的模 \(p\) 商上用拉格朗日插值得到八个域的直积，再用整扩张的素理想上升定理证明到 \(\mathcal O_K/(p)\) 的映射单射，最后用两侧的基数相等得到同构。生成序的指数是独立复核数据。脚本还通过 `idealprimedec` 重算两次分解。判别式 \(163^{16}\) 同时由 PARI 的整基计算和下述 Lean 整除证书核验。

### 中心 Artin 分解

PARI 验证该域是 Galois，群为二元四面体群 \(Q_8\rtimes C_3\)，并验证 163 上的四个素理想均有 \((e,f)=(3,2)\)。令 \(\rho\) 为群在 \(\mathrm{SU}_2\) 中的忠实二维表示。正则表示中 \(\rho\) 的重数为 2。因此 Artin 乘法性在 \(\Re s>1\) 上给出 \(\zeta_K=L(\rho)^2R\)，其中 \(R\) 是其余不可约因子的乘积，指数等于各自次数。三个一维表示给出狄利克雷因子，其中平凡因子只有 \(s=1\) 极点。三个二维表示是 \(\rho\) 的三次特征扭曲，射影像为 \(A_4\)，适用 Langlands 的四面体定理。三维表示从 \(Q_8\) 的非平凡一维特征诱导，给出非平凡 Hecke 因子。故这些因子在中心附近解析，恒等定理将分解带到中心。 [Langlands《Base Change for GL(2)》定理 3.3](https://publications.ias.edu/sites/default/files/base-change-for-gl2_rpl_2.pdf#page=24)

\(\rho\) 自对偶。复共轭是唯一的非平凡二阶元，作用为 \(-I\)，无穷位根数为 \(i^2=-1\)。在 163，惯性群为 \(C_3\)，驯分歧 Frobenius 按 163 次幂作用在惯性群上，因 \(163\equiv1\bmod3\) 而平凡。局部表示分裂成一对互逆的非平凡驯特征 \(\chi,\chi^{-1}\)，行列式为 1。局部根数乘积为 \(\chi(-1)=1\)。其余有限位不分歧。因此总根数为 \(-1\)。完成乘子 \(163^s\Gamma_\mathbb R(s+1)^2\) 在 \(1/2\) 非零，负号函数方程推出 \(L(\rho,1/2)=0\)。右半平面内的非零性保证零点阶有限。这是原来的二维表示路线。完整 Lean 证明采用下面的一维四次特征，并直接验证其根数和函数方程。

### 用循环四次扩张代替二维 Artin 全纯性

取 \(H=\langle a\rangle\simeq C_4\subset Q_8\subset G\)，令 \(M=K^H\)、
\(T=K^{\langle a^2\rangle}\)。`Check-Arithmetic.gp` 精确生成这两个固定域，给出
\([M:\mathbb Q]=6\)、\([T:\mathbb Q]=12\)，且二者均全实。
\(|D_M|=163^4\)，\(|D_K|=163^{16}=|D_M|^4\)，所以 \(K/M\) 在有限位处不分歧。

取 \(H\) 的生成特征 \(\chi(a)=i\)，由 Artin 互反视为 \(M\) 的有限阶 Hecke 特征。
循环扩张的欧拉因子分解给出
\[
\zeta_K=\zeta_M L_M(\chi^2)L_M(\chi)L_M(\chi^{-1}),
\qquad
\zeta_T=\zeta_M L_M(\chi^2).
\]
\(Q_8\) 中另一个四阶元正规化 \(H\) 并把 \(a\) 送为 \(a^{-1}\)。它限制为 \(M\) 的自同构，
重排素理想并交换 \(\chi\) 与 \(\chi^{-1}\)，因此两条 Hecke \(L\) 函数相同。由此可在
现有证书中取 \(L=L_M(\chi)\) 和 \(R=\zeta_T\)。解析延拓只需要有限阶 Hecke 理论与已接通的
Dedekind \(\zeta\) 理论。

六个实位的复共轭在 \(H\) 中都是 \(a^2\)，故 \(\chi\) 在每个实位都是符号特征。
无穷位的根数乘积是 \(i^6=-1\)。有限位的局部特征不分歧，因而局部根数由其在不同理想上的值给出
（取逆的归一化也给出同一结果）。\(M\) 在 163 上有两个素理想，都满足 \((e,f)=(3,1)\)，
所以不同理想在两处的指数均为 2。\(T\) 在 163 上有四个 \((e,f)=(3,1)\) 的素理想，
因而 \(T/M\) 在这两处完全分裂，\(\chi(\operatorname{Frob})^2=1\)，对应的两个有限根数均为 1。
其余有限位的不同理想指数为零。 [有限阶 Hecke 函数方程及局部根数](https://openmaths.org/courses/NT-ADL/NT-ADL-10.html)
总根数为 \(-1\)，从而 \(L_M(\chi)\) 在中心有有限正零点阶。

这个推导把 Langlands 的四面体全纯性和二维 Artin 局部根数替换成循环四次扩张的 Hecke
函数方程。固定域及其分解数据已由 PARI/GP 复核。把具体 Galois 作用、互反特征及其函数方程
接进 Lean 还需要上游形式化。

PARI/GP 的 `bnfcertify` 认证了 \(M\) 的类群计算。普通类群为 \(C_2\)，全实位模数的窄类群为 \(C_4\)。
结合有限位不分歧与循环四次性，\(K\) 是 \(M\) 的窄 Hilbert 类域。Hecke 路线可使用该窄类群的两个四阶特征。

### 判别式的整除证书

定义三个秩 24 的整序 \(\mathbb Z[\alpha]\)、\(\mathbb Z[a,t]\)、\(\mathbb Z[a,b]\)。
前者的判别式是 \(\operatorname{disc}(P)\)，后两个分别由张量基的公式
\(\operatorname{disc}(c)^8\operatorname{disc}(g)^3\) 和
\(\operatorname{disc}(c)^8\operatorname{disc}(h)^3\) 给出。
Lean 核验四个多项式判别式，并以迹矩阵的 Kronecker 积公式得到两个乘积基的判别式。
域判别式整除三个序判别式，而三者的最大公因数恰为 \(163^{16}\)。
这给出 \(|D_K|\le 163^{16}\)。三次子域的多项式判别式为 \(163^2\)，其域判别式与之
相差平方指数。若该指数为 163，则域判别式绝对值为 1，与次数大于一的判别式下界矛盾。
故三次子域的判别式绝对值为 \(163^2\)。相对次数为 8，判别式塔公式给出
\(163^{16}\mid |D_K|\)，从而得到 \(|D_K|=163^{16}\)。全程已接入 Lean。

### 中心阶的无条件归约

真实完成函数的 Hadamard–Euler 证书给出中心阶小于四。由函数方程
\(F(1-s)=F(s)\)，中心处的奇阶导数为零，所以最低非零导数的阶只能为 0 或 2。
除去在中心非零的完成乘子保持解析阶。Lean 由此证明
\(\operatorname{ord}_{1/2}\zeta_K\in\{0,2\}\)，并把精确题面归约到
\(\zeta_K(1/2)=0\)。

AxiomMath 的公开 Lean 项目包含一般阿贝尔扩张的右半平面分解。
该项目的 `heckeFunctionalEquation` 要求基域全复，且只给出模为一的函数方程常数。
此处的基域 \(M\) 全实，仍需全实基域的带符号版本及其根数计算。
[阿贝尔分解](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/AbelianRayCharacterFactorization.lean)
· [Hecke 函数方程](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Hecke/FunctionalEquation.lean)

### 循环四次扩张的 Lean 证书

用 PARI/GP 的 `polredabs(P,1)` 寻找较小的首一多项式和原生成元的像。
`MO404462QuarticCertificate.lean` 把域同构所需的根关系、四次生成元 \(a\)
和正规化元 \(b\) 的多项式恒等式交给 Lean 内核核验。由此得到
\(a^4=1\)、\(a^2\ne1\)、\(b^2=a^2\) 和 \(bab^{-1}=a^{-1}\)。
Galois 对应给出 \(M=K^{\langle a\rangle}\)、\(T=K^{\langle a^2\rangle}\)，
以及 \(K/M\) 的循环四次性和 \([M:\mathbb Q]=6\)、\([T:\mathbb Q]=12\)。

`quarticBaseNormalizer` 是 \(b\) 在 \(M\) 上的限制。其整数环同构置换素理想，
并保持各剩余环的基数。`quarticEuler_inverse_eq` 用该置换重排欧拉乘积。
它需要逐素理想的特征相容性 \(\chi(b\mathfrak p)=\chi(\mathfrak p)^{-1}\)。
`target_of_quartic_tate_euler` 将右半平面的乘积分解和整个完成函数的负号方程
接到实际题面。完成函数中的 \(\Gamma_{\mathbb R}(s+1)^6\) 可用其整的倒数去掉。

Anthropic 的费马大定理 Lean 项目提供 `LanglandsTunnell.HeckeTate.isNicePinned_heckeDatum`。
实位允许符号奇偶参数，根数定义为实位、复位和有限位局部因子的乘积。
有限位的 `stdRootNumberAt_mul_of_hasConductorExponentAt_zero` 可将不分歧特征的
局部根数化为其在一致化元上的值的幂。这里已经核对接口，尚未把该项目的 Lean 4.33.1
依赖接进本地的 Lean 4.37.0-rc1 对接层。还需构造对应该四次扩张的 idèle 类特征，
核验局部限制，并应用该 Tate 定理。任取一个实位，嵌入该处的 \(-1\) 得到范数为一且特征值
为 \(-1\) 的 idèle，可满足定理对范数一子群上非平凡性的要求。
[显式根数的 Tate 定理](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LanglandsTunnell_HeckeTate_isNicePinned_heckeDatum.lean)
· [根数定义](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_LanglandsTunnell_HeckeTate.lean)
· [不分歧局部公式](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LanglandsTunnell_TateLocal_stdRootNumberAt_mul_of_hasConductorExponentAt_zero.lean)

类域论方面，AxiomMath 所附源码的 `arithmeticGlobalNormResidueMonoidHom`
直接从 idèle 类群映到 Galois 群，并提供连续性、有限位和无限位的局部相容性。
若将其与 `quarticGaloisCharacter` 复合，有限位需识别一致化元的算术 Frobenius
以及单位上的平凡性，实位的 \(-1\) 则由局部互反的复共轭公式处理。
这部分源码使用 Lean 4.36.0。 [算术归一化的整体与局部互反](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/vendor/class-field-theory/Lean4/ClassFieldTheory/GlobalClassFieldTheory/Reciprocity/ArithmeticNormalization.lean)

### 四次扩张在有限位不分歧

三次多项式的一根 \(x\) 给出另外两根 \(-x^2+11x+13\) 和 \(x^2-12x-2\)。
Lean 验证这两个根变换按三次循环作用。因此四阶自同构 \(a\) 固定三次子域 \(C\)，
该子域同时嵌入 \(M\) 和 \(T\)。由 \(|D_C|=163^2\) 和判别式塔公式，
得到 \(|D_M|=163^4\)、\(|D_T|=163^8\) 及相对不同理想
\(\mathfrak D_{K/M}=\mathcal O_K\)。`quarticBase_isUnramifiedAt` 证明 \(K/M\)
在每个有限素位不分歧。

`MO404462FiniteDifferent.lean` 证明了另一种有限根数计算。绝对不同理想
\(\mathfrak D_C\) 包含 \((c'(x))\)，其范数同为 \(163^2\)，所以二者相等。
由 \(c'(x)x(x+1)=(x^2+x+1)^2\) 以及 \(x,x+1\) 都是单位，
得到 \(\mathfrak D_C=(x^2+x+1)^2\)。判别式等式 \(|D_M|=|D_C|^2\)
说明 \(M/C\) 有限不分歧。由不同理想的传递公式，
\(\mathfrak D_M=J^2\)，其中 \(J=(x^2+x+1)\mathcal O_M\)。
正规化元 \(b\) 固定 \(x\)，所以保持 \(J\) 不变，同时把素理想特征值置换为其逆。
因此 \(\chi(J)=\chi(J)^{-1}\)，从而 \(\chi(\mathfrak D_M)=1\)。
`quarticDifferent_localPowerProduct` 将这条等式写成 Tate 局部公式中的整数指数乘积，
指数取不同理想在各有限位的赋值。

### 实位和具体 Frobenius 特征

六次固定域的生成元 \(\theta\) 满足
\(m(Y)=Y^6-3Y^5-33Y^4+71Y^3+233Y^2-269Y+65\)，且正规化元将 \(\theta\)
送到 \(1-\theta\)。令 \(u=\theta^2-\theta\)，则
\(u^3-36u^2+269u+65=0\)。这个三次式模 2 不可约，正规化元固定 \(u\) 且移动
\(\theta\)，因此 \(\theta\) 生成整个六次域。三次式在三个不相交的有理区间上各有一实根，
最小的根也大于 \(-1/4\)。由此 Lean 证明 \(\theta\) 在每个复嵌入下的像都为实数。
这给出 \(M\) 的六个实位。

`quarticGaloisCharacter` 是把循环四次 Galois 群的生成元送到 \(i\) 的忠实特征。
`quarticArtinPrimeValue` 取该特征在实际算术 Frobenius 元处的值。Lean 证明
Frobenius 元的阶等于剩余次数，并证明正规化元在素理想上的置换把这组取值送到其逆。
这给出了 `quarticEuler_inverse_eq` 所需的具体相容性。

`MO404462PrimeEulerRegroup.lean` 按基域的素理想重排 Dedekind ζ 的欧拉乘积，并证明
四阶特征的加权乘积在 \(\operatorname{Re}s>1\) 收敛。局部重排使用按素理想缩并划分
的纤维分解。 [阿贝尔扩张欧拉乘积的相同重排思路](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/EulerProductRegrouping.lean)

`quarticCharacter_conjugation` 证明每个真实嵌入上的复共轭在四阶特征下等于 \(-1\)。
因此六个实位在奇符号归一化下给出总无穷位贡献 \(i^6=-1\)。

局部恒等式以 \(f=\operatorname{ord}\chi(\mathfrak p)\) 和
\(d=\operatorname{ord}\chi(\mathfrak p)^2\) 为输入，涵盖 \(f=1,2,4\)，
将四次扩张的欧拉因子写成二次因子与两个互逆特征因子的乘积。
Lean 在 `quadraticFixedField_inertiaDeg` 中验证二次固定域的剩余次数为 \(d\)。
`dedekindZeta_eq_quarticArtinEuler` 将局部恒等式汇总为实际 Dedekind ζ 的右半平面分解。
`target_of_quartic_tate_root_factors` 用 \(i^6\chi(\mathfrak D_M)=-1\) 把
所需的函数方程归约为实位、有限位局部因子的乘积。完整入口通过四阶 idèle 类特征的 Tate 整延拓和该函数方程得到中心消失。

### 主 idèle 上的下降条件

2026-12-11，题面版本 Lean 4.33.1 已验证实际四次 idèle 特征的局部限制、有限 ε 因子乘积、全局根数 $-1$，以及对偶和原特征具有相同 Euler 乘积。右半平面的平方分解和原题的五阶上界也在该版本通过。局部结果怎样用于带指定根数的函数方程，可直接查看 `target_of_quartic_pinned_native` 的定理陈述。[条件定理](MO404462FLTPinnedTarget.lean) · [根数](MO404462FLTQuarticRoot.lean) · [公理审计](q1-native-continuation-audit.log)

在带指定根数的 Tate 归一化中，四次特征在六个实位的参数均为 `(u,a)=(0,1)`。实位的 Gamma 乘积是 `Gammaℝ(s+1)^6`，其根数乘积是 `I^6=-1`。只在一个实位取 −1、其余分量都取 1 的 idèle 的平方为 1，因此每个取非负实数值的模特征在它上都取 1，而四次特征在它上取 −1。`MO404462FLTQuarticData.lean` 在题面的 Lean 版本中核验了这一点、有限位的单位判据和对偶欧拉因子。由 `target_of_quartic_pinned_native` 可将带根数的函数方程用于原 Q1。[局部数据](MO404462FLTQuarticData.lean) · [函数方程到 Q1](MO404462FLTPinnedTarget.lean)

`MO404462QuarticIdele` 将有限位的算术 Frobenius 值按赋值取幂，再乘六个实位的符号，得到整个 idèle 群上的连续酉特征。对非零代数整数 $a$，它在对应主 idèle 上取值为主理想 $(a)$ 的四次 Artin 值乘以有理范数的符号。`quarticIdeleCharacter_principal_iff` 将对全体主 idèle 的平凡性归约为对整主理想的这条等式。

`MO404462ArtinReciprocity` 核验上游 Artin 特征的有限导子为单位理想、六个实位全奇、每个理想系数的归一化与本地 Frobenius 乘积一致。对非零整主理想，上游 Artin 符号与本地理想特征一致。给定上游主理想符号公式，`quarticIdeleClassCharacter_of_artinSymbol_sign` 得到 idèle 类群上的连续特征及其拉回公式。2026-12-11 已在题面工具链上编译全局 Tate 定理，并将它特化到这里的四次特征。`q1_of_principal_ideles_native` 只需该特征在主 idèle 上恒等于 1，即可推出原题。两次编译均只用了三个标准公理。下面的不分歧互反律在同一工具链中给出主 idèle 条件的证明。[Tate 特化](MO404462FLTTate.lean) · [编译日志](q1-native-tate-audit.log) · [上游主理想公式](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ArtinL_Abelian_apply_artinSymbol_eq_prod_sign_of_sub_one_mem_conductor_u0.lean)

这里还可以利用有限处处不分歧来缩短互反律的证明。由分歧素理想组成的射线模是空积，等于单位理想，因此全正主元的射线符号为 1。对任意非零整元 $a$，用弱逼近选取 $b$，使它在一个给定的有限模下同余于 1，且在每个实嵌入处都与 $a$ 同号。于是 $ab$ 全正。把同余于 1 的主元符号公式用于 $b$，再利用乘法性，就能得到 $a$ 的符号公式。上游射线类互反律及其依赖已经从固定提交的源码编译。定理 `quartic_principal_ideles_unramified` 因而无条件成立。带根数的 Tate 函数方程使中心消失，再由五阶证书的上界得到恰为二阶。[不分歧互反律](MO404462UnramifiedQ1.lean) · [完整公理审计](q1-short-global-audit.log)
