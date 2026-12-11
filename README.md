# MO404462 Q1 完整 Lean 证明

对题面给出的 24 次多项式的根域，Dedekind ζ 函数在 $s=1/2$ 的零点恰为二阶。
也就是说，$\zeta_K(1/2)=\zeta'_K(1/2)=0$，且 $\zeta''_K(1/2)\ne 0$。[MathOverflow 原题](https://mathoverflow.net/questions/404462/double-zero-at-1-2-of-zeta-function-of-number-field) · [官方 Lean 题面](statement/mo-404462.lean)

[六个子问题与逐项证明](Q1Parts/README.md) · [从子问题合成官方原题](Q1Parts/Assemble.lean) · [编译与公理审计记录](Q1Parts/verification.log) · [两个可独立编译的算术证书](standalone/README.md)

`MO404462FLTQ1.lean` 给出原题的 `q1_native`，并证明每个满足原题理想级数条件的延拓在中心的解析阶都等于 2。
`q1-official-target-audit.log` 记录了直接使用官方题面时的 `OMA.solution` 与中心阶定理的公理审计。`q1-unramified-*.log` 记录了不分歧互反律路线在三个对象目录中的核验。

## 复编

安装 Git、Python、PowerShell 和 elan。将下列命令放在解压后的根目录执行。
Windows 建议把压缩包解压到短路径，源文件名可能较长。若计算机已经有同一提交的 formal-conjectures 和 Mathlib 缓存，可直接从第二段命令开始。

```powershell
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
git -C ../formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Push-Location ../formal-conjectures
lake exe cache get
Pop-Location
```

```powershell
python Build-FLT-Q1.py vendor/fermats-last-theorem ../formal-conjectures ../mo404462-flt-objects --git-tree provenance/FLT-tree
./Check-MO404462.ps1 -OfficialStatement ./statement/mo-404462.lean -Packages ../formal-conjectures/.lake/packages -FLTObjects ../mo404462-flt-objects
```

第一个命令校验固定提交、525 个上游文件的 Git blob，并将它们编译在题面固定的 Mathlib 上。附加 `--check-only` 可只做源码核对。随包附带的 `provenance/FLT-tree` 保存该固定提交及用于验证的 Git 目录树对象。第二个命令校验官方题面的 Git blob，以其实际类型重新编译项目，最后检查 `OMA.solution` 的公理依赖。官方题面文件自带待证占位；最终解答的公理审计应只列出 `propext`、`Classical.choice`、`Quot.sound`。

## 证明位置

- `MO404462FLTUpper.lean` 由真实 Hadamard–Euler 展开和原五阶证书，把中心阶限制为 0 或 2。
- `MO404462UnramifiedQ1.lean` 用有限素位不分歧、射线类互反与实位符号逼近，证明具体四次特征在主 idèle 上取值 1。
- `MO404462FLTHecke.lean` 用带指定根数的 Tate 函数方程得到中心消失。右半平面的平方分解延拓到中心，由此排除阶数 0。
- `MO404462FLTQ1.lean` 给出原题结论和每个延拓的精确解析阶。

Lean 为 4.33.1，Mathlib 固定在 `0df444a360eaa60ab8c11dca51a86af692955474`。
上游证明固定在 `anthropics/fermats-last-theorem` 的 `6e837e75355538c7f80bab5b956861e86c4eacc2`。源文件、许可证和归属说明位于 `vendor`。包内提供用于本地复编的多文件源码，Left to Solve 另有单文件提交规则。
