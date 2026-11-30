# 低次布尔函数能否写成两个 bent 函数之和？

设 n 为正偶数。Tokareva 提出的问题是，每个代数次数至多为 n/2 的 n 变量布尔函数，能否写成两个定义在同一空间上的 bent 函数之和？这里的和是逐点异或。在本文约定下，bent 函数的所有未归一化 Walsh 系数的绝对值均为 2^(n/2)。

| 维数 | 结论 | 论文 | 数学证明 | Lean 源码 |
| --- | --- | --- | --- | --- |
| 8 | 四次函数 x₆x₇(x₀x₁+x₂x₃+x₄x₅) 不能作此分解 | [PDF](constructive-8/paper.pdf) · [TeX](constructive-8/paper.tex) | [证明](constructive-8/proof.md) | [Proof.lean](constructive-8/Proof.lean) |
| 12 | 一个含十六个函数的族中至少有一个不能分解。若全都可分解，总重量应是 16 的倍数，实际为 1400 | [PDF](nonconstructive-12/paper.pdf) · [TeX](nonconstructive-12/paper.tex) | [证明](nonconstructive-12/proof.md) | [Proof.lean](nonconstructive-12/Proof.lean) |

两项结果各自否定原全称命题。十二变量的计数证明没有选出具体的反例函数。研究使用 [PSF](https://github.com/28-xc/psf-framework)。本仓库记录这两份证明，不主张结果的发表优先权。

## 用 Lean 检查

安装 Git 和 Elan 后，在仓库根目录执行：

~~~sh
lake exe cache get
lake env lean constructive-8/Proof.lean
lake env lean nonconstructive-12/Proof.lean
~~~

工具链固定为 Lean 4.19.0。两个文件应分别通过编译，输出最终定理及其公理依赖。最终定理的短名分别为 p4b0c61a83e_refutation 和 p9e7ad6d2fa_target。排版源码使用 XeLaTeX 和 ctex 的 Windows 字体配置。

## 问题出处

- N. Tokareva, *On the number of bent functions from iterative constructions: lower bounds and hypotheses* (2011), Hypothesis 1. [DOI](https://doi.org/10.3934/amc.2011.5.609)
- C. Carlet, *Open Problems on Binary Bent Functions* (2014), Open Problem 2, p. 210. [DOI](https://doi.org/10.1007/978-3-319-10683-0_10)

## 许可

署名 28-xc。两个 Proof.lean 文件和构建配置采用 [MIT](LICENSE)。论文（PDF、LaTeX）、证明文字与本说明采用 [CC BY 4.0](LICENSE-CC-BY-4.0.txt)。Lean 与 mathlib 使用其各自的许可。
