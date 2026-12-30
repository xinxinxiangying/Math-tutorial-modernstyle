# 第 5 章　谱论初步

> 谱论研究一个算子或 Banach 代数元素“不可逆”的程度的集合。本章先建立 Banach 代数的基本词法：预解式、谱、谱半径；再说明全纯函数演算如何把标量解析函数作用于代数元素；最后讨论紧算子谱的特殊性质与 Fredholm 二择一。

## 5.1 Banach 代数、谱与预解式

本章的 Banach 代数均指复含幺 Banach 代数：一个复代数 \(A\)，带有范数 \(\lVert\cdot\rVert\)，使 \(A\) 完备、\(\lVert ab\rVert\le\lVert a\rVert\lVert b\rVert\)、\(1\ne0\) 且（可重新赋范使）\(\lVert1\rVert=1\)。\(A\) 不必交换；若 \(ab=ba\) 对一切 \(a,b\) 成立，称为交换 Banach 代数。

:::def 定义 5.1.1（Banach 代数）
称满足下列条件的复代数 \(A\) 为 **Banach 代数**：\(A\) 关于范数完备；\(\lVert ab\rVert\le\lVert a\rVert\lVert b\rVert\) 对一切 \(a,b\in A\)；存在单位元 \(1\) 使 \(1\ne0\)、\(\lVert1\rVert=1\) 且 \(1a=a1=a\)。若乘法交换，称 \(A\) 为交换 Banach 代数。称 \(a\in A\) **可逆**，若存在 \(a^{-1}\in A\) 使 \(aa^{-1}=a^{-1}a=1\)；记可逆元全体为 \(G(A)\)。
:::

典型例子：对 Banach 空间 \(X\)，\(B(X)\) 是 Banach 代数（算子范数、复合乘法）；对紧 Hausdorff 空间 \(K\)，\(C(K)\) 关于逐点乘法与上确界范数是交换 Banach 代数；\(\ell^1(\mathbb Z)\) 关于卷积
\[
(a*b)_n:=\sum_{k\in\mathbb Z}a_kb_{n-k}
\]
是交换 Banach 代数。

:::prop 命题 5.1.2（Neumann 级数与可逆元群）
设 \(A\) 是 Banach 代数。

1. 若 \(\lVert a\rVert<1\)，则 \(1-a\) 可逆，且
\[
(1-a)^{-1}=\sum_{n=0}^\infty a^n,\qquad
\lVert(1-a)^{-1}\rVert\le\frac1{1-\lVert a\rVert}.
\]
2. \(G(A)\) 是 \(A\) 的开集；求逆映射 \(x\mapsto x^{-1}\) 在 \(G(A)\) 上连续。
:::

事实上，1：级数 \(\sum_{n\ge0}a^n\) 在范数下绝对收敛（\(\lVert a^n\rVert\le\lVert a\rVert^n\)），由完备性收敛于某 \(s\in A\)。因为
\[
(1-a)\sum_{n=0}^Na^n=1-a^{N+1},\qquad
\Bigl(\sum_{n=0}^Na^n\Bigr)(1-a)=1-a^{N+1},
\]
令 \(N\to\infty\)（\(a^{N+1}\to0\)）得 \((1-a)s=s(1-a)=1\)，故 \(s=(1-a)^{-1}\)；范数估计由几何级数得到。

2：若 \(x\in G(A)\) 且 \(\lVert h\rVert<\lVert x^{-1}\rVert^{-1}\)，则
\[
x+h=x(1+x^{-1}h),
\]
而 \(\lVert x^{-1}h\rVert<1\)，故由 1 知 \(x+h\) 可逆。所以 \(G(A)\) 开。连续性也可由 Neumann 级数：当 \(\lVert h\rVert\) 小时
\[
(x+h)^{-1}=(1+x^{-1}h)^{-1}x^{-1},\qquad
(1+u)^{-1}-1=-u(1+u)^{-1},
\]
故 \(\lVert(x+h)^{-1}-x^{-1}\rVert\to0\) 当 \(h\to0\)。

:::def 定义 5.1.3（谱、预解集与预解式）
设 \(A\) 是 Banach 代数，\(a\in A\)。定义 \(a\) 的**谱**与**预解集**分别为
\[
\sigma(a):=\{\lambda\in\mathbb C:\lambda1-a\notin G(A)\},\qquad
\rho(a):=\mathbb C\setminus\sigma(a).
\]
对 \(\lambda\in\rho(a)\)，称 \(R(\lambda,a):=(\lambda1-a)^{-1}\) 为 \(a\) 的**预解式**；在不引起混淆时简记 \(R(\lambda)\)。谱半径定义为
\[
r(a):=\sup_{\lambda\in\sigma(a)}|\lambda|.
\]
:::

:::prop 命题 5.1.4（谱的基本性质）
设 \(A\) 是 Banach 代数，\(a\in A\)。则：

1. \(\rho(a)\) 是开集，\(\sigma(a)\) 是紧集；
2. 若 \(|\lambda|>\lVert a\rVert\)，则 \(\lambda\in\rho(a)\)，且
\[
R(\lambda)=\sum_{n=0}^\infty\lambda^{-n-1}a^n,
\qquad
\lVert R(\lambda)\rVert\le\frac1{|\lambda|-\lVert a\rVert}.
\]
3. 预解式 \(R(\lambda)\) 在 \(\rho(a)\) 上解析（Banach 值解析）；具体地，对 \(\mu\in\rho(a)\)，当 \(|\lambda-\mu|<\lVert R(\mu)\rVert^{-1}\) 时
\[
R(\lambda)=\sum_{n=0}^\infty(-1)^n(\lambda-\mu)^nR(\mu)^{n+1}.
\]
:::

事实上，1：由命题 5.1.2(2)，映射 \(\lambda\mapsto\lambda1-a\) 连续且 \(\rho(a)\) 是 \(G(A)\) 的原像，故为开集；其补集 \(\sigma(a)\) 闭。2：若 \(|\lambda|>\lVert a\rVert\)，则 \(\lVert\lambda^{-1}a\rVert<1\)，于是
\[
\lambda1-a=\lambda(1-\lambda^{-1}a),
\]
由命题 5.1.2(1) 可逆，且
\[
R(\lambda)=\lambda^{-1}(1-\lambda^{-1}a)^{-1}
=\sum_{n=0}^\infty\lambda^{-n-1}a^n,
\]
取范数估计即得。再由 \(|\lambda|>\lVert a\rVert\) 时 \(\lVert R(\lambda)\rVert\to0\)，谱包含于闭圆盘 \(\{\lambda:|\lambda|\le\lVert a\rVert\}\)，从而是紧集。3：写 \(S:=R(\mu)\)；由
\[
\lambda1-a=(\mu1-a)\bigl(1+(\lambda-\mu)S\bigr)
\]
及 \(\lVert(\lambda-\mu)S\rVert<1\)，用 Neumann 级数展开 \(\bigl(1+(\lambda-\mu)S\bigr)^{-1}\) 即得所给级数，故 \(R\) 在 \(\mu\) 的邻域内为幂级数，因而解析。

:::thm 定理 5.1.5（谱非空）
设 \(A\) 是 Banach 代数，\(a\in A\)。则 \(\sigma(a)\ne\varnothing\)；因此 \(r(a)=\max_{\lambda\in\sigma(a)}|\lambda|\) 有定义且 \(r(a)\le\lVert a\rVert\)。
:::

事实上，若 \(\sigma(a)=\varnothing\)，则由命题 5.1.4(3)，\(R(\lambda)\) 在整个 \(\mathbb C\) 上解析（整函数）；又由命题 5.1.4(2)，当 \(|\lambda|\to\infty\) 时 \(\lVert R(\lambda)\rVert\to0\)，故 \(R\) 有界。由 Liouville 定理（第五册），\(R\) 为常值函数；但 \(R(\lambda)\to0\) 迫使该常数为 \(0\)，而 \(R(\lambda)\) 是可逆元，不可能为 \(0\)，矛盾。故 \(\sigma(a)\ne\varnothing\)。由 \(\sigma(a)\subseteq\{\lambda:|\lambda|\le\lVert a\rVert\}\) 即得其余结论。

:::thm 定理 5.1.6（谱半径公式）
设 \(A\) 是 Banach 代数，\(a\in A\)。则
\[
r(a)=\lim_{n\to\infty}\lVert a^n\rVert^{1/n}
=\inf_{n\ge1}\lVert a^n\rVert^{1/n}.
\]
:::

证明思路：由次可乘性 \(\lVert a^{n+m}\rVert\le\lVert a^n\rVert\lVert a^m\rVert\)，Fekete 型论证给出极限存在且等于下确界（把 \(n\) 除以某个固定的 \(m\) 作带余除法）。为识别该极限为 \(r(a)\)，在 \(|\lambda|>\lVert a\rVert\) 时使用预解式的 Laurent 展开 \(R(\lambda)=\sum_{n\ge0}a^n\lambda^{-n-1}\)，并注意 \(R\) 在 \(\rho(a)\) 上解析、在 \(\sigma(a)\) 上至少有一个奇点；结合 Cauchy–Hadamard 公式（或对连续线性泛函应用标量 Cauchy–Hadamard 公式）即得极限等于最大谱模。严格证明属于 Banach 代数一般理论，本册只给上述路线，不把公式作为后续论证的前提。

## 5.2 预解式恒等式与谱映射

:::prop 命题 5.2.1（预解式恒等式）
设 \(a\in A\)，\(\lambda,\mu\in\rho(a)\)。则
\[
R(\lambda)-R(\mu)=(\mu-\lambda)R(\lambda)R(\mu).
\]
并且 \(R(\lambda)R(\mu)=R(\mu)R(\lambda)\)。
:::

事实上，
\[
R(\lambda)-R(\mu)=R(\lambda)\bigl[(\mu1-a)-(\lambda1-a)\bigr]R(\mu)
=(\mu-\lambda)R(\lambda)R(\mu),
\]
这里用了 \(R(\lambda)(\lambda1-a)=1=(\mu1-a)R(\mu)\) 以及 \(\lambda1-a\) 与 \(\mu1-a\) 可交换。两个预解式都是同一元素 \(a\) 的有理函数，故可交换：它们是可交换元素 \(\lambda1-a\) 与 \(\mu1-a\) 的逆元。

:::thm 定理 5.2.2（多项式谱映射）
设 \(a\in A\)，\(p\in\mathbb C[z]\)。则
\[
\sigma(p(a))=p(\sigma(a)).
\]
:::

事实上，若 \(p(z)-\mu=c\prod_{j=1}^n(z-\lambda_j)\) 是非常值多项式的分解（\(\lambda_j\in\mathbb C\)），则
\[
p(a)-\mu1=c\prod_{j=1}^n(a-\lambda_j1).
\]
这些因子都是 \(a\) 的多项式，因而两两交换。交换环中的一个乘积可逆当且仅当每个因子可逆；故
\[
\mu\notin\sigma(p(a))
\iff \text{每个 }a-\lambda_j1\text{ 可逆}
\iff \lambda_j\notin\sigma(a)\ (j=1,\dots,n)
\iff \mu\notin p(\sigma(a)).
\]
因此 \(\sigma(p(a))=p(\sigma(a))\)。常值多项式 \(p\equiv c\) 时，\(p(a)=c1\)，\(\sigma(c1)=\{c\}\)，结论也成立（直接由 \(\lambda1-c1=(\lambda-c)1\) 可逆当且仅当 \(\lambda\ne c\)）。

:::prop 命题 5.2.3（自伴算子与酉算子的谱）
设 \(H\) 是复 Hilbert 空间。

1. 若 \(A\in B(H)\) 自伴，则 \(\sigma(A)\subseteq\mathbb R\)，并且
\[
r(A)=\lVert A\rVert=\max_{\lambda\in\sigma(A)}|\lambda|.
\]
2. 若 \(U\in B(H)\) 是酉算子，则 \(\sigma(U)\subseteq\{\lambda\in\mathbb C:|\lambda|=1\}\)。
:::

事实上，1：先证谱为实。设 \(\lambda=\alpha+i\beta\)，\(\beta\ne0\)。对 \(x\in H\)，因 \(\langle(\alpha I-A)x,x\rangle\in\mathbb R\)，展开得
\[
\lVert(\lambda I-A)x\rVert^2
=\lVert(\alpha I-A)x\rVert^2+\beta^2\lVert x\rVert^2
\ge\beta^2\lVert x\rVert^2.
\]
故 \(\lambda I-A\) 单射且像闭；又
\[
(\operatorname{im}(\lambda I-A))^\perp
=\ker((\lambda I-A)^*)=\ker(\bar\lambda I-A),
\]
而 \(\bar\lambda\) 也非实，同一估计说明 \(\ker(\bar\lambda I-A)=\{0\}\)，故像稠密，于是 \(\lambda I-A\) 是双射且逆有界，即 \(\lambda\in\rho(A)\)。因此 \(\sigma(A)\subseteq\mathbb R\)。

由引理 4.5.2，\(M:=\lVert A\rVert=\sup_{\lVert x\rVert=1}|\langle Ax,x\rangle|\)。取单位向量 \(x_n\) 使 \(\langle Ax_n,x_n\rangle\to\lambda\) 且 \(\lambda\in\{M,-M\}\)（必要时取子列；若 \(A=0\) 则 \(\lambda=0\)）。则
\[
\lVert(A-\lambda I)x_n\rVert^2
=\lVert Ax_n\rVert^2-2\lambda\langle Ax_n,x_n\rangle+\lambda^2
\le2M^2-2\lambda\langle Ax_n,x_n\rangle\to0.
\]
若 \(\lambda\in\rho(A)\)，则 \(x_n=(A-\lambda I)^{-1}(A-\lambda I)x_n\) 将推出 \(\lVert x_n\rVert\to0\)，矛盾。故 \(\lambda\in\sigma(A)\)，从而 \(r(A)\ge|\lambda|=M=\lVert A\rVert\)；结合 \(r(A)\le\lVert A\rVert\) 得等号。

2：酉算子 \(U\) 满足 \(\lVert Ux\rVert=\lVert x\rVert\)，故 \(\lVert U\rVert=1\)。若 \(|\lambda|<1\)，则
\[
\lambda I-U=-U(1-\lambda U^{-1})
\]
且 \(\lVert\lambda U^{-1}\rVert=|\lambda|<1\)，由 Neumann 级数知右边两个因子均可逆，故 \(\lambda\notin\sigma(U)\)。若 \(|\lambda|>1\)，则 \(\lambda I-U=\lambda(1-\lambda^{-1}U)\)，而 \(\lVert\lambda^{-1}U\rVert<1\)，同理可逆。因此 \(\sigma(U)\subseteq\{|\lambda|=1\}\)。

:::ex 例 5.2.4（谱的计算）
1. 在交换 Banach 代数 \(C(K)\) 中，对 \(f\in C(K)\)，
\[
\sigma(f)=\{f(t):t\in K\}.
\]
因为 \(\lambda1-f\) 可逆当且仅当函数 \(\lambda-f\) 在 \(K\) 上处处非零（其逆为 \(1/(\lambda-f)\)）。于是 \(r(f)=\lVert f\rVert_\infty\)，与谱半径公式一致。
2. 在 \(\ell^p\)（\(1\le p\le\infty\)）上考虑对角算子 \(D_\lambda e_n=\lambda_ne_n\)（\(\lambda\in\ell^\infty\)）。则
\[
\sigma(D_\lambda)=\overline{\{\lambda_n:n\ge1\}}.
\]
证明：若 \(\mu\notin\overline{\{\lambda_n\}}\)，则 \(\inf_n|\mu-\lambda_n|>0\)，对角算子 \((\mu-D_\lambda)^{-1}\) 存在且有界，故 \(\mu\notin\sigma(D_\lambda)\)；反之若 \(\mu=\lambda_n\)，则 \(e_n\) 是特征向量，故不可逆；若 \(\mu\) 是聚点但不等于任何 \(\lambda_n\)，取子列 \(\lambda_{n_k}\to\mu\)，则 \(\lVert(\mu-D_\lambda)e_{n_k}\rVert=|\mu-\lambda_{n_k}|\to0\)，故 \(\mu I-D_\lambda\) 不可能有有界逆。
3. 若 \(a^m=0\)（\(m\ge1\)），则 \(\sigma(a)=\{0\}\)。事实上对 \(\lambda\ne0\)，\(\lambda1-a\) 可逆，逆为 \(\lambda^{-1}\sum_{k=0}^{m-1}(\lambda^{-1}a)^k\)。
:::

## 5.3 紧算子的谱性质

:::thm 定理 5.3.1（Fredholm 二择一）
设 \(X\) 是 Banach 空间，\(T\in K(X)\)。则：

1. \(\dim\ker(I-T)<\infty\)；
2. \(\operatorname{im}(I-T)\) 是 \(X\) 中的闭子空间；
3. \(\dim X/\operatorname{im}(I-T)=\dim\ker(I-T)<\infty\)；
4. \(I-T\) 是满射当且仅当它是单射。

也就是说，对任意 \(y\in X\)，方程 \(x-Tx=y\) 要么对每个 \(y\) 都有解，要么齐次方程 \(x-Tx=0\) 有非零解；在第一种情形解在模去核后唯一。
:::

证明思路：1：若 \(\dim\ker(I-T)=\infty\)，在核中取单位向量列，使每项到前面向量张成空间的距离不小于 \(1/2\)（Riesz 引理）。在核上 \(Tx=x\)，故 \(T\) 把上述有界序列的像取为无收敛子列的序列，与 \(T\) 紧矛盾。2、3：先对 \(T\) 的共轭 \(T^*\) 证明相应的有限维核与闭值域结论（Schauder 定理说明 \(T^*\) 也紧），再利用
\[
(\operatorname{im}(I-T))^\perp=\ker(I-T^*)
\]
即可把闭值域与余维陈述化归；像的闭性本身可由“若 \(y_n=(I-T)x_n\) 收敛且 \(\operatorname{dist}(x_n,\ker(I-T))\) 有界，则取子列”的标准紧性论证得到。4：由 3，若 \(I-T\) 满射则其余维为 \(0\)，故核为 \(0\)，即单射；反之若单射则核为 \(0\)，由 3 余维为 \(0\)，再由 2 得满射。这是 Riesz–Schauder 定理的标准证明框架；闭性等细节从略，本册只在说明 5.3.2 的证明思路时条件地引用本定理，不把它当作后续完整论证的前提。

:::thm 定理 5.3.2（紧算子的谱）
设 \(X\) 是无限维 Banach 空间，\(T\in K(X)\)。则：

1. \(0\in\sigma(T)\)；\(\sigma(T)\) 至多可数，并且非零谱集由 \(T\) 的特征值组成；
2. 每个非零特征值 \(\lambda\) 的特征子空间 \(\ker(\lambda I-T)\) 有限维；
3. 非零特征值只能以 \(0\) 为聚点；换言之，对每个 \(\varepsilon>0\)，集合 \(\{\lambda\in\sigma(T):|\lambda|\ge\varepsilon\}\) 有限。
:::

证明思路：以下在定理 5.3.1 的陈述成立的前提下作条件推导（两者在本册都不构成后续完整论证的前提）。设 \(\lambda\ne0\)。若 \(\lambda\notin\sigma(T)\)，则 \(T-\lambda I\) 可逆，不存在特征值问题。若 \(\lambda\in\sigma(T)\)，则 \(T/\lambda\) 仍紧，而 \(I-T/\lambda\) 不可逆；由定理 5.3.1 的 4，它必不是单射，故存在 \(x\ne0\) 使 \(Tx=\lambda x\)。因此非零谱点都是特征值。特征子空间有限维由 5.3.1 的 1（用于 \(T/\lambda\)）得到。若有一列互异特征值 \(\lambda_n\) 满足 \(|\lambda_n|\ge\varepsilon>0\)，记 \(E_n:=\ker(\lambda_nI-T)\)、\(F_{n-1}:=\operatorname{span}\{E_1,\dots,E_{n-1}\}\)（取其中一个单位向量作基即可）。因特征值互异，\(E_n\cap F_{n-1}=\{0\}\)。对闭子空间 \(F_{n-1}\) 与有限维子空间 \(F_{n-1}+E_n\) 应用 Riesz 引理，选取单位向量 \(x_n\in F_{n-1}+E_n\) 使 \(\operatorname{dist}(x_n,F_{n-1})\ge1/2\)；注意 \(x_n\) 不必是特征向量。写 \(x_n=f_n+e_n\)（\(f_n\in F_{n-1},e_n\in E_n\)），则 \((T-\lambda_nI)x_n=(T-\lambda_nI)f_n\in F_{n-1}\)，且对 \(m<n\)，\(Tx_m=\lambda_mx_m\in F_{n-1}\)。于是对 \(n>m\)，
\[
Tx_n-Tx_m=\lambda_n x_n+\bigl((T-\lambda_nI)x_n-Tx_m\bigr),
\]
其中括号内的向量属于 \(F_{n-1}\)，故 \(\lVert Tx_n-Tx_m\rVert\ge|\lambda_n|\operatorname{dist}(x_n,F_{n-1})\ge\varepsilon/2\)，与 \(T\) 的紧性（有界序列的像有收敛子列）矛盾。故只有有限多个特征值满足 \(|\lambda|\ge\varepsilon\)，由此 \(\sigma(T)\) 至多可数且非零聚点只能是 \(0\)。最后，若 \(T\) 可逆，则 \(I=T^{-1}T\) 紧，与定理 3.5.5（无限维空间中恒等算子不紧）矛盾，故 \(0\in\sigma(T)\)。

:::ex 例 5.3.3（Volterra 算子与对角算子的谱）
1. 设 \(V:C[0,1]\to C[0,1]\) 是 Volterra 算子 \((Vf)(x)=\int_0^xf(t)\,dt\)。由例 3.5.6，\(V\) 紧。下面直接计算其谱。设 \(\lambda\ne0\)，并令 \(h:=Vf\)。则 \(h\in C^1[0,1]\)、\(h(0)=0\)、\(h'=f\)，原方程 \(\lambda f-Vf=g\) 等价于
\[
\lambda h'(x)-h(x)=g(x),\qquad h(0)=0.
\]
这是 \(h\) 的一阶线性初值问题；右端 \(g\in C[0,1]\) 连续，故它有唯一解 \(h\in C^1[0,1]\)（例如用积分因子 \(e^{-x/\lambda}\)）。令 \(f:=h'\in C[0,1]\)，则 \(Vf=h\) 且 \(\lambda f-Vf=g\)。因此 \(\lambda I-V:C[0,1]\to C[0,1]\) 是连续线性双射（其逆由上述唯一性给出），由有界逆定理（推论 2.3.2）其逆有界。故 \(\lambda\notin\sigma(V)\)。另一方面 \(0\in\sigma(V)\)：若 \(Vf=1\) 则 \(f=V'=0\)，从而 \(Vf=0\ne1\)，故 \(V\) 非满射。因此
\[
\sigma(V)=\{0\},
\]
且 \(V\) 没有非零特征值（若有 \(Vf=\lambda f\)，\(\lambda\ne0\)，则 \((\lambda I-V)f=0\)，由 \(\lambda I-V\) 的单射性得 \(f=0\)）。
2. 取 \(\lambda_n\to0\)，在 \(\ell^p\) 上令 \(D_\lambda e_n=\lambda_ne_n\)。由例 3.5.6，\(D_\lambda\) 紧；其谱由例 5.2.4 为
\[
\sigma(D_\lambda)=\{0\}\cup\{\lambda_n:n\ge1\}.
\]
这与定理 5.3.2 一致：非零特征值就是非零的 \(\lambda_n\)，而且只有 \(0\) 可能是聚点。
:::

## 5.4 函数演算选读

:::thm 定理 5.4.1（全纯函数演算）
设 \(A\) 是 Banach 代数，\(a\in A\)。设 \(U\subseteq\mathbb C\) 是包含 \(\sigma(a)\) 的开集，\(f:U\to\mathbb C\) 全纯。取完全位于 \(U\) 内的有限条正向 Jordan 曲线 \(\Gamma\)，使 \(\sigma(a)\) 在其内部且绕数为 \(1\)，而 \(U\) 的外点的绕数为 \(0\)。定义
\[
f(a):=\frac1{2\pi i}\int_\Gamma f(\lambda)R(\lambda,a)\,d\lambda,
\]
其中积分按 Banach 值连续函数的 Riemann 积分理解。则 \(f(a)\) 与 \(\Gamma\) 的选取无关，并且：

1. \(f\mapsto f(a)\) 是线性的，且 \(1(a)=1\)、\(z(a)=a\)（\(z(\lambda)=\lambda\)）；
2. 若 \(f,g\) 在同一 \(U\) 上全纯，则 \((fg)(a)=f(a)g(a)\)；
3. **谱映射定理**：\(\sigma(f(a))=f(\sigma(a))\)；
4. 若 \(f_n\to f\) 在 \(\sigma(a)\) 的某个邻域上一致收敛（各 \(f_n\) 全纯），则 \(f_n(a)\to f(a)\)。
:::

证明思路：由预解式恒等式 5.2.1 及 Cauchy 积分定理，积分与 \(\Gamma\) 的微小变形无关；在有两条围道时用 \(R(\lambda)R(\mu)\) 的可交换性把二重积分化成标量 Cauchy 积分。线性与乘积性也由 Cauchy 积分公式及预解式恒等式得到。谱映射定理的证明要点是：对 \(\mu\notin f(\sigma(a))\)，函数 \((\lambda\mapsto(f(\lambda)-\mu)^{-1})\) 在 \(\sigma(a)\) 附近全纯，其函数演算给出 \((f(a)-\mu1)^{-1}\)。反之，设 \(\mu=f(\lambda_0)\)（\(\lambda_0\in\sigma(a)\)）。若 \(f-\mu\) 在 \(\sigma(a)\) 的某邻域恒为零，则 \(f(a)=\mu1\)，当然不可逆。否则 \(f-\mu\) 在 \(\sigma(a)\) 附近只有有限多个零点 \(\lambda_1,\dots,\lambda_m\)（包括 \(\lambda_0\)），可分解
\[
f(z)-\mu=\prod_{j=1}^m(z-\lambda_j)^{k_j}g(z),
\]
其中 \(g\) 在 \(\sigma(a)\) 的某邻域全纯且不为零。于是 \(g(a)\) 可逆（\(1/g\) 在包含 \(\sigma(a)\) 的某开集上全纯并给出其逆），而某个 \(\lambda_j\in\sigma(a)\) 使 \(a-\lambda_jI\) 不可逆。由于这些因子彼此可交换，乘积 \(f(a)-\mu1\) 不可逆。完整技术细节属于 Banach 代数函数演算的标准内容，本册只作选读，不在后续使用这些性质。

:::ex 例 5.4.2（指数函数）
对任意 \(a\in A\)，级数
\[
e^a:=\sum_{n=0}^\infty\frac{a^n}{n!}
\]
在范数下绝对收敛，故定义良好。由乘积性（当 \(ab=ba\) 时 \(e^{a+b}=e^ae^b\)），\(e^a\) 可逆且 \((e^a)^{-1}=e^{-a}\)。若 \(H\) 是 Hilbert 空间且 \(A\in B(H)\) 自伴，则
\[
(e^{itA})^*=e^{-itA},
\]
故 \(e^{itA}\) 是酉算子（\(t\in\mathbb R\)）。这说明函数演算把标量指数函数的性质转移到算子指数上。此例仅依赖幂级数的绝对收敛与伴随算子的连续性，不依赖定理 5.4.1 的谱映射部分。
:::

## 本章要点

- Banach 代数是带次可乘完备范数的复含幺代数。\(\lVert a\rVert<1\) 时 \(1-a\) 可逆（Neumann 级数）；可逆元群是开集，求逆连续。
- 对 \(a\in A\)，预解集 \(\rho(a)\) 开、谱 \(\sigma(a)\) 是紧集且含于闭圆盘 \(\{\lambda:|\lambda|\le\lVert a\rVert\}\)；\(\sigma(a)\ne\varnothing\)（Liouville 定理）。预解式 \(R(\lambda)\) 在 \(\rho(a)\) 上解析，并满足预解式恒等式。
- 谱半径公式（证明思路）：\(r(a)=\lim_n\lVert a^n\rVert^{1/n}=\inf_n\lVert a^n\rVert^{1/n}\)。
- 多项式谱映射：\(\sigma(p(a))=p(\sigma(a))\)。自伴算子的谱为实且 \(r(A)=\lVert A\rVert\)；酉算子的谱在单位圆上。\(C(K)\) 中 \(\sigma(f)=f(K)\)；对角算子的谱是系数集合的闭包。
- 紧算子的 Fredholm 二择一（只给证明思路）：\(I-T\) 的核有限维、像闭、余维等于核维数，且满射等价于单射。无限维 Banach 空间上紧算子的谱由 \(0\) 与至多可数的非零特征值组成，非零特征值有限重且聚于 \(0\)；Volterra 算子的谱为 \(\{0\}\)。
- 全纯函数演算（选读）把围绕谱的全纯函数作用于 Banach 代数元素，给出代数同态与谱映射；指数级数 \(e^a\) 给出酉群 \(e^{itA}\)（\(A\) 自伴）的例子。
