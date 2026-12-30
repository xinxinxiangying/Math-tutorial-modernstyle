# 第 3 章　Banach 空间与经典函数空间

> 泛函分析的具体内容来自一批可计算的 Banach 空间。本章系统讨论序列空间 \(\ell^p\)、\(c_0\)、\(c_{00}\) 与函数空间 \(C(K)\)、\(L^p\)，建立有界线性算子的算子范数与共轭算子，给出常见的对偶表示，并以 Arzelà–Ascoli 定理与紧算子收束。

## 3.1 序列空间

:::def 定义 3.1.1（\(\ell^p\)、\(c_0\) 与 \(c_{00}\)）
设 \(1\le p<\infty\)。记
\[
\ell^p:=\Bigl\{x=(x_n)_{n\ge1}\subseteq\mathbb K:\ \sum_{n=1}^\infty|x_n|^p<\infty\Bigr\},
\qquad
\lVert x\rVert_p:=\Bigl(\sum_{n=1}^\infty|x_n|^p\Bigr)^{1/p}.
\]
再记
\[
\ell^\infty:=\{x:\sup_n|x_n|<\infty\},\qquad
\lVert x\rVert_\infty:=\sup_n|x_n|,
\]
\[
c_0:=\{x\in\ell^\infty:\lim_{n\to\infty}x_n=0\},\qquad
c_{00}:=\{x:\text{仅有有限个}\ n\ \text{使}\ x_n\ne0\}.
\]
对 \(1\le p<\infty\)，有包含关系 \(c_{00}\subset\ell^p\subset c_0\subset\ell^\infty\)。
:::

:::prop 命题 3.1.2（\(\ell^p\) 是 Banach 空间）
对 \(1\le p\le\infty\)，\(\ell^p\) 在范数 \(\lVert\cdot\rVert_p\) 下是 Banach 空间。
:::

事实上，\(p=1\) 与 \(p=\infty\) 的三角不等式直接验证；\(1<p<\infty\) 时由 Hölder 与 Minkowski 不等式（离散情形）知 \(\ell^p\) 是赋范空间。

设 \(1\le p<\infty\)，\((x^{(k)})_{k\ge1}\) 是 \(\ell^p\) 中的 Cauchy 列。对每个固定的 \(n\)，\((x_n^{(k)})_k\) 是 \(\mathbb K\) 中的 Cauchy 列，故收敛于某 \(x_n\)。对每个 \(N\in\mathbb N\)，由有限和的三角不等式，
\[
\Bigl(\sum_{n=1}^N|x_n^{(k)}-x_n^{(m)}|^p\Bigr)^{1/p}\le\lVert x^{(k)}-x^{(m)}\rVert_p.
\]
令 \(m\to\infty\) 得
\[
\Bigl(\sum_{n=1}^N|x_n^{(k)}-x_n|^p\Bigr)^{1/p}\le\limsup_{m\to\infty}\lVert x^{(k)}-x^{(m)}\rVert_p.
\]
右端在 \(k\to\infty\) 时趋于 \(0\)，且与 \(N\) 无关；再令 \(N\to\infty\)，得 \(x^{(k)}-x\in\ell^p\)，从而 \(x\in\ell^p\) 且 \(\lVert x^{(k)}-x\rVert_p\to0\)。故 \(\ell^p\) 完备。

\(p=\infty\) 时，若 \((x^{(k)})\) 是上确界范数的 Cauchy 列，则每个坐标收敛于 \(x_n\)，且
\[
|x_n|\le|x_n-x_n^{(k)}|+|x_n^{(k)}|\le\lVert x-x^{(k)}\rVert_\infty+\sup_k\lVert x^{(k)}\rVert_\infty<\infty,
\]
故 \(x\in\ell^\infty\)；由 \(\lVert x-x^{(k)}\rVert_\infty\to0\) 得完备性。

:::prop 命题 3.1.3（序列空间的基本性质）
1. \(c_0\) 是 \(\ell^\infty\) 的闭线性子空间，因而在范数 \(\lVert\cdot\rVert_\infty\) 下是 Banach 空间。
2. \(c_{00}\) 在 \(c_0\) 中关于 \(\lVert\cdot\rVert_\infty\) 稠密，在 \(\ell^p\)（\(1\le p<\infty\)）中关于 \(\lVert\cdot\rVert_p\) 稠密，但 \(c_{00}\) 自身在这两个范数下都不完备。
3. \(c_{00}\) 含线性无关组 \(\{e_n:n\ge1\}\)，故 \(c_{00},c_0,\ell^p,\ell^\infty\) 都不是有限维空间。
4. 对 \(1\le p<q\le\infty\)，有严格包含 \(\ell^p\subsetneq\ell^q\)；而 \(\ell^p\subsetneq c_0\subsetneq\ell^\infty\) 对每个 \(1\le p<\infty\) 成立。
:::

事实上，1：若 \(x^{(k)}\in c_0\) 且 \(x^{(k)}\to x\) 在 \(\ell^\infty\) 中，则给定 \(\varepsilon>0\)，取 \(k\) 使 \(\lVert x-x^{(k)}\rVert_\infty<\varepsilon/2\)，再取 \(N\) 使 \(n>N\) 时 \(|x_n^{(k)}|<\varepsilon/2\)，于是 \(n>N\) 时 \(|x_n|<\varepsilon\)，故 \(x\in c_0\)。闭子空间完备。

2：对 \(x\in c_0\)，令 \(x^{(N)}=(x_1,\dots,x_N,0,\dots)\)，则 \(\lVert x-x^{(N)}\rVert_\infty=\sup_{n>N}|x_n|\to0\)。对 \(x\in\ell^p\)，同样有
\[
\lVert x-x^{(N)}\rVert_p^p=\sum_{n>N}|x_n|^p\to0.
\]
再证不完备：取几何尾序列 \(x^{(k)}=(2^{-1},2^{-2},\dots,2^{-k},0,\dots)\)。对每个 \(1\le p<\infty\)，当 \(l\ge k\) 时
\[
\lVert x^{(l)}-x^{(k)}\rVert_p^p=\sum_{n=k+1}^l2^{-np}\le\sum_{n>k}2^{-np}\to0,
\]
故 \((x^{(k)})\) 是 \(\ell^p\)-Cauchy 列；在 \(\ell^\infty\) 中同样 \(\lVert x^{(l)}-x^{(k)}\rVert_\infty=2^{-(k+1)}\to0\)。其逐点极限为 \(x=(2^{-n})\in\ell^p\cap c_0\)，但 \(x\notin c_{00}\)。因此 \(c_{00}\) 在 \(\ell^p\)（\(1\le p<\infty\)）与 \(\ell^\infty\) 范数下都不完备。

3：\(e_n=(\delta_{nm})_m\) 线性无关，因为任一非平凡有限线性组合在某个坐标上非零。

4：若 \(x\in\ell^p\)（\(p<\infty\)），则 \(x_n\to0\)，故 \(x\in c_0\)；若 \(p<q<\infty\)，设 \(\lVert x\rVert_p\le1\)，则 \(|x_n|^q=|x_n|^p|x_n|^{q-p}\le|x_n|^p\)，故 \(\sum|x_n|^q\le\sum|x_n|^p\)，从而 \(\ell^p\subseteq\ell^q\)。当 \(q=\infty\) 时取 \(x=1\)，则 \(x\in\ell^\infty\setminus\ell^p\)；当 \(p<q<\infty\) 时取 \(x_n=n^{-\alpha}\)，其中 \(1/q<\alpha\le1/p\)，则 \(\sum|x_n|^q=\sum n^{-\alpha q}<\infty\) 而 \(\sum|x_n|^p=\sum n^{-\alpha p}=\infty\)，故 \(x\in\ell^q\setminus\ell^p\)。又 \(1\in\ell^\infty\setminus c_0\)，且 \(x_n=n^{-1/p}\in c_0\setminus\ell^p\)。这些例子同时说明所给包含都是严格的。

:::ex 例 3.1.4（不完备的赋范空间）
1. \(c_{00}\) 配以上确界范数不完备，其完备化是 \(c_0\)；配以 \(\ell^p\) 范数（\(1\le p<\infty\)）不完备，其完备化是 \(\ell^p\)。
2. \([0,1]\) 上的多项式全体 \(\mathcal P\) 配上确界范数不完备：\(e^t\) 的 Taylor 多项式部分和一致收敛于 \(e^t\notin\mathcal P\)；其完备化是 \(C[0,1]\)。这里用了第五册的 Weierstrass 逼近定理。
3. 在 \(C[0,1]\) 上取 \(\lVert f\rVert_1=\int_0^1|f|\)，它不等价于上确界范数，\((C[0,1],\lVert\cdot\rVert_1)\) 也不完备；其完备化是 \(L^1[0,1]\)。此例只作对照，本册不证明其完备化结论。
:::

## 3.2 有界线性算子与算子范数

:::def 定义 3.2.1（有界线性算子与算子范数）
设 \(X,Y\) 是赋范空间，\(T:X\to Y\) 线性。若存在 \(C\ge0\) 使
\[
\lVert Tx\rVert\le C\lVert x\rVert\qquad(x\in X),
\]
称 \(T\) **有界**。记
\[
\lVert T\rVert:=\sup_{\lVert x\rVert\le1}\lVert Tx\rVert
=\sup_{x\ne0}\frac{\lVert Tx\rVert}{\lVert x\rVert}
=\sup_{\lVert x\rVert=1}\lVert Tx\rVert,
\]
称为**算子范数**。有界线性算子的全体记作 \(B(X,Y)\)；当 \(X=Y\) 时记作 \(B(X)\)。显然 \(\lVert Tx\rVert\le\lVert T\rVert\,\lVert x\rVert\)。
:::

:::thm 定理 3.2.2（有界性与空间 \(B(X,Y)\)）
设 \(X,Y\) 是赋范空间，\(T:X\to Y\) 线性。则以下等价：

1. \(T\) 在 \(0\) 处连续；
2. \(T\) 在 \(X\) 上连续；
3. \(T\) 有界；
4. \(T\) 是 Lipschitz 映射：存在 \(C\) 使 \(\lVert Tx-Ty\rVert\le C\lVert x-y\rVert\)。

此外，\(B(X,Y)\) 在算子范数下是赋范空间；若 \(Y\) 是 Banach 空间，则 \(B(X,Y)\) 是 Banach 空间。
:::

事实上，\(1\Rightarrow2\) 由线性映射的平移不变性：若 \(x_n\to x\)，则 \(x_n-x\to0\)，故 \(T(x_n-x)\to0\)；\(2\Rightarrow1\) 显然；\(1\Rightarrow3\)：由 \(T\) 在 \(0\) 连续，存在 \(\delta>0\) 使 \(\lVert x\rVert\le\delta\Rightarrow\lVert Tx\rVert\le1\)，于是 \(\lVert Tx\rVert\le\delta^{-1}\lVert x\rVert\)；\(3\Rightarrow4\Rightarrow2\) 直接。算子范数的等价表达式由齐次性得到。

\(B(X,Y)\) 是线性空间，算子范数满足三角不等式与齐次性，且 \(\lVert T\rVert=0\Rightarrow Tx=0\ \forall x\)。若 \(Y\) 完备，设 \((T_n)\) 是 \(B(X,Y)\) 中的 Cauchy 列。对每个 \(x\)，\(\lVert T_nx-T_mx\rVert\le\lVert T_n-T_m\rVert\lVert x\rVert\to0\)，故 \(Tx:=\lim_nT_nx\) 存在；\(T\) 线性。又 \(\lVert Tx\rVert\le\limsup_n\lVert T_n\rVert\lVert x\rVert\)，故 \(T\in B(X,Y)\)。给定 \(\varepsilon>0\)，取 \(N\) 使 \(n,m\ge N\) 时 \(\lVert T_n-T_m\rVert\le\varepsilon\)；令 \(m\to\infty\) 得 \(\lVert T_n-T\rVert\le\varepsilon\)，故 \(T_n\to T\)。

:::prop 命题 3.2.3（共轭算子）
设 \(X,Y\) 是赋范空间，\(T\in B(X,Y)\)。定义
\[
T^*:Y^*\to X^*,\qquad (T^*g)(x):=g(Tx)\qquad(g\in Y^*,\ x\in X).
\]
则 \(T^*\in B(Y^*,X^*)\)，且
\[
\lVert T^*\rVert=\lVert T\rVert,\qquad
(T_1+T_2)^*=T_1^*+T_2^*,\qquad
(\lambda T)^*=\lambda T^*,\qquad
(ST)^*=T^*S^*.
\]
其中 \(S\in B(Y,Z)\)，\(ST\in B(X,Z)\)；\(I_X^*=I_{X^*}\)。
:::

事实上，\(|(T^*g)(x)|=|g(Tx)|\le\lVert g\rVert\,\lVert T\rVert\,\lVert x\rVert\)，故 \(\lVert T^*\rVert\le\lVert T\rVert\)，且 \(T^*\) 线性有界。反过来，取 \(x\in X\)，若 \(Tx\ne0\)，由命题 2.1.5 取 \(g\in Y^*\) 使 \(\lVert g\rVert=1\) 且 \(g(Tx)=\lVert Tx\rVert\)；于是
\[
\lVert T^*g\rVert\ge\frac{|g(Tx)|}{\lVert x\rVert}=\frac{\lVert Tx\rVert}{\lVert x\rVert}.
\]
取上确界得 \(\lVert T^*\rVert\ge\lVert T\rVert\)，故等号成立。线性运算的等式逐点验证；例如
\[
(ST)^*g(x)=g(S(Tx))=(S^*g)(Tx)=T^*(S^*g)(x)=(T^*S^*g)(x).
\]

:::ex 例 3.2.4（算子范数的例子）
1. **乘法算子**：设 \(a\in\ell^\infty\)，在 \(\ell^p\)（\(1\le p\le\infty\)）上令 \(M_ax=(a_nx_n)\)。则 \(M_a\in B(\ell^p)\) 且 \(\lVert M_a\rVert=\lVert a\rVert_\infty\)。同样，在 \(c_0\) 上 \(M_a\) 有界，范数为 \(\lVert a\rVert_\infty\)。
2. **移位算子**：在 \(\ell^p\)（\(1\le p\le\infty\)）上令 \(R(x_1,x_2,\dots)=(0,x_1,x_2,\dots)\)。则 \(\lVert R\rVert=1\)，且 \(R\) 是到真闭子空间上的等距同构。
3. **Volterra 积分算子**：在 \(C[0,1]\) 上令 \((Vf)(x)=\int_0^x f(t)\,dt\)。则 \(V\in B(C[0,1])\) 且 \(\lVert V\rVert=1\)：由上确界范数的估计 \(|Vf(x)|\le\lVert f\rVert_\infty\) 得 \(\lVert V\rVert\le1\)，而 \(f\equiv1\) 时 \(\lVert Vf\rVert_\infty=1\)。
4. **坐标泛函**：在 \(\ell^p\) 上 \(\varphi_n(x)=x_n\) 是连续线性泛函，范数为 \(1\)。
:::

## 3.3 经典函数空间：\(C(K)\) 与 \(L^p\)

:::def 定义 3.3.1（\(C(K)\) 与 \(C_b(X)\)）
设 \(K\) 是紧 Hausdorff 空间。\(C(K)\) 表示 \(K\) 上连续 \(\mathbb K\)-值函数的全体，赋以上确界范数
\[
\lVert f\rVert_\infty:=\sup_{t\in K}|f(t)|.
\]
若 \(X\) 是一般拓扑空间，\(C_b(X)\) 表示 \(X\) 上有界连续函数的全体，仍赋以上确界范数。这里 \(\mathbb K=\mathbb R\) 或 \(\mathbb C\)。
:::

:::prop 命题 3.3.2（\(C(K)\) 的完备性）
设 \(K\) 是紧 Hausdorff 空间，则 \(C(K)\) 是 Banach 空间。当 \(K=[0,1]\) 时，\(C[0,1]\) 含多项式全体，故是无限维的。更一般地，无限紧度量空间上的 \(C(K)\) 也是无限维的。
:::

事实上，\(C(K)\) 是线性空间，上确界范数满足范数公理。设 \((f_n)\) 是 \(C(K)\) 中的 Cauchy 列。对每个 \(t\in K\)，\((f_n(t))\) 是 \(\mathbb K\) 中的 Cauchy 列，故收敛于某 \(f(t)\)。给定 \(\varepsilon>0\)，取 \(N\) 使 \(n,m\ge N\) 时 \(\lVert f_n-f_m\rVert_\infty\le\varepsilon\)；令 \(m\to\infty\) 得 \(|f_n(t)-f(t)|\le\varepsilon\) 对一切 \(t\) 成立，故 \(f_n\to f\) 一致。一致收敛保持连续性（第五册），故 \(f\in C(K)\)。因此完备。有限维情形之外，\(C[0,1]\) 包含所有多项式 \(1,t,t^2,\dots\)，它们线性无关，故无限维；对一般无限紧度量空间，可用 Urysohn 引理构造无穷多个线性无关函数，或参考拓扑学中的标准论证。

:::def 定义 3.3.3（\(L^p\) 空间）
设 \((\Omega,\mu)\) 是测度空间，\(1\le p<\infty\)。\(L^p(\Omega,\mu)\) 是使
\[
\lVert f\rVert_p:=\Bigl(\int_\Omega|f|^p\,d\mu\Bigr)^{1/p}<\infty
\]
的可测函数（模去几乎处处相等的函数）的全体。\(L^\infty(\Omega,\mu)\) 是本质有界可测函数（模去几乎处处相等）的全体，赋以本性上确界范数
\[
\lVert f\rVert_\infty:=\operatorname{ess\,sup}_{t\in\Omega}|f(t)|.
\]
本书采用的 \(L^p\) 构造与“几乎处处相等”的约定来自第五册。
:::

:::thm 定理 3.3.4（Hölder 与 Minkowski 不等式）
设 \(1\le p\le\infty\)，\(q\) 是 \(p\) 的共轭指数：\(1/p+1/q=1\)（约定 \(1/1+1/\infty=1\)）。若 \(f\in L^p\)，\(g\in L^q\)，则 \(fg\in L^1\) 且
\[
\lVert fg\rVert_1\le\lVert f\rVert_p\lVert g\rVert_q.
\]
又若 \(f,g\in L^p\)，则 \(f+g\in L^p\) 且
\[
\lVert f+g\rVert_p\le\lVert f\rVert_p+\lVert g\rVert_p.
\]
同样的不等式对 \(\ell^p\) 成立（取计数测度即可）。
:::

事实上，\(p=1,\infty\) 的情形直接验证。对 \(1<p<\infty\)，Young 不等式
\[
ab\le\frac{a^p}{p}+\frac{b^q}{q}\qquad(a,b\ge0)
\]
给出 Hölder 不等式：不妨设 \(\lVert f\rVert_p=\lVert g\rVert_q=1\)，则
\[
\int|fg|\le\frac1p\int|f|^p+\frac1q\int|g|^q=1.
\]
一般情形对 \(f/\lVert f\rVert_p\)、\(g/\lVert g\rVert_q\) 应用即可。Minkowski 不等式的标准证明是对 \(|f+g|^p\le|f||f+g|^{p-1}+|g||f+g|^{p-1}\) 用 Hölder；完整细节见第五册。作为交换测度的特例，\(\ell^p\) 的对应不等式也成立。

:::thm 定理 3.3.5（Riesz–Fischer 定理）
对 \(1\le p\le\infty\)，\(L^p(\Omega,\mu)\) 在范数 \(\lVert\cdot\rVert_p\) 下是 Banach 空间。
:::

证明引用第五册 Riesz–Fischer 定理，本册不重复其测度论细节；其要点是：取 Cauchy 列的子列使相邻差的范数不超过 \(2^{-k}\)，由单调收敛与控制收敛得到几乎处处收敛，再证明 \(L^p\) 收敛与完备性。以下直接使用这一结论。

## 3.4 对偶空间初步

:::thm 定理 3.4.1（\(\ell^p\) 与 \(c_0\) 的对偶）
设 \(1\le p<\infty\)，\(q\) 是共轭指数（\(p=1\) 时 \(q=\infty\)）。映射
\[
\Phi:\ell^q\longrightarrow(\ell^p)^*,\qquad
\Phi(y)(x):=\sum_{n=1}^\infty x_ny_n
\]
是等距同构。又映射
\[
\Psi:\ell^1\longrightarrow c_0^*,\qquad
\Psi(y)(x):=\sum_{n=1}^\infty x_ny_n
\]
也是等距同构。特别地，\((\ell^p)^*\cong\ell^q\)（\(1\le p<\infty\)），且 \(c_0^*\cong\ell^1\)。
:::

事实上，先设 \(1<p<\infty\)。对 \(y\in\ell^q\)，Hölder 不等式给出 \(|\Phi(y)(x)|\le\lVert x\rVert_p\lVert y\rVert_q\)，故 \(\lVert\Phi(y)\rVert\le\lVert y\rVert_q\)；取 \(x_n=|y_n|^{q-2}\overline{y_n}\) 的有限截断（符号约定使 \(x_ny_n=|y_n|^q\)）得等号，故 \(\Phi\) 是等距的。为证满射，取 \(\varphi\in(\ell^p)^*\) 并令 \(y_n:=\varphi(e_n)\)。对任意 \(N\)，取 \(x^{(N)}\) 满足 \(x^{(N)}_n=|y_n|^{q-2}\overline{y_n}\)（\(n\le N\)），其余为 \(0\)。则
\[
\sum_{n=1}^N|y_n|^q=\varphi(x^{(N)})\le\lVert\varphi\rVert\Bigl(\sum_{n=1}^N|y_n|^q\Bigr)^{1/p},
\]
故 \(\bigl(\sum_{n\le N}|y_n|^q\bigr)^{1/q}\le\lVert\varphi\rVert\)。令 \(N\to\infty\) 得 \(y\in\ell^q\) 且 \(\lVert y\rVert_q\le\lVert\varphi\rVert\)。对 \(x\in\ell^p\)，其截断 \(x^{(N)}\to x\) 于 \(\ell^p\)，故
\[
\varphi(x)=\lim_{N\to\infty}\varphi(x^{(N)})
=\lim_{N\to\infty}\sum_{n\le N}x_ny_n=\sum_{n=1}^\infty x_ny_n=\Phi(y)(x),
\]
故 \(\Phi\) 满射且保范。

\(p=1\)（\(q=\infty\)）的情形：由 Hölder 型估计得 \(\lVert\Phi(y)\rVert\le\lVert y\rVert_\infty\)。反之，给定 \(\varepsilon>0\)，取 \(n\) 使 \(|y_n|>\lVert y\rVert_\infty-\varepsilon\)（若 \(\lVert y\rVert_\infty=0\) 则显然），令 \(x=\overline{y_n}e_n/|y_n|\)，则 \(\lVert x\rVert_1=1\) 且 \(\Phi(y)(x)=|y_n|\)，故 \(\lVert\Phi(y)\rVert=\lVert y\rVert_\infty\)。满射的证明与上面相同，只是用 \(|y_n|\le\lVert\varphi\rVert\) 先得 \(y\in\ell^\infty\)，再由截断逼近得 \(\varphi=\Phi(y)\)。最后，\(c_0^*\cong\ell^1\)：对 \(y\in\ell^1\)，有 \(\lVert\Psi(y)\rVert\le\lVert y\rVert_1\)；取 \(x_n=\overline{y_n}/|y_n|\)（\(n\le N\)，\(y_n\ne0\)，否则取 \(0\)）得 \(\lVert\Psi(y)\rVert\ge\sum_{n\le N}|y_n|\)，故等号成立。若 \(\varphi\in c_0^*\)，令 \(y_n=\varphi(e_n)\)，取 \(x^{(N)}_n=\overline{y_n}/|y_n|\)（\(n\le N\)，\(y_n\ne0\)，否则取 \(0\)）得 \(\sum_{n\le N}|y_n|\le\lVert\varphi\rVert\)，故 \(y\in\ell^1\)；再由 \(c_{00}\) 在 \(c_0\) 中稠密得 \(\varphi=\Psi(y)\)。注意当 \(p=\infty\) 时，求和给出 \(\ell^1\hookrightarrow(\ell^\infty)^*\) 的等距嵌入，但它不是满射：由 Hahn–Banach 定理可构造 Banach 极限，得到不属于 \(\ell^1\) 的连续线性泛函。

当 \(1<p<\infty\) 时，标准基 \(e_n\) 在 \(\ell^p\) 中弱收敛于 \(0\)：对任意 \(\varphi=\Phi(y)\in(\ell^p)^*\)，\(\varphi(e_n)=y_n\to0\)（因 \(y\in\ell^q\)），但 \(\lVert e_n\rVert_p=1\)，故不依范数收敛。这个例子说明弱拓扑确实严格粗于范数拓扑。相反，在 \(\ell^1\) 中 \(e_n\) 不弱收敛于 \(0\)：取 \(y=(1,1,\dots)\in\ell^\infty=(\ell^1)^*\)，则 \(\Psi(y)(e_n)=1\) 不趋于 \(0\)。

:::thm 定理 3.4.2（\(L^p\) 的 Riesz 表示）
设 \((\Omega,\mu)\) 是 \(\sigma\)-有限测度空间，\(1\le p<\infty\)，\(q\) 是共轭指数。映射
\[
g\longmapsto\varphi_g,\qquad \varphi_g(f):=\int_\Omega fg\,d\mu
\]
是 \(L^q(\Omega,\mu)\to(L^p(\Omega,\mu))^*\) 的等距同构。
:::

本定理的证明使用 Radon–Nikodym 定理与 Hölder 不等式，属于测度论的较高结论，本册只陈述而不证明；我们只在 \(p=2\) 的 Hilbert 空间情形于第 4 章独立证明 Riesz 表示定理。当 \(p=\infty\) 时，\((L^\infty)^*\) 一般严格大于 \(L^1\)，故上述结论不覆盖 \(p=\infty\)。

:::thm 定理 3.4.3（\(C(K)\) 的 Riesz 表示）
设 \(K\) 是紧 Hausdorff 空间。则 \(C(K)^*\) 等距同构于 \(K\) 上正则复 Borel 测度（或实符号测度）的空间 \(M(K)\)，其范数为全变差范数，同构由
\[
f\longmapsto\int_K f\,d\mu
\]
给出。此即 Riesz–Markov–Kakutani 表示定理。
:::

本定理的证明需要 Borel 测度与正则性理论，超出本册范围，故只作陈述，不在后续证明中使用。它的意义是：\(C(K)\) 的对偶是测度空间，与 \(\ell^p\) 的对偶是序列空间形成对照。

:::def 定义 3.4.4（自反空间）
设 \(X\) 是赋范空间，定义自然嵌入
\[
J:X\to X^{**},\qquad J(x)(f):=f(x)\qquad(f\in X^*).
\]
由命题 2.1.5，\(\lVert Jx\rVert=\lVert x\rVert\)，故 \(J\) 是等距线性嵌入。若 \(J\) 是满射，称 \(X\) 为**自反空间**。由已证明的对偶表示（\(\ell^p\) 的初等情形与 Hilbert 空间的 Riesz 表示）可得：每个 Hilbert 空间自反，\(\ell^p\)（\(1<p<\infty\)）自反。\(L^p\)（\(1<p<\infty\)）的自反性依赖只作陈述的 \(L^p\) 对偶定理 3.4.2，本册不把它列为已证结论；而 \(\ell^1,\ell^\infty,c_0,L^1[0,1],C[0,1]\) 都不是自反的（证明略；本册不需要自反性的一般理论）。
:::

## 3.5 紧性：Arzelà–Ascoli 定理与紧算子

:::def 定义 3.5.1（等度连续与逐点有界）
设 \(K\) 是紧度量空间，\(\mathcal F\subseteq C(K)\)。称 \(\mathcal F\) **等度连续**，若对每个 \(x\in K\) 与 \(\varepsilon>0\)，存在 \(\delta>0\)，使 \(d(x,y)<\delta\) 时
\[
|f(y)-f(x)|<\varepsilon\qquad\text{对一切 }f\in\mathcal F.
\]
称 \(\mathcal F\) **逐点有界**，若对每个 \(x\in K\)，\(\sup_{f\in\mathcal F}|f(x)|<\infty\)。
:::

:::thm 定理 3.5.2（Arzelà–Ascoli 定理）
设 \(K\) 是紧度量空间，\(\mathcal F\subseteq C(K)\)。则 \(\mathcal F\) 相对紧（即其闭包在 \(C(K)\) 的上确界范数下紧），当且仅当 \(\mathcal F\) 等度连续且逐点有界。
:::

事实上，先证必要性。若 \(\overline{\mathcal F}\) 紧，则它全有界：对 \(\varepsilon>0\)，存在有限个 \(f_1,\dots,f_m\in C(K)\) 使每个 \(f\in\mathcal F\) 都满足 \(\lVert f-f_i\rVert_\infty<\varepsilon/3\) 对某个 \(i\)。每个 \(f_i\) 在紧度量空间 \(K\) 上一致连续，故存在 \(\delta>0\) 使 \(d(x,y)<\delta\) 时 \(|f_i(x)-f_i(y)|<\varepsilon/3\) 对所有 \(i\) 成立。于是对 \(f\in\mathcal F\)，
\[
|f(x)-f(y)|\le|f(x)-f_i(x)|+|f_i(x)-f_i(y)|+|f_i(y)-f(y)|<\varepsilon.
\]
故 \(\mathcal F\) 等度连续。逐点有界由紧性（或全有界性）直接得到。

再证充分性。只需证明 \(\mathcal F\) 中任意序列 \((f_n)\) 都有在 \(C(K)\) 中收敛的子列。因 \(K\) 紧度量，\(K\) 可分，取可数稠密集 \(D=\{x_j\}\)。对每个固定 \(x_j\)，数集 \(\{f_n(x_j)\}\) 有界，于是用对角线法可取到子列（仍记作 \(f_n\)）使 \(f_n(x_j)\) 对每个 \(j\) 收敛。下证该子列在 \(C(K)\) 中为 Cauchy 列。给定 \(\varepsilon>0\)，由等度连续性及 \(K\) 的紧性（对每点取局部 \(\delta_x\)，再用有限覆盖），存在与 \(x,y\) 无关的 \(\delta>0\)，使 \(d(x,y)<\delta\) 时 \(|f_n(x)-f_n(y)|<\varepsilon/3\) 对一切 \(n\) 成立。\(K\) 紧，故存在有限个 \(x_{j_1},\dots,x_{j_r}\) 使 \(K=\bigcup_{l=1}^rB(x_{j_l},\delta)\)。因 \(f_n(x_{j_l})\) 对每个 \(l\) 收敛，可取 \(N\) 使 \(n,m\ge N\) 时
\[
|f_n(x_{j_l})-f_m(x_{j_l})|<\varepsilon/3\qquad(l=1,\dots,r).
\]
任取 \(x\in K\)，选 \(l\) 使 \(d(x,x_{j_l})<\delta\)，则 \(n,m\ge N\) 时
\[
|f_n(x)-f_m(x)|
\le|f_n(x)-f_n(x_{j_l})|+|f_n(x_{j_l})-f_m(x_{j_l})|+|f_m(x_{j_l})-f_m(x)|
<\varepsilon.
\]
故 \((f_n)\) 在 \(C(K)\) 中为 Cauchy 列，由命题 3.3.2 收敛。因此 \(\mathcal F\) 中任意序列有收敛子列，\(\overline{\mathcal F}\) 在度量空间中序列紧，从而紧。

:::def 定义 3.5.3（紧算子）
设 \(X,Y\) 是赋范空间，\(T\in B(X,Y)\)。若 \(T\) 把 \(X\) 的闭单位球映为 \(Y\) 中的相对紧集（即其闭包紧），称 \(T\) 为**紧算子**。等价地，对每个有界集 \(B\subseteq X\)，\(T(B)\) 相对紧；对 Banach 空间，这等价于：每个有界序列 \((x_n)\) 都有子列使 \((Tx_{n_k})\) 收敛。记 \(X\to Y\) 的紧算子全体为 \(K(X,Y)\)，并记 \(K(X):=K(X,X)\)。
:::

:::prop 命题 3.5.4（紧算子的理想性质）
1. \(K(X,Y)\) 是 \(B(X,Y)\) 的线性子空间；当 \(Y\) 是 Banach 空间时，它还是 \(B(X,Y)\) 的闭子空间。
2. 若 \(T\in K(X,Y)\)，\(S\in B(Y,Z)\)，\(R\in B(W,X)\)，则 \(ST\in K(X,Z)\)，\(TR\in K(W,Y)\)。因此当 \(X\) 是 Banach 空间时，\(K(X)\) 是 \(B(X)\) 的闭双边理想。
3. 有限秩算子（像为有限维的算子）是紧算子。
:::

事实上，1 的线性性：若 \(S,T\) 紧，则对单位球中的序列 \((x_n)\)，有子列使 \(Sx_{n_k}\) 收敛；再用紧性取子列使 \(Tx_{n_{k_l}}\) 收敛，于是 \((S+T)x_{n_{k_l}}\) 收敛。闭性：若 \(T_n\in K(X,Y)\)，\(T_n\to T\)，对单位球 \(B_X\) 及 \(\varepsilon>0\)，取 \(n\) 使 \(\lVert T-T_n\rVert<\varepsilon/3\)。因 \(\overline{T_n(B_X)}\) 紧，可用有限个半径为 \(\varepsilon/3\) 的球覆盖它；于是 \(T(B_X)\) 可被有限个半径为 \(2\varepsilon/3\) 的球覆盖，故 \(\overline{T(B_X)}\) 全有界。\(Y\) Banach，故其闭包紧。

2：连续线性映射把相对紧集映为相对紧集；\(R\) 把有界集映为有界集，故 \(TR\) 紧。3：若 \(T\) 的值域为有限维，则 \(T(B_X)\) 是该有限维空间中的有界集，由 Heine–Borel 定理其闭包紧。

:::thm 定理 3.5.5（有限维判别）
设 \(X\) 是赋范空间。恒等算子 \(I_X\) 紧，当且仅当 \(\dim X<\infty\)。
:::

事实上，若 \(\dim X<\infty\)，由 Heine–Borel 定理闭单位球紧，故 \(I_X\) 紧。若 \(\dim X=\infty\)，由 Riesz 引理（推论 1.3.5 的证明中已构造）存在单位向量列 \((x_n)\) 使 \(\lVert x_n-x_m\rVert\ge1/2\)（\(n\ne m\)）；于是 \(I_X(x_n)=x_n\) 无收敛子列，故 \(I_X\) 不紧。

:::ex 例 3.5.6（两个紧算子）
1. **Volterra 算子**：\(V:C[0,1]\to C[0,1]\)，\((Vf)(x)=\int_0^x f(t)\,dt\)。它紧：\(\lVert f\rVert_\infty\le1\) 时 \(\lVert Vf\rVert_\infty\le1\)，且
\[
|(Vf)(x)-(Vf)(y)|=\Bigl|\int_x^y f(t)\,dt\Bigr|\le|x-y|,
\]
故 \(\{Vf:\lVert f\rVert_\infty\le1\}\) 等度连续且逐点有界，由 Arzelà–Ascoli 定理相对紧。
2. **对角算子**：在 \(\ell^p\)（\(1\le p\le\infty\)）上令 \(D_\lambda x=(\lambda_nx_n)\)，其中 \(\lambda\in\ell^\infty\)。则 \(D_\lambda\) 紧当且仅当 \(\lambda_n\to0\)。若 \(\lambda_n\to0\)，\(D_\lambda\) 是有限秩截断 \(D_N\)（前 \(N\) 个坐标）的算子范数极限：\(\lVert D_\lambda-D_N\rVert=\sup_{n>N}|\lambda_n|\to0\)。反之若 \(|\lambda_{n_k}|\ge\varepsilon>0\)，则单位向量 \(e_{n_k}\) 的像 \(\lambda_{n_k}e_{n_k}\) 两两距离 \(\ge\varepsilon\)（在 \(\ell^p\) 范数下），无收敛子列，故 \(D_\lambda\) 不紧。
:::

## 本章要点

- \(\ell^p\)（\(1\le p\le\infty\)）与 \(c_0\) 是 Banach 空间；\(c_{00}\) 在 \(c_0\) 与 \(\ell^p\) 中稠密但不完备；\(\ell^p\subsetneq\ell^q\)（\(p<q\)），且 \(\ell^p\subsetneq c_0\subsetneq\ell^\infty\)。这些空间都含无穷线性无关组，因而都不是有限维的。
- \(B(X,Y)\) 在算子范数下是赋范空间，当 \(Y\) 完备时是 Banach 空间；\(T^*:Y^*\to X^*\) 满足 \(\lVert T^*\rVert=\lVert T\rVert\) 及 \((ST)^*=T^*S^*\)。
- \(C(K)\) 与 \(L^p\) 都是 Banach 空间；\(L^p\) 的完备性由第五册 Riesz–Fischer 定理提供。Hölder 与 Minkowski 不等式给出 \(L^p\) 的对偶配对估计。
- \((\ell^p)^*\cong\ell^q\)（\(1\le p<\infty\)）、\(c_0^*\cong\ell^1\) 有初等证明；\(L^p\) 的对偶（\(1\le p<\infty\)）与 \(C(K)\) 的对偶只作 Riesz 表示陈述。\(\ell^p\)（\(1<p<\infty\)）与 Hilbert 空间自反。
- Arzelà–Ascoli 定理：\(C(K)\) 中相对紧等价于等度连续加逐点有界。紧算子是闭双边理想，有限秩算子紧；\(\ell^p\) 上的对角算子 \(D_\lambda\) 紧当且仅当 \(\lambda_n\to0\)，Volterra 算子紧。
