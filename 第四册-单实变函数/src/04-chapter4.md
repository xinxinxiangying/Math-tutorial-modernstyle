# 第 4 章　一致收敛、等度连续与逼近

> 逐点收敛只对每个固定的自变量起作用，不能保证连续性、有界性或可导性在极限中保持。一致收敛以同一个误差界控制整个定义域，成为交换极限与连续、求和、求导的正确语言。本章还讨论 Arzelà–Ascoli 紧性定理与 Weierstrass 多项式逼近。

## 4.1 函数列与一致收敛

:::def 定义 4.1.1（逐点收敛、一致收敛与上确界范数）
设 \(D\subseteq\mathbb R\) 非空，\(f_n,f:D\to\mathbb R\)。

1. 若对每个 \(x\in D\) 都有 \(f_n(x)\to f(x)\)，称 \(f_n\) **逐点收敛**于 \(f\)。
2. 若对任意 \(\varepsilon>0\)，存在 \(N\)，使
   \[
   n\ge N\Longrightarrow |f_n(x)-f(x)|<\varepsilon\qquad\text{对一切 }x\in D,
   \]
   则称 \(f_n\) **一致收敛**于 \(f\)，记作 \(f_n\rightrightarrows f\)。
3. 对有界函数 \(g:D\to\mathbb R\)，令
   \[
   \|g\|_D:=\sup_{x\in D}|g(x)|.
   \]
   称其为 \(g\) 在 \(D\) 上的**上确界范数**。对一般实值函数仍可把右端理解为 \([0,+\infty]\) 中的上确界。于是 \(f_n\rightrightarrows f\) 当且仅当 \(\|f_n-f\|_D\to0\)。
:::

:::prop 命题 4.1.2（一致收敛的基本性质）
若 \(f_n\rightrightarrows f\) 于 \(D\)，则 \(f_n\) 逐点收敛于 \(f\)。若每个 \(f_n\) 在 \(D\) 上有界，则 \(f\) 也在 \(D\) 上有界；特别地，若 \(D=[a,b]\) 且每个 \(f_n\) 连续，则一致极限 \(f\) 有界。
:::

事实上，一致收敛的定义中取定 \(x\) 即得逐点收敛。设有界性部分：取 \(\varepsilon=1\)，由一致收敛得 \(N\)，使 \(n\ge N\) 时 \(\|f_n-f\|_D<1\)。取一个这样的 \(n\)，并设 \(|f_n(x)|\le M_n\)，则对一切 \(x\in D\)，
\[
|f(x)|\le |f(x)-f_n(x)|+|f_n(x)|<1+M_n.
\]
故 \(f\) 有界。

:::thm 定理 4.1.3（一致收敛的 Cauchy 准则）
设 \(f_n:D\to\mathbb R\)。则存在 \(f:D\to\mathbb R\) 使 \(f_n\rightrightarrows f\)，当且仅当对任意 \(\varepsilon>0\)，存在 \(N\)，使得
\[
m,n\ge N\Longrightarrow \sup_{x\in D}|f_m(x)-f_n(x)|\le\varepsilon.
\]
:::

事实上，若 \(f_n\rightrightarrows f\)，取 \(N\) 使 \(n\ge N\) 时 \(\|f_n-f\|_D<\varepsilon/2\)，则 \(m,n\ge N\) 时
\[
|f_m(x)-f_n(x)|\le |f_m(x)-f(x)|+|f_n(x)-f(x)|<\varepsilon
\]
对一切 \(x\) 成立，故得上确界估计。反之，设“一致 Cauchy”条件成立。对每个 \(x\in D\)，\((f_n(x))\) 是实 Cauchy 列，由定理 1.2.4 收敛；定义 \(f(x):=\lim_{n\to\infty}f_n(x)\)。对 \(\varepsilon>0\)，取 \(N\) 使 \(m,n\ge N\) 时 \(\sup_D|f_m-f_n|\le\varepsilon/2\)。固定 \(n\ge N\) 与 \(x\in D\)，令 \(m\to\infty\) 得 \(|f_n(x)-f(x)|\le\varepsilon/2<\varepsilon\)。于是 \(n\ge N\) 时对一切 \(x\) 成立，故 \(f_n\rightrightarrows f\)。

:::thm 定理 4.1.4（一致极限保持连续性）
设 \(f_n:D\to\mathbb R\) 都在 \(D\) 上连续，且 \(f_n\rightrightarrows f\)。则 \(f\) 在 \(D\) 上连续。
:::

事实上，任取 \(a\in D\) 与 \(\varepsilon>0\)。由一致收敛，取 \(N\) 使 \(n\ge N\) 时 \(\|f_n-f\|_D<\varepsilon/3\)。取一个这样的 \(n\)。由 \(f_n\) 在 \(a\) 连续，存在 \(\delta>0\)，使 \(x\in D\) 且 \(|x-a|<\delta\) 时 \(|f_n(x)-f_n(a)|<\varepsilon/3\)。于是对这样的 \(x\)，
\[
|f(x)-f(a)|
\le |f(x)-f_n(x)|+|f_n(x)-f_n(a)|+|f_n(a)-f(a)|
<\frac\varepsilon3+\frac\varepsilon3+\frac\varepsilon3=\varepsilon.
\]
故 \(f\) 在 \(a\) 连续；由 \(a\) 任意，结论成立。

:::ex 例 4.1.5
1. 在 \([0,1]\) 上，\(f_n(x)=x^n\) 逐点收敛于
   \[
   f(x)=\begin{cases}0,&0\le x<1,\\ 1,&x=1.\end{cases}
   \]
   但收敛不一致：若一致，则由定理 4.1.4，\(f\) 应连续，而 \(f\) 在 \(1\) 不连续。
2. 对 \(0<r<1\)，\(f_n(x)=x^n\) 在 \([0,r]\) 上一致收敛于 \(0\)，因为 \(\sup_{[0,r]}|x^n|=r^n\to0\)。在 \([0,1)\) 上，对每个 \(n\) 有 \(\sup_{[0,1)}x^n=1\)，故不一致收敛。
3. 在 \(\mathbb R\) 上，\(g_n(x)=x/n\) 逐点收敛于 \(0\)，但 \(\|g_n\|_{\mathbb R}=+\infty\)，故不一致收敛；在任意有界区间上则一致收敛。
:::

## 4.2 函数项级数与 Weierstrass M-判别法

:::def 定义 4.2.1（函数项级数）
设 \(f_n:D\to\mathbb R\)。称形式和 \(\sum_{n=1}^\infty f_n\) 为 \(D\) 上的**函数项级数**，其第 \(N\) 个部分和为
\[
S_N(x):=\sum_{n=1}^N f_n(x).
\]
若对每个 \(x\in D\)，数项级数 \(\sum f_n(x)\) 收敛，则称函数项级数逐点收敛，并把 \(x\mapsto\sum_{n=1}^\infty f_n(x)\) 称为和函数。若部分和函数列 \(S_N\) 在 \(D\) 上一致收敛，则称该函数项级数在 \(D\) 上**一致收敛**。若 \(\sum_{n=1}^\infty |f_n(x)|\) 对每个 \(x\) 收敛，则称其**绝对收敛**。
:::

:::thm 定理 4.2.2（Weierstrass M-判别法）
设 \(f_n:D\to\mathbb R\)，\(M_n\ge0\)，并且
\[
|f_n(x)|\le M_n\qquad(x\in D,\ n\ge1),\qquad \sum_{n=1}^\infty M_n<\infty.
\]
则 \(\sum_{n=1}^\infty f_n(x)\) 对每个 \(x\in D\) 绝对收敛，并且 \(\sum_{n=1}^\infty f_n\) 在 \(D\) 上一致收敛。
:::

事实上，对固定 \(x\)，正项部分和 \(\sum_{n=1}^N|f_n(x)|\le\sum_{n=1}^N M_n\le\sum_{n=1}^\infty M_n\) 单调有界，由单调有界定理收敛，故绝对收敛。对一致收敛，任取 \(\varepsilon>0\)。数项级数 \(\sum M_n\) 的部分和是 Cauchy 列，故可取 \(N\)，使 \(m>n\ge N\) 时
\[
\sum_{k=n+1}^m M_k<\varepsilon.
\]
于是对一切 \(x\in D\)，
\[
\left|\sum_{k=n+1}^m f_k(x)\right|\le\sum_{k=n+1}^m M_k<\varepsilon.
\]
这说明部分和函数列在 \(D\) 上一致 Cauchy，由定理 4.1.3 一致收敛。

:::cor 推论 4.2.3（M-判别法与连续性）
设每个 \(f_n:D\to\mathbb R\) 连续，且存在 \(M_n\ge0\) 使 \(|f_n(x)|\le M_n\) 于 \(D\) 上且 \(\sum M_n<\infty\)。则和函数
\[
f(x):=\sum_{n=1}^\infty f_n(x)
\]
在 \(D\) 上连续。
:::

事实上，由 M-判别法，部分和 \(S_N=\sum_{n=1}^N f_n\) 一致收敛于 \(f\)；每个 \(S_N\) 是有限个连续函数之和，故连续。由定理 4.1.4，极限 \(f\) 连续。

## 4.3 一致收敛与求导

:::thm 定理 4.3.1（可导性的极限定理）
设 \(I=(a,b)\) 是有界开区间，\(f_n:I\to\mathbb R\) 在 \(I\) 上可导，\(g:I\to\mathbb R\)。假设
\[
f_n'\rightrightarrows g\quad\text{于 }I,
\]
并且存在 \(x_0\in I\)，使数列 \(f_n(x_0)\) 收敛。则存在 \(f:I\to\mathbb R\)，使 \(f_n\rightrightarrows f\) 于 \(I\)，\(f\) 在 \(I\) 上可导，并且 \(f'=g\)。
:::

事实上，记 \(L:=b-a\)。对 \(\varepsilon>0\)，取 \(N_1\) 使 \(n,m\ge N_1\) 时
\[
\sup_{x\in I}|f_n'(x)-f_m'(x)|<\frac{\varepsilon}{2(L+1)},
\]
并取 \(N_2\) 使 \(m,n\ge N_2\) 时 \(|f_n(x_0)-f_m(x_0)|<\varepsilon/2\)。令 \(N:=\max\{N_1,N_2\}\)。对 \(n,m\ge N\) 与 \(x\in I\)，在 \(x_0\) 和 \(x\) 之间对 \(f_n-f_m\) 用中值定理，得某 \(\xi\) 介于两者之间，使
\[
|f_n(x)-f_m(x)|
\le |f_n(x_0)-f_m(x_0)|+|f_n'(\xi)-f_m'(\xi)|\,|x-x_0|
<\frac\varepsilon2+\frac{\varepsilon}{2(L+1)}L<\varepsilon.
\]
故 \((f_n)\) 在 \(I\) 上一致 Cauchy，由定理 4.1.3 一致收敛于某个 \(f\)。

下面确定 \(f'\)。固定 \(x\in I\) 与 \(\varepsilon>0\)。由于 \(f_n'\rightrightarrows g\) 且一致收敛的导数序列是逐项的 Cauchy 列，可由一致 Cauchy 条件取 \(N\)，使 \(m,n\ge N\) 时 \(\sup_I|f_m'-f_n'|<\varepsilon/3\)。再取 \(n\ge N\)，使 \(|f_n'(x)-g(x)|<\varepsilon/3\)。对任意 \(h\ne0\) 且 \(x+h\in I\)，记
\[
D_h u(x):=\frac{u(x+h)-u(x)}h.
\]
对 \(m\ge N\)，在 \(x\) 与 \(x+h\) 之间对 \(f_m-f_n\) 用中值定理，得
\[
|D_h f_m(x)-D_h f_n(x)|\le\sup_{t\in I}|f_m'(t)-f_n'(t)|<\frac\varepsilon3.
\]
令 \(m\to\infty\)（逐点收敛），得 \(|D_h f(x)-D_h f_n(x)|\le\varepsilon/3\)。又 \(f_n\) 在 \(x\) 可导，取 \(\delta>0\)，使 \(0<|h|<\delta\) 且 \(x+h\in I\) 时
\[
|D_h f_n(x)-f_n'(x)|<\frac\varepsilon3.
\]
于是
\[
|D_h f(x)-g(x)|
\le |D_h f(x)-D_h f_n(x)|+|D_h f_n(x)-f_n'(x)|+|f_n'(x)-g(x)|
<\varepsilon.
\]
由 \(h\to0\) 的任意性，\(f'(x)=g(x)\)。

:::cor 推论 4.3.2（逐项求导）
设 \(I=(a,b)\) 有界，\(f_n:I\to\mathbb R\) 在 \(I\) 上可导。若存在 \(x_0\in I\) 使 \(\sum_{n=1}^\infty f_n(x_0)\) 收敛，并且 \(\sum_{n=1}^\infty f_n'\) 在 \(I\) 上一致收敛，则 \(\sum_{n=1}^\infty f_n\) 在 \(I\) 上一致收敛于某个可导函数 \(F\)，且
\[
F'(x)=\sum_{n=1}^\infty f_n'(x)\qquad(x\in I).
\]
:::

事实上，令 \(S_N=\sum_{n=1}^N f_n\)。则 \(S_N\) 在 \(I\) 上可导，\(S_N'=\sum_{n=1}^N f_n'\) 一致收敛于所给和函数，且 \(S_N(x_0)\) 收敛。对 \(S_N\) 应用定理 4.3.1，即得 \(S_N\rightrightarrows F\) 且 \(F'=\lim_N S_N'\)。

:::ex 例 4.3.3（一致收敛不足以保证逐项求导）
在 \([0,1]\) 上令 \(f_n(x)=x^n/n\)。由于 \(\|f_n\|_{[0,1]}=1/n\to0\)，\(f_n\rightrightarrows0\)；但 \(f_n'(x)=x^{n-1}\)，其逐点极限在 \(0\le x<1\) 为 \(0\)、在 \(x=1\) 为 \(1\)，并不一致收敛，且在 \(x=1\) 处与零函数的导数不符。故不能由 \(f_n\) 的一致收敛推出 \(f_n'\) 一致收敛，更不能推出逐项求导；这里 \(f_n'\) 不一致收敛，恰好不满足定理 4.3.1 的条件。
:::

## 4.4 等度连续与 Arzelà–Ascoli 定理

:::def 定义 4.4.1（一致有界与等度连续）
设 \(\mathcal F\subseteq C([a,b])\)，其中 \(C([a,b])\) 表示 \([a,b]\) 上全体连续实函数。

1. 若存在 \(M>0\)，使 \(|f(x)|\le M\) 对一切 \(f\in\mathcal F\)、\(x\in[a,b]\) 成立，则称 \(\mathcal F\) **一致有界**。
2. 若对任意 \(\varepsilon>0\)，存在 \(\delta>0\)，使
   \[
   f\in\mathcal F,\quad x,y\in[a,b],\quad |x-y|<\delta
   \quad\Longrightarrow\quad |f(x)-f(y)|<\varepsilon,
   \]
   则称 \(\mathcal F\) **等度连续**。这里的 \(\delta\) 只依赖于 \(\varepsilon\)，不对 \(f\in\mathcal F\) 或 \(x,y\) 分别选取。
:::

:::lem 引理 4.4.2（区间上的有限网）
对任意 \(\delta>0\)，存在有限个有理数 \(q_1,\ldots,q_m\in[a,b]\)，使对每个 \(x\in[a,b]\)，存在 \(j\) 满足 \(|x-q_j|<\delta\)。
:::

事实上，先证存在有限个点（不必是有理数）组成这样的网。若不存在，则递归选取点列为：任取 \(x_1\in[a,b]\)；已有 \(x_1,\ldots,x_{n-1}\) 不能覆盖 \([a,b]\) 时，取 \(x_n\in[a,b]\) 使 \(|x_n-x_j|\ge\delta\) 对一切 \(j<n\) 成立。于是 \((x_n)\) 有界，由 Bolzano–Weierstrass 定理有收敛子列，从而是 Cauchy 列；但任意两个不同项的距离都不小于 \(\delta\)，与 Cauchy 性矛盾。故有限网存在。再对每个网点用有理数的稠密性（第一册 3.4.4），取 \(q_j\in\mathbb Q\cap[a,b]\) 使 \(|x_j-q_j|<\delta/2\)；于是每个 \(x\) 到某个 \(q_j\) 的距离小于 \(3\delta/2\)，把 \(\delta\) 预先换成 \(2\delta/3\) 即得结论。

:::thm 定理 4.4.3（Arzelà–Ascoli 定理）
设 \(\mathcal F\subseteq C([a,b])\)。则 \(\mathcal F\) 中的每个函数列都有在 \([a,b]\) 上一致收敛的子列，当且仅当 \(\mathcal F\) 一致有界且等度连续。
:::

事实上，先证充分性。设 \((f_n)\) 是 \(\mathcal F\) 中的函数列。把 \(\mathbb Q\cap[a,b]\) 排成一列 \(r_1,r_2,\ldots\)。由一致有界，\((f_n(r_1))\) 是有界实数列，由定理 1.2.3 可取子列 \(f^{(1)}_k\) 在 \(r_1\) 收敛。再对 \(f^{(1)}_k(r_2)\) 用 Bolzano–Weierstrass，取子列 \(f^{(2)}_k\)，它在 \(r_2\) 也收敛。如此继续，得到第 \(j\) 次抽取的子列 \(f^{(j)}_k\) 在 \(r_1,\ldots,r_j\) 都收敛。取对角线子列 \(g_k:=f^{(k)}_k\)。由于每个 \(f^{(k)}\) 是前一个的子列，\((g_k)\) 是原序列的子列；对每个固定 \(r_j\)，当 \(k\ge j\) 时 \(g_k\) 属于在第 \(j\) 步取出的子列 \(f^{(j)}\)，故 \(g_k(r_j)\) 收敛。

现在证明 \((g_k)\) 在 \([a,b]\) 上一致 Cauchy。任取 \(\varepsilon>0\)。由等度连续性，取 \(\delta>0\)，使对一切 \(g_k\) 及 \(|x-y|<\delta\) 有 \(|g_k(x)-g_k(y)|<\varepsilon/3\)。由引理 4.4.2，取有限个 \(q_1,\ldots,q_m\in\mathbb Q\cap[a,b]\)，使每个 \(x\) 都与某个 \(q_j\) 相距小于 \(\delta\)。对每个 \(j\)，\((g_k(q_j))\) 收敛，故存在 \(K_j\)，使 \(k,l\ge K_j\) 时 \(|g_k(q_j)-g_l(q_j)|<\varepsilon/3\)。取 \(K:=\max_j K_j\)。对任意 \(x\in[a,b]\)，取 \(q_j\) 使 \(|x-q_j|<\delta\)；当 \(k,l\ge K\) 时，
\[
|g_k(x)-g_l(x)|
\le |g_k(x)-g_k(q_j)|+|g_k(q_j)-g_l(q_j)|+|g_l(q_j)-g_l(x)|
<\varepsilon.
\]
故 \((g_k)\) 一致 Cauchy，由定理 4.1.3 一致收敛到某个函数；由定理 4.1.4，该极限连续。

再证必要性。若 \(\mathcal F\) 不一致有界，则对每个 \(n\)，存在 \(f_n\in\mathcal F\) 与 \(x_n\in[a,b]\) 使 \(|f_n(x_n)|>n\)。若其中能取出在 \([a,b]\) 上一致收敛的子列 \(f_{n_k}\to f\)，则取 \(k\) 充分大，使 \(\sup_{[a,b]}|f_{n_k}-f|<1\)；又 \(f\) 有界，设 \(|f|\le M\)，于是 \(\sup_{[a,b]}|f_{n_k}|\le M+1\)，即该子列一致有界。但 \(|f_{n_k}(x_{n_k})|>n_k\to\infty\)，矛盾。故不存在一致收敛子列。

若 \(\mathcal F\) 不等度连续，则存在 \(\varepsilon_0>0\)，使对每个 \(n\) 都有 \(f_n\in\mathcal F\) 与 \(x_n,y_n\in[a,b]\)，满足
\[
|x_n-y_n|<\frac1n,\qquad |f_n(x_n)-f_n(y_n)|\ge\varepsilon_0.
\]
取子列使 \(x_{n_k}\to x\in[a,b]\)（定理 1.2.3）；则
\[
|y_{n_k}-x|\le |y_{n_k}-x_{n_k}|+|x_{n_k}-x|\to0,
\]
故 \(y_{n_k}\to x\)。若还能取出子列 \(f_{n_{k_j}}\to f\) 一致收敛，则由定理 4.1.4，\(f\) 连续。于是对充分大的 \(j\)，
\[
|f_{n_{k_j}}(x_{n_{k_j}})-f_{n_{k_j}}(y_{n_{k_j}})|
\le |f_{n_{k_j}}(x_{n_{k_j}})-f(x_{n_{k_j}})|
+|f(x_{n_{k_j}})-f(y_{n_{k_j}})|
+|f(y_{n_{k_j}})-f_{n_{k_j}}(y_{n_{k_j}})|
<\varepsilon_0,
\]
这里前、后两项由一致收敛控制，中间项由 \(f\) 在 \(x\) 连续及 \(x_{n_{k_j}},y_{n_{k_j}}\to x\) 控制。这与它不小于 \(\varepsilon_0\) 矛盾。

:::ex 例 4.4.4（一致有界但不等度连续的例子）
在 \([0,1]\) 上取 \(f_n(x)=x^n\)。这个函数族一致有界（\(|f_n(x)|\le1\)），但不等度连续：任取 \(\delta\in(0,1)\)，令 \(x=1-\delta/2\)，则 \(|x-1|<\delta\) 而 \(x^n\to0\)，故对充分大的 \(n\) 有 \(|x^n-1|\ge1/2\)，这违背了取 \(\varepsilon=1/2\) 时的等度连续性。并且它没有在 \([0,1]\) 上一致收敛的子列：若有，其极限必连续，但任何子列仍逐点收敛于例 4.1.5 中的不连续函数，矛盾。故等度连续的条件不能省略。
:::

## 4.5 Weierstrass 逼近与 Stone–Weierstrass 定理

:::thm 定理 4.5.1（Weierstrass 逼近定理）
设 \(f\in C([a,b])\)。对任意 \(\varepsilon>0\)，存在实系数多项式 \(P\)，使
\[
\sup_{x\in[a,b]}|f(x)-P(x)|<\varepsilon.
\]
:::

事实上，先设 \([a,b]=[0,1]\)（一般区间由仿射变换 \(x=a+(b-a)t\) 化归）。\(f\) 在 \([0,1]\) 上连续，故由 Heine–Cantor 定理一致连续。记 \(M:=\max_{[0,1]}|f|\)；若 \(M=0\) 则 \(f=0\) 已为多项式。任取 \(\varepsilon>0\)，由一致连续取 \(\delta>0\)，使 \(|u-v|<\delta\) 时 \(|f(u)-f(v)|<\varepsilon/2\)。对 \(n\ge1\)，定义 Bernstein 多项式
\[
B_n(x):=\sum_{k=0}^n f\left(\frac kn\right)\binom nk x^k(1-x)^{n-k}.
\]
由二项式定理及恒等式 \(k\binom nk=n\binom{n-1}{k-1}\)、\(k(k-1)\binom nk=n(n-1)\binom{n-2}{k-2}\)，有
\[
\sum_{k=0}^n\binom nk x^k(1-x)^{n-k}=1,\quad
\sum_{k=0}^n k\binom nk x^k(1-x)^{n-k}=nx,
\]
\[
\sum_{k=0}^n k^2\binom nk x^k(1-x)^{n-k}=n(n-1)x^2+nx,
\]
从而
\[
\sum_{k=0}^n\left(\frac kn-x\right)^2\binom nk x^k(1-x)^{n-k}
=\frac{x(1-x)}n\le\frac1{4n}.
\]
当 \(|k/n-x|<\delta\) 时，相应项满足 \(|f(k/n)-f(x)|<\varepsilon/2\)；当 \(|k/n-x|\ge\delta\) 时，把中括号中的因子用 \(|k/n-x|^2/\delta^2\) 放大，并用 \(|f(k/n)-f(x)|\le2M\)。由于各权重非负且和为 \(1\)，
\[
|B_n(x)-f(x)|
\le\frac{\varepsilon}{2}\cdot1
+2M\cdot\frac1{\delta^2}\cdot\frac1{4n}
=\frac{\varepsilon}{2}+\frac{M}{2n\delta^2}.
\]
取 \(n\) 使 \(M/(2n\delta^2)<\varepsilon/2\)，即 \(n>M/(\varepsilon\delta^2)\)，便得 \(\sup_{[0,1]}|B_n-f|<\varepsilon\)。故 \(B_n\) 即所求多项式。

:::thm 定理 4.5.2（Stone–Weierstrass 定理，实区间形式）
设 \(A\subseteq C([a,b])\) 满足：

1. 若 \(f,g\in A\)，\(c\in\mathbb R\)，则 \(f+g\)、\(cf\)、\(fg\in A\)；
2. 常数函数属于 \(A\)；
3. 对任意 \(x\ne y\in[a,b]\)，存在 \(f\in A\) 使 \(f(x)\ne f(y)\)（分离点）。

则 \(A\) 在 \(C([a,b])\) 中关于上确界范数稠密：对每个 \(f\in C([a,b])\) 与 \(\varepsilon>0\)，存在 \(g\in A\) 使 \(\|f-g\|_{[a,b]}<\varepsilon\)。
:::

证明思路（仅作说明，本段不构成后文论证）：由 Weierstrass 定理，可用多项式在闭区间上一致逼近 \(t\mapsto|t|\)，从而用
\[
\max(f,g)=\frac{f+g+|f-g|}{2},\qquad \min(f,g)=\frac{f+g-|f-g|}{2}
\]
说明 \(A\) 的闭包对有限取最大、最小封闭。对固定的 \(x\)，用分离点条件可在每点 \(y\ne x\) 构造 \(g_y\in A\)，使 \(g_y(x)=f(x)\) 而在 \(y\) 附近 \(g_y<f+\varepsilon\)；由有限覆盖取这些函数的有限下确界，再对 \(x\) 取有限上确界，即得一致逼近。完整证明需要一般紧空间上的有限覆盖论证；本册只把结论作为背景陈述，后续各章均不使用它。

## 本章要点

- 一致收敛等价于上确界范数趋于零，也等价于一致 Cauchy 条件；它保持连续性，并在每个 \(f_n\) 有界时保持有界性。逐点收敛不保持这些性质。
- Weierstrass M-判别法用控制级数给出一致绝对收敛；连续函数项级数若一致收敛，其和连续。
- 若导数序列一致收敛且函数列在某一点收敛，则函数列一致收敛、极限可导，且可逐项求导；仅有函数列一致收敛不够。
- Arzelà–Ascoli 定理：连续函数族相对序列紧，当且仅当一致有界且等度连续；证明用有理点上的对角线抽取与有限网。
- Weierstrass 逼近定理用 Bernstein 多项式给出构造性证明；Stone–Weierstrass 定理是它的代数推广，本册只陈述其证明思路而不在后续使用。
