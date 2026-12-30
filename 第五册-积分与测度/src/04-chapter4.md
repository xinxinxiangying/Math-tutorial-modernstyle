# 第 4 章　Lp 空间与收敛

> 几乎处处相等的可测函数若具有有限的 \(p\) 次积分，便组成一个赋范空间 \(L^p\)。Hölder 与 Minkowski 不等式给出它的几何结构；Riesz–Fischer 定理证明它是完备的，从而成为 Banach 空间。对偶理论把 \((L^p)^*\) 识别为 \(L^q\)；当 \(p=2\) 时，内积使 \(L^2\) 成为 Hilbert 空间，Riesz 表示定理在此可以不借助一般测度论工具而完整证明。

以下固定测度空间 \((X,\mathcal A,\mu)\)。标量域 \(\mathbb K\) 在实情形为 \(\mathbb R\)，在复情形为 \(\mathbb C\)；若未特别说明，函数取实值，复值函数的积分按实部与虚部分别定义。

## 4.1 定义与基本不等式

:::def 定义 4.1.1（\(L^p\) 与 \(L^\infty\) 空间）
设 \(1\le p<\infty\)。对可测函数 \(f:X\to\mathbb K\)（在 \(\mathbb K=\mathbb C\) 时按模积分），令
\[
\|f\|_p:=\left(\int_X|f|^p\,d\mu\right)^{1/p}\in[0,\infty].
\]
记 \(L^p(\mu)\)（或 \(L^p(X,\mathcal A,\mu)\)）为所有满足 \(\|f\|_p<\infty\) 的可测函数按“\(\mu\)-a.e. 相等”取商所得的集合；元素通常仍记作 \(f\)。

另约定
\[
\|f\|_\infty:=\operatorname*{ess\,sup}_X|f|
:=\inf\{c\ge0:\ |f|\le c\ \mu\text{-a.e.}\},
\]
并令 \(L^\infty(\mu)\) 为所有满足 \(\|f\|_\infty<\infty\) 的可测函数按几乎处处相等取商所得的集合。下面将证明，对 \(1\le p\le\infty\)，\(\|\cdot\|_p\) 是 \(L^p\) 上的范数。
:::

:::lem 引理 4.1.2（Young 不等式）
设 \(1<p<\infty\)，\(1/p+1/q=1\)。则对一切 \(a,b\ge0\)，
\[
ab\le \frac{a^p}{p}+\frac{b^q}{q}.
\]
:::

事实上，若 \(ab=0\) 则平凡；设 \(a,b>0\)。令 \(u:=a^p/b^q>0\)。由对数函数的凹性，对 \(1/p+1/q=1\) 有
\[
\frac1p\log u=\frac1p\log u+\frac1q\log1
\le\log\left(\frac up+\frac1q\right),
\]
故 \(u^{1/p}\le u/p+1/q\)。两边乘以 \(b^q\)，即得
\[
ab=b^q u^{1/p}\le b^q\left(\frac up+\frac1q\right)
=\frac{a^p}{p}+\frac{b^q}{q}.
\]
（注意 \(u^{1/p}=a/b^{q/p}\)，故 \(b^q u^{1/p}=a b^{q-q/p}=a b^{q(1-1/p)}=ab\)。）

:::thm 定理 4.1.3（Hölder 不等式）
设 \(1\le p,q\le\infty\) 且 \(1/p+1/q=1\)（当 \(p=1\) 时取 \(q=\infty\)，反之亦然）。若 \(f\in L^p(\mu)\)，\(g\in L^q(\mu)\)，则 \(fg\in L^1(\mu)\)，且
\[
\int_X|fg|\,d\mu\le\|f\|_p\|g\|_q.
\]
:::

事实上，\(p=1,q=\infty\) 的情形由 \(|g|\le\|g\|_\infty\) a.e. 直接得到；\(p=\infty,q=1\) 对称。设 \(1<p,q<\infty\)。若 \(\|f\|_p=0\) 或 \(\|g\|_q=0\)，则由命题 3.2.5，\(f=0\) a.e. 或 \(g=0\) a.e.，结论平凡。设 \(A:=\|f\|_p>0\)，\(B:=\|g\|_q>0\)。对每个 \(x\)，在 Young 不等式中取 \(a=|f(x)|/A\)、\(b=|g(x)|/B\)，得
\[
\frac{|f(x)g(x)|}{AB}\le \frac{|f(x)|^p}{pA^p}+\frac{|g(x)|^q}{qB^q}.
\]
积分得
\[
\frac1{AB}\int_X|fg|\,d\mu
\le\frac1p+\frac1q=1,
\]
即 \(\int|fg|\le AB\)。对复值函数取模后逐点使用上述不等式即可。

:::thm 定理 4.1.4（Minkowski 不等式）
设 \(1\le p\le\infty\)，\(f,g\in L^p(\mu)\)。则 \(f+g\in L^p(\mu)\)，且
\[
\|f+g\|_p\le\|f\|_p+\|g\|_p.
\]
:::

事实上，\(p=1\) 时由 \(|f+g|\le|f|+|g|\) 直接得到；\(p=\infty\) 时由 \(|f+g|\le|f|+|g|\) a.e. 取本质确界得到。设 \(1<p<\infty\)。若 \(\|f+g\|_p=0\)，则 \(f+g=0\) a.e.，结论由三角不等式 \(\|f+g\|_p=0\le\|f\|_p+\|g\|_p\) 给出。否则，由
\[
|f+g|^p\le(|f|+|g|)|f+g|^{p-1}
\]
及 Hölder 不等式（指数 \(p\) 与 \(q=p/(p-1)\)），
\[
\begin{aligned}
\int|f+g|^p
&\le\int|f|\,|f+g|^{p-1}+\int|g|\,|f+g|^{p-1}\\
&\le\bigl(\|f\|_p+\|g\|_p\bigr)
\left(\int|f+g|^{(p-1)q}\right)^{1/q}\\
&=\bigl(\|f\|_p+\|g\|_p\bigr)\|f+g\|_p^{p-1}.
\end{aligned}
\]
两边除以 \(\|f+g\|_p^{p-1}\) 即得 \(\|f+g\|_p\le\|f\|_p+\|g\|_p\)。由 \(|f+g|^p\le2^{p-1}(|f|^p+|g|^p)\) 知 \(f+g\in L^p\)。

:::prop 命题 4.1.5（赋范空间与有限测度时的包含关系）
(i) 对 \(1\le p\le\infty\)，\(L^p(\mu)\) 是 \(\mathbb K\) 上的赋范线性空间。

(ii) 若 \(\mu(X)<\infty\)，且 \(1\le p\le q\le\infty\)，则 \(L^q(\mu)\subseteq L^p(\mu)\)，并且
\[
\|f\|_p\le \mu(X)^{\frac1p-\frac1q}\|f\|_q
\]
（当 \(q=\infty\) 时约定 \(1/q=0\)）。
:::

事实上，(i)：线性运算的封闭性由 Minkowski 不等式（以及 \(|f+g|^p\le2^{p-1}(|f|^p+|g|^p)\)）得到；齐次性 \(\|\lambda f\|_p=|\lambda|\|f\|_p\) 显然；正定性 \(\|f\|_p=0\iff f=0\) a.e. 由命题 3.2.5（或其在 \(p=\infty\) 时的定义）得到。三角不等式即 Minkowski 不等式（\(p=\infty\) 显然）。

(ii)：\(p=q\) 时是恒等式；以下设 \(p<q\)。先设 \(q<\infty\)：写 \(q=p\cdot(q/p)\)，对 \(|f|^p\) 与常数 \(1\) 用 Hölder 不等式，指数取 \(q/p\) 与 \(q/(q-p)\)：
\[
\int|f|^p\,d\mu
\le\left(\int|f|^q\,d\mu\right)^{p/q}\mu(X)^{1-p/q}.
\]
两边开 \(p\) 次方即得 \(\|f\|_p\le\|f\|_q\,\mu(X)^{1/p-1/q}\)。当 \(q=\infty\) 时，由 \(|f|\le\|f\|_\infty\) a.e. 得
\[
\int|f|^p\,d\mu\le\|f\|_\infty^p\mu(X),
\]
开 \(p\) 次方即得。注意指数 \(1/p-1/q\ge0\)，故 \(\mu(X)<\infty\) 时这是有限的常数。

:::ex 例 4.1.6（\(\ell^p\)、幂函数与 \(p<1\) 的失败）
(i) 在 \(\mathbb N\) 上取计数测度，\(L^p(\#)=\ell^p:=\{x=(x_n):\sum_n|x_n|^p<\infty\}\)；\(L^\infty(\#)=\ell^\infty\)。

(ii) 设 \(1\le p<\infty\)。对 \((0,1)\) 上的 Lebesgue 测度，\(f_\alpha(x)=x^{-\alpha}\) 属于 \(L^p\) 当且仅当 \(\alpha<1/p\)；对 \((1,\infty)\) 上的 Lebesgue 测度，\(f_\alpha\) 属于 \(L^p\) 当且仅当 \(\alpha>1/p\)。因此当 \(\mu(X)=\infty\) 时，\(L^p\) 与 \(L^q\) 之间一般没有包含关系。

(iii) 若 \(0<p<1\)，在含有两个不交正有限测度集的测度空间上，\(\|f\|_p=(\int|f|^p)^{1/p}\) 不满足三角不等式：取 \(A,B\) 不交且 \(\mu(A),\mu(B)\in(0,\infty)\)，则
\[
\|1_A+1_B\|_p=(\mu(A)+\mu(B))^{1/p}
>\mu(A)^{1/p}+\mu(B)^{1/p}
=\|1_A\|_p+\|1_B\|_p,
\]
因为 \(t\mapsto t^{1/p}\) 在 \(t>0\) 上严格凸（\(1/p>1\)）。故 \(L^p\) 只有在 \(p\ge1\) 时才是赋范空间；本册限于 \(p\ge1\)。
:::

## 4.2 Lp 的完备性：Riesz–Fischer 定理

:::def 定义 4.2.1（Banach 空间）
称赋范线性空间 \((E,\|\cdot\|)\) 为 **Banach 空间**，若它按度量 \(d(x,y)=\|x-y\|\) 完备：每个 Cauchy 序列都在 \(E\) 中收敛。
:::

:::thm 定理 4.2.2（Riesz–Fischer 定理）
设 \(1\le p<\infty\)。则 \(L^p(\mu)\) 是 Banach 空间。
:::

事实上，只需证明每个 \(L^p\)-Cauchy 序列收敛。设 \((f_n)\) 在 \(L^p\) 中 Cauchy。取严格递增子列 \(g_k:=f_{n_k}\)，使
\[
\|g_{k+1}-g_k\|_p\le2^{-k}\qquad(k\ge1).
\]
定义非负可测函数
\[
h:=|g_1|+\sum_{k=1}^\infty|g_{k+1}-g_k|\in[0,\infty].
\]
由 Minkowski 不等式与单调收敛定理，
\[
\|h\|_p\le\|g_1\|_p+\sum_{k=1}^\infty\|g_{k+1}-g_k\|_p
\le\|g_1\|_p+1<\infty.
\]
故 \(h<\infty\) a.e.。对几乎处处的 \(x\)，级数
\[
g_1(x)+\sum_{k=1}^\infty\bigl(g_{k+1}(x)-g_k(x)\bigr)
\]
绝对收敛；把其和记作 \(f(x)\)（在零测集上令 \(f=0\)）。则 \(g_k\to f\) a.e.。又对每个 \(k\)，
\[
|g_k-f|^p\le h^p\quad\text{a.e.},\qquad h^p\in L^1,
\]
故由控制收敛定理（或对 \(h^p-|g_k-f|^p\) 用 Fatou 引理）得
\[
\|g_k-f\|_p\longrightarrow0.
\]
最后验证整个序列收敛。给定 \(\varepsilon>0\)，由 Cauchy 性取 \(N\) 使 \(m,n\ge N\) 时 \(\|f_m-f_n\|_p<\varepsilon\)。再取 \(k\) 使 \(n_k\ge N\) 且 \(\|g_k-f\|_p<\varepsilon\)；于是对一切 \(n\ge N\)，
\[
\|f_n-f\|_p\le\|f_n-g_k\|_p+\|g_k-f\|_p<2\varepsilon.
\]
故 \(f_n\to f\) in \(L^p\)，完备性得证。

:::prop 命题 4.2.3（\(L^\infty\) 的完备性）
\(L^\infty(\mu)\) 也是 Banach 空间。
:::

事实上，设 \((f_n)\) 在 \(L^\infty\) 中 Cauchy。取子列 \(g_k=f_{n_k}\) 使
\[
\|g_{k+1}-g_k\|_\infty\le2^{-k}\qquad(k\ge1).
\]
对每个 \(k\)，存在零测集 \(N_k\) 使在 \(X\setminus N_k\) 上 \(|g_{k+1}-g_k|\le2^{-k}\)。令 \(N:=\bigcup_kN_k\)，则 \(\mu(N)=0\)，且在 \(X\setminus N\) 上 \((g_k)\) 一致 Cauchy：对 \(l>k\)，
\[
|g_l-g_k|\le\sum_{j=k}^{l-1}2^{-j}\le2^{-k+1}.
\]
故在 \(X\setminus N\) 上 \(g_k\) 一致收敛到某个有限函数 \(f\)；在 \(N\) 上令 \(f=0\)。则 \(f\) 可测（测度完备化后由命题 3.1.6），且 \(\|g_k-f\|_\infty\le2^{-k+1}\to0\)。在 Cauchy 序列中，子列收敛蕴含全体收敛：给定 \(\varepsilon>0\)，取 \(k\) 充分大与 \(N\) 使 \(m,n\ge N\) 时 \(\|f_m-f_n\|_\infty<\varepsilon\)、\(\|g_k-f\|_\infty<\varepsilon\)，则对 \(n\ge N\) 有 \(\|f_n-f\|_\infty<2\varepsilon\)。故 \(L^\infty\) 完备。

:::thm 定理 4.2.4（简单函数的稠密性）
设 \(1\le p<\infty\)。则简单函数全体在 \(L^p(\mu)\) 中稠密；甚至还可要求每个非零水平集具有有限测度。
:::

事实上，给定 \(f\in L^p(\mu)\)，令 \(f_N:=f1_{\{|f|\le N\}}\)。则 \(|f_N-f|^p\le|f|^p\) 且 \(f_N\to f\) a.e.，由控制收敛定理，\(\|f_N-f\|_p\to0\)。故可用有界函数逼近 \(f\)。

设有界可测函数 \(F\)（可取实值或复值）满足 \(F\in L^p\)。先设 \(F\ge0\)，且 \(0\le F\le N\)。取定理 3.1.5 的简单函数 \(s_n\uparrow F\)；当 \(n\ge N\) 时 \(s_n\) 随 \(n\) 单调上升且 \(s_n\le F\)，并有 \(s_n\to F\) a.e.。由 \(|F-s_n|^p\le F^p\in L^1\) 及控制收敛定理，\(\|F-s_n\|_p\to0\)。一般实值 \(F\) 写成 \(F^+-F^-\)，复值 \(F\) 写成 \(\Re F+i\Im F\)，分别用非负结果逼近再取有限线性组合。这样得到简单函数 \(s_N\to f\) in \(L^p\)。又因为 \(s_N\in L^p\)，其取非零值的水平集必为有限测度（否则积分为无穷）；故满足最后一句的加强。由三角不等式，简单函数全体在 \(L^p\) 中稠密。

:::thm 定理 4.2.5（紧支连续函数的稠密性）
设 \(1\le p<\infty\)，\(m=m_d\) 为 \(\mathbb R^d\) 上的 Lebesgue 测度。则 \(C_c(\mathbb R^d)\) 在 \(L^p(\mathbb R^d)\) 中稠密。
:::

事实上，由定理 4.2.4，只需用 \(C_c\) 逼近形如 \(s=\sum_{i=1}^m a_i1_{A_i}\) 的简单函数，其中每个 \(A_i\) 可测且 \(m(A_i)<\infty\)。于是只需证明：对有限测度可测集 \(A\) 与任意 \(\delta>0\)，存在 \(\varphi\in C_c(\mathbb R^d)\) 使
\[
\|1_A-\varphi\|_p<\delta.
\]
先取 \(R>0\) 使 \(m(A\setminus B(0,R))<\delta^p/8\)，并记 \(A_0:=A\cap B(0,R)\)。由正则性（定理 2.3.5），存在紧集 \(K\subseteq A_0\) 与有界开集 \(U\supseteq A_0\)，使
\[
m(A_0\setminus K)<\frac{\delta^p}{8},\qquad m(U\setminus A_0)<\frac{\delta^p}{8}.
\]
若 \(K=\varnothing\)，取 \(\varphi=0\) 即可；否则定义
\[
\varphi(x):=\frac{d(x,\mathbb R^d\setminus U)}{d(x,K)+d(x,\mathbb R^d\setminus U)}.
\]
因 \(K\) 紧、\(U\) 有界开，分母在 \(U\) 上不为零；该函数连续，在 \(K\) 上等于 \(1\)，在 \(U\) 外等于 \(0\)，且 \(\operatorname{supp}\varphi\subseteq\overline U\) 为紧集，故 \(\varphi\in C_c(\mathbb R^d)\)。于是
\[
|1_A-\varphi|^p\le 1_{A\setminus K}+1_{U\setminus A}
\]
（在 \(A\setminus K\) 外、\(U\setminus A\) 外两函数相等；注意 \(A\setminus K\subseteq(A\setminus A_0)\cup(A_0\setminus K)\)），故
\[
\|1_A-\varphi\|_p^p\le m(A\setminus A_0)+m(A_0\setminus K)+m(U\setminus A_0)
<\frac{3\delta^p}{8}<\delta^p.
\]
因此 \(\|1_A-\varphi\|_p<\delta\)。对有限个 \(A_i\) 分别逼近并取线性组合，即得 \(s\) 的 \(C_c\) 逼近；再用三角不等式得结论。

:::ex 例 4.2.6（简单逼近未必已经完备）
在 \(\ell^p(\mathbb N)\)（\(1\le p<\infty\)）中，有限支撑序列的空间
\[
c_{00}:=\{x=(x_n):\text{只有有限多个 }x_n\ne0\}
\]
在 \(\ell^p\) 中稠密：截断 \((x_1,\dots,x_N,0,\dots)\to x\)。但它不完备：取 \(a=(1,2^{-2},3^{-2},\dots)\in\ell^p\)（注意 \(\sum_n n^{-2p}<\infty\)），其部分和 \(a^{(N)}=(1,2^{-2},\dots,N^{-2},0,\dots)\) 在 \(\ell^p\) 中收敛于 \(a\)，而 \(a\notin c_{00}\)。故 \(\ell^p\) 的完备性（Riesz–Fischer）不能由简单逼近直接得到，必须使用定理 4.2.2 的极限论证。
:::

## 4.3 Lp 的对偶

以下设 \(1\le p\le\infty\)，其**共轭指数** \(q\) 由
\[
\frac1p+\frac1q=1
\]
确定（\(p=1\) 时 \(q=\infty\)，\(p=\infty\) 时 \(q=1\)）。若 \(p,q\in(1,\infty)\)，则 \(p+q=pq\)。本节除特别声明外设 \(\mu\) 是 σ-有限的。

:::def 定义 4.3.1（对偶空间）
赋范空间 \(E\) 的**对偶空间** \(E^*\) 是全体有界线性泛函 \(\varphi:E\to\mathbb K\) 所成的赋范空间，范数为
\[
\|\varphi\|:=\sup_{\|x\|\le1}|\varphi(x)|<\infty.
\]
对 \(g\in L^q(\mu)\)，定义
\[
\varphi_g(f):=\int_X f g\,d\mu\qquad(f\in L^p(\mu)).
\]
由 Hölder 不等式，\(\varphi_g\) 是有界线性泛函。
:::

:::prop 命题 4.3.2（\(L^q\) 嵌入 \((L^p)^*\)）
设 \(g\in L^q(\mu)\)。则 \(\varphi_g\in(L^p)^*\)，且
\[
\|\varphi_g\|\le\|g\|_q.
\]
当 \(1\le p<\infty\) 且 \(\mu\) 为 σ-有限时等号成立；当 \(p=\infty\) 时等号对任意测度空间成立。
:::

事实上，不等式就是 Hölder 不等式。下证等号。

- \(1<p<\infty\)：若 \(g\ne0\)，令 \(f:=\overline g\,|g|^{q-2}\)（在 \(g\ne0\) 处，其余处取 \(0\)）。则
\[
|f|^p=|g|^{p(q-1)}=|g|^q,\qquad \int fg=\int|g|^q,
\]
故 \(\|f\|_p=\|g\|_q^{q/p}\)，从而
\[
|\varphi_g(f)|=\|g\|_q^q=\|f\|_p\|g\|_q,
\]
（因为 \(\|f\|_p=\|g\|_q^{q/p}\)，而 \(q-q/p=q(1-1/p)=1\)）；所以 \(\|\varphi_g\|\ge\|g\|_q\)。若 \(g=0\) 则平凡。

- \(p=1\)，\(q=\infty\)：给定 \(g\in L^\infty\)，可设 \(\|g\|_\infty>0\)。对每个 \(n\)，集合 \(B_n:=\{|g|>\|g\|_\infty-1/n\}\) 有正测度；由 σ-有限性，存在可测集 \(F_n\subseteq B_n\)，使 \(0<\mu(F_n)<\infty\)。令 \(f:=\overline g\,1_{F_n}/(|g|\mu(F_n))\)（在 \(g=0\) 处取 \(0\)）。则 \(\|f\|_1=1\)，且
\[
\varphi_g(f)=\frac{1}{\mu(F_n)}\int_{F_n}|g|
>\|g\|_\infty-\frac1n.
\]
令 \(n\to\infty\) 得 \(\|\varphi_g\|\ge\|g\|_\infty\)。

- \(p=\infty\)，\(q=1\)：令 \(f:=\overline g/|g|\)（\(g\ne0\) 处）而 \(g=0\) 处取 \(0\)，则 \(\|f\|_\infty\le1\)，且 \(\varphi_g(f)=\|g\|_1\)，故 \(\|\varphi_g\|\ge\|g\|_1\)。

结合上界即得等号。注意映射 \(g\mapsto\varphi_g\) 是单射：若对所有 \(f\in L^p\) 有 \(\int fg=0\)，则取 \(f\) 为 \(g\) 的符号（或上面的极值函数）即得 \(\|g\|_q=0\)。

:::thm 定理 4.3.3（Riesz 表示定理：\(1<p<\infty\)）
设 \(1<p<\infty\)，\(q\) 为共轭指数，且 \(\mu\) 为 σ-有限。则每个 \(\varphi\in(L^p)^*\) 都可唯一写成
\[
\varphi=\varphi_g,\qquad g\in L^q(\mu),
\]
并且 \(\|g\|_q=\|\varphi\|\)。故 \(g\mapsto\varphi_g\) 是从 \(L^q\) 到 \((L^p)^*\) 的等距同构。
:::

证明从略：一般 \(p\) 的情形可用 Radon–Nikodym 定理与 \(L^p\) 的凸性/一致可积性得到；本册不证明 Radon–Nikodym 定理，也不把本定理作为后续已证结论使用。\(p=2\) 的情形将在 4.4 节用 Hilbert 空间的 Riesz 表示定理独立证明（定理 4.4.3）；它与本定理在 \(p=2\) 时的结论一致，但证明不依赖本定理。

:::thm 定理 4.3.4（\(L^1\) 的对偶）
设 \(\mu\) 为 σ-有限。则每个 \(\varphi\in(L^1)^*\) 都存在唯一的 \(g\in L^\infty(\mu)\)，使
\[
\varphi(f)=\int_X fg\,d\mu\qquad(f\in L^1),
\]
并且 \(\|g\|_\infty=\|\varphi\|\)。故 \((L^1)^*\cong L^\infty\)。
:::

证明从略：这是 Radon–Nikodym 定理应用于 \(\nu(A):=\varphi(1_A)\) 的标准结论；本册只陈述，后续不使用。注意 σ-有限性在这里不可随意去掉：在一般测度空间上，\((L^1)^*\) 可能严格大于 \(L^\infty\)。

:::rem 注 4.3.5（关于对偶的几点）
(i) 对 \(1<p<\infty\)，定理 4.3.3 给出 \((L^p)^*\cong L^q\)；对 \(p=2\)，\(q=2\)，所以 \(L^2\) 是自对偶的。(ii) \((L^\infty)^*\) 一般严格大于 \(L^1\)（除非空间退化到有限维），本册不展开其描述。(iii) 若去掉 σ-有限性，\(L^1\) 的对偶未必能由 \(L^\infty\) 的函数表示；这是测度空间“太大”时出现的现象。(iv) \(L^p\) 的对偶理论不是 Riesz–Fischer 完备性的替代：完备性保证了 \((L^p)^{**}\) 中可以自然嵌入 \(L^p\)，而一般 \(p\) 的表示定理需要额外的测度论工具。
:::

## 4.4 L2 内积空间与 Riesz 表示

:::def 定义 4.4.1（内积空间、Hilbert 空间与 \(L^2\) 的内积）
设 \(H\) 是 \(\mathbb K\)（\(\mathbb R\) 或 \(\mathbb C\)）上的线性空间。映射 \(\langle\cdot,\cdot\rangle:H\times H\to\mathbb K\) 称为**内积**，若对一切 \(x,y,z\in H\)、\(\lambda\in\mathbb K\)：

1. \(\langle x,x\rangle\ge0\)，且 \(\langle x,x\rangle=0\iff x=0\)；
2. \(\langle x,z\rangle=\overline{\langle z,x\rangle}\)；
3. \(\langle \lambda x+y,z\rangle=\lambda\langle x,z\rangle+\langle y,z\rangle\)（对第一个变量线性）。

记 \(\|x\|:=\sqrt{\langle x,x\rangle}\)。若 \((H,\|\cdot\|)\) 完备，称 \(H\) 为 **Hilbert 空间**。在 \(L^2(\mu)\) 上定义
\[
\langle f,g\rangle:=\int_X f\overline g\,d\mu.
\]
由 \(2\in(1,\infty)\) 及 Hölder 不等式，\(f\overline g\in L^1(\mu)\)，故此内积有定义；当 \(\mathbb K=\mathbb R\) 时即 \(\langle f,g\rangle=\int fg\)。
:::

:::prop 命题 4.4.2（Cauchy–Schwarz 与极化恒等式）
设 \(H\) 为内积空间。则对一切 \(x,y\in H\)：

1. **Cauchy–Schwarz 不等式**：\(|\langle x,y\rangle|\le\|x\|\,\|y\|\)，等号当且仅当 \(x,y\) 线性相关。
2. **平行四边形恒等式**：
\[
\|x+y\|^2+\|x-y\|^2=2\|x\|^2+2\|y\|^2.
\]
3. **极化恒等式**（\(\mathbb K=\mathbb C\)）：
\[
\langle x,y\rangle=\frac14\bigl(\|x+y\|^2-\|x-y\|^2\bigr)
+\frac{i}{4}\bigl(\|x+iy\|^2-\|x-iy\|^2\bigr).
\]
若 \(\mathbb K=\mathbb R\)，则只需第一项。由这些恒等式，内积可由范数恢复。

特别地，\(L^2(\mu)\) 是 Hilbert 空间：线性空间结构由 4.1.5 给出，完备性由定理 4.2.2 给出，内积与范数相容。
:::

事实上，1：若 \(y=0\) 平凡。设 \(y\ne0\)，令 \(\lambda:=\langle x,y\rangle/\|y\|^2\)，则
\[
0\le\|x-\lambda y\|^2=\|x\|^2-|\lambda|^2\|y\|^2
=\|x\|^2-\frac{|\langle x,y\rangle|^2}{\|y\|^2},
\]
故 \(|\langle x,y\rangle|^2\le\|x\|^2\|y\|^2\)。等号条件由二次式的判别式得到（或直接考察 \(\|x-\lambda y\|=0\)）。

2：直接展开定义：
\[
\|x\pm y\|^2=\|x\|^2+\|y\|^2\pm\langle x,y\rangle\pm\langle y,x\rangle.
\]
两式相加，交叉项相消，得平行四边形恒等式。3：将右端的四个平方展开并按第一个变量线性、第二个变量共轭线性归并，即得 \(\langle x,y\rangle\)。由于 \(L^2\) 中的内积诱导范数 \(\|f\|_2=(\int|f|^2)^{1/2}\)，故由 4.1.5 与 4.2.2 知 \(L^2\) 完备；于是 \(L^2(\mu)\) 是 Hilbert 空间。

:::thm 定理 4.4.3（Hilbert 空间的 Riesz 表示定理）
设 \(H\) 为 \(\mathbb K\) 上的 Hilbert 空间，\(\varphi\in H^*\)。则存在唯一的 \(u\in H\)，使
\[
\varphi(x)=\langle x,u\rangle\qquad(x\in H),
\]
并且 \(\|u\|=\|\varphi\|\)。
:::

事实上，若 \(\varphi=0\)，取 \(u=0\)。设 \(\varphi\ne0\)，则 \(M:=\ker\varphi\) 是 \(H\) 的闭真子空间。我们验证 \(M^\perp:=\{z\in H:\langle z,m\rangle=0\ \forall m\in M\}\) 中有非零向量。取 \(x_0\notin M\)，令 \(d:=\inf_{m\in M}\|x_0-m\|>0\)。取 \(m_n\in M\) 使 \(\|x_0-m_n\|\to d\)。由平行四边形恒等式，
\[
\|m_n-m_k\|^2
=2\|x_0-m_n\|^2+2\|x_0-m_k\|^2
-4\Bigl\|x_0-\frac{m_n+m_k}{2}\Bigr\|^2
\le2\|x_0-m_n\|^2+2\|x_0-m_k\|^2-4d^2\to0.
\]
故 \((m_n)\) 是 Cauchy 序列；\(M\) 闭（\(\varphi\) 连续），故 \(m_n\to m\in M\)。令 \(z:=x_0-m\ne0\)。对任意 \(h\in M\) 与 \(t\in\mathbb R\)，由 \(\|z-th\|^2\ge\|z\|^2\) 得
\[
\|z\|^2-t\langle h,z\rangle-t\langle z,h\rangle+t^2\|h\|^2\ge\|z\|^2.
\]
除以 \(t>0\) 并令 \(t\to0^+\)，得 \(\operatorname{Re}\langle h,z\rangle\le0\)；以 \(-h\) 代替 \(h\) 得 \(\operatorname{Re}\langle h,z\rangle=0\)。在复情形再以 \(ih\) 代替 \(h\)，得 \(\operatorname{Im}\langle h,z\rangle=0\)。故 \(\langle h,z\rangle=0\)，即 \(z\in M^\perp\)。

因 \(z\notin M=\ker\varphi\)，有 \(\varphi(z)\ne0\)。定义
\[
u:=\frac{\overline{\varphi(z)}}{\|z\|^2}\,z\in H.
\]
对任意 \(x\in H\)，令 \(y:=x-\dfrac{\varphi(x)}{\varphi(z)}z\)。则 \(\varphi(y)=0\)，即 \(y\in M\)，故 \(\langle y,z\rangle=0\)。于是
\[
\langle x,z\rangle
=\frac{\varphi(x)}{\varphi(z)}\langle z,z\rangle
=\frac{\varphi(x)}{\varphi(z)}\|z\|^2,
\]
从而
\[
\langle x,u\rangle
=\frac{\varphi(z)}{\|z\|^2}\langle x,z\rangle
=\varphi(x).
\]
最后由 Cauchy–Schwarz，\(|\varphi(x)|=|\langle x,u\rangle|\le\|x\|\|u\|\)，故 \(\|\varphi\|\le\|u\|\)；取 \(x=u\) 得 \(\|u\|\le\|\varphi\|\)（若 \(u\ne0\)），故 \(\|u\|=\|\varphi\|\)。唯一性：若 \(\langle x,u-u'\rangle=0\) 对一切 \(x\) 成立，取 \(x=u-u'\) 得 \(u=u'\)。

:::cor 推论 4.4.4（\(L^2\) 的对偶）
映射 \(g\mapsto\varphi_g\)（\(\varphi_g(f)=\int f g\,d\mu=\langle f,\overline g\rangle\)）是从 \(L^2(\mu)\) 到 \((L^2(\mu))^*\) 的等距同构。因此 \(L^2(\mu)\) 是自对偶的 Hilbert 空间；其共轭线性（相对于 \(\mathbb K=\mathbb C\)）的结构已包含在内积的定义中。
:::

事实上，由命题 4.4.2，\(L^2(\mu)\) 是 Hilbert 空间；对每个 \(\varphi\in(L^2)^*\)，由定理 4.4.3 存在唯一的 \(u\in L^2\) 使 \(\varphi(f)=\langle f,u\rangle=\int f\overline u\,d\mu\)。令 \(g:=\overline u\)，则 \(\varphi=\varphi_g\)；映射 \(g\mapsto\varphi_g\) 的等距性来自 Hölder 等号的命题 4.3.2，或直接由 \(\|\varphi_g\|=\|g\|_2\)（取 \(f=\overline g/\|g\|\) 达到）。故为等距同构。

:::ex 例 4.4.5（\(L^p\) 何时为 Hilbert 空间）
设测度空间含有两个不交的正有限测度集 \(A,B\)。则 \(L^p\) 可由内积诱导范数当且仅当 \(p=2\)（\(1\le p\le\infty\)）。
:::

事实上，若 \(p=2\)，由命题 4.4.2 已证。设 \(1\le p<\infty\) 且 \(p\ne2\)，令
\[
f=\frac{1_A}{\mu(A)^{1/p}},\qquad g=\frac{1_B}{\mu(B)^{1/p}},
\]
则 \(\|f\|_p=\|g\|_p=1\)，且由 \(A\cap B=\varnothing\)，
\[
\|f+g\|_p=\|f-g\|_p=2^{1/p}.
\]
若范数可由内积诱导，则平行四边形恒等式给出
\[
2\cdot2^{2/p}=2^{1+2/p}=4,
\]
即 \(2/p=1\)，\(p=2\)，矛盾。当 \(p=\infty\) 时，取 \(f=1_A\)、\(g=1_B\)，则 \(\|f\pm g\|_\infty=1\)，而 \(\|f\|_\infty=\|g\|_\infty=1\)，故
\[
\|f+g\|_\infty^2+\|f-g\|_\infty^2=2\ne4=2\|f\|_\infty^2+2\|g\|_\infty^2,
\]
同样矛盾。故只有 \(p=2\) 时 \(L^p\) 具有 Hilbert 空间的几何结构。

## 本章要点
- \(L^p\)（\(1\le p\le\infty\)）是赋范空间；Hölder 与 Minkowski 不等式是其基本不等式；有限测度下 \(L^q\subseteq L^p\)（\(q\ge p\)）。
- Riesz–Fischer 定理：\(L^p\) 完备；简单函数在 \(L^p\)（\(p<\infty\)）中稠密，\(\mathbb R^d\) 上 \(C_c(\mathbb R^d)\) 在其中稠密。
- 对 \(1<p<\infty\)，σ-有限时 \((L^p)^*\cong L^q\)（本册陈述）；\(p=2\) 时由 Hilbert 空间 Riesz 表示得到 \(L^2\) 自对偶。\(L^p\) 为 Hilbert 空间当且仅当 \(p=2\)（同例 4.4.5 的假设）。
