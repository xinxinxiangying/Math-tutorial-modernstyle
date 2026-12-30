# 第 1 章　实数的极限与连续性

> 分析学从“任意接近”的精确化开始。本章先证明实数序列的完备性等价形式，再把序列语言转化为函数的极限与连续，最后得到闭区间上连续函数的三个基本性质：最值定理、介值定理与一致连续性。

## 1.1 数列与收敛

:::def 定义 1.1.1（数列与收敛）
定义在正整数集上的映射 \(x:\mathbb N_{\ge1}\to\mathbb R\)，\(n\mapsto x_n\)，称为**实数列**，记作 \((x_n)\)。若存在 \(x\in\mathbb R\)，使得对任意 \(\varepsilon>0\) 都有
\[
\exists N\in\mathbb N_{\ge1}\quad\forall n\ge N,\qquad |x_n-x|<\varepsilon,
\]
则称 \((x_n)\) **收敛于** \(x\)，记作 \(x_n\to x\) 或 \(\lim_{n\to\infty}x_n=x\)，并称 \(x\) 为此数列的**极限**。不收敛的数列称为**发散**的。
:::

:::prop 命题 1.1.2（极限的唯一性与有界性）
若数列 \((x_n)\) 收敛，则其极限唯一；并且存在 \(C>0\)，使得
\[
|x_n|\le C\qquad\text{对一切 }n\ge1.
\]
:::

事实上，设 \(x_n\to x\) 且 \(x_n\to y\)。若 \(x\ne y\)，取 \(\varepsilon=|x-y|/2\)。存在 \(N_x,N_y\)，使得 \(n\ge N_x\) 时 \(|x_n-x|<\varepsilon\)，\(n\ge N_y\) 时 \(|x_n-y|<\varepsilon\)。取 \(n\ge\max\{N_x,N_y\}\)，由三角不等式
\[
|x-y|\le |x-x_n|+|x_n-y|<2\varepsilon=|x-y|,
\]
矛盾，故 \(x=y\)。对有界性，取 \(\varepsilon=1\)，得 \(N\) 使 \(n\ge N\) 时 \(|x_n|<|x|+1\)。令
\[
C:=\max\{|x_1|,\ldots,|x_N|,\ |x|+1\},
\]
便得所需结论。

:::prop 命题 1.1.3（数列极限的四则运算与保序性）
设 \(x_n\to x\)，\(y_n\to y\)。则
\[
x_n+y_n\to x+y,\qquad c x_n\to cx\quad(c\in\mathbb R),\qquad x_ny_n\to xy.
\]
若 \(y\ne0\)，则存在 \(N\) 使 \(n\ge N\) 时 \(y_n\ne0\)，并且
\[
\frac{x_n}{y_n}\longrightarrow \frac{x}{y}.
\]
此外，若存在 \(N_0\) 使 \(n\ge N_0\) 时 \(x_n\le y_n\)，则 \(x\le y\)。
:::

事实上，以乘积为例。由命题 1.1.2，\((x_n)\) 有界，设 \(|x_n|\le C\)。对 \(\varepsilon>0\)，取 \(N_1,N_2\) 使
\[
n\ge N_1\Rightarrow |x_n-x|<\frac{\varepsilon}{2(C+|y|+1)},\qquad
n\ge N_2\Rightarrow |y_n-y|<\frac{\varepsilon}{2(C+|y|+1)}.
\]
于是 \(n\ge\max\{N_1,N_2\}\) 时
\[
|x_ny_n-xy|\le |x_n|\,|y_n-y|+|y|\,|x_n-x|<\varepsilon.
\]
加法与数乘完全类似。若 \(y\ne0\)，由 \(|y_n-y|<\varepsilon\) 取 \(\varepsilon=|y|/2\)，可见 \(n\) 充分大时 \(|y_n|>|y|/2\)，从而 \(y_n\ne0\)；
\[
\left|\frac1{y_n}-\frac1y\right|=\frac{|y_n-y|}{|y_n|\,|y|}\le \frac{2}{|y|^2}|y_n-y|\to0,
\]
再与 \(x_n\to x\) 相乘即得商法则。最后，若 \(x_n\le y_n\) 最终成立而 \(x>y\)，取 \(\varepsilon=(x-y)/3\)。当 \(n\) 充分大时 \(x_n>x-\varepsilon\) 且 \(y_n<y+\varepsilon\)，于是 \(x_n>y_n\)，矛盾。故 \(x\le y\)。

:::ex 例 1.1.4
在 \(\mathbb R\) 中，\(\frac1n\to0\)；若 \(|q|<1\)，则 \(q^n\to0\)；对任意实数 \(a\)，
\[
\frac{2n+1}{n+3}\longrightarrow 2.
\]
:::

事实上，对 \(\varepsilon>0\)，由 Archimedes 性（第一册 3.4.4）取 \(N>1/\varepsilon\)，则 \(n\ge N\) 时 \(1/n<\varepsilon\)。对 \(q^n\)，若 \(q=0\) 则显然。若 \(0<|q|<1\)，写 \(|q|=1/(1+h)\)，其中 \(h>0\)。由二项式展开 \((1+h)^n\ge1+nh\)，
\[
|q|^n\le\frac1{1+nh}<\varepsilon
\]
只要 \(n>1/(h\varepsilon)\)，故 \(q^n\to0\)。最后，\(\frac{2n+1}{n+3}=2-\frac5{n+3}\)，由 \(1/(n+3)\to0\) 及四则运算法则即得。

:::lem 引理 1.1.5（子列）
设 \((x_{n_k})\) 是 \((x_n)\) 的子列，其中 \(n_1<n_2<\cdots\)。

1. 若 \(x_n\to x\)，则 \(x_{n_k}\to x\)。
2. 设 \((x_{2k-1})\) 与 \((x_{2k})\) 都收敛于同一个 \(x\)，则 \(x_n\to x\)。
:::

事实上，1：对 \(\varepsilon>0\) 取 \(N\) 使 \(n\ge N\) 时 \(|x_n-x|<\varepsilon\)。由于 \(n_k\ge k\)，当 \(k\ge N\) 时 \(n_k\ge N\)，故 \(|x_{n_k}-x|<\varepsilon\)。2：对 \(\varepsilon>0\)，取 \(N_1,N_2\) 使
\[
k\ge N_1\Rightarrow |x_{2k-1}-x|<\varepsilon,\qquad
k\ge N_2\Rightarrow |x_{2k}-x|<\varepsilon.
\]
令 \(N:=\max\{2N_1-1,2N_2\}\)。若 \(n\ge N\)，则 \(n\) 为奇数时 \(n=2k-1\ge N\) 给出 \(k\ge N_1\)，为偶数时 \(n=2k\ge N\) 给出 \(k\ge N_2\)，两种情形均有 \(|x_n-x|<\varepsilon\)。

## 1.2 单调性、区间套与完备性

:::thm 定理 1.2.1（单调有界定理）
若数列 \((x_n)\) 单调不减且有上界，则它收敛，并且 \(\lim_{n\to\infty}x_n=\sup\{x_n:n\ge1\}\)。若 \((x_n)\) 单调不增且有下界，则它收敛于 \(\inf\{x_n:n\ge1\}\)。
:::

事实上，只证单调不减的情形，另一情形对 \((-x_n)\) 应用即可。由第一册 3.4.2，集合 \(\{x_n:n\ge1\}\) 有上确界 \(x\)。任取 \(\varepsilon>0\)。由于 \(x-\varepsilon\) 不是上界，存在 \(N\) 使 \(x_N>x-\varepsilon\)。当 \(n\ge N\) 时，由单调性 \(x_N\le x_n\le x\)，故 \(x-\varepsilon<x_n\le x<x+\varepsilon\)，即 \(x_n\to x\)。

:::thm 定理 1.2.2（闭区间套定理）
设闭区间 \(I_n=[a_n,b_n]\) 满足 \(I_{n+1}\subseteq I_n\)（\(n\ge0\)），且 \(b_n-a_n\to0\)。则 \(\bigcap_{n\ge0}I_n\) 恰含一个点。
:::

事实上，由 \(I_{n+1}\subseteq I_n\) 得 \(a_n\le a_{n+1}\) 且 \(b_{n+1}\le b_n\)。于是 \((a_n)\) 单调不减且以 \(b_0\) 为上界，\((b_n)\) 单调不增且以 \(a_0\) 为下界。由定理 1.2.1，存在 \(a,b\in\mathbb R\) 使 \(a_n\to a\)，\(b_n\to b\)。对任意 \(m,n\)，当 \(n\ge m\) 时 \(a_n\le b_n\le b_m\)，当 \(n<m\) 时 \(a_n\le a_m\le b_m\)，故总有 \(a_n\le b_m\)。固定 \(m\) 并令 \(n\to\infty\)，得 \(a\le b_m\)；再令 \(m\to\infty\) 得 \(a\le b\)。另一方面，对每个 \(n\) 有 \(a_n\le a\le b\le b_n\)，故
\[
0\le b-a\le b_n-a_n.
\]
对任意 \(\varepsilon>0\)，由 \(b_n-a_n\to0\) 可取 \(n\) 使 \(b_n-a_n<\varepsilon\)，从而 \(b-a<\varepsilon\)；因此 \(a=b\)。记此公共值为 \(c\)。对每个 \(n\)，\(a_n\le c\le b_n\)，故 \(c\in I_n\)，于是 \(c\in\bigcap_nI_n\)。若 \(d\) 也属于所有 \(I_n\)，则 \(a_n\le d\le b_n\)，故 \(|d-c|\le b_n-a_n\to0\)；由任意 \(\varepsilon>0\) 所确定的最终不等式得 \(d=c\)。

:::thm 定理 1.2.3（Bolzano–Weierstrass）
每个有界实数列都有收敛子列。
:::

事实上，设 \(|x_n|\le M\)。称指标 \(n\) 为**峰点**，若 \(x_n\ge x_m\) 对一切 \(m\ge n\) 成立。若峰点有无穷多个 \(n_1<n_2<\cdots\)，则对每个 \(k\)，由 \(n_k\) 是峰点得 \(x_{n_k}\ge x_{n_{k+1}}\)，故 \((x_{n_k})\) 单调不增且以 \(-M\) 为下界，由定理 1.2.1 收敛。若峰点只有有限多个，取 \(N\) 大于所有峰点。于是每个 \(n\ge N\) 都不是峰点，故存在 \(m>n\) 使 \(x_m>x_n\)。从 \(n_1:=N\) 开始反复选取 \(n_{k+1}>n_k\) 使 \(x_{n_{k+1}}>x_{n_k}\)，得到单调递增且有上界的子列 \((x_{n_k})\)，再由定理 1.2.1 收敛。

:::thm 定理 1.2.4（Cauchy 收敛准则）
实数列 \((x_n)\) 收敛，当且仅当它是 Cauchy 列：对任意 \(\varepsilon>0\)，存在 \(N\)，使得
\[
m,n\ge N\Rightarrow |x_m-x_n|<\varepsilon.
\]
:::

事实上，若 \(x_n\to x\)，对 \(\varepsilon>0\) 取 \(N\) 使 \(n\ge N\) 时 \(|x_n-x|<\varepsilon/2\)，则 \(m,n\ge N\) 时
\[
|x_m-x_n|\le |x_m-x|+|x_n-x|<\varepsilon.
\]
反之，设 \((x_n)\) 为 Cauchy 列。先证它有界：取 \(\varepsilon=1\)，得 \(N\) 使 \(n\ge N\) 时 \(|x_n-x_N|<1\)，故
\[
|x_n|\le\max\{|x_1|,\ldots,|x_{N-1}|,\ |x_N|+1\}.
\]
由定理 1.2.3，可取子列 \(x_{n_k}\to x\)。对 \(\varepsilon>0\)，取 \(N_1\) 使 \(m,n\ge N_1\) 时 \(|x_m-x_n|<\varepsilon/2\)，再取 \(K\) 使 \(k\ge K\) 时 \(n_k\ge N_1\) 且 \(|x_{n_k}-x|<\varepsilon/2\)。固定一个这样的 \(k\)。则对一切 \(n\ge N_1\)，
\[
|x_n-x|\le |x_n-x_{n_k}|+|x_{n_k}-x|<\varepsilon,
\]
故 \(x_n\to x\)。

:::def 定义 1.2.5（上极限与下极限）
在扩充实数 \(\overline{\mathbb R}:=\mathbb R\cup\{-\infty,+\infty\}\) 中按通常方式规定序，并约定每个非空子集有上确界与下确界。对实数列 \((x_n)\)，令
\[
s_n:=\sup_{k\ge n}x_k,\qquad t_n:=\inf_{k\ge n}x_k,
\]
并定义
\[
\limsup_{n\to\infty}x_n:=\inf_{n\ge1}s_n,\qquad
\liminf_{n\to\infty}x_n:=\sup_{n\ge1}t_n.
\]
分别称为 \((x_n)\) 的**上极限**与**下极限**。当 \((x_n)\) 有界时，\(s_n,t_n\in\mathbb R\)。
:::

:::prop 命题 1.2.6（上、下极限的聚点性质）
设有界实数列 \((x_n)\) 的上、下极限分别为 \(M\) 与 \(m\)。则 \(m\le M\)；存在子列 \(x_{n_k}\to M\) 与子列 \(x_{m_k}\to m\)；并且若子列 \(x_{q_k}\to L\)，则 \(m\le L\le M\)。
:::

事实上，由定义 1.2.5，\((s_n)\) 单调不增且以 \(M=\inf_n s_n\) 为下确界，由定理 1.2.1 得 \(s_n\to M\)；同理 \(t_n\to m\)。下面归纳地选取子列。令 \(n_0:=0\)。对每个 \(j\ge1\)，先取 \(N_j>\max\{j,n_{j-1}\}\)，使 \(s_{N_j}<M+1/j\)（由 \(s_n\to M\) 可取）。再在尾集 \(\{x_k:k\ge N_j\}\) 的上确界定义中取 \(n_j\ge N_j\)，使 \(x_{n_j}>s_{N_j}-1/j\)。则 \(n_j>n_{j-1}\)，并且
\[
M-\frac1j\le s_{N_j}-\frac1j<x_{n_j}\le s_{N_j}<M+\frac1j,
\]
故 \(x_{n_j}\to M\)。下极限的论证完全对称。最后，若 \(x_{q_k}\to L\)，则对任意 \(\varepsilon>0\)，取 \(n\) 使 \(s_n<M+\varepsilon\)。当 \(k\) 充分大时 \(q_k\ge n\)，故 \(x_{q_k}\le s_n<M+\varepsilon\)；令 \(k\to\infty\) 得 \(L\le M+\varepsilon\)，再令 \(\varepsilon\downarrow0\) 得 \(L\le M\)。同理由 \(t_n>m-\varepsilon\) 得 \(L\ge m\)。

:::cor 推论 1.2.7（收敛的上、下极限判别）
有界实数列 \((x_n)\) 收敛于 \(x\)，当且仅当
\[
\limsup_{n\to\infty}x_n=\liminf_{n\to\infty}x_n=x.
\]
:::

事实上，若 \(x_n\to x\)，由引理 1.1.5 任何子列都收敛于 \(x\)。由命题 1.2.6，存在子列分别收敛于 \(M\) 与 \(m\)，故 \(M=x=m\)。反之，设 \(M=m=x\)。由上、下极限定义中的单调性，对任意 \(\varepsilon>0\) 可取 \(N\) 使 \(n\ge N\) 时
\[
x-\varepsilon<t_n\le s_n<x+\varepsilon.
\]
当 \(k\ge n\ge N\) 时 \(t_n\le x_k\le s_n\)，故 \(|x_k-x|<\varepsilon\)，即 \(x_n\to x\)。

:::ex 例 1.2.8
对 \(x_n=(-1)^n\)，有 \(\limsup x_n=1\)，\(\liminf x_n=-1\)。对 \(x_n=n\)，在 \(\overline{\mathbb R}\) 中 \(\limsup x_n=\liminf x_n=+\infty\)，但 \((x_n)\) 在 \(\mathbb R\) 中不收敛。对 \(x_n=(-1)^n+1/n\)，上、下极限仍分别为 \(1\) 与 \(-1\)。
:::

## 1.3 函数的极限

:::def 定义 1.3.1（聚点与函数极限）
设 \(D\subseteq\mathbb R\)，\(f:D\to\mathbb R\)，\(a\in\mathbb R\)。若对任意 \(\delta>0\)，都存在 \(x\in D\) 使 \(0<|x-a|<\delta\)，则称 \(a\) 为 \(D\) 的**聚点**。设 \(a\) 是 \(D\) 的聚点。若存在 \(L\in\mathbb R\)，使得对任意 \(\varepsilon>0\)，存在 \(\delta>0\)，满足
\[
x\in D,\quad 0<|x-a|<\delta\quad\Longrightarrow\quad |f(x)-L|<\varepsilon,
\]
则称 \(f\) 在 \(x\to a\) 时**以 \(L\) 为极限**，记作
\[
\lim_{x\to a}f(x)=L.
\]
这里不要求 \(a\in D\)，也不要求 \(f(a)\) 与 \(L\) 有任何关系。
:::

:::prop 命题 1.3.2（函数极限的唯一性与局部有界性）
设 \(a\) 是 \(D\) 的聚点，\(f:D\to\mathbb R\)。若 \(\lim_{x\to a}f(x)=L\) 存在，则 \(L\) 唯一；并且存在 \(\delta_0>0\) 与 \(M>0\)，使得
\[
x\in D,\quad 0<|x-a|<\delta_0\quad\Longrightarrow\quad |f(x)|\le M.
\]
:::

事实上，唯一性的证明与命题 1.1.2 相同：若 \(L\ne L'\)，取 \(\varepsilon=|L-L'|/2\)，分别取对应的 \(\delta,\delta'\)，再取 \(x\in D\) 满足 \(0<|x-a|<\min\{\delta,\delta'\}\)，由三角不等式得 \(|L-L'|<|L-L'|\)，矛盾。对局部有界性，取 \(\varepsilon=1\)，得 \(\delta_0\) 使 \(0<|x-a|<\delta_0\) 时 \(|f(x)-L|<1\)，于是 \(|f(x)|\le|L|+1=:M\)。

:::thm 定理 1.3.3（函数极限的序列刻画）
设 \(a\) 是 \(D\) 的聚点，\(f:D\to\mathbb R\)，\(L\in\mathbb R\)。则 \(\lim_{x\to a}f(x)=L\) 当且仅当：对每个满足 \(x_n\in D\setminus\{a\}\) 且 \(x_n\to a\) 的数列 \((x_n)\)，都有 \(f(x_n)\to L\)。
:::

事实上，设极限为 \(L\)。对 \(\varepsilon>0\)，取定义 1.3.1 中的 \(\delta>0\)。若 \(x_n\to a\) 且 \(x_n\ne a\)，则存在 \(N\) 使 \(n\ge N\) 时 \(0<|x_n-a|<\delta\)，于是 \(n\ge N\) 时 \(|f(x_n)-L|<\varepsilon\)，即 \(f(x_n)\to L\)。

反之，设序列条件成立而极限不为 \(L\)。按定义 1.3.1 的否定，存在 \(\varepsilon_0>0\)，使得对每个 \(\delta>0\) 都有 \(x\in D\) 满足 \(0<|x-a|<\delta\) 且 \(|f(x)-L|\ge\varepsilon_0\)。对 \(\delta=1/n\) 依次选取这样的 \(x_n\)，则 \(x_n\in D\setminus\{a\}\)，\(x_n\to a\)，但 \(|f(x_n)-L|\ge\varepsilon_0\) 对一切 \(n\) 成立，与 \(f(x_n)\to L\) 矛盾。

:::prop 命题 1.3.4（函数极限的代数运算）
设 \(a\) 是 \(D\) 的聚点，\(\lim_{x\to a}f(x)=L\)，\(\lim_{x\to a}g(x)=M\)。则
\[
\lim_{x\to a}(f+g)(x)=L+M,\qquad
\lim_{x\to a}(fg)(x)=LM,\qquad
\lim_{x\to a}cf(x)=cL\quad(c\in\mathbb R).
\]
若 \(M\ne0\)，则存在 \(\delta_0>0\)，使 \(0<|x-a|<\delta_0\) 时 \(g(x)\ne0\)，并且
\[
\lim_{x\to a}\frac{f(x)}{g(x)}=\frac{L}{M}.
\]
:::

事实上，对任意趋于 \(a\) 的 \(x_n\in D\setminus\{a\}\)，由定理 1.3.3 有 \(f(x_n)\to L\)，\(g(x_n)\to M\)。由命题 1.1.3，它们的和、积、数乘及（当 \(M\ne0\) 时的）商分别收敛于 \(L+M\)、\(LM\)、\(cL\)、\(L/M\)。再由定理 1.3.3 的序列刻画即得函数极限。商式要求分母在 \(a\) 附近非零：当 \(M\ne0\) 时，取 \(\varepsilon_0=|M|/2\)，由 \(g(x)\to M\) 得 \(\delta_0>0\)，使 \(0<|x-a|<\delta_0\) 时 \(|g(x)-M|<|M|/2\)，从而 \(g(x)\ne0\)。

:::prop 命题 1.3.5（保序与夹逼）
设 \(a\) 是 \(D\) 的聚点，且在 \(a\) 的某个去心邻域内 \(f(x)\le g(x)\)。若 \(\lim_{x\to a}f(x)=L\)，\(\lim_{x\to a}g(x)=M\)，则 \(L\le M\)。若还有 \(h:D\to\mathbb R\) 满足 \(f(x)\le h(x)\le g(x)\)，且 \(L=M\)，则 \(\lim_{x\to a}h(x)=L\)。
:::

事实上，对任意满足 \(x_n\in D\setminus\{a\}\)、\(x_n\to a\) 的数列，最终有 \(f(x_n)\le g(x_n)\)，故由命题 1.1.3 的保序性得 \(L\le M\)。在夹逼情形，对 \(\varepsilon>0\)，取 \(N\) 使 \(n\ge N\) 时 \(L-\varepsilon<f(x_n)\le h(x_n)\le g(x_n)<L+\varepsilon\)，故 \(h(x_n)\to L\)。再由定理 1.3.3 得结论。

:::def 定义 1.3.6（单侧极限、无穷极限与无穷远处的极限）
设 \(D\subseteq\mathbb R\)，\(f:D\to\mathbb R\)。

1. 若 \(a\) 是 \(D\cap(a,\infty)\) 的聚点，则 \(L^+:=\lim_{x\to a^+}f(x)\) 表示：对任意 \(\varepsilon>0\)，存在 \(\delta>0\)，使 \(x\in D\) 且 \(a<x<a+\delta\) 时 \(|f(x)-L^+|<\varepsilon\)。左侧极限 \(\lim_{x\to a^-}f(x)\) 在 \(D\cap(-\infty,a)\) 上对称定义。
2. 设 \(a\) 是 \(D\) 的聚点。\(\lim_{x\to a}f(x)=+\infty\) 表示：对任意 \(M>0\)，存在 \(\delta>0\)，使 \(x\in D\) 且 \(0<|x-a|<\delta\) 时 \(f(x)>M\)。类似地定义 \(-\infty\)。
3. 当 \(D\) 包含某个 \((A,\infty)\) 时，\(\lim_{x\to+\infty}f(x)=L\) 表示：对任意 \(\varepsilon>0\)，存在 \(A_0>A\)，使 \(x\in D\) 且 \(x>A_0\) 时 \(|f(x)-L|<\varepsilon\)。对 \(x\to-\infty\) 对称定义。
:::

若 \(a\) 同时是 \(D\cap(a,\infty)\) 与 \(D\cap(-\infty,a)\) 的聚点，则由定义直接可见：\(\lim_{x\to a}f(x)=L\) 当且仅当 \(\lim_{x\to a^+}f(x)=\lim_{x\to a^-}f(x)=L\)。事实上，两个单侧条件分别覆盖 \(a\) 左右两侧的去心邻域，取公共的 \(\delta\) 即得双边极限；反过来，双边极限的 \(\delta\) 直接限制到每一侧即可。单侧极限与无穷极限的代数法则可在两个极限都有限且分母极限非零时逐条验证，留作读者核对；后文只使用定义本身与有限极限的法则。

## 1.4 连续性

:::def 定义 1.4.1（连续与一致连续）
设 \(D\subseteq\mathbb R\)，\(f:D\to\mathbb R\)，\(a\in D\)。若对任意 \(\varepsilon>0\)，存在 \(\delta>0\)，使得
\[
x\in D,\quad |x-a|<\delta\quad\Longrightarrow\quad |f(x)-f(a)|<\varepsilon,
\]
则称 \(f\) 在 \(a\) **连续**。若 \(f\) 在 \(D\) 的每一点连续，则称 \(f\) 在 \(D\) 上**连续**。若对任意 \(\varepsilon>0\)，存在仅依赖于 \(\varepsilon\) 的 \(\delta>0\)，使对一切 \(x,y\in D\)，
\[
|x-y|<\delta\quad\Longrightarrow\quad |f(x)-f(y)|<\varepsilon,
\]
则称 \(f\) 在 \(D\) 上**一致连续**。
:::

:::prop 命题 1.4.2（连续函数的运算与复合）
设 \(f,g:D\to\mathbb R\) 在 \(a\in D\) 连续，\(c\in\mathbb R\)。则 \(f+g\)、\(fg\)、\(cf\) 在 \(a\) 连续。若 \(g(a)\ne0\)，则 \(f/g\) 在 \(a\) 的某个邻域内有定义，并在 \(a\) 连续。若 \(h:E\to\mathbb R\) 在 \(a\) 连续且 \(h(E)\subseteq D\)，而 \(f\) 在 \(h(a)\) 连续，则 \(f\circ h:E\to\mathbb R\) 在 \(a\) 连续。特别地，每个多项式在 \(\mathbb R\) 上连续，有理函数在其分母不为零的点连续。
:::

事实上，由定义 1.4.1，\(f\) 在 \(a\) 连续当且仅当：对每个满足 \(x_n\in D\)、\(x_n\to a\) 的数列，都有 \(f(x_n)\to f(a)\)。这由定理 1.3.3 应用于去心邻域并单独处理 \(x_n=a\) 的情形得到。于是和、积、商的连续性由命题 1.1.3 的序列法则得到；复合的连续性由
\[
x_n\to a\ \Rightarrow\ h(x_n)\to h(a)\ \Rightarrow\ f(h(x_n))\to f(h(a))
\]
得到。常函数与恒等函数 \(x\mapsto x\) 连续，反复使用乘积与加法可知每个多项式连续；商的情形再由除法法则得到。

:::def 定义 1.4.3（间断点的分类）
设 \(a\) 是 \(f\) 的间断点（即 \(f\) 在 \(a\) 不连续或 \(f\) 在 \(a\) 无定义），且 \(f\) 在 \(a\) 的某个去心邻域内有定义。若左、右单侧极限 \(\lim_{x\to a^-}f(x)\) 与 \(\lim_{x\to a^+}f(x)\) 都存在且有限，则称 \(a\) 为 \(f\) 的**第一类间断点**；否则称为**第二类间断点**。在第一类中，两个单侧极限存在且相等时，因 \(a\) 是间断点，公共值必不等于 \(f(a)\) 或 \(f\) 在 \(a\) 无定义，此时称 \(a\) 为**可去间断点**；若两个单侧极限有限但不相等，称 \(a\) 为**跳跃间断点**。
:::

:::thm 定理 1.4.4（最值定理）
若 \(f:[a,b]\to\mathbb R\) 连续，则 \(f\) 在 \([a,b]\) 上有界，并且存在 \(u,v\in[a,b]\)，使
\[
f(u)=\max_{x\in[a,b]}f(x),\qquad f(v)=\min_{x\in[a,b]}f(x).
\]
:::

事实上，先证上有界。若否，则对每个 \(n\ge1\) 存在 \(x_n\in[a,b]\) 使 \(f(x_n)>n\)。由定理 1.2.3，存在子列 \(x_{n_k}\to x\)。由 \(a\le x_{n_k}\le b\) 及极限保序性得 \(a\le x\le b\)。由 \(f\) 连续，\(f(x_{n_k})\to f(x)\)，故收敛数列有界；但 \(f(x_{n_k})\ge n_k\to\infty\)，矛盾。下界同理（考虑 \(-f\)）。于是 \(M:=\sup_{x\in[a,b]}f(x)\) 是有限实数。由上确界的定义，对每个 \(n\) 存在 \(y_n\in[a,b]\) 使 \(M-\frac1n<f(y_n)\le M\)。再次用定理 1.2.3 取子列 \(y_{n_k}\to y\in[a,b]\)；由连续性 \(f(y_{n_k})\to f(y)\)，再由两侧夹逼得 \(f(y)=M\)。最小值的存在可对 \(-f\) 应用上述结论。

:::thm 定理 1.4.5（介值定理）
若 \(f:[a,b]\to\mathbb R\) 连续，且 \(f(a)<\gamma<f(b)\)，则存在 \(c\in(a,b)\) 使 \(f(c)=\gamma\)。当 \(f(a)>\gamma>f(b)\) 时结论同样成立。
:::

事实上，设 \(f(a)<\gamma<f(b)\)；另一情形对 \(-f\) 应用。令 \(a_0=a\)，\(b_0=b\)。递归构造闭区间列 \(I_n=[a_n,b_n]\) 满足 \(I_{n+1}\subseteq I_n\)，
\[
f(a_n)<\gamma<f(b_n),\qquad b_n-a_n=\frac{b-a}{2^n}.
\]
若在第 \(n\) 步有 \(f((a_n+b_n)/2)=\gamma\)，则已经得到所需点。否则令 \(m_n=(a_n+b_n)/2\)；若 \(f(m_n)<\gamma\)，置 \(a_{n+1}=m_n\)，\(b_{n+1}=b_n\)；若 \(f(m_n)>\gamma\)，置 \(a_{n+1}=a_n\)，\(b_{n+1}=m_n\)。这样归纳地得到区间列。由例 1.1.4，\(2^{-n}\to0\)，故 \(b_n-a_n\to0\)，定理 1.2.2 给出唯一的 \(c\in\bigcap_nI_n\)。于是 \(a_n\to c\)，\(b_n\to c\)。由连续性 \(f(a_n)\to f(c)\)，\(f(b_n)\to f(c)\)；又 \(f(a_n)<\gamma<f(b_n)\)，取极限得 \(f(c)\le\gamma\) 与 \(f(c)\ge\gamma\)，故 \(f(c)=\gamma\)。由严格不等式可知 \(c\ne a,b\)。

:::thm 定理 1.4.6（Heine–Cantor 定理）
若 \(f:[a,b]\to\mathbb R\) 连续，则 \(f\) 在 \([a,b]\) 上一致连续。
:::

事实上，若 \(f\) 在 \([a,b]\) 上不一致连续，则存在 \(\varepsilon_0>0\)，使对每个 \(\delta>0\) 都有 \(x,y\in[a,b]\) 满足 \(|x-y|<\delta\) 而 \(|f(x)-f(y)|\ge\varepsilon_0\)。取 \(\delta=1/n\)，得 \(x_n,y_n\in[a,b]\) 满足
\[
|x_n-y_n|<\frac1n,\qquad |f(x_n)-f(y_n)|\ge\varepsilon_0.
\]
由定理 1.2.3，\((x_n)\) 有子列 \(x_{n_k}\to x\in[a,b]\)。由
\[
|y_{n_k}-x|\le |y_{n_k}-x_{n_k}|+|x_{n_k}-x|<\frac1{n_k}+|x_{n_k}-x|\to0
\]
得 \(y_{n_k}\to x\)。由 \(f\) 在 \(x\) 连续，\(f(x_{n_k})\to f(x)\) 且 \(f(y_{n_k})\to f(x)\)，故
\[
|f(x_{n_k})-f(y_{n_k})|\le |f(x_{n_k})-f(x)|+|f(x)-f(y_{n_k})|\to0,
\]
与它不小于 \(\varepsilon_0\) 矛盾。

:::thm 定理 1.4.7（连续单射的严格单调性与反函数）
设 \(I\) 为区间，\(f:I\to\mathbb R\) 连续且单射。则 \(f\) 在 \(I\) 上严格单调，值域 \(J:=f(I)\) 是区间，并且反函数 \(f^{-1}:J\to I\) 连续。
:::

事实上，先证对任意 \(x<y<z\)，\(f(y)\) 严格位于 \(f(x)\) 与 \(f(z)\) 之间。若 \(f(y)>\max\{f(x),f(z)\}\)，取 \(\gamma\) 满足 \(\max\{f(x),f(z)\}<\gamma<f(y)\)。在 \([x,y]\) 与 \([y,z]\) 上分别用介值定理，得 \(u\in(x,y)\)、\(v\in(y,z)\) 使 \(f(u)=f(v)=\gamma\)，与单射矛盾；若 \(f(y)<\min\{f(x),f(z)\}\) 同理。现取定 \(x_0<x_1\)。若 \(f(x_0)<f(x_1)\)，则对 \(x>x_1\)，三点 \(x_0<x_1<x\) 的夹在性质给出 \(f(x_1)<f(x)\)；对 \(x_0<x<x_1\) 给 \(f(x_0)<f(x)<f(x_1)\)；对 \(x<x_0\)，由 \(f(x_0)\) 夹在 \(f(x)\) 与 \(f(x_1)\) 之间且 \(f(x_0)<f(x_1)\)，得 \(f(x)<f(x_0)\)。故 \(f\) 严格递增。若 \(f(x_0)>f(x_1)\)，同理得严格递减。值域为区间由介值定理直接得到：若 \(f(x),f(z)\in J\) 且 \(f(x)<\gamma<f(z)\)，则在 \(x,z\) 之间的区间上取到 \(\gamma\)。

最后证反函数连续。只写 \(f\) 严格递增且 \(y_0=f(x_0)\) 为内点的情形，端点只取单侧，论证相同。对 \(\varepsilon>0\)，取 \(x_0-\varepsilon<x_0<x_0+\varepsilon\) 仍在 \(I\) 内（否则缩小 \(\varepsilon\)），令
\[
\delta:=\min\{f(x_0)-f(x_0-\varepsilon),\ f(x_0+\varepsilon)-f(x_0)\}>0.
\]
若 \(y\in J\) 且 \(|y-y_0|<\delta\)，则 \(f(x_0-\varepsilon)<y<f(x_0+\varepsilon)\)。若 \(f^{-1}(y)\ge x_0+\varepsilon\)，由 \(f\) 递增得 \(y\ge f(x_0+\varepsilon)\)，矛盾；若 \(f^{-1}(y)\le x_0-\varepsilon\)，则 \(y\le f(x_0-\varepsilon)\)，也矛盾。因此 \(|f^{-1}(y)-x_0|<\varepsilon\)。由 \(\varepsilon\) 的任意性，\(f^{-1}\) 在 \(y_0\) 连续。

## 本章要点

- 实数序列的极限唯一且有界；极限保持四则运算与最终不等式；子列的极限与原数列相容。
- 完备性的工作形式：单调有界收敛、闭区间套、Bolzano–Weierstrass、Cauchy 准则。有界数列的上、下极限分别是最大与最小的子列极限，收敛当且仅当两者相等。
- 函数极限的 \(\varepsilon\)-\(\delta\) 定义可用序列刻画；极限唯一、局部有界，并满足四则运算、保序与夹逼。
- 连续函数的和、积、商与复合仍连续；闭区间上的连续函数有界、取得最值、满足介值定理，并一致连续。连续单射严格单调，其反函数连续。
- 一致连续与逐点连续不同；Heine–Cantor 定理说明在闭有界区间上两者一致。证明的关键工具是序列紧致性，而不是积分或拓扑学的一般理论。
