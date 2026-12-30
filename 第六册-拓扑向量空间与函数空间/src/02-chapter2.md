# 第 2 章　Hahn–Banach 定理与线性算子的三条基本定理

> 本章的四个定理构成线性泛函分析的骨架。Hahn–Banach 定理把子空间上的线性泛函延拓到全空间而不增加界；Banach–Steinhaus 定理把逐点有界提升为一致有界；开映射定理与闭图像定理把“满射”“闭图形”这类定性假设转化为定量估计。最后引入对偶空间与弱拓扑，为紧性论证做准备。

## 2.1 Hahn–Banach 延拓定理

:::def 定义 2.1.1（次线性泛函）
设 \(X\) 是实线性空间。函数 \(p:X\to\mathbb R\) 称为**次线性泛函**，若
\[
p(x+y)\le p(x)+p(y),\qquad p(tx)=tp(x)\qquad(x,y\in X,\ t\ge0).
\]
半范数是次线性泛函的特例；次线性泛函不必非负，也不必对称。
:::

:::thm 定理 2.1.2（实 Hahn–Banach 定理）
设 \(X\) 是实线性空间，\(p:X\to\mathbb R\) 次线性，\(M\subseteq X\) 是线性子空间，\(f:M\to\mathbb R\) 线性，且
\[
f(x)\le p(x)\qquad(x\in M).
\]
则存在线性泛函 \(F:X\to\mathbb R\)，使 \(F|_M=f\) 且 \(F(x)\le p(x)\) 对一切 \(x\in X\) 成立。
:::

事实上，考虑所有二元组 \((N,g)\)：\(N\) 是包含 \(M\) 的子空间，\(g:N\to\mathbb R\) 线性，\(g|_M=f\) 且 \(g\le p\) 在 \(N\) 上成立。以“\(N_1\subseteq N_2\) 且 \(g_2|_{N_1}=g_1\)”为序，这是偏序集且由 \((M,f)\) 非空。任一链 \(\{(N_i,g_i)\}\) 的上界可取
\[
N:=\bigcup_iN_i,\qquad g(x):=g_i(x)\quad(x\in N_i).
\]
链的条件保证 \(g\) 良定义、线性且 \(g\le p\)。由 Zorn 引理，存在极大元 \((N,g)\)。若 \(N\ne X\)，取 \(x_0\in X\setminus N\)。对实数 \(c\)，在 \(N\oplus\mathbb R x_0\) 上定义
\[
\widetilde g(x+tx_0):=g(x)+tc\qquad(x\in N,\ t\in\mathbb R).
\]
要使 \(\widetilde g\le p\)，只需对 \(t>0\) 与 \(t<0\) 分别要求
\[
c\le\frac{p(x+tx_0)-g(x)}{t},\qquad
c\ge\frac{g(x)-p(x-tx_0)}{t}\qquad(x\in N,\ t>0).
\]
这两组不等式的右、左端可以比较：对 \(x,y\in N\) 及 \(s,t>0\)，由 \(g\le p\)、线性与次线性，
\[
tg(x)+sg(y)=g(tx+sy)\le p(tx+sy)=p\bigl(t(x-sx_0)+s(y+tx_0)\bigr)
\le t\,p(x-sx_0)+s\,p(y+tx_0).
\]
移项即得
\[
\frac{g(x)-p(x-sx_0)}{s}\le\frac{p(y+tx_0)-g(y)}{t}.
\]
故可取 \(c\) 介于左端全体之上确界与右端全体之下确界之间。于是 \(\widetilde g\) 满足 \(\widetilde g\le p\)，与 \((N,g)\) 的极大性矛盾。因此 \(N=X\)，定理得证。

:::cor 推论 2.1.3（复 Hahn–Banach 定理）
设 \(X\) 是复线性空间，\(p:X\to\mathbb R\) 满足
\[
p(x+y)\le p(x)+p(y),\qquad p(\lambda x)=|\lambda|p(x)\qquad(x,y\in X,\ \lambda\in\mathbb C).
\]
设 \(M\subseteq X\) 是复子空间，\(f:M\to\mathbb C\) 是复线性泛函且 \(|f(x)|\le p(x)\) 在 \(M\) 上成立。则存在复线性 \(F:X\to\mathbb C\)，使 \(F|_M=f\) 且 \(|F(x)|\le p(x)\) 对一切 \(x\in X\) 成立。
:::

事实上，写 \(f=u+iv\)，其中 \(u=\operatorname{Re}f\)，\(v=\operatorname{Im}f\) 是实线性泛函。对 \(x\in M\)，\(f(ix)=i f(x)\)，比较实部得 \(u(ix)=-v(x)\)，即 \(v(x)=-u(ix)\)。对实线性泛函 \(u\) 应用定理 2.1.2（把 \(X\) 看成实空间），得到实线性 \(U:X\to\mathbb R\)，满足 \(U|_M=u\) 与 \(U\le p\) 在 \(X\) 上成立。由 \(p(-x)=p(x)\)，也有 \(-U(x)=U(-x)\le p(x)\)，故 \(|U(x)|\le p(x)\)。令
\[
F(x):=U(x)-iU(ix).
\]
则 \(F\) 实线性，且
\[
F(ix)=U(ix)-iU(-x)=U(ix)+iU(x)=i\bigl(U(x)-iU(ix)\bigr)=iF(x),
\]
所以 \(F\) 复线性；对 \(x\in M\)，\(F(x)=u(x)-iu(ix)=u(x)+iv(x)=f(x)\)。最后，对任意 \(x\)，取 \(\theta\in\mathbb R\) 使 \(e^{-i\theta}F(x)=|F(x)|\)。则
\[
|F(x)|=\operatorname{Re}\bigl(e^{-i\theta}F(x)\bigr)
=\operatorname{Re}F(e^{-i\theta}x)=U(e^{-i\theta}x)
\le p(e^{-i\theta}x)=p(x),
\]
这里用了 \(F\) 的复线性与 \(U\le p\)。

:::cor 推论 2.1.4（保范延拓）
设 \(X\) 是赋范空间，\(M\subseteq X\) 是线性子空间，\(f\in M^*\)。则存在 \(F\in X^*\) 使 \(F|_M=f\) 且 \(\lVert F\rVert=\lVert f\rVert\)。
:::

事实上，在 \(M\) 上定义
\[
p(x):=\lVert f\rVert\,\lVert x\rVert\qquad(x\in X).
\]
它是半范数，且对 \(x\in M\) 有 \(|f(x)|\le p(x)\)。由定理 2.1.2（实情形）或推论 2.1.3（复情形），得到线性延拓 \(F\) 满足 \(|F(x)|\le p(x)=\lVert f\rVert\,\lVert x\rVert\)，故 \(\lVert F\rVert\le\lVert f\rVert\)。另一方面 \(F\) 延拓 \(f\)，故 \(\lVert F\rVert\ge\lVert f\rVert\)，从而等号成立。

:::prop 命题 2.1.5（对偶空间分离点与范数）
设 \(X\) 是赋范空间。对每个 \(x\in X\)，
\[
\lVert x\rVert=\sup_{\lVert f\rVert\le1}|f(x)|=\max_{\lVert f\rVert\le1}|f(x)|.
\]
特别地，若 \(x\ne0\)，存在 \(f\in X^*\) 使 \(\lVert f\rVert=1\) 且 \(f(x)=\lVert x\rVert\)；因此 \(X^*\) **分离点**，且当 \(X\ne\{0\}\) 时 \(X^*\ne\{0\}\)。
:::

事实上，上界 \(|f(x)|\le\lVert f\rVert\,\lVert x\rVert\) 给出 \(\sup\le\lVert x\rVert\)。若 \(x\ne0\)，在子空间 \(\mathbb Kx\) 上定义
\[
g(\alpha x):=\alpha\lVert x\rVert.
\]
则 \(g\) 线性且 \(\lVert g\rVert=1\)。由推论 2.1.4 取保范延拓 \(f\)，则 \(f(x)=\lVert x\rVert\)。当 \(x=0\) 时结论显然。最大值由上述 \(f\) 取得。

:::thm 定理 2.1.6（Hahn–Banach 的几何形式）
设 \(X\) 是实拓扑向量空间，\(A,B\subseteq X\) 是非空凸集，\(A\) 开且 \(A\cap B=\varnothing\)。则存在连续实线性泛函 \(f:X\to\mathbb R\) 及 \(c\in\mathbb R\)，使
\[
f(a)<c\le f(b)\qquad(a\in A,\ b\in B).
\]
:::

证明思路：令 \(C:=A-B\)，它是包含于 \(X\setminus\{0\}\) 的开凸集。取 \(a_0\in C\)，则 \(D:=C-a_0\) 是含 \(0\) 的开凸集且 \(-a_0\notin D\)。\(D\) 吸收（它是原点的邻域），其 Minkowski 泛函
\[
p_D(x)=\inf\{t>0:x\in tD\}
\]
是次线性泛函，且由 \(D\) 开可知 \(p_D\) 连续。在直线 \(\mathbb R(-a_0)\) 上定义 \(g(-a_0)=1\)，由 \(-a_0\notin D\) 得 \(p_D(-a_0)\ge1\)，故 \(g\le p_D\)。由定理 2.1.2 延拓为线性 \(f\) 满足 \(f\le p_D\)。对 \(c=a-b\in C\)，写 \(c-a_0\in D\)，则
\[
f(c)=-1+f(c-a_0)\le-1+p_D(c-a_0)<0,
\]
故 \(f(a)<f(b)\) 对一切 \(a\in A,b\in B\) 成立。连续性来自 \(|f(x)|\le\max\{p_D(x),p_D(-x)\}\) 在 \(0\) 的某邻域上有界。最后令 \(c:=\sup_{a\in A}f(a)\)；由于 \(A\) 开且 \(f\not\equiv0\)，\(f(A)\) 是开区间，故 \(f(a)<c\)，而 \(c\le f(b)\) 由 \(f(a)<f(b)\) 对一切 \(a,b\) 得到。

## 2.2 Banach–Steinhaus 一致有界原理

:::thm 定理 2.2.1（Banach–Steinhaus）
设 \(X\) 是 Banach 空间，\(Y\) 是赋范空间，\(\{T_i\}_{i\in I}\subseteq B(X,Y)\)。若对每个 \(x\in X\)，
\[
\sup_{i\in I}\lVert T_ix\rVert<\infty,
\]
则
\[
\sup_{i\in I}\lVert T_i\rVert<\infty.
\]
:::

事实上，对 \(n\in\mathbb N\) 令
\[
A_n:=\{x\in X:\sup_{i\in I}\lVert T_ix\rVert\le n\}.
\]
由每个 \(T_i\) 的连续性与 \(\{T_ix\}\) 的逐点有界性，\(A_n\) 是闭集且 \(X=\bigcup_{n=1}^\infty A_n\)。由 Baire 纲定理（第五册），某个 \(A_N\) 具有非空内部。取 \(x_0\in X\) 与 \(r>0\) 使 \(x_0+rB_X\subseteq A_N\)，其中 \(B_X\) 是开单位球。于是 \(x_0\in A_N\)，且对 \(\lVert y\rVert<1\) 有 \(x_0+ry\in A_N\)。故
\[
\lVert T_i(ry)\rVert\le\lVert T_i(x_0+ry)\rVert+\lVert T_ix_0\rVert\le2N.
\]
对所有 \(\lVert y\rVert<1\) 取上确界，得 \(\lVert T_i\rVert\le2N/r\)，与 \(i\) 无关；因此 \(\sup_i\lVert T_i\rVert\le2N/r<\infty\)。

:::cor 推论 2.2.2（逐点极限）
设 \(X\) 是 Banach 空间，\(Y\) 是 Banach 空间，\(T_n\in B(X,Y)\)。若对每个 \(x\in X\)，极限 \(Tx:=\lim_{n\to\infty}T_nx\) 存在，则 \(T\in B(X,Y)\) 且
\[
\lVert T\rVert\le\liminf_{n\to\infty}\lVert T_n\rVert<\infty.
\]
:::

事实上，每个 \(x\) 出发的序列 \(\{T_nx\}\) 收敛，故有界；由定理 2.2.1，\(\sup_n\lVert T_n\rVert<\infty\)。显见 \(T\) 线性；且
\[
\lVert Tx\rVert=\lim_{n\to\infty}\lVert T_nx\rVert\le\liminf_n\lVert T_n\rVert\,\lVert x\rVert,
\]
故 \(T\) 有界并满足所给估计。

:::prop 命题 2.2.3（Fréchet 空间版本）
设 \(X\) 是 Fréchet 空间，\(Y\) 是局部凸拓扑向量空间。若线性映射族 \(T_i:X\to Y\) 连续且**逐点有界**（即对每个 \(x\)，\(\{T_ix\}\) 在 \(Y\) 中有界），则 \(\{T_i\}\) **等度连续**：对每个 \(0\) 的邻域 \(V\subseteq Y\)，存在 \(0\) 的邻域 \(U\subseteq X\) 使 \(T_i(U)\subseteq V\) 对一切 \(i\) 成立。

这里 \(B\subseteq Y\) 有界指：对每个 \(0\) 的邻域 \(V\)，存在 \(t>0\) 使 \(B\subseteq tV\)。
:::

事实上，取 \(Y\) 中闭绝对凸的 \(0\) 的邻域 \(V\)。逐点有界给出
\[
X=\bigcup_{n=1}^\infty A_n,\qquad A_n:=\{x:T_ix\in nV\ \forall i\}.
\]
每个 \(A_n\) 闭（\(T_i\) 连续，\(V\) 闭）；由 \(X\) 完备可度量，Baire 定理给出某个 \(A_n\) 含一个开球，例如 \(x_0+U_0\subseteq A_n\)。于是 \(x_0\in A_n\)，且对 \(x\in U_0\)，
\[
T_ix=T_i(x_0+x)-T_ix_0\in nV-nV\subseteq2nV,
\]
这里用了 \(V\) 是绝对凸的。故 \(T_i(U_0)\subseteq2nV\)。令 \(U:=(2n)^{-1}U_0\)，它仍是 \(0\) 的邻域，于是 \(T_i(U)=(2n)^{-1}T_i(U_0)\subseteq V\)。由于闭绝对凸邻域构成邻域基，等度连续性得证。

:::ex 例 2.2.4（完备性不可去掉）
设 \(X=c_{00}\) 是仅有有限个非零项的序列空间，赋以上确界范数。定义 \(T_n(x):=nx_n\)。对每个 \(x\in c_{00}\)，只有有限个 \(n\) 使 \(x_n\ne0\)，故 \(\sup_n|T_nx|<\infty\)。但 \(\lVert T_n\rVert=n\)（在标准基向量 \(e_n\) 处取到），故 \(\sup_n\lVert T_n\rVert=\infty\)。这说明定理 2.2.1 中 \(X\) 的完备性不可去掉。
:::

## 2.3 开映射定理与闭图像定理

:::thm 定理 2.3.1（开映射定理）
设 \(X,Y\) 是 Banach 空间，\(T\in B(X,Y)\) 是满射。则 \(T\) 是开映射：对每个开集 \(U\subseteq X\)，\(T(U)\) 是 \(Y\) 中的开集。
:::

事实上，记 \(B_X\) 为 \(X\) 的开单位球。只需证明 \(T(B_X)\) 包含某个 \(0\) 的邻域：因为若 \(U\) 开且 \(x\in U\)，取 \(r>0\) 使 \(x+rB_X\subseteq U\)，则
\[
T(x)+rT(B_X)\subseteq T(U);
\]
若 \(T(B_X)\) 包含一个球，则 \(T(U)\) 也包含 \(0\) 的某个球经平移得到的球。

由于 \(T\) 满射，\(Y=T(X)=\bigcup_{n=1}^\infty T(nB_X)\)。\(Y\) 完备，Baire 定理给出某个 \(n\) 使 \(\overline{T(nB_X)}\) 有非空内部。记 \(W:=\overline{T(B_X)}\)；由伸缩的连续性，\(\overline{T(nB_X)}=nW\)，故 \(W\) 有非空内部。又 \(W\) 凸且对称（\(B_X\) 凸且对称），若 \(W\) 包含球 \(B_Y(y,\varepsilon)\)，则由对称性也包含 \(B_Y(-y,\varepsilon)\)，于是由凸性
\[
B_Y(y,\varepsilon)+B_Y(-y,\varepsilon)\subseteq2W,
\]
即 \(B_Y(0,\varepsilon)\subseteq W\)。因此存在 \(\delta>0\) 使
\[
\overline{T(B_X)}\supseteq B_Y(0,\delta).
\]

今证 \(B_Y(0,\delta)\subseteq T(2B_X)\)。取 \(y\in B_Y(0,\delta)\)。由 \(\overline{T(B_X)}\supseteq B_Y(0,\delta)\)，可取 \(x_1\in B_X\) 使 \(\lVert y-Tx_1\rVert<\delta/2\)。设已取 \(x_1,\dots,x_{k-1}\)，使
\[
y_{k-1}:=y-\sum_{j=1}^{k-1}Tx_j\in B_Y(0,\delta/2^{k-1}).
\]
对 \(W\) 缩放：\(\overline{T(2^{-(k-1)}B_X)}=2^{-(k-1)}W\supseteq B_Y(0,\delta/2^{k-1})\)，故存在 \(x_k\in2^{-(k-1)}B_X\) 使
\[
\lVert y_{k-1}-Tx_k\rVert<\delta/2^k.
\]
递归得到 \((x_k)\)，满足 \(\lVert x_k\rVert<2^{-(k-1)}\)，故 \(\sum_k\lVert x_k\rVert<2\)。因 \(X\) Banach，\(x:=\sum_{k=1}^\infty x_k\) 收敛且 \(\lVert x\rVert<2\)；由 \(T\) 连续，\(Tx=y\)。因此 \(y\in T(2B_X)\)。对一般 \(r>0\) 缩放可得 \(T(rB_X)\supseteq B_Y(0,r\delta/2)\)，故 \(T(B_X)\) 包含 \(B_Y(0,\delta/2)\)，从而 \(T\) 开。

:::cor 推论 2.3.2（有界逆定理）
设 \(X,Y\) 是 Banach 空间，\(T\in B(X,Y)\) 是连续线性双射。则 \(T^{-1}\) 有界，即存在 \(c>0\) 使
\[
\lVert Tx\rVert\ge c\lVert x\rVert\qquad(x\in X).
\]
:::

事实上，由定理 2.3.1，\(T\) 是开映射；双射的开映射之逆连续，故 \(T^{-1}\in B(Y,X)\)。取 \(c=\lVert T^{-1}\rVert^{-1}\) 即得不等式。

:::prop 命题 2.3.3（两个范数等价的判据）
设线性空间 \(X\) 关于两个范数 \(\lVert\cdot\rVert_1,\lVert\cdot\rVert_2\) 都完备。若存在 \(C>0\) 使
\[
\lVert x\rVert_1\le C\lVert x\rVert_2\qquad(x\in X),
\]
则两个范数等价：存在 \(c>0\) 使 \(\lVert x\rVert_2\le c\lVert x\rVert_1\)。
:::

事实上，恒等映射 \(I:(X,\lVert\cdot\rVert_2)\to(X,\lVert\cdot\rVert_1)\) 是有界线性双射，两空间均 Banach。由推论 2.3.2，其逆有界，这正是所要的不等式。

:::thm 定理 2.3.4（闭图像定理）
设 \(X,Y\) 是 Banach 空间，\(T:X\to Y\) 是线性映射（未假设连续）。若 \(T\) 的图像
\[
\Gamma(T):=\{(x,Tx):x\in X\}
\]
在 \(X\times Y\) 中闭，则 \(T\in B(X,Y)\)。
:::

事实上，在 \(\Gamma(T)\) 上赋予图范数
\[
\lVert(x,Tx)\rVert_\Gamma:=\lVert x\rVert+\lVert Tx\rVert.
\]
由于 \(\Gamma(T)\) 是 Banach 空间 \(X\times Y\) 的闭子空间，且图范数与乘积范数在 \(\Gamma(T)\) 上相同，故 \((\Gamma(T),\lVert\cdot\rVert_\Gamma)\) 是 Banach 空间。投影
\[
\pi_1:\Gamma(T)\to X,\qquad (x,Tx)\mapsto x
\]
是有界线性双射。由推论 2.3.2，\(\pi_1^{-1}\) 有界：存在 \(C>0\) 使
\[
\lVert x\rVert+\lVert Tx\rVert\le C\lVert x\rVert\qquad(x\in X),
\]
从而 \(\lVert Tx\rVert\le C\lVert x\rVert\)，即 \(T\) 有界。

:::ex 例 2.3.5（闭但无界的微分算子）
在 \(X=C[0,1]\) 上取上确界范数，令
\[
D(D):=C^1[0,1]\subseteq X,\qquad Df:=f'.
\]
则 \(D\) 的图像在 \(X\times X\) 中闭。事实上，若 \(f_n\to f\) 且 \(f_n'\to g\) 在 \(X\) 中一致收敛，则由微积分基本定理
\[
f_n(x)=f_n(0)+\int_0^x f_n'(t)\,dt
\]
令 \(n\to\infty\) 得 \(f(x)=f(0)+\int_0^x g(t)\,dt\)，故 \(f\in C^1[0,1]\) 且 \(f'=g\)。但 \(D\) 无界：取 \(f_n(t)=t^n\)，则 \(\lVert f_n\rVert\le1\) 而 \(\lVert Df_n\rVert=n\)。这里的 \(D\) 定义在真稠子空间 \(C^1[0,1]\) 上，不是全空间 \(X\) 上的线性映射；这说明闭图像定理要求 \(T\) 定义在整个 Banach 空间上。
:::

## 2.4 对偶空间与弱拓扑初步

:::def 定义 2.4.1（对偶空间）
设 \(X\) 是赋范空间，\(X^*:=B(X,\mathbb K)\) 为 \(X\) 上连续线性泛函的全体，称为 \(X\) 的**对偶空间**（或共轭空间）。对 \(f\in X^*\)，其范数为
\[
\lVert f\rVert:=\sup_{\lVert x\rVert\le1}|f(x)|.
\]
对一般拓扑向量空间 \(X\)，\(X^*\) 表示 \(X\) 上连续线性泛函的全体；此时不定义统一范数。
:::

:::prop 命题 2.4.2（对偶空间是 Banach 空间）
若 \(X\) 是赋范空间，则 \(X^*\) 关于上述范数是 Banach 空间。
:::

事实上，设 \((f_n)\) 是 \(X^*\) 中的 Cauchy 列。对每个 \(x\in X\)，
\[
|f_n(x)-f_m(x)|\le\lVert f_n-f_m\rVert\,\lVert x\rVert\to0,
\]
故极限 \(f(x):=\lim_nf_n(x)\) 存在。显然 \(f\) 线性，且 \(\lVert f\rVert\le\sup_n\lVert f_n\rVert<\infty\)。给定 \(\varepsilon>0\)，取 \(N\) 使 \(n,m\ge N\) 时 \(\lVert f_n-f_m\rVert\le\varepsilon\)。对 \(\lVert x\rVert\le1\) 取 \(m\to\infty\) 得 \(|f_n(x)-f(x)|\le\varepsilon\)，故 \(\lVert f_n-f\rVert\to0\)。所以 \(X^*\) 完备。

:::def 定义 2.4.3（弱拓扑与弱星拓扑）
设 \(X\) 是赋范空间。由半范数族
\[
p_f(x):=|f(x)|\qquad(f\in X^*)
\]
按命题 1.2.4 诱导的拓扑称为 \(X\) 上的**弱拓扑**，记作 \(\sigma(X,X^*)\)。类似地，在 \(X^*\) 上由
\[
q_x(f):=|f(x)|\qquad(x\in X)
\]
诱导的拓扑称为**弱星拓扑**，记作 \(\sigma(X^*,X)\)。两者的基本邻域分别形如
\[
\{y:|f_j(y-x)|<\varepsilon,\ j=1,\dots,n\},\qquad
\{g:|(g-f)(x_j)|<\varepsilon,\ j=1,\dots,n\}.
\]
:::

:::prop 命题 2.4.4（弱拓扑的基本性质）
设 \(X\) 是赋范空间。则：

1. \(\sigma(X,X^*)\) 是局部凸 Hausdorff 拓扑，且粗于范数拓扑；若 \(\dim X=\infty\)，则严格粗于范数拓扑。
2. \(\sigma(X,X^*)\) 中的连续线性泛函恰为 \(X^*\) 中的元素。即 \((X,\sigma(X,X^*))^*=X^*\)。
3. \(\sigma(X^*,X)\) 是 \(X^*\) 上的局部凸 Hausdorff 拓扑，且每个 \(x\in X\) 给出的赋值泛函 \(\widehat x(f)=f(x)\) 连续。
:::

事实上，1：由定义，弱拓扑由半范数族诱导，故局部凸；由命题 2.1.5，\(X^*\) 分离点，故由命题 1.2.4 它是 Hausdorff 的。弱邻域由有限个 \(|f_j(x)|<\varepsilon\) 定义，故弱开集是范数开集，弱拓扑粗于范数拓扑。若 \(\dim X=\infty\)，开单位球不是弱开集：否则存在有限个 \(f_1,\dots,f_n\in X^*\) 与 \(\varepsilon>0\) 使
\[
\{x:|f_j(x)|<\varepsilon,\ j\le n\}\subseteq\{x:\lVert x\rVert<1\}.
\]
但 \(\bigcap_{j=1}^n\ker f_j\) 的余维不超过 \(n\)，故包含非零向量 \(x\)；于是 \(tx\) 对一切 \(t\) 都属于该邻域，却不一定属于单位球，取 \(|t|\) 大便矛盾。因此弱拓扑严格粗于范数拓扑。

2：若 \(\varphi\) 在弱拓扑下连续，则存在弱基本邻域 \(U=\{x:|f_j(x)|<\varepsilon\}\) 使 \(|\varphi(x)|<1\) 在 \(U\) 上成立。于是 \(\bigcap_j\ker f_j\subseteq\ker\varphi\)。因为 \(\bigcap_j\ker f_j\) 是有限余维的，\(\varphi\) 必为 \(f_1,\dots,f_n\) 的线性组合（线性代数中的有限维商空间论证），故 \(\varphi\in X^*\)。反之，\(X^*\) 的每个元素按弱拓扑的定义连续。

3：同理，\(q_x\) 是半范数族，且由 \(f\ne g\) 存在 \(x\) 使 \(f(x)\ne g(x)\)，它们分离点，故 \(\sigma(X^*,X)\) 是局部凸 Hausdorff 拓扑。赋值泛函 \(\widehat x\) 关于弱星拓扑连续是定义使然。

:::rem 注 2.4.5（Banach–Alaoglu 定理）
设 \(X\) 是赋范空间，\(B_{X^*}\) 是 \(X^*\) 的闭单位球。则 \(B_{X^*}\) 在弱星拓扑 \(\sigma(X^*,X)\) 下紧。证明思路：映射
\[
\Phi:B_{X^*}\longrightarrow\prod_{x\in X}\{z\in\mathbb K:|z|\le\lVert x\rVert\},\qquad
\Phi(f):=(f(x))_{x\in X},
\]
是单射；由 Tychonoff 定理，右端是紧空间。\(\Phi(B_{X^*})\) 由线性条件 \(f(x+y)=f(x)+f(y)\)、\(f(\lambda x)=\lambda f(x)\) 与界条件 \(|f(x)|\le\lVert x\rVert\) 界定，因而是闭集。弱星拓扑正是乘积拓扑在 \(\Phi(B_{X^*})\) 上的限制，故 \(B_{X^*}\) 弱星紧。此定理不假设 \(X\) 可分或自反，是弱拓扑论证中最常用的紧性来源；本书后续只作引用，不把它作为其他结论的前提。
:::

## 本章要点

- 实 Hahn–Banach 定理：被次线性泛函 \(p\) 控制的线性泛函可以延拓并保持 \(f\le p\)；复情形由实部 \(u=\operatorname{Re}f\) 与 \(v(x)=-u(ix)\) 化归实数情形。赋范空间中子空间上的连续泛函可保范延拓。
- 后果：\(\lVert x\rVert=\max_{\lVert f\rVert\le1}|f(x)|\)，故 \(X^*\) 分离点；几何形式给出开凸集与凸集的分离。
- Banach–Steinhaus 定理：Banach 空间上逐点有界的线性算子族一致有界，证明使用 Baire 纲定理。Fréchet 空间版本为逐点有界则等度连续。\(c_{00}\) 上的例子说明完备性不可去掉。
- 开映射定理：Banach 空间之间的满射有界算子为开映射；推论是双射有界算子的逆有界、两个范数在都完备且可比较时等价。闭图像定理把“图像闭”提升为“连续”。
- 对偶空间 \(X^*\) 是 Banach 空间；弱拓扑 \(\sigma(X,X^*)\) 与弱星拓扑 \(\sigma(X^*,X)\) 均为局部凸 Hausdorff 拓扑，且 \((X,\sigma(X,X^*))^*=X^*\)。\(X^*\) 的闭单位球弱星紧（Banach–Alaoglu）。
