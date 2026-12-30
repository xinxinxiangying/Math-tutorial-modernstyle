# 第 5 章　一致结构与度量空间

> 一致连续性不属于拓扑性质：它取决于“两点有多接近”的度量，而不只是开集。本章把这种“接近程度”抽象为一致性，介绍伴随子语言，然后回到度量空间，完整构造完备化，证明 Baire 范畴定理，并在函数空间中讨论一致收敛与 Arzelà–Ascoli 定理。

## 5.1 度量空间中的一致连续性

:::def 定义 5.1.1（一致连续与 Lipschitz 映射）
设 \((X,d)\)、\((Y,d')\) 为度量空间，\(f:X\to Y\)。若对每个 \(\varepsilon>0\) 存在 \(\delta>0\)，使对一切 \(x,y\in X\)，
\[
d(x,y)<\delta\Longrightarrow d'(f(x),f(y))<\varepsilon,
\]
则称 \(f\) **一致连续**。若存在常数 \(L\ge0\) 使
\[
d'(f(x),f(y))\le L\,d(x,y)\qquad\text{对一切 }x,y\in X,
\]
则称 \(f\) 为 **Lipschitz 映射**，\(L\) 为一个 Lipschitz 常数。
:::

Lipschitz 映射一致连续（取 \(\delta=\varepsilon/(L+1)\)）；一致连续映射连续（对给定的 \(x\)，条件中的 \(\delta\) 只依赖 \(\varepsilon\)，自然给出 \(x\) 处的连续性）。但连续不一定一致连续。

:::ex 例 5.1.2
1. \(x\mapsto x^2\) 在任意有界区间 \([-M,M]\) 上一致连续：\(|x^2-y^2|=|x+y|\,|x-y|\le2M|x-y|\)，故它在 \([-M,M]\) 上 Lipschitz。它在 \(\mathbb R\) 上不一致连续：取 \(x_n=n\)、\(y_n=n+1/n\)，则 \(|x_n-y_n|\to0\)，而 \(|x_n^2-y_n^2|=2+1/n^2\ge2\)。
2. \(x\mapsto1/x\) 在 \((0,1)\) 上不一致连续：取 \(n\ge2\)，\(x_n=1/n\)、\(y_n=1/(2n)\)，则 \(|x_n-y_n|=1/(2n)\to0\) 而 \(|1/x_n-1/y_n|=|n-2n|=n\to\infty\)。在 \([1,\infty)\) 上它却是 Lipschitz 的：\(|1/x-1/y|=|x-y|/(xy)\le|x-y|\)。
3. \(x\mapsto\sin x\) 是 Lipschitz 映射，常数为 \(1\)；常值映射与恒等映射也一致连续。
:::

:::prop 命题 5.1.3（一致连续映射的运算）
1. 恒等映射与常值映射一致连续；一致连续映射的复合一致连续。
2. 一致连续映射连续；Lipschitz 映射一致连续。
3. 一致连续性依赖于所选的度量，不是拓扑性质。
:::

事实上，1、2 由定义直接验证。3：令 \(h(x)=x/(1+|x|)\)，它是 \(\mathbb R\) 到 \((-1,1)\) 的同胚，且直接验证为 1-Lipschitz。令 \(d_2(x,y)=|h(x)-h(y)|\)；这是 \(\mathbb R\) 上的度量，且因为 \(h\) 是同胚，\(d_2\) 与通常度量 \(d_1(x,y)=|x-y|\) 诱导同一拓扑。恒等映射 \((\mathbb R,d_1)\to(\mathbb R,d_2)\) 一致连续，因为 \(d_2\le d_1\)。但反向恒等映射 \((\mathbb R,d_2)\to(\mathbb R,d_1)\) 不一致连续：取 \(x_n=n\)、\(y_n=n+1\)，则
\[
d_2(x_n,y_n)=h(n+1)-h(n)=\frac{1}{(n+1)(n+2)}\to0,\qquad d_1(x_n,y_n)=1.
\]
故同一拓扑可由不同度量给出，而一致连续性不同。这正是下一节一致空间概念的出发点。

:::thm 定理 5.1.4（Heine–Cantor）
设 \(X\) 为紧致度量空间，\(Y\) 为度量空间，\(f:X\to Y\) 连续。则 \(f\) 一致连续。
:::

事实上，若 \(f\) 不一致连续，存在 \(\varepsilon>0\)，使对每个 \(n\ge1\) 有 \(x_n,y_n\in X\) 满足 \(d(x_n,y_n)<1/n\) 而 \(d'(f(x_n),f(y_n))\ge\varepsilon\)。由定理 3.6.5，紧致度量空间序列紧致，故存在子序列 \(x_{n_k}\to x\)。又
\[
d(y_{n_k},x)\le d(y_{n_k},x_{n_k})+d(x_{n_k},x)<\frac1{n_k}+d(x_{n_k},x)\to0,
\]
故 \(y_{n_k}\to x\)。由 \(f\) 在 \(x\) 连续，\(d'(f(x_{n_k}),f(x))\to0\)、\(d'(f(y_{n_k}),f(x))\to0\)，从而由三角不等式 \(d'(f(x_{n_k}),f(y_{n_k}))\to0\)，与它始终不小于 \(\varepsilon\) 矛盾。

## 5.2 一致空间初步

:::def 定义 5.2.1（一致性与伴随子）
设 \(X\) 为非空集合，\(\mathcal U\) 是 \(X\times X\) 上的滤子。若
1. 对每个 \(U\in\mathcal U\)，对角线 \(\Delta=\{(x,x):x\in X\}\subseteq U\)；
2. 对每个 \(U\in\mathcal U\)，存在 \(V\in\mathcal U\) 使 \(V^{-1}\subseteq U\)；
3. 对每个 \(U\in\mathcal U\)，存在 \(V\in\mathcal U\) 使 \(V\circ V\subseteq U\)，

则称 \(\mathcal U\) 为 \(X\) 上的一个**一致性**，\((X,\mathcal U)\) 称为**一致空间**，\(\mathcal U\) 的元素称为**伴随子**。这里
\[
V^{-1}=\{(y,x):(x,y)\in V\},\qquad
V\circ W=\{(x,z):\exists y\in X,\ (x,y)\in W,\ (y,z)\in V\}.
\]
:::

下面的事实将反复使用：每个伴随子的逆仍是伴随子；每个伴随子包含一个对称的伴随子，且该对称伴随子还满足 \(W\circ W\subseteq U\)。事实上，若给定 \(U\)，先取 \(V\) 使 \(V\circ V\subseteq U\)，再取 \(W=V\cap V^{-1}\)，则 \(W\) 对称，\(W\subseteq V\)，故 \(W\circ W\subseteq V\circ V\subseteq U\)；又 \(V^{-1}\) 属于 \(\mathcal U\)（由条件 2，若 \(Z^{-1}\subseteq V\)，则 \(Z\subseteq V^{-1}\)，故 \(V^{-1}\in\mathcal U\)），所以 \(W\in\mathcal U\)。

:::prop 命题 5.2.2（一致拓扑）
设 \((X,\mathcal U)\) 为一致空间。对 \(x\in X\)，\(U\in\mathcal U\)，令 \(U[x]=\{y:(x,y)\in U\}\)，再令
\[
\mathcal N_x=\{N\subseteq X:\ \exists U\in\mathcal U,\ U[x]\subseteq N\}.
\]
则 \(\mathcal N_x\) 是某个拓扑 \(\tau_{\mathcal U}\) 的邻域系，称为**一致拓扑**。
:::

事实上，固定 \(x\)。若 \(N\in\mathcal N_x\)，取对称 \(W\in\mathcal U\) 使 \(W\circ W\subseteq U\)（其中 \(U[x]\subseteq N\)）。令
\[
O=\{y\in X:\ \exists V\in\mathcal U,\ V[y]\subseteq N\}.
\]
则 \(x\in O\)：由 \(W\circ W\subseteq U\) 及 \(\Delta\subseteq W\) 得 \(W[x]\subseteq U[x]\subseteq N\)。显然 \(O\subseteq N\)，且 \(O\) 是开集：若 \(y\in O\)，取 \(V\in\mathcal U\) 使 \(V[y]\subseteq N\)，再取对称 \(W\in\mathcal U\) 使 \(W\circ W\subseteq V\)；则对 \(z\in W[y]\) 有
\[
W[z]\subseteq W\circ W[y]\subseteq V[y]\subseteq N,
\]
故 \(z\in O\)，即 \(W[y]\subseteq O\)，这说明 \(O\in\mathcal N_y\)。于是每个 \(N\in\mathcal N_x\) 都包含 \(x\) 的一个开邻域，而由定义 \(\mathcal N_x\) 对超集封闭、对有限交封闭（\((U\cap V)[x]=U[x]\cap V[x]\)）且不含空集。因此
\[
\tau_{\mathcal U}=\{O\subseteq X:\ \forall x\in O,\ O\in\mathcal N_x\}
\]
对并封闭（若 \(O_i\in\tau_{\mathcal U}\)，\(x\in\bigcup_iO_i\)，取 \(i\) 使 \(x\in O_i\)，则 \(O_i\subseteq\bigcup_iO_i\)，故并属于 \(\mathcal N_x\)），对有限交封闭；空集与 \(X\) 属于其中。由上面构造，每个 \(N\in\mathcal N_x\) 都含有一个开集 \(O\ni x\)，故 \(\mathcal N_x\) 恰为 \(\tau_{\mathcal U}\) 的邻域系。称 \(\tau_{\mathcal U}\) 为由 \(\mathcal U\) 诱导的拓扑。

:::def 定义 5.2.3（度量一致结构）
设 \((X,d)\) 为度量空间。对 \(\varepsilon>0\)，令
\[
U_\varepsilon=\{(x,y)\in X\times X:d(x,y)<\varepsilon\},\qquad
\mathcal U_d=\{U\subseteq X\times X:\ \exists\varepsilon>0,\ U_\varepsilon\subseteq U\}.
\]
则 \(\mathcal U_d\) 是 \(X\) 上的一致性，称为由 \(d\) 诱导的**度量一致结构**。
:::

事实上，\(\mathcal U_d\) 是由 \(\{U_\varepsilon:\varepsilon>0\}\) 生成的滤子：\(\varnothing\) 不属于其中，上封闭与有限交（\(U_\varepsilon\cap U_\delta=U_{\min\{\varepsilon,\delta\}}\)）显然。每个 \(U_\varepsilon\) 含对角线，并且对称；又 \(U_{\varepsilon/2}\circ U_{\varepsilon/2}\subseteq U_\varepsilon\)（三角不等式）。因此 \(\mathcal U_d\) 满足一致性公理。

:::prop 命题 5.2.4（度量一致结构诱导的拓扑）
对度量空间 \((X,d)\)，\(\mathcal U_d\) 诱导的拓扑 \(\tau_{\mathcal U_d}\) 就是度量拓扑 \(\tau_d\)。
:::

事实上，\(\mathcal U_d\) 在 \(x\) 处的邻域基是 \(U_\varepsilon[x]=B(x,\varepsilon)\)（\(\varepsilon>0\)）；这与度量拓扑的邻域基相同。

:::def 定义 5.2.5（一致连续与一致同构）
设 \((X,\mathcal U)\)、\((Y,\mathcal V)\) 为一致空间，\(f:X\to Y\)。若对每个 \(V\in\mathcal V\)，存在 \(U\in\mathcal U\) 使
\[
(f\times f)(U)=\{(f(x),f(y)):(x,y)\in U\}\subseteq V,
\]
则称 \(f\) **一致连续**。若 \(f\) 是双射且 \(f\) 与 \(f^{-1}\) 都一致连续，称 \(f\) 为**一致同构**。
:::

若把 \(X,Y\) 上的 \(\mathcal U,\mathcal V\) 取为度量一致结构，则这里的定义与 5.1.1 一致：给定 \(\varepsilon>0\)，取 \(V=U^Y_\varepsilon\)，得到 \(U^X_\delta\subseteq U\) 后即有 \(d(x,y)<\delta\Rightarrow d'(f(x),f(y))<\varepsilon\)；反之，任给 \(V\in\mathcal V\)，取 \(\varepsilon>0\) 使 \(U^Y_\varepsilon\subseteq V\)，再把 5.1.1 的 \(\varepsilon\)-\(\delta\) 条件用于 \(U^X_\delta\) 即可。一致连续映射是连续的：给定 \(x\) 与 \(f(x)\) 的邻域 \(N\)，取 \(V\in\mathcal V\) 使 \(V[f(x)]\subseteq N\)，再取 \(U\) 使 \((f\times f)(U)\subseteq V\)，则 \(f(U[x])\subseteq V[f(x)]\subseteq N\)，故 \(f^{-1}(N)\) 是 \(x\) 的邻域。一致同构因而是一致连续的双射且其逆一致连续。

:::prop 命题 5.2.6（乘积一致性）
设 \(\{(X_i,\mathcal U_i)\}_{i\in I}\) 为一致空间族，\(X=\prod_{i\in I}X_i\)。对有限集 \(J\subseteq I\) 与 \(U_i\in\mathcal U_i\)（\(i\in J\)），令
\[
W(J,(U_i))=\{(x,y)\in X\times X:(x_i,y_i)\in U_i\ \text{对一切 }i\in J\}.
\]
这些集合组成滤子基，生成 \(X\) 上的一致性 \(\mathcal U\)，称为**乘积一致性**。它满足：
1. 每个投影 \(p_i:(X,\mathcal U)\to(X_i,\mathcal U_i)\) 一致连续；
2. \(\mathcal U\) 是使所有 \(p_i\) 一致连续的最粗一致性；
3. \(\mathcal U\) 诱导的拓扑就是积拓扑。
:::

事实上，\(W(J,(U_i))\cap W(K,(V_i))=W(J\cup K,(U_i\cap V_i))\)（在交叠处取交），故这些集合组成滤子基。对角线条件由 \(\Delta\subseteq U_i\) 得到；对称性：对每个 \(U_i\) 取 \(V_i\in\mathcal U_i\) 使 \(V_i^{-1}\subseteq U_i\)，则 \(W(J,(V_i))^{-1}\subseteq W(J,(U_i))\)；三角条件：取 \(V_i\) 使 \(V_i\circ V_i\subseteq U_i\)，则 \(W(J,(V_i))\circ W(J,(V_i))\subseteq W(J,(U_i))\)。因此它生成一致性。投影的一致连续性由 \(W(\{i\},U_i)\subseteq(p_i\times p_i)^{-1}(U_i)\) 得到。若 \(\mathcal W\) 是使所有投影一致连续的任意一致性，则对每个 \(U_i\in\mathcal U_i\)，存在 \(W_i\in\mathcal W\) 使 \((p_i\times p_i)(W_i)\subseteq U_i\)；于是 \(W_i\subseteq\{(x,y):(x_i,y_i)\in U_i\}\)，其有限交属于 \(\mathcal W\)，从而是 \(W(J,(U_i))\subseteq\mathcal W\) 的成员；由滤子上封闭性得每个 \(W(J,(U_i))\in\mathcal W\)，即 \(\mathcal U\subseteq\mathcal W\)。这证明 2。拓扑：在 \(x\) 处的邻域基由
\[
W(J,(U_i))[x]=\bigcap_{i\in J}p_i^{-1}(U_i[x_i])
\]
给出（在其余坐标不加限制），这正是积拓扑的有限个坐标邻域构成的基本邻域；反过来，积拓扑中任一基本开集只限制有限多个坐标，选对应的 \(U_i\) 使 \(U_i[x_i]\) 含于给定的坐标开集即可。故 3 成立。

## 5.3 度量空间的完备化

:::lem 引理 5.3.1（\(\mathbb R\) 的完备性）
\(\mathbb R\) 中每个 Cauchy 序列收敛。
:::

事实上，设 \((a_n)\) Cauchy。先证有界：取 \(N\) 使 \(n\ge N\) 时 \(|a_n-a_N|\le1\)，令 \(M=1+\max\{|a_0|,\ldots,|a_N|\}\)。对 \(n\) 令 \(s_n=\sup_{k\ge n}a_k\in\mathbb R\)，它非空有界，且 \(s_n\) 单调不增、有下界 \(-M\)；令 \(s=\inf_ns_n\)。对任意 \(\varepsilon>0\)，取 \(n_0\) 使 \(s_{n_0}<s+\varepsilon\)，则 \(n\ge n_0\) 时 \(s\le s_n\le s_{n_0}<s+\varepsilon\)，故 \(s_n\to s\)。再取 \(N\ge n_0\) 使 \(m,n\ge N\) 时 \(|a_m-a_n|<\varepsilon\)。于是对 \(n\ge N\)，\(a_n\le s_n\le a_n+\varepsilon\)，故 \(|a_n-s_n|\le\varepsilon\)；又 \(|s_n-s|<\varepsilon\)，所以 \(|a_n-s|<2\varepsilon\)。这说明 \(a_n\to s\)。

:::thm 定理 5.3.2（闭球套定理）
设 \((X,d)\) 完备，\(\overline B(x_n,r_n)\) 为一列闭球，满足
\[
\overline B(x_{n+1},r_{n+1})\subseteq\overline B(x_n,r_n),\qquad r_n\to0.
\]
则 \(\bigcap_n\overline B(x_n,r_n)\ne\varnothing\)。
:::

事实上，当 \(m\ge n\) 时 \(x_m\in\overline B(x_n,r_n)\)，故 \(d(x_m,x_n)\le r_n\to0\)，所以 \((x_n)\) 是 Cauchy 序列。由完备性，设 \(x_n\to x\)。固定 \(n\)，由闭球闭得 \(x\in\overline B(x_n,r_n)\)，故 \(x\) 属于所有闭球之交。

:::thm 定理 5.3.3（完备化的存在性）
设 \((X,d)\) 为度量空间。则存在完备度量空间 \((\widehat X,\widehat d)\) 及等距映射 \(i:X\to\widehat X\)，使 \(i(X)\) 在 \(\widehat X\) 中稠密。此 \((\widehat X,i)\) 称为 \(X\) 的**完备化**。
:::

事实上，令 \(\mathcal C\) 为 \(X\) 中全体 Cauchy 序列之集。对 \((x_n),(y_n)\in\mathcal C\)，令
\[
(x_n)\sim(y_n)\iff d(x_n,y_n)\to0.
\]
由三角不等式与引理 5.3.1，\(d(x_n,y_n)\) 是 \(\mathbb R\) 中 Cauchy 序列，因而收敛；且 \(\sim\) 是等价关系。令 \(\widehat X=\mathcal C/\sim\)，对 \(\xi=[(x_n)]\)、\(\eta=[(y_n)]\) 定义
\[
\widehat d(\xi,\eta)=\lim_{n\to\infty}d(x_n,y_n).
\]
若用等价序列替换，则由
\[
|d(x_n,y_n)-d(x'_n,y'_n)|\le d(x_n,x'_n)+d(y_n,y'_n)\to0
\]
知极限不变；对称性与三角不等式由 \(d\) 的相应性质取极限得到。又 \(\widehat d(\xi,\eta)=0\) 当且仅当 \((x_n)\sim(y_n)\)，故 \(\widehat d\) 是度量。令 \(i(x)\) 为常值序列 \((x,x,\ldots)\) 的类，则 \(\widehat d(i(x),i(y))=d(x,y)\)，即 \(i\) 是等距嵌入。

\(i(X)\) 稠密：若 \(\xi=[(x_n)]\)、\(\varepsilon>0\)，由 Cauchy 性取 \(N\)，使 \(n\ge N\) 时 \(d(x_n,x_N)<\varepsilon\)；于是 \(\widehat d(\xi,i(x_N))=\lim_nd(x_n,x_N)\le\varepsilon\)。

最后证完备性。设 \((\xi_k)_{k\ge1}\) 是 \(\widehat X\) 中的 Cauchy 序列。由稠密性，对每个 \(k\) 取 \(x_k\in X\)，使 \(\widehat d(i(x_k),\xi_k)<1/k\)。对 \(\varepsilon>0\)，取 \(K>3/\varepsilon\)，使 \(k,l\ge K\) 时 \(\widehat d(\xi_k,\xi_l)<\varepsilon/3\)；于是对 \(k,l\ge K\)，
\[
d(x_k,x_l)=\widehat d(i(x_k),i(x_l))
\le\frac1k+\frac1l+\widehat d(\xi_k,\xi_l)<\varepsilon
\]
故 \((x_k)\) 是 \(X\) 中的 Cauchy 序列，令 \(\xi=[(x_k)]\in\widehat X\)。对 \(k\ge K\)，
\[
\widehat d(\xi_k,\xi)
\le\widehat d(\xi_k,i(x_k))+\widehat d(i(x_k),\xi)
<\frac1k+\sup_{n\ge K}d(x_k,x_n)\le\frac1k+\varepsilon,
\]
故 \(\xi_k\to\xi\)。于是 \(\widehat X\) 完备。

:::thm 定理 5.3.4（完备化的泛性质与唯一性）
设 \(i:X\to\widehat X\) 为完备化，\(Y\) 为完备度量空间，\(f:X\to Y\) 一致连续。则存在唯一的一致连续映射 \(\widehat f:\widehat X\to Y\)，使 \(\widehat f\circ i=f\)。若 \(f\) 为等距嵌入，则 \(\widehat f\) 也是等距嵌入。由此，\(X\) 的完备化在保距同胚的意义下唯一。
:::

事实上，对 \(\xi=[(x_n)]\in\widehat X\)，令 \(\widehat f(\xi)=\lim_nf(x_n)\)。由 \(f\) 一致连续，\((x_n)\) Cauchy 蕴含 \((f(x_n))\) Cauchy；\(Y\) 完备，故极限存在。若 \((x_n)\sim(y_n)\)，则 \(d(x_n,y_n)\to0\)，由一致连续性 \(d'(f(x_n),f(y_n))\to0\)，故极限相同。这给出 \(\widehat f\) 良定义，并且对常值序列，\(\widehat f(i(x))=f(x)\)。

若 \(\varepsilon>0\)，取 \(\delta>0\) 使 \(d(x,y)<\delta\Rightarrow d'(f(x),f(y))<\varepsilon\)。若 \(\widehat d(\xi,\eta)<\delta\)，取表示 \((x_n),(y_n)\)，则当 \(n\) 充分大时 \(d(x_n,y_n)<\delta\)，故 \(d'(f(x_n),f(y_n))<\varepsilon\)；令 \(n\to\infty\) 得 \(d'(\widehat f(\xi),\widehat f(\eta))\le\varepsilon\)。故 \(\widehat f\) 一致连续。若 \(f\) 等距，则
\[
d'(\widehat f(\xi),\widehat f(\eta))
=\lim_nd'(f(x_n),f(y_n))
=\lim_nd(x_n,y_n)=\widehat d(\xi,\eta),
\]
故 \(\widehat f\) 等距。唯一性：若 \(g,h:\widehat X\to Y\) 都连续且都在 \(i(X)\) 上等于 \(f\)，则集合 \(\{\xi:g(\xi)=h(\xi)\}\) 是 \(Y\) 对角线之原像；因 \(Y\) 是 Hausdorff 空间，对角线闭（命题 2.3.2(2)），故该集合闭。它包含稠密的 \(i(X)\)，故为全空间。

至于完备化的唯一性：若 \(j:X\to Z\) 是另一完备化，把定理用于一致连续（事实上等距）映射 \(j:X\to Z\)，得到等距嵌入 \(\widehat j:\widehat X\to Z\)。其像包含稠密子集 \(j(X)\) 且为闭集（等距像完备因而闭），故等于 \(Z\)，于是 \(\widehat j\) 是保距同胚。

## 5.4 Baire 范畴定理

:::def 定义 5.4.1（贫集与 Baire 空间）
拓扑空间 \(X\) 的子集 \(A\) 称为**贫集**（第一范畴集），若 \(A\) 可表示为可数多个无处稠密集之并（无处稠密的定义见 1.3.5）。若可数多个稠密开集之交仍稠密，称 \(X\) 为 **Baire 空间**；这与“每个非空开集不是贫集”等价，可由取补集直接得到。
:::

:::thm 定理 5.4.2（Baire 范畴定理）
完备度量空间是 Baire 空间。
:::

事实上，设 \(X\) 完备，\((U_n)\) 为一列稠密开集，\(V\subseteq X\) 为非空开集。下面归纳构造闭球 \(\overline B(x_n,r_n)\)。先取 \(x_1\in V\cap U_1\)（非空，因为 \(V\) 非空开、\(U_1\) 稠密），取 \(0<r_1<1\) 使
\[
\overline B(x_1,r_1)\subseteq V\cap U_1.
\]
设 \(\overline B(x_{n-1},r_{n-1})\) 已取定；由于 \(B(x_{n-1},r_{n-1})\) 是非空开集而 \(U_n\) 稠密，可取 \(x_n\in B(x_{n-1},r_{n-1})\cap U_n\)，再取 \(0<r_n<1/n\)，使
\[
\overline B(x_n,r_n)\subseteq B(x_{n-1},r_{n-1})\cap U_n.
\]
由定理 5.3.2，\(\bigcap_n\overline B(x_n,r_n)\) 非空；取 \(x\) 属于此交。则 \(x\in\overline B(x_1,r_1)\subseteq V\)，且对每个 \(n\)，\(x\in\overline B(x_n,r_n)\subseteq U_n\)。故 \(x\in V\cap\bigcap_nU_n\)。因此 \(\bigcap_nU_n\) 与每个非空开集相交，即为稠密集。所以 \(X\) 是 Baire 空间。

:::cor 推论 5.4.3
1. 每个 \(\mathbb R^n\)（取欧氏度量）是 Baire 空间。
2. \(\mathbb Q\) 不是 Baire 空间。
:::

事实上，由引理 5.3.1，\(\mathbb R\) 完备；坐标投影是 Lipschitz 的，故 \(\mathbb R^n\) 中 Cauchy 序列的各坐标也是 Cauchy 序列并收敛，从而 \(\mathbb R^n\) 完备；由定理 5.4.2，它是 Baire 空间。若 \(\mathbb Q\) 是 Baire 空间，由于 \(\mathbb Q=\bigcup_{q\in\mathbb Q}\{q\}\)，而每个单点集在 \(\mathbb Q\) 中是无处稠密的（其内部为空），可数个无处稠密集之并应有空内部；但 \(\mathbb Q\) 作为自身的子集内部为 \(\mathbb Q\ne\varnothing\)，矛盾。故 \(\mathbb Q\) 不是 Baire 空间。

:::note 说明（局部紧情形）
局部紧 Hausdorff 空间也是 Baire 空间：证明以“相对紧开集”代替上式中的小球，并在每个非空开集中递归选取闭包紧致的非空开集。其论证与定理 5.4.2 平行，本册不展开，也不用入后续。
:::

## 5.5 函数空间中的一致收敛与 Arzelà–Ascoli 定理

:::def 定义 5.5.1（一致收敛）
设 \(X\) 为集合，\((Y,d)\) 为度量空间，\(f_n,f:X\to Y\)。若对每个 \(\varepsilon>0\)，存在 \(N\)，使 \(n\ge N\) 时对一切 \(x\in X\) 都有 \(d(f_n(x),f(x))<\varepsilon\)，则称 \(f_n\) **一致收敛**于 \(f\)。若对每个 \(\varepsilon>0\)，存在 \(N\)，使 \(m,n\ge N\) 时对一切 \(x\in X\) 都有 \(d(f_m(x),f_n(x))<\varepsilon\)，则称 \((f_n)\) 为**一致 Cauchy 序列**。
:::

一致收敛强于逐点收敛：\(Y\) 上的误差界与 \(x\) 无关。若 \(X\) 为拓扑空间、\(Y=\mathbb R\)，则 \(f_n\to f\) 一致当且仅当 \(\sup_x|f_n(x)-f(x)|\to0\)；若某些 \(f_n\) 无界，需在扩充实数中理解该上确界。

:::prop 命题 5.5.2（一致极限的连续性）
设 \(X\) 为拓扑空间，\((Y,d)\) 为度量空间，\(f_n:X\to Y\) 连续，且 \(f_n\) 一致收敛于 \(f\)。则 \(f\) 连续。
:::

事实上，给定 \(x\in X\) 与 \(\varepsilon>0\)，取 \(N\) 使 \(n\ge N\) 时对一切 \(y\in X\) 有 \(d(f_n(y),f(y))<\varepsilon/3\)。取 \(n=N\)。由 \(f_N\) 在 \(x\) 连续，存在 \(x\) 的邻域 \(U\)，使 \(y\in U\) 时 \(d(f_N(y),f_N(x))<\varepsilon/3\)。于是 \(y\in U\) 时
\[
d(f(y),f(x))\le d(f(y),f_N(y))+d(f_N(y),f_N(x))+d(f_N(x),f(x))<\varepsilon,
\]
故 \(f\) 在 \(x\) 连续。

:::thm 定理 5.5.3（连续函数空间的完备性）
设 \(X\) 为非空拓扑空间，\((Y,d)\) 为非空完备度量空间。令 \(C_b(X,Y)\) 为 \(X\) 到 \(Y\) 的有界连续映射之集，配以
\[
d_\infty(f,g)=\sup_{x\in X}d(f(x),g(x)).
\]
则 \(d_\infty\) 是 \(C_b(X,Y)\) 上的度量，且 \(C_b(X,Y)\) 完备。
:::

事实上，\(d_\infty\) 有限、非负；对称性显然，三角不等式由 \(d(f(x),g(x))\le d(f(x),h(x))+d(h(x),g(x))\) 取上确界得到；\(d_\infty(f,g)=0\) 蕴含 \(f=g\)。下面证完备。设 \((f_n)\) 是 \(d_\infty\)-Cauchy 序列。对每个 \(x\)，由 \(d(f_n(x),f_m(x))\le d_\infty(f_n,f_m)\)，数 \(f_n(x)\) 是 \(Y\) 中的 Cauchy 序列，由 \(Y\) 完备收敛于某个 \(f(x)\)。给定 \(\varepsilon>0\)，取 \(N\) 使 \(m,n\ge N\) 时 \(d_\infty(f_n,f_m)\le\varepsilon\)；对每个 \(x\) 令 \(m\to\infty\) 得 \(d(f_n(x),f(x))\le\varepsilon\)，所以 \(f_n\to f\) 一致。由命题 5.5.2，\(f\) 连续。最后证有界：取 \(N\) 使 \(n\ge N\) 时 \(d_\infty(f_n,f_N)\le1\)。取一点 \(x_0\)，设 \(M=\sup_x d(f_N(x),f_N(x_0))<\infty\) 且 \(B=d(f_N(x_0),y_0)\)（任取 \(y_0\in Y\)）；则对一切 \(x\)，
\[
d(f(x),y_0)\le d(f(x),f_N(x))+d(f_N(x),y_0)\le1+M+B,
\]
故 \(f\) 有界。于是 \(f\in C_b(X,Y)\)，且 \(d_\infty(f_n,f)\to0\)。故 \(C_b(X,Y)\) 完备。

:::def 定义 5.5.4（等度连续）
设 \(K\) 为紧致度量空间，\(\mathcal F\subseteq C(K,\mathbb R)\)。若对每个 \(\varepsilon>0\) 存在 \(\delta>0\)，使对一切 \(f\in\mathcal F\) 及一切 \(x,y\in K\) 满足 \(d(x,y)<\delta\) 时有
\[
|f(x)-f(y)|<\varepsilon,
\]
则称 \(\mathcal F\) **等度连续**。这里采用一致形式；在紧致度量空间上，它与逐点等度连续的通常定义等价，证明只用到有限覆盖。
:::

:::thm 定理 5.5.5（Arzelà–Ascoli，证明）
设 \(K\) 为紧致度量空间，\((f_n)\subseteq C(K,\mathbb R)\) 等度连续，且对每个 \(x\in K\)，数列 \((f_n(x))\) 有界（逐点有界）。则 \((f_n)\) 有子序列在 \(K\) 上一致收敛于某个连续函数。
:::

事实上，由定理 3.6.5，\(K\) 全有界；对每个 \(m\) 取有限的 \(1/m\)-网，其并是一个可数稠密集 \(D\subseteq K\)。对每个 \(d\in D\)，数列 \((f_n(d))\) 有界，由 Bolzano–Weierstrass 定理有收敛子列。用标准对角线论证：先取子列在 \(D\) 的第一个点收敛，再取其子列在第二个点收敛，依次进行；取对角线子列 \((g_k)=(f_{n_k})\)，则对每个 \(d\in D\)，\((g_k(d))\) 收敛。

现证 \((g_k)\) 一致 Cauchy。给定 \(\varepsilon>0\)，由等度连续性取 \(\delta>0\)，使对一切 \(n\) 及 \(d(x,y)<\delta\) 有 \(|f_n(x)-f_n(y)|<\varepsilon/3\)。由 \(K\) 全有界及 \(D\) 稠密，可取有限多个 \(y_1,\ldots,y_m\in D\)，使每个 \(x\in K\) 都满足某个 \(d(x,y_j)<\delta\)。由于每个 \((g_k(y_j))\) 收敛，取 \(N\) 使 \(k,l\ge N\) 时对一切 \(j\) 有 \(|g_k(y_j)-g_l(y_j)|<\varepsilon/3\)。于是对任意 \(x\in K\)，取 \(j\) 使 \(d(x,y_j)<\delta\)，则
\[
|g_k(x)-g_l(x)|
\le|g_k(x)-g_k(y_j)|+|g_k(y_j)-g_l(y_j)|+|g_l(y_j)-g_l(x)|<\varepsilon,
\]
故 \((g_k)\) 一致 Cauchy。由于 \(K\) 紧致，\(C(K,\mathbb R)=C_b(K,\mathbb R)\)；由定理 5.5.3，\((g_k)\) 一致收敛于某个连续函数。

## 本章要点

- 一致连续性强于连续，紧致度量空间上的连续函数一致连续；它依赖度量而不仅是拓扑。
- 一致性以伴随子滤子定义，度量一致结构恢复度量拓扑；乘积一致性诱导积拓扑。
- 完备度量空间有保距唯一的完备化；完备度量空间是 Baire 空间。
- 一致极限保持连续；\(C_b(X,Y)\) 在 \(Y\) 完备时完备；Arzelà–Ascoli 定理给出紧致度量空间上函数列的一致收敛子列。
