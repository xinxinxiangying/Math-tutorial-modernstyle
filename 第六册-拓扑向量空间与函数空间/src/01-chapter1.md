# 第 1 章　拓扑向量空间与局部凸空间

> 拓扑向量空间把线性运算的连续性与拓扑的分离性放进同一个公理系统。本章从原点邻域出发，建立平衡化、半范数族与 Minkowski 泛函这三件工具，证明局部凸空间恰可由一族半范数定义；随后讨论 Fréchet 空间、有限维空间的拓扑唯一性、商空间与完备性。

## 1.1 拓扑向量空间的基本概念

本书约定 \(\mathbb K=\mathbb R\) 或 \(\mathbb C\)，并在 \(\mathbb K\) 上取通常的绝对值拓扑。

:::def 定义 1.1.1（拓扑向量空间）
设 \(X\) 是 \(\mathbb K\) 上的线性空间，\(\tau\) 是 \(X\) 上的拓扑。若加法
\[
+:X\times X\to X,\qquad (x,y)\mapsto x+y
\]
与数乘
\[
\cdot:\mathbb K\times X\to X,\qquad (\lambda,x)\mapsto \lambda x
\]
都连续（定义域取积拓扑），则称 \((X,\tau)\) 为 \(\mathbb K\) 上的**拓扑向量空间**。本书若不特别声明，所论的拓扑向量空间均为 Hausdorff 空间。
:::

拓扑向量空间的公理只涉及两个线性运算的连续性，却已强制拓扑具有极强的平移不变性。以下始终记 \(\mathcal N(0)\) 为原点的全体邻域。

:::prop 命题 1.1.2（平移、伸缩与原点邻域）
设 \(X\) 是拓扑向量空间。

1. 对每个 \(a\in X\)，平移 \(T_a(x)=x+a\) 是同胚；对每个 \(\lambda\in\mathbb K^\times\)，伸缩 \(M_\lambda(x)=\lambda x\) 是同胚。
2. \(V\subseteq X\) 是开集，当且仅当对每个 \(x\in V\) 存在 \(U\in\mathcal N(0)\) 使 \(x+U\subseteq V\)。因此 \(X\) 的整个拓扑由 \(\mathcal N(0)\) 决定。
3. 对每个 \(U\in\mathcal N(0)\)，存在 \(V\in\mathcal N(0)\) 使 \(V+V\subseteq U\)；对任意 \(x\in X\)，存在 \(\varepsilon>0\) 使 \(|\lambda|<\varepsilon\) 时 \(\lambda x\in U\)。
:::

事实上，1 中 \(T_a\) 的逆为 \(T_{-a}\)，\(M_\lambda\) 的逆为 \(M_{1/\lambda}\)，它们由加法与数乘的连续性直接得到。2：若 \(V\) 开且 \(x\in V\)，则 \(V-x\) 是 \(0\) 的邻域，取 \(U=V-x\) 即可；反之，若条件成立，则 \(V=\bigcup_{x\in V}(x+U_x)\)，其中每个 \(x+U_x\) 是开集（可取开邻域 \(U_x\)，再用平移是同胚）。3：第一式由加法在 \((0,0)\) 处的连续性得到；第二式由映射 \(\lambda\mapsto\lambda x\) 在 \(0\) 处连续得到。

:::def 定义 1.1.3（吸收、平衡、凸与绝对凸）
设 \(U\subseteq X\) 是拓扑向量空间的子集。

- 若对每个 \(x\in X\) 存在 \(t>0\) 使 \(x\in tU\)，称 \(U\) 为**吸收集**；
- 若 \(|\lambda|\le 1\) 时 \(\lambda U\subseteq U\)，称 \(U\) 为**平衡集**；
- 若对 \(x,y\in U\) 与 \(t\in[0,1]\) 有 \(tx+(1-t)y\in U\)，称 \(U\) 为**凸集**；
- 若 \(U\) 既凸又平衡，称它是**绝对凸集**。等价地，若 \(x,y\in U\) 与 \(|\alpha|+|\beta|\le1\)，则 \(\alpha x+\beta y\in U\)。
:::

:::prop 命题 1.1.4（平衡邻域基）
拓扑向量空间 \(X\) 的原点邻域构成一个由平衡吸收集组成的邻域基：每个 \(0\) 的邻域都包含某个平衡的 \(0\) 的邻域；并且每个 \(0\) 的邻域都是吸收集。
:::

事实上，先证吸收性。给定 \(U\in\mathcal N(0)\) 与 \(x\in X\)，由命题 1.1.2(3) 取 \(\varepsilon>0\) 使 \(|\lambda|<\varepsilon\) 时 \(\lambda x\in U\)；取 \(0\ne\lambda\)，得到 \(x=(1/\lambda)(\lambda x)\in(1/\lambda)U\)，故 \(U\) 吸收。

再证平衡邻域基。任取 \(U\in\mathcal N(0)\)。由命题 1.1.2(3)，可取对称的 \(V\in\mathcal N(0)\) 使 \(V+V\subseteq U\)。由数乘在 \((0,0)\) 处的连续性，存在 \(\delta>0\) 与 \(W\in\mathcal N(0)\)，使得 \(|\lambda|<\delta\) 时 \(\lambda W\subseteq V\)。令
\[
W^{\mathrm b}:=\bigcup_{|\lambda|<\delta}\lambda W.
\]
它包含 \((\delta/2)W\)，因而是 \(0\) 的邻域；它含于 \(V\subseteq U\)；并且若 \(|\mu|\le1\)，则
\[
\mu W^{\mathrm b}=\bigcup_{|\lambda|<\delta}\mu\lambda W\subseteq W^{\mathrm b},
\]
因为 \(|\mu\lambda|<\delta\)。故 \(W^{\mathrm b}\) 平衡，且 \(W^{\mathrm b}\subseteq U\)。这说明平衡的 \(0\) 的邻域构成邻域基。

:::prop 命题 1.1.5（Hausdorff 判别）
设 \(X\) 是拓扑向量空间，则以下三者等价：

1. \(X\) 是 Hausdorff 空间；
2. 单点集 \(\{0\}\) 是闭集；
3. \(\bigcap_{U\in\mathcal N(0)}U=\{0\}\)。
:::

事实上，\(1\Rightarrow2\) 是 Hausdorff 空间的基本性质，\(2\Rightarrow3\) 是因为 \(x\in\bigcap\mathcal N(0)\) 等价于 \(x\in\overline{\{0\}}\)：每个 \(x\) 的邻域都与 \(\{0\}\) 相交。最后设 3 成立。若 \(x\ne y\)，则 \(x-y\ne0\)，故存在 \(U\in\mathcal N(0)\) 使 \(x-y\notin U\)。取对称的 \(V\in\mathcal N(0)\) 使 \(V+V\subseteq U\)；若 \(z\in(x+V)\cap(y+V)\)，写 \(z=x+v=y+w\)，\(v,w\in V\)，则 \(x-y=w-v\in V+V\subseteq U\)，矛盾。因此 \(x+V\) 与 \(y+V\) 是互不相交的邻域，\(X\) Hausdorff。

## 1.2 半范数、局部凸性与 Fréchet 空间

:::def 定义 1.2.1（半范数）
线性空间 \(X\) 上的**半范数**是函数 \(p:X\to[0,\infty)\)，满足
\[
p(x+y)\le p(x)+p(y),\qquad p(\lambda x)=|\lambda|p(x)\qquad(x,y\in X,\ \lambda\in\mathbb K).
\]
满足 \(p(x)=0\Rightarrow x=0\) 的半范数称为**范数**。半范数的核 \(\ker p=\{x:p(x)=0\}\) 是一个线性子空间，但未必为 \(\{0\}\)。
:::

:::prop 命题 1.2.2（半范数的基本性质）
设 \(p\) 是 \(X\) 上的半范数。则对一切 \(x,y\in X\)：

1. \(p(0)=0\)，\(p(-x)=p(x)\)，且 \(|p(x)-p(y)|\le p(x-y)\)；
2. 对 \(r>0\)，\(B_r(p):=\{x:p(x)<r\}\) 是绝对凸吸收集，且 \(B_r(p)+B_s(p)\subseteq B_{r+s}(p)\)；
3. \(p\) 连续的充分必要条件是：对每个 \(\varepsilon>0\)，\(B_\varepsilon(p)\) 是原点邻域。特别地，由 \(p\) 定义的拓扑中 \(p\) 连续。
:::

事实上，1 由 \(p(0)=p(0\cdot0)=0\)、\(p(-x)=|-1|p(x)\) 以及
\[
p(x)\le p(y)+p(x-y),\qquad p(y)\le p(x)+p(x-y)
\]
得到。2：凸性由三角不等式，平衡性由 \(|\lambda|\le1\) 时 \(p(\lambda x)=|\lambda|p(x)<r\)，吸收性由 \(p(x)<\infty\)：若 \(p(x)>0\)，取 \(t>r/p(x)\)；若 \(p(x)=0\)，则 \(x\in sB_r(p)\) 对一切 \(s>0\) 成立。加法包含关系由 \(p(x+y)\le p(x)+p(y)<r+s\) 得到。3：\(p\) 在 \(0\) 连续等价于每个 \(B_\varepsilon(p)=p^{-1}((-\varepsilon,\varepsilon))\) 为原点邻域；再由 1 中的不等式得 \(p\) 在任意点连续。

这里“由 \(p\) 定义的拓扑”指 \(p\) 的球构成原点邻域基后所得的拓扑，其一般构造见下面的命题 1.2.4。

:::def 定义 1.2.3（局部凸空间）
若拓扑向量空间 \(X\) 的原点具有由凸邻域组成的邻域基，则称 \(X\) 为**局部凸空间**。等价地，原点具有由绝对凸邻域组成的邻域基。等价性的证明：若 \(U\) 是凸的 \(0\) 的邻域，由命题 1.1.4 取平衡的 \(0\) 的邻域 \(W\subseteq U\cap(-U)\)，则 \(W\) 的凸包 \(C\) 含于 \(U\)，是包含 \(W\) 的绝对凸邻域；反过来绝对凸当然凸。
:::

:::prop 命题 1.2.4（半范数族诱导的拓扑）
设 \(X\) 是线性空间，\(\{p_i\}_{i\in I}\) 是 \(X\) 上的一族半范数。对有限集 \(F\subseteq I\) 与 \(\varepsilon>0\)，令
\[
U_{F,\varepsilon}:=\{x\in X:p_i(x)<\varepsilon\ \text{对一切}\ i\in F\}.
\]
则存在唯一的拓扑使 \(X\) 成为拓扑向量空间，且 \(\{U_{F,\varepsilon}\}\) 是原点的邻域基。此拓扑是局部凸的；它是 Hausdorff 的，当且仅当 \(\{p_i\}\) **分离点**，即 \(x\ne0\) 时存在 \(i\in I\) 使 \(p_i(x)>0\)。
:::

事实上，有限个 \(U_{F,\varepsilon}\) 的交包含另一个同类集合，且 \(U_{F,\varepsilon}\cap U_{G,\delta}\supseteq U_{F\cup G,\min(\varepsilon,\delta)}\)，故它们构成原点邻域基。令
\[
\tau:=\{V\subseteq X:\forall x\in V\ \exists F,\varepsilon\ \text{使}\ x+U_{F,\varepsilon}\subseteq V\}.
\]
由定义 \(\tau\) 是拓扑。加法连续：\(U_{F,\varepsilon/2}+U_{F,\varepsilon/2}\subseteq U_{F,\varepsilon}\)。数乘在 \((0,0)\) 处连续：\(|\lambda|<1\) 时 \(\lambda U_{F,\varepsilon}\subseteq U_{F,\varepsilon}\)；在一般点 \((\lambda_0,x_0)\) 处，写
\[
\lambda x-\lambda_0x_0=\lambda(x-x_0)+(\lambda-\lambda_0)x_0
\]
并利用 \(p_i(\lambda(x-x_0))\le(|\lambda_0|+\delta)p_i(x-x_0)\) 与 \(p_i((\lambda-\lambda_0)x_0)=|\lambda-\lambda_0|p_i(x_0)\)，可依次取 \(\eta,\delta>0\) 使两式之和小于 \(\varepsilon\)。每个 \(U_{F,\varepsilon}\) 是有限个 \(B_\varepsilon(p_i)\) 的交，因而绝对凸，故 \(\tau\) 局部凸。由命题 1.1.5，\(\tau\) Hausdorff 当且仅当
\[
\bigcap_{F,\varepsilon}U_{F,\varepsilon}=\{x:p_i(x)=0\ \forall i\}=\{0\},
\]
这正是分离性。

:::thm 定理 1.2.5（局部凸性的半范数刻画）
拓扑向量空间 \(X\) 局部凸，当且仅当它的拓扑由 \(X\) 上的一族连续半范数诱导。此时可取半范数族为
\[
p_U(x):=\inf\{t>0:x\in tU\},\qquad U\ \text{遍历某个由开绝对凸邻域组成的 }0\ \text{的邻域基},
\]
其中 \(p_U\) 称为 \(U\) 的 **Minkowski 泛函**。
:::

事实上，若拓扑由半范数族诱导，则由命题 1.2.4，基本邻域 \(U_{F,\varepsilon}\) 绝对凸，故 \(X\) 局部凸。

反之，设 \(X\) 局部凸，并取由开绝对凸邻域组成的原点邻域基 \(\mathcal B\)。对 \(U\in\mathcal B\)，因 \(U\) 吸收，集合 \(\{t>0:x\in tU\}\) 非空；定义 \(p_U(x)\) 为它的下确界。今证 \(p_U\) 是半范数且诱导原拓扑。

先证半范数。由 \(U\) 对称（平衡），\(x\in tU\iff-x\in tU\)，故 \(p_U(-x)=p_U(x)\)；又 \(0\in U\)，\(x\in tU\Rightarrow x\in stU\)（\(s\ge1\)），于是对 \(\alpha>0\) 有 \(p_U(\alpha x)=\alpha p_U(x)\)，而 \(\alpha=0\) 显然。若 \(x\in sU\)、\(y\in tU\)，则
\[
x+y\in sU+tU=(s+t)\Bigl(\tfrac{s}{s+t}U+\tfrac{t}{s+t}U\Bigr)\subseteq(s+t)U
\]
（用了 \(U\) 凸），故 \(p_U(x+y)\le s+t\)；对 \(s,t\) 取下确界即得次可加性。因此 \(p_U\) 是半范数，并且
\[
\{p_U<1\}\subseteq U\subseteq\{p_U\le1\}.
\]
次证拓扑相同。对 \(\varepsilon>0\)，集合 \(\{p_U<\varepsilon\}=\bigcup_{0<t<\varepsilon}tU\) 是原拓扑下的开集（左包含：若 \(p_U(x)<\varepsilon\)，取下确界参数 \(0<t<\varepsilon\) 使 \(x\in tU\)；右包含由 \(p_U(tu)\le t\) 得到），而 \(tU\) 为开集是标量乘法的同胚性。于是每个诱导基本开集 \(\{p_U<\varepsilon\}\) 都是原拓扑开集，故由 \(\{p_U\}\) 诱导的拓扑 **粗于** 原拓扑；另一方面每个 \(U\in\mathcal B\) 包含诱导开邻域 \(\{p_U<1\}\)，故原拓扑中的每个开集也是诱导拓扑开集，即诱导拓扑 **细于** 原拓扑。两者相同。

:::def 定义 1.2.6（Fréchet 空间）
完备的可度量局部凸拓扑向量空间称为 **Fréchet 空间**。若 \(X\) 的拓扑由可数族半范数 \(\{p_n\}_{n\ge1}\) 诱导，可以取 \(p_1\le p_2\le\cdots\)（用有限个 \(p_k\) 的最大值代替之），并令
\[
d(x,y):=\sum_{n=1}^{\infty}2^{-n}\frac{p_n(x-y)}{1+p_n(x-y)}.
\]
则 \(d\) 是平移不变度量，且诱导原拓扑；反之，可度量的局部凸空间总可由可数半范数族描述。于是 Fréchet 空间也刻画为：拓扑由可数分离的半范数族诱导的完备空间。
:::

事实上，\(q_n(t)=t/(1+t)\) 单调且在 \([0,\infty)\) 上次可加，由 \(p_n(x-z)\le p_n(x-y)+p_n(y-z)\) 得三角不等式；平移不变性直接可见；分离性保证 \(x\ne y\) 时 \(d(x,y)>0\)。由级数中的 \(q_n\) 可以控制原拓扑中的基本邻域，反过来基本邻域也控制 \(d\)-球，因此两者相容。可数半范数族的情形是上述公式的直接应用；反过来，可度量局部凸空间有可数邻域基，取其绝对凸邻域的 Minkowski 泛函即得可数半范数族。

:::def 定义 1.2.7（赋范空间与 Banach 空间）
若线性空间 \(X\) 上的半范数 \(p\) 满足 \(p(x)=0\Rightarrow x=0\)，则称 \(p\) 为**范数**，记作 \(\lVert x\rVert\)。此时
\[
d(x,y)=\lVert x-y\rVert
\]
是 \(X\) 上的度量；若 \(X\) 关于此度量完备，称 \(X\) 为 **Banach 空间**。每个赋范空间都是局部凸的；每个 Banach 空间都是 Fréchet 空间，其拓扑可由单个范数诱导。反之，Fréchet 空间未必可赋范。
:::

:::ex 例 1.2.8（非可赋范的 Fréchet 空间）
(i) 设 \(X=\mathbb K^{\mathbb N}\) 为所有序列，取坐标半范数 \(p_n(x)=|x_n|\)。这是可数分离半范数族，所得拓扑为积拓扑；由坐标收敛的完备性，\(X\) 是 Fréchet 空间。它不是可赋范的：每个原点邻域都包含一个形如 \(\{x_1=\cdots=x_N=0\}\) 的非零线性子空间，而 Hausdorff 拓扑向量空间中的有界线性子空间必为 \(\{0\}\)（这里 \(B\subseteq X\) 有界指对每个 \(0\) 的邻域 \(V\)，存在 \(t>0\) 使 \(B\subseteq tV\)；这一概念将在命题 2.2.3 处正式使用），故不存在有界邻域，赋范空间却以单位球为有界邻域。

(ii) 设 \(\Omega\subseteq\mathbb R^d\) 是非空开集，\(C^\infty(\Omega)\) 为光滑函数全体，取
\[
p_{m,K}(f)=\max_{|\alpha|\le m}\sup_{x\in K}|\partial^\alpha f(x)|\qquad(m\in\mathbb N,\ K\subseteq\Omega\ \text{紧}).
\]
可数多个紧集 \(K_j\) 加上 \(m\le j\) 给出可数半范数族；由局部一致收敛定理，\(C^\infty(\Omega)\) 是 Fréchet 空间。它也是非可赋范的；此处只把它作为说明 Fréchet 类严格大于 Banach 类的例子，非可赋范性的证明从略。
:::

## 1.3 有限维拓扑向量空间

:::lem 引理 1.3.1（有限维空间上的范数等价）
设 \(X\) 为 \(\mathbb K\) 上 \(n\) 维线性空间。则 \(X\) 上任意两个范数 \(\lVert\cdot\rVert_1,\lVert\cdot\rVert_2\) 等价：存在 \(c,C>0\) 使
\[
c\lVert x\rVert_1\le\lVert x\rVert_2\le C\lVert x\rVert_1\qquad(x\in X).
\]
特别地，它们诱导相同的拓扑，且 \(X\) 关于任一范数都是 Banach 空间。
:::

事实上，取基 \(e_1,\dots,e_n\)，先固定 \(\lVert x\rVert_\infty:=\max_i|a_i|\)（\(x=\sum a_ie_i\)）。对任一范数 \(\lVert\cdot\rVert\)，有
\[
\Bigl\lVert\sum_{i=1}^n a_ie_i\Bigr\rVert\le \sum_{i=1}^n|a_i|\,\lVert e_i\rVert\le C\lVert x\rVert_\infty,\qquad C:=\sum_{i=1}^n\lVert e_i\rVert.
\]
再证反向不等式。令 \(S=\{a\in\mathbb K^n:\max_i|a_i|=1\}\)，它紧（用 Heine–Borel 定理）。由上式，函数 \(a\mapsto\lVert\sum a_ie_i\rVert\) 连续；它在 \(S\) 上处处为正，因 \(e_1,\dots,e_n\) 线性无关。故其最小值 \(m>0\)。于是对 \(x=\sum a_ie_i\ne0\)，
\[
\lVert x\rVert=\lVert x\rVert_\infty\Bigl\lVert\sum_i\frac{a_i}{\lVert x\rVert_\infty}e_i\Bigr\rVert\ge m\lVert x\rVert_\infty.
\]
因此 \(\lVert\cdot\rVert\) 与 \(\lVert\cdot\rVert_\infty\) 等价；任意两个范数比较即得等价性。完备性由有限维空间上的 \(\lVert\cdot\rVert_\infty\) 完备及范数等价得到。

:::thm 定理 1.3.2（有限维 Hausdorff 拓扑向量空间的拓扑唯一）
设 \(X\) 是 \(n\) 维 Hausdorff 拓扑向量空间。取线性同构 \(\Phi:\mathbb K^n\to X\)，则 \(\Phi\) 是同胚，其中 \(\mathbb K^n\) 取任意范数拓扑。因此 \(X\) 的拓扑必等于由任一范数诱导的拓扑；特别地，\(X\) 具有唯一的 Hausdorff 拓扑向量空间拓扑。
:::

事实上，\(\Phi(a)=\sum a_ie_i\) 连续，因为它由有限次向量加法与数乘复合而成。下面证明 \(\Phi^{-1}\) 连续。在 \(\mathbb K^n\) 上取欧氏范数（或最大范数），令 \(S=\{a:\lVert a\rVert=1\}\)。由引理 1.3.1 的估计，\(\Phi\) 是单射；于是 \(0\notin\Phi(S)\)。\(S\) 紧而 \(\Phi\) 连续，故 \(\Phi(S)\) 紧；\(X\) Hausdorff，故 \(\Phi(S)\) 闭。于是 \(X\setminus\Phi(S)\) 是 \(0\) 的开邻域。由命题 1.1.4 取平衡的 \(0\) 的邻域 \(W\subseteq X\setminus\Phi(S)\)。今断言
\[
\Phi^{-1}(W)\subseteq\{a\in\mathbb K^n:\lVert a\rVert<1\}.
\]
否则有 \(\lVert a\rVert\ge1\) 而 \(\Phi(a)\in W\)。此时 \(a/\lVert a\rVert\in S\)，且
\[
\Phi(a/\lVert a\rVert)=\lVert a\rVert^{-1}\Phi(a)\in W
\]
（因 \(W\) 平衡且 \(0<\lVert a\rVert^{-1}\le1\)），这与 \(W\cap\Phi(S)=\varnothing\) 矛盾。断言表明 \(\Phi^{-1}\) 在 \(0\) 连续，从而线性映射 \(\Phi^{-1}\) 连续，故 \(\Phi\) 是同胚。若 \(\lVert\cdot\rVert\) 是 \(X\) 上任意范数，则 \(\lVert\Phi^{-1}(\cdot)\rVert\) 是 \(\mathbb K^n\) 上的范数，由引理 1.3.1 与标准拓扑等价，所以 \(\lVert\cdot\rVert\) 诱导的拓扑等于 \(\tau\)。唯一性得证。

:::cor 推论 1.3.3（有限维子空间是闭的）
Hausdorff 拓扑向量空间的每个有限维线性子空间都是闭的。特别地，有限维 Hausdorff 拓扑向量空间是完备的。
:::

事实上，设 \(Y\subseteq X\) 是有限维子空间。限制拓扑仍 Hausdorff，故由定理 1.3.2，\(Y\cong\mathbb K^n\) 作为拓扑向量空间；\(\mathbb K^n\) 完备，故 \(Y\) 完备。若 \(y_k\in Y\) 收敛于 \(x\in X\)，则 \((y_k)\) 是 \(Y\) 中的 Cauchy 列，故在 \(Y\) 中收敛于某 \(y\in Y\)；由 Hausdorff 空间中极限唯一，\(x=y\in Y\)。因此 \(Y\) 闭。

:::thm 定理 1.3.4（Riesz 引理）
设 \(X\) 是赋范空间，\(Y\subsetneq X\) 是真闭子空间。则对每个 \(0<\theta<1\)，存在 \(x\in X\) 使 \(\lVert x\rVert=1\) 且
\[
\operatorname{dist}(x,Y):=\inf_{y\in Y}\lVert x-y\rVert\ge\theta.
\]
:::

事实上，取 \(x_0\in X\setminus Y\)，令 \(d:=\operatorname{dist}(x_0,Y)>0\)（若 \(d=0\)，由 \(Y\) 闭得 \(x_0\in Y\)）。取 \(y_0\in Y\) 使
\[
\lVert x_0-y_0\rVert\le \frac d\theta.
\]
令 \(x=(x_0-y_0)/\lVert x_0-y_0\rVert\)，则 \(\lVert x\rVert=1\)。对任意 \(y\in Y\)，有 \(y_0+\lVert x_0-y_0\rVert\,y\in Y\)，故
\[
\lVert x-y\rVert=\frac{\lVert x_0-(y_0+\lVert x_0-y_0\rVert\,y)\rVert}{\lVert x_0-y_0\rVert}
\ge\frac d{\lVert x_0-y_0\rVert}\ge\theta.
\]
取下确界即得 \(\operatorname{dist}(x,Y)\ge\theta\)。

:::cor 推论 1.3.5（局部紧性）
赋范空间 \(X\) 的闭单位球紧，当且仅当 \(\dim X<\infty\)。因此无限维赋范空间不是局部紧的。
:::

事实上，若 \(X\) 有限维，则由定理 1.3.2 与 Heine–Borel 定理，闭单位球紧。若 \(X\) 无限维，由 Riesz 引理（取 \(\theta=1/2\)）递归地选取单位向量 \(x_1,x_2,\dots\)，使
\[
\operatorname{dist}(x_{n+1},\operatorname{span}\{x_1,\dots,x_n\})\ge \tfrac12.
\]
每个 \(\operatorname{span}\{x_1,\dots,x_n\}\) 是有限维的，从而是闭子空间；于是 \(\lVert x_n-x_m\rVert\ge1/2\)（\(n\ne m\)），单位球中的这个序列没有收敛子列，故单位球不紧。若 \(X\) 局部紧，则存在紧邻域，其中包含某个闭球，与上述结论矛盾。

## 1.4 商空间与完备性

:::def 定义 1.4.1（商拓扑向量空间）
设 \(X\) 是拓扑向量空间，\(M\subseteq X\) 是闭线性子空间，\(\pi:X\to X/M\) 是自然投影。在 \(X/M\) 上取**商拓扑**
\[
\tau_{X/M}:=\{V\subseteq X/M:\pi^{-1}(V)\ \text{是}\ X\ \text{中的开集}\}.
\]
若 \(X\) 是赋范空间，还定义
\[
\lVert x+M\rVert:=\inf_{m\in M}\lVert x-m\rVert.
\]
商空间的基本性质是：\(\pi\) 连续、线性且开；\(\tau_{X/M}\) 使 \(X/M\) 成为拓扑向量空间；线性映射 \(\overline T:X/M\to Y\) 连续当且仅当 \(\overline T\circ\pi:X\to Y\) 连续。这些性质在下面命题中一并验证。
:::

:::prop 命题 1.4.2（商空间的拓扑与范数）
设 \(X\) 是拓扑向量空间，\(M\) 是闭线性子空间。则：

1. \(X/M\) 取商拓扑后是拓扑向量空间，且 \(\pi:X\to X/M\) 是连续、线性、开的满射；
2. \(X/M\) 是 Hausdorff 的，当且仅当 \(M\) 闭；若 \(X\) 局部凸，则 \(X/M\) 局部凸；
3. 若 \(X\) 是赋范空间，则 \(\lVert\cdot\rVert\) 在 \(X/M\) 上是范数，其诱导拓扑等于商拓扑，且 \(\lVert\pi(x)\rVert\le\lVert x\rVert\)。
:::

事实上，\(\pi\) 连续由商拓扑的定义；\(\pi\) 是开映射：若 \(O\subseteq X\) 开，则
\[
\pi^{-1}(\pi(O))=O+M=\bigcup_{m\in M}(O+m)
\]
是开集，故由商拓扑 \(\pi(O)\) 开。要验证加法与数乘的连续性，只需注意：商空间上的加法与数乘的复合 \(\pi\) 满足相应的交换图表；对 \(X/M\) 中任意开集 \(W\)，其逆像在 \(X\times X\)（或 \(\mathbb K\times X\)）中为开集，而 \(\pi\times\pi\)（或 \(\mathrm{id}\times\pi\)）是开映射（开映射的积仍开）。因此连续性从 \(X\) 的连续性推出。1 得证。

2：\(X/M\) 中的 \(\{0\}\) 的原像为 \(M\)，故由命题 1.1.5 及商映射的连续性，\(X/M\) Hausdorff 当且仅当 \(M\) 闭。局部凸性：若 \(U\) 是 \(X\) 中原点的绝对凸邻域，则 \(\pi(U)\) 是 \(X/M\) 中原点的绝对凸邻域（\(\pi\) 线性满射且开）。3：\(\lVert x+M\rVert\) 的有限性与三角不等式由下确界定义直接验证；若 \(\lVert x+M\rVert=0\)，取 \(m_k\in M\) 使 \(x-m_k\to0\)，则 \(x\in\overline M=M\)，故 \(x+M=M\)。又对 \(r>0\)，
\[
\pi(B_X(0,r))=\{x+M:\lVert x+M\rVert<r\},
\]
左边是由开映射 \(\pi\) 得到的商拓扑基本开集，右边是商范数的开球，故两拓扑一致；\(\lVert\pi(x)\rVert\le\lVert x\rVert\) 由下确界立即得到。

:::thm 定理 1.4.3（Fréchet 空间的商）
设 \(X\) 是 Fréchet 空间，\(M\) 是闭线性子空间。则 \(X/M\) 是 Fréchet 空间。
:::

事实上，由命题 1.4.2，\(X/M\) 是局部凸可度量化的；只需证完备。取 \(X\) 上由可数半范数族给出的平移不变度量 \(d\)，并在 \(X/M\) 上令
\[
\bar d([x],[y]):=\inf_{m\in M}d(x-y+m).
\]
因 \(M\) 闭且 \(d\) 平移不变，容易验证 \(\bar d\) 是 \(X/M\) 上的度量并诱导商拓扑（这是度量空间商的标准论证）。若 \(([x_n])\) 是 \(\bar d\)-Cauchy 列，取子列使 \(\bar d([x_{n_k}],[x_{n_{k+1}}])<2^{-k}\)，并递归选取代表元 \(y_k\in[x_{n_k}]\) 使
\[
d(y_k,y_{k+1})<2^{-k}.
\]
（第一步任取 \(y_1\)；每一步利用 \(\bar d\) 的下确界定义并调整下一个代表元。）于是 \((y_k)\) 是 \(X\) 中的 Cauchy 列，\(y_k\to y\)；由 \(\bar d([y_k],[y])\le d(y_k,y)\to0\)，子列收敛。Cauchy 列有收敛子列即本身收敛，故 \(X/M\) 完备。

:::def 定义 1.4.4（Cauchy 网与完备性）
设 \(X\) 是拓扑向量空间。称网 \((x_\alpha)\) 为 **Cauchy 网**，若对每个 \(U\in\mathcal N(0)\)，存在 \(\alpha_0\) 使 \(\alpha,\beta\ge\alpha_0\) 时 \(x_\alpha-x_\beta\in U\)。若每个 Cauchy 网都收敛，称 \(X\) **完备**。对可度量化（例如 Fréchet）空间，这等价于每个 Cauchy 序列都收敛；下文只在 Fréchet 与 Banach 空间中使用这一概念，读者也可把网换成序列。
:::

:::prop 命题 1.4.5（完备性的初等性质）
1. 完备拓扑向量空间的闭子空间完备；可数个完备可度量拓扑向量空间的积完备。
2. 设 \(X\) 是 Fréchet 空间，其拓扑由递增的可数半范数族 \(\{p_n\}\) 诱导。则 \(X\) 完备，当且仅当：对每个序列 \((x_k)\subseteq X\)，若对每个 \(n\) 有 \(\sum_{k=1}^\infty p_n(x_k)<\infty\)，则级数 \(\sum_{k=1}^\infty x_k\) 收敛。
:::

事实上，1 的第一部分是闭集包含所有极限点的直接推论；积空间按坐标收敛。2：若 \(X\) 完备且 \(\sum_kp_n(x_k)<\infty\) 对每个 \(n\) 成立，则部分和 \(S_N=\sum_{k=1}^Nx_k\) 满足
\[
p_n(S_N-S_M)\le\sum_{k=M+1}^Np_n(x_k)\to0
\]
对每个固定 \(n\)，右端随 \(M,N\to\infty\) 趋于 \(0\)；再由 \(d\) 的级数定义中尾项 \(2^{-n}\) 的一致控制，得 \((S_N)\) 是 Cauchy 列，因而收敛。反之，若收敛级数判据成立，取任意 Cauchy 列 \((x_k)\)，并选子列使
\[
p_n(x_{k_{j+1}}-x_{k_j})<2^{-j}\qquad(n\le j).
\]
令 \(h_j:=x_{k_{j+1}}-x_{k_j}\)，则对固定 \(n\)，当 \(j\ge n\) 时 \(p_n(h_j)<2^{-j}\)，故 \(\sum_jp_n(h_j)<\infty\)。由假设 \(\sum_jh_j\) 收敛于某 \(h\)，于是 \(x_{k_j}=x_{k_1}+\sum_{i<j}h_i\to x_{k_1}+h\)。Cauchy 列有收敛子列故收敛，于是 \(X\) 完备。

:::thm 定理 1.4.6（完备化）
每个 Hausdorff 拓扑向量空间 \(X\) 都有一个完备的 Hausdorff 拓扑向量空间 \(\widehat X\) 及具有稠密像的线性同胚嵌入 \(X\hookrightarrow\widehat X\)；若 \(X\) 局部凸，则可取 \(\widehat X\) 局部凸；若 \(X\) 赋范，则可取 \(\widehat X\) 为 Banach 空间且范数延拓。\(\widehat X\) 在保拓扑向量空间同构的意义下唯一。
:::

证明思路：在 \(X\) 的 Cauchy 网（或 Cauchy 滤子）的集合上定义等价关系：两网之差趋于 \(0\)；以等价类为点，以“最终落在 \(U\) 中”的类为原点邻域基，直接验证得到完备拓扑向量空间。将 \(x\in X\) 映到常值网的类是稠密嵌入；局部凸性与范数情形由相应的半范数或范数延拓得到。技术细节属于一般拓扑学，本册不展开；下文只引用赋范空间的完备化是 Banach 空间这一通常结论。

## 本章要点

- 拓扑向量空间的所有平移与伸缩都是同胚，整个拓扑由原点的邻域滤子决定；原点具有平衡邻域基，且每个原点邻域都是吸收的。
- \(X\) 是 Hausdorff 的，当且仅当 \(\{0\}\) 闭，当且仅当 \(\bigcap_{U\in\mathcal N(0)}U=\{0\}\)。
- 半范数族通过有限交球 \(U_{F,\varepsilon}\) 诱导局部凸拓扑；它 Hausdorff 当且仅当半范数族分离点。局部凸空间恰由连续半范数族（可取 Minkowski 泛函）定义。
- Fréchet 空间是完备可度量局部凸空间，可由可数分离半范数族描述；每个 Banach 空间是 Fréchet 空间，但 \(\mathbb K^{\mathbb N}\) 与 \(C^\infty(\Omega)\) 表明反之不然。
- 有限维 Hausdorff 拓扑向量空间上的拓扑唯一，即 \(\mathbb K^n\) 的范数拓扑；有限维子空间闭。Riesz 引理给出无限维赋范空间单位球不紧的定量根源。
- 闭子空间上的商仍是拓扑向量空间；赋范空间有商范数，Fréchet 空间的商仍 Fréchet。完备性可用 Cauchy 网定义；在 Fréchet 空间中可用绝对收敛级数判据检验。
