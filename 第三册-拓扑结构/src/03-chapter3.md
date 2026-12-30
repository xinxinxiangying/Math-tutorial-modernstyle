# 第 3 章　紧致性

> 紧致性是拓扑学中第一个“把局部信息压缩为有限信息”的全局性质：开覆盖可化为有限子覆盖，连续函数因而有界并取得最值。本章依次讨论紧致性的闭集刻画、有限交性质与超滤子刻画、连续像、管状引理、Tychonoff 定理和局部紧致，最后给出度量空间中的序列刻画。

## 3.1 开覆盖与紧致性

:::def 定义 3.1.1（开覆盖与紧致）
设 \(X\) 为拓扑空间。若 \(U_i\) 均为开集且 \(X=\bigcup_{i\in I}U_i\)，称 \(\{U_i\}_{i\in I}\) 为 \(X\) 的一个**开覆盖**。\(X\) 称为**紧致的**，若它的每个开覆盖都有有限子覆盖。子集 \(A\subseteq X\) 称为紧致的，若 \(A\) 取子空间拓扑时紧致。

本册的紧致性不要求空间 Hausdorff；这与 Bourbaki 的 *quasi-compact* 一致。需要时我们写“紧 Hausdorff”。
:::

:::ex 例 3.1.2
1. 有限空间紧致；离散空间紧致当且仅当它是有限集，因为单点集组成开覆盖。
2. 无限集上的余有限拓扑紧致：给定开覆盖，取其中一个非空开集 \(U_0\)，其补集有限；对补集中的每个点取一个覆盖成员，即得有限子覆盖。
3. 闭区间 \([a,b]\subseteq\mathbb R\) 紧致。下面给出直接证明。
4. \(\mathbb R\) 不是紧致的：开覆盖 \(\{(-n,n):n\ge1\}\) 没有有限子覆盖。
:::

例 3.1.2(3) 的证明如下。设 \(\mathcal U\) 是 \([a,b]\) 的开覆盖，令
\[
S=\{x\in[a,b]:[a,x]\ \text{可被}\ \mathcal U\ \text{中有限多个成员覆盖}\}.
\]
由于 \(a\in S\)，\(S\) 非空且有上界 \(b\)，记 \(c=\sup S\in[a,b]\)。选择 \(U\in\mathcal U\) 使 \(c\in U\)。由子空间拓扑，存在开集 \(V\subseteq\mathbb R\) 使 \(U=[a,b]\cap V\)；取 \(\delta>0\) 使 \((c-\delta,c+\delta)\subseteq V\)。若 \(c<b\)，取 \(x\in S\) 使 \(x>c-\delta\)，并令 \(y=\min\{b,c+\delta/2\}>c\)。用覆盖 \([a,x]\) 的有限多个成员与 \(U\) 覆盖 \([a,y]\)（\([x,y]\subseteq(c-\delta,c+\delta)\cap[a,b]\subseteq U\)），得到 \(y\in S\)，与 \(c=\sup S\) 矛盾。故 \(c=b\)。再取 \(x\in S\) 使 \(x>b-\delta\)，则 \([a,b]=[a,x]\cup[x,b]\) 被 \([a,x]\) 的有限覆盖与 \(U\) 覆盖，因此 \(b\in S\)，即 \([a,b]\) 紧致。事实上，下节将看到闭区间是更一般的 Heine–Borel 定理的出发点。

## 3.2 闭集、有限交性质与超滤子

:::prop 命题 3.2.1（闭子集紧致）
紧致空间的闭子集是紧致的。
:::

事实上，设 \(X\) 紧致，\(F\subseteq X\) 闭，\(\{U_i\}\) 为 \(F\) 的开覆盖。对每个 \(i\) 取 \(X\) 中开集 \(V_i\) 使 \(U_i=F\cap V_i\)。则 \(\{V_i\}\cup\{X\setminus F\}\) 是 \(X\) 的开覆盖；取有限子覆盖后，只保留 \(V_i\)（去掉可能出现的 \(X\setminus F\)），得到 \(F\) 的有限子覆盖。

:::prop 命题 3.2.2（紧子集在 Hausdorff 空间中闭）
设 \(X\) Hausdorff，\(K\subseteq X\) 紧致，则 \(K\) 闭。
:::

事实上，取 \(x\in X\setminus K\)。对每个 \(y\in K\)，由 Hausdorff 性取不交开集 \(U_y\ni y\)、\(V_y\ni x\)。族 \(\{U_y:y\in K\}\) 覆盖 \(K\)，由紧致性取有限多个 \(U_{y_1},\ldots,U_{y_n}\) 覆盖 \(K\)。令 \(V=\bigcap_{j=1}^nV_{y_j}\)，则 \(V\) 是 \(x\) 的开邻域，且与 \(\bigcup_jU_{y_j}\) 不交，从而 \(V\cap K=\varnothing\)。故 \(X\setminus K\) 开，\(K\) 闭。

:::thm 定理 3.2.3（有限交性质）
空间 \(X\) 紧致，当且仅当对任意具有**有限交性质**的闭集族 \(\{F_i\}_{i\in I}\)（即任意有限多个成员之交非空），都有 \(\bigcap_{i\in I}F_i\ne\varnothing\)。
:::

事实上，若 \(X\) 不紧，取开覆盖 \(\{U_i\}\) 无有限子覆盖，令 \(F_i=X\setminus U_i\)。则 \(\{F_i\}\) 是闭集族，而任意有限个 \(F_i\) 之交等于 \(X\setminus\bigcup_{\text{有限}}U_i\ne\varnothing\)，但全体之交为 \(X\setminus\bigcup_iU_i=\varnothing\)。反之，若闭集族 \(\{F_i\}\) 具有有限交性质而全交为空，则 \(\{X\setminus F_i\}\) 是开覆盖，任何有限多个成员都不能覆盖 \(X\)，与紧致性矛盾。

:::thm 定理 3.2.4（超滤子刻画）
拓扑空间 \(X\) 紧致，当且仅当 \(X\) 上每个超滤子都收敛于某一点。
:::

事实上，设 \(X\) 紧致，\(\mathcal U\) 为 \(X\) 上的超滤子。族
\[
\mathcal F_0=\{F\subseteq X:F\ \text{闭},\ F\in\mathcal U\}
\]
具有有限交性质：有限多个这样的闭集之交仍属于 \(\mathcal U\)，特别地非空。由定理 3.2.3，存在 \(x\in\bigcap_{F\in\mathcal F_0}F\)。若 \(O\) 是 \(x\) 的开邻域而 \(O\notin\mathcal U\)，则 \(X\setminus O\) 是闭集且属于 \(\mathcal U\)，故 \(x\in X\setminus O\)，与 \(x\in O\) 矛盾。因此 \(x\) 的所有开邻域都属于 \(\mathcal U\)；任意邻域 \(V\ni x\) 含某个开邻域 \(O\ni x\)，由滤子上封闭性得 \(V\in\mathcal U\)。于是 \(\mathcal U\to x\)。

反之，设每个超滤子都收敛，\(\{F_i\}\) 为具有有限交性质的闭集族。令 \(\mathcal B\) 为这些闭集的有限交族，它是滤子基，生成滤子 \(\mathcal F\)。由超滤子引理 2.2.8，取超滤子 \(\mathcal U\supseteq\mathcal F\)；于是每个 \(F_i\in\mathcal U\)。由假设 \(\mathcal U\to x\)。若某个 \(F_i\) 不含 \(x\)，则 \(X\setminus F_i\) 是 \(x\) 的邻域，故 \(X\setminus F_i\in\mathcal U\)，与 \(F_i\in\mathcal U\) 矛盾（两者之交为空）。因此 \(x\in\bigcap_iF_i\)，由定理 3.2.3 得 \(X\) 紧致。

## 3.3 连续像与紧 Hausdorff 空间

:::thm 定理 3.3.1（连续像紧致）
紧致空间的连续像是紧致的。即若 \(f:X\to Y\) 连续、\(X\) 紧致，则 \(f(X)\) 紧致。
:::

事实上，设 \(\{V_i\}\) 为 \(f(X)\) 的开覆盖，每个 \(V_i=f(X)\cap W_i\)，\(W_i\) 在 \(Y\) 中开。则 \(\{f^{-1}(W_i)\}\) 为 \(X\) 的开覆盖；取有限子覆盖 \(f^{-1}(W_{i_1}),\ldots,f^{-1}(W_{i_n})\)，便有 \(f(X)\subseteq W_{i_1}\cup\cdots\cup W_{i_n}\)，即 \(V_{i_1},\ldots,V_{i_n}\) 覆盖 \(f(X)\)。

:::prop 命题 3.3.2（紧空间到 Hausdorff 空间的映射）
设 \(X\) 紧致，\(Y\) Hausdorff，\(f:X\to Y\) 连续。则 \(f\) 是闭映射。若 \(f\) 还是双射，则 \(f\) 是同胚。
:::

事实上，若 \(F\subseteq X\) 闭，则 \(F\) 紧致（命题 3.2.1），\(f(F)\) 紧致（定理 3.3.1），而 Hausdorff 空间中的紧子集闭（命题 3.2.2）。故 \(f(F)\) 闭。若 \(f\) 是双射，则每个闭集 \(F\) 的像 \(f(F)\) 是 \(Y\) 中闭集，这说明 \(f^{-1}:Y\to X\) 把闭集的原像（即 \(f\) 下的像）变为闭集，故 \(f^{-1}\) 连续。于是 \(f\) 是同胚。

:::thm 定理 3.3.3（紧 Hausdorff 空间的正规性）
紧 Hausdorff 空间是正规的；从而是 T\(_4\) 空间。
:::

事实上，先证正则性。设 \(B\) 闭，\(x\notin B\)。对每个 \(y\in B\)，由 Hausdorff 性取不交开集 \(U_y\ni y\)、\(V_y\ni x\)。闭子集 \(B\) 在紧空间 \(X\) 中紧致（命题 3.2.1），故族 \(\{U_y:y\in B\}\) 有有限子覆盖 \(U_{y_1},\ldots,U_{y_n}\)。令
\[
U=\bigcup_{j=1}^nU_{y_j},\qquad V=\bigcap_{j=1}^nV_{y_j}.
\]
则 \(U,V\) 开，\(B\subseteq U\)，\(x\in V\)，且 \(U\cap V=\varnothing\)。故 \(X\) 正则。

再设 \(A,B\) 为不交闭集。对每个 \(x\in A\)，由刚证的正则性取不交开集 \(U_x\ni x\)、\(W_x\supseteq B\)。\(A\) 紧致，故有有限多个 \(U_{x_1},\ldots,U_{x_m}\) 覆盖 \(A\)。令
\[
U=\bigcup_{j=1}^mU_{x_j},\qquad W=\bigcap_{j=1}^mW_{x_j}.
\]
则 \(A\subseteq U\)、\(B\subseteq W\)，且 \(U\cap W=\varnothing\)。故 \(X\) 正规。又紧 Hausdorff 空间是 T\(_1\) 的，于是它是 T\(_4\) 空间。

## 3.4 管状引理与 Tychonoff 定理

:::lem 引理 3.4.1（管状引理）
设 \(X\) 紧致，\(Y\) 为任意拓扑空间，\(N\subseteq X\times Y\) 为开集，且 \(X\times\{y_0\}\subseteq N\)。则存在 \(y_0\) 的开邻域 \(W\subseteq Y\)，使 \(X\times W\subseteq N\)。
:::

事实上，对每个 \(x\in X\)，\((x,y_0)\in N\)。由积拓扑的基本开集，存在 \(x\) 的开邻域 \(U_x\) 与 \(y_0\) 的开邻域 \(V_x\)，使 \(U_x\times V_x\subseteq N\)。\(\{U_x:x\in X\}\) 覆盖紧致的 \(X\)，取有限子覆盖 \(U_{x_1},\ldots,U_{x_n}\)。令 \(W=\bigcap_{j=1}^nV_{x_j}\)，则 \(W\) 是有限个开集之交，故是 \(y_0\) 的开邻域，且对 \(y\in W\)，由 \(U_{x_j}\) 覆盖 \(X\) 得 \((x,y)\in U_{x_j}\times V_{x_j}\subseteq N\) 对某个 \(j\) 成立，故 \(X\times W\subseteq N\)。称这样的 \(W\) 为包含纤维 \(X\times\{y_0\}\) 的“管子”。

:::cor 推论 3.4.2（有限积紧致）
设 \(X_1,\ldots,X_n\) 紧致，则积 \(X_1\times\cdots\times X_n\) 紧致。
:::

事实上，只需对两个因子证明；多个因子由归纳得到。设 \(X,Y\) 紧致，\(\{N_i\}\) 为 \(X\times Y\) 的开覆盖。对每个 \(y\in Y\)，固定 \(y\) 后，族 \(\{N_i\cap(X\times\{y\})\}\) 覆盖紧致的 \(X\times\{y\}\cong X\)，可取有限多个 \(N_i\) 覆盖 \(X\times\{y\}\)；记它们的并为 \(N^{(y)}\)，它是包含 \(X\times\{y\}\) 的开集。由管状引理，存在 \(y\) 的开邻域 \(W_y\subseteq Y\) 使 \(X\times W_y\subseteq N^{(y)}\)，于是覆盖 \(X\times W_y\) 的仍是刚才那有限多个 \(N_i\)。族 \(\{W_y:y\in Y\}\) 覆盖紧致的 \(Y\)，取有限子覆盖 \(W_{y_1},\ldots,W_{y_m}\)。把这 \(m\) 组有限多个 \(N_i\) 合并，得到 \(X\times Y\) 的有限子覆盖。

:::thm 定理 3.4.3（Tychonoff 定理，用 AC）
设 \(\{X_i\}_{i\in I}\) 为一族紧致拓扑空间，则积空间 \(X=\prod_{i\in I}X_i\) 紧致。
:::

事实上，由定理 3.2.4，只需证明 \(X\) 上每个超滤子 \(\mathcal U\) 收敛。对每个 \(i\in I\)，令
\[
p_i(\mathcal U)=\{A\subseteq X_i:p_i^{-1}(A)\in\mathcal U\}.
\]
由原像与有限交、补集相容，\(p_i(\mathcal U)\) 是 \(X_i\) 上的超滤子；于是由 \(X_i\) 紧致及定理 3.2.4，存在 \(x_i\in X_i\) 使 \(p_i(\mathcal U)\to x_i\)。令 \(x=(x_i)_{i\in I}\)。对 \(x\) 的任一开邻域 \(O\)，由积拓扑存在有限集 \(J\subseteq I\) 及开集 \(U_i\ni x_i\)（\(i\in J\)），使
\[
\bigcap_{i\in J}p_i^{-1}(U_i)\subseteq O.
\]
因 \(p_i(\mathcal U)\to x_i\)，有 \(U_i\in p_i(\mathcal U)\)，即 \(p_i^{-1}(U_i)\in\mathcal U\)；由滤子对有限交封闭，\(\bigcap_{i\in J}p_i^{-1}(U_i)\in\mathcal U\)，再由上封闭性得 \(O\in\mathcal U\)。因此 \(\mathcal U\to x\)。由 \( \mathcal U\) 任意及定理 3.2.4，\(X\) 紧致。证明中使用了选择公理：超滤子引理 2.2.8（其证明用 Zorn 引理）以及在每个 \(X_i\) 中同时选取极限点 \(x_i\)。Tychonoff 定理与 AC 的等价性是集合论拓扑中的标准事实，本册不展开。

## 3.5 局部紧致与单点紧化

:::def 定义 3.5.1（局部紧致）
拓扑空间 \(X\) 称为**局部紧致的**，若每一点 \(x\in X\) 都有一个紧致的邻域，即存在紧致子集 \(K\subseteq X\) 与开集 \(U\subseteq X\)，使 \(x\in U\subseteq K\)。
:::

紧空间本身当然局部紧致；离散空间也局部紧致，因为每个单点集是紧致开邻域。下一节将看到 \(\mathbb R^n\) 是局部紧致的。

:::prop 命题 3.5.2（局部紧致空间的子空间）
设 \(X\) 为局部紧 Hausdorff 空间。则 \(X\) 的每个开子空间与每个闭子空间都是局部紧致的。
:::

事实上，先设 \(F\subseteq X\) 闭，\(x\in F\)。取 \(X\) 中紧邻域 \(K\) 与开集 \(O\) 使 \(x\in O\subseteq K\)。则 \(K\cap F\) 是 \(K\) 的闭子集，因而紧致；而 \(F\cap O\) 是 \(F\) 中包含 \(x\) 的开集，且 \(F\cap O\subseteq K\cap F\)，故 \(K\cap F\) 是 \(x\) 在 \(F\) 中的紧邻域。

再设 \(U\subseteq X\) 开，\(x\in U\)。取紧邻域 \(K\) 及开集 \(O\) 使 \(x\in O\subseteq K\)。因 \(X\) Hausdorff，紧子集 \(K\) 是紧 Hausdorff 空间，从而是正则的（定理 3.3.3）；令 \(C=K\setminus U\)，它是 \(K\) 中不含 \(x\) 的闭集。于是存在在 \(K\) 中开的 \(A,B\)，使 \(x\in A\)、\(C\subseteq B\)、\(A\cap B=\varnothing\)。则 \(K\setminus B\) 是紧集，含于 \(K\setminus C=K\cap U\subseteq U\)，且 \(x\in A\subseteq K\setminus B\)。最后，由 \(K\) 是 \(x\) 的邻域可取 \(X\) 中开集 \(O_x\) 使 \(x\in O_x\subseteq K\)；又 \(A=K\cap V\)（\(V\) 在 \(X\) 中开），故 \(O_x\cap V\) 是 \(X\) 中含 \(x\) 的开集，且含于 \(A\subseteq K\setminus B\)。这说明 \(K\setminus B\) 是 \(x\) 在 \(X\) 中的紧邻域，并且含于 \(U\)，从而是 \(U\) 中 \(x\) 的紧邻域。

:::thm 定理 3.5.3（Alexandroff 单点紧化）
设 \(X\) 为局部紧致、Hausdorff 且非紧致的空间。令 \(X^*=X\cup\{\infty\}\)（\(\infty\notin X\)），并在 \(X^*\) 上取拓扑
\[
\tau^*=\{U:U\subseteq X\ \text{开}\}\ \cup\ \bigl\{\{\infty\}\cup(X\setminus K):K\subseteq X\ \text{紧致}\bigr\}.
\]
则 \((X^*,\tau^*)\) 是紧 Hausdorff 空间，\(X\) 是其中开且稠密的子空间。此空间称为 \(X\) 的**单点紧化**。
:::

事实上，\(\tau^*\) 是拓扑：两个含 \(\infty\) 的开集之交对应于两个紧集之并的补集，任意多个含 \(\infty\) 的开集之并对应于紧集之交的补集，而 Hausdorff 空间中紧集闭、紧集的闭子集紧；含 \(\infty\) 的开集与含于 \(X\) 的开集之并、交也仍为所述形式。每个 \(X\) 的开集属于 \(\tau^*\)，故 \(X\) 是开子空间。若 \(V=\{\infty\}\cup(X\setminus K)\) 是 \(\infty\) 的邻域，而 \(K\supseteq X\)，则 \(X=K\) 紧，与假设矛盾；故 \(V\cap X\ne\varnothing\)，即 \(X\) 在 \(X^*\) 中稠密。

再证 Hausdorff。\(X\) 中两点可由 \(X\) 的开集分离。对 \(x\in X\) 与 \(\infty\)，取 \(X\) 中紧邻域 \(K\) 及开集 \(O\ni x\) 使 \(O\subseteq K\)；则 \(O\) 与 \(X^*\setminus K=\{\infty\}\cup(X\setminus K)\) 分别是 \(x\) 与 \(\infty\) 的不交开邻域。最后证紧致：设 \(\{V_i\}\) 为 \(X^*\) 的开覆盖，取包含 \(\infty\) 的成员 \(V_{i_0}\)，则 \(V_{i_0}=X^*\setminus K_0\)，其中 \(K_0\subseteq X\) 紧。\(K_0\) 被其余成员覆盖（与 \(X\) 取交后仍在 \(X\) 中开），由紧致性取有限子覆盖，加上 \(V_{i_0}\) 即得 \(X^*\) 的有限子覆盖。

## 3.6 紧致度量空间

:::def 定义 3.6.1（Cauchy 序列与完备性）
设 \((X,d)\) 为度量空间。序列 \((x_n)\) 称为**Cauchy 序列**，若对每个 \(\varepsilon>0\)，存在 \(N\)，使 \(m,n\ge N\) 时 \(d(x_m,x_n)<\varepsilon\)。若每个 Cauchy 序列都收敛，称 \(X\) 为**完备的**。
:::

收敛序列是 Cauchy 序列：若 \(x_n\to x\)，则对 \(m,n\) 充分大，\(d(x_m,x_n)\le d(x_m,x)+d(x,x_n)<\varepsilon\)。若度量空间 \(X\) 完备，则子空间 \(A\subseteq X\) 完备当且仅当 \(A\) 闭。

:::def 定义 3.6.2（全有界）
度量空间 \(X\) 称为**全有界的**，若对每个 \(\varepsilon>0\)，存在有限集 \(F\subseteq X\)，使
\[
X=\bigcup_{x\in F}B(x,\varepsilon).
\]
这样的有限集称为一个 \(\varepsilon\)-网。
:::

:::def 定义 3.6.3（序列紧致）
度量空间 \(X\) 称为**序列紧致的**，若 \(X\) 中每个序列都有收敛于 \(X\) 中某点的子序列。
:::

:::lem 引理 3.6.4（Lebesgue 数引理）
设 \(X\) 为序列紧致度量空间，\(\{U_i\}_{i\in I}\) 为 \(X\) 的开覆盖。则存在 \(\delta>0\)，使对每个 \(x\in X\)，开球 \(B(x,\delta)\) 都包含于某个 \(U_i\)。
:::

事实上，若不存在这样的 \(\delta\)，则对每个 \(n\ge1\)，可取 \(x_n\in X\)，使 \(B(x_n,1/n)\) 不包含于任何 \(U_i\)。由序列紧致性，存在子序列 \(x_{n_k}\to x\)。取 \(\alpha\) 使 \(x\in U_\alpha\)，并取 \(r>0\) 使 \(B(x,r)\subseteq U_\alpha\)。当 \(k\) 充分大时，\(d(x_{n_k},x)<r/2\) 且 \(1/n_k<r/2\)，于是
\[
B(x_{n_k},1/n_k)\subseteq B(x,r)\subseteq U_\alpha,
\]
与 \(x_{n_k}\) 的取法矛盾。称这样的 \(\delta\) 为开覆盖的一个 Lebesgue 数。

:::thm 定理 3.6.5（紧致度量空间的等价刻画）
对度量空间 \(X\)，下列说法等价：
1. \(X\) 紧致；
2. \(X\) 序列紧致；
3. \(X\) 完备且全有界。
:::

事实上，按 \(1\Rightarrow2\Rightarrow3\Rightarrow2\Rightarrow1\) 的顺序证明。

\(1\Rightarrow2\)：设 \((x_n)\) 没有收敛子列。若某点 \(x\in X\) 的每个邻域都含序列的无限多项，则对每个 \(k\)，球 \(B(x,1/k)\) 含无穷多项；取 \(n_1<n_2<\cdots\) 使 \(x_{n_k}\in B(x,1/k)\)，便得 \(x_{n_k}\to x\)，矛盾。因此每点 \(x\) 有开邻域 \(U_x\) 只含序列的有限多项。\(\{U_x\}\) 为 \(X\) 的开覆盖，有限子覆盖意味着整个序列只含有限多项，这不可能。故 \(X\) 序列紧致。

\(2\Rightarrow3\)：若 \((x_n)\) 是 Cauchy 序列，取收敛子列 \(x_{n_k}\to x\)。给定 \(\varepsilon>0\)，取 \(N\) 使 \(m,n\ge N\) 时 \(d(x_m,x_n)<\varepsilon/2\)，再取 \(k\) 使 \(n_k\ge N\) 且 \(d(x_{n_k},x)<\varepsilon/2\)。于是 \(n\ge N\) 时
\[
d(x_n,x)\le d(x_n,x_{n_k})+d(x_{n_k},x)<\varepsilon,
\]
故 \(x_n\to x\)，即 \(X\) 完备。若不全有界，取 \(\varepsilon>0\) 使不存在有限的 \(\varepsilon\)-网；递归选取 \(x_1,x_2,\ldots\) 使 \(n\ne m\) 时 \(d(x_n,x_m)\ge\varepsilon\)（第 \(n\) 步取 \(x_n\notin\bigcup_{m<n}B(x_m,\varepsilon)\)）。这个序列没有 Cauchy 子列，因而没有收敛子列，矛盾。故 \(X\) 全有界。

\(3\Rightarrow2\)：设 \((x_n)\) 为任意序列。由全有界性，\(X\) 可被有限多个半径 \(1\) 的球覆盖，其中必有一个球含此序列的无限多项；取这些项组成的子序列。对这个子序列再用半径 \(1/2\) 的有限球覆盖，取无限子列；如此继续。得到嵌套的指标集 \(S_1\supseteq S_2\supseteq\cdots\)，使 \(S_k\) 对应的项都在某个半径 \(1/k\) 的球中。依次取 \(n_k\in S_k\) 使 \(n_1<n_2<\cdots\)；则对 \(j\ge k\)，\(x_{n_j},x_{n_k}\) 同属于半径 \(1/k\) 的球，故 \(d(x_{n_j},x_{n_k})<2/k\)。因此 \((x_{n_k})\) 是 Cauchy 序列，由完备性收敛。

\(2\Rightarrow1\)：设 \(\{U_i\}\) 为开覆盖。由引理 3.6.4 取其 Lebesgue 数 \(\delta>0\)。由序列紧致性及已证的 \(2\Rightarrow3\)，\(X\) 全有界，取有限的 \(\delta\)-网 \(F=\{z_1,\ldots,z_m\}\)。每个球 \(B(z_j,\delta)\) 包含于某个 \(U_{i_j}\)，故 \(U_{i_1},\ldots,U_{i_m}\) 覆盖 \(X\)。于是 \(X\) 紧致。

:::cor 推论 3.6.6（Heine–Borel 定理）
对 \(K\subseteq\mathbb R^n\)（取欧氏拓扑），\(K\) 紧致当且仅当 \(K\) 有界且闭。
:::

事实上，若 \(K\) 紧致，则 \(K\) 作为 Hausdorff 空间 \(\mathbb R^n\) 的紧子集是闭的（命题 3.2.2）；开覆盖 \(\{B(0,m):m\ge1\}\) 的有限子覆盖给出有界性。反之，设 \(K\) 有界且闭，取 \(M>0\) 使 \(K\subseteq[-M,M]^n\)。每个 \([-M,M]\) 紧致（例 3.1.2(3)），故其有限积紧致（推论 3.4.2）；又 \(K\) 在 \([-M,M]^n\) 中闭，由命题 3.2.1 得 \(K\) 紧致。这里使用了 \(\mathbb R^n\) 的积拓扑与欧氏拓扑一致：以坐标长方体为基本开集与以欧氏开球为基本开集给出同一拓扑（一方包含另一方于其内部的适当缩放）。

:::cor 推论 3.6.7（最值定理）
设 \(X\) 紧致且非空，\(f:X\to\mathbb R\) 连续。则 \(f\) 有界，并且取得最大值与最小值。
:::

事实上，\(f(X)\) 是非空紧致集（定理 3.3.1）。由 Heine–Borel 定理（\(n=1\)），\(f(X)\) 有界且闭。令 \(M=\sup f(X)\)。取 \(y_k\in f(X)\) 使 \(y_k\to M\)；因 \(f(X)\) 闭，\(M\in f(X)\)，故存在 \(x_{\max}\in X\) 使 \(f(x_{\max})=M\)。对最小值同理。

## 本章要点

- 紧致性由开覆盖的有限子覆盖定义；有限交性质与超滤子收敛给出等价刻画。
- 紧空间的闭子集紧，紧子集在 Hausdorff 空间中闭；连续像紧，紧 Hausdorff 空间正规。
- 管状引理给出有限积紧致；超滤子证明 Tychonoff 定理；局部紧 Hausdorff 空间有单点紧化。
- 度量空间中紧致 \(\Leftrightarrow\) 序列紧致 \(\Leftrightarrow\) 完备且全有界；由此得 Heine–Borel 定理与最值定理。
