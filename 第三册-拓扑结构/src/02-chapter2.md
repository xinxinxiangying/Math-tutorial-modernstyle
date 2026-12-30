# 第 2 章　收敛、滤子与分离公理

> 序列收敛是分析中最熟悉的收敛概念，但在一般拓扑空间中，序列不足以刻画闭包与连续性。本章先说明这种局限，再引入滤子与超滤子；后者在紧致性一章中给出 Tychonoff 定理的简洁证明。本章最后讨论分离公理以及正规空间上的三个经典定理。

## 2.1 序列收敛及其局限

:::def 定义 2.1.1（序列收敛）
设 \(X\) 为拓扑空间，\((x_n)_{n\in\mathbb N}\) 为 \(X\) 中的序列，\(x\in X\)。若对 \(x\) 的每个邻域 \(U\)，存在 \(N\in\mathbb N\) 使得 \(n\ge N\) 时 \(x_n\in U\)，则称 \((x_n)\) **收敛**于 \(x\)，记 \(x_n\to x\)，并称 \(x\) 为序列的一个**极限**。当极限唯一时，记作 \(\lim_{n\to\infty}x_n\)。
:::

当 \(X\) 为度量空间时，由开球组成局部基，\(x_n\to x\) 当且仅当 \(d(x_n,x)\to0\)。极限未必唯一：在余有限拓扑中，取互异的点列，它收敛于每一点（见例 2.1.3）。

:::prop 命题 2.1.2（序列与连续性）
1. 若 \(f:X\to Y\) 在 \(x\) 连续，\(x_n\to x\)，则 \(f(x_n)\to f(x)\)。
2. 若 \(X\) 第一可数，则 \(f:X\to Y\) 在 \(x\) 连续，当且仅当对每个收敛于 \(x\) 的序列 \((x_n)\) 都有 \(f(x_n)\to f(x)\)。
3. 若 \(X\) 第一可数，则 \(A\subseteq X\) 闭，当且仅当每个取值于 \(A\) 且收敛的序列，其极限仍属于 \(A\)。
:::

事实上，1：设 \(V\) 为 \(f(x)\) 的邻域，由连续性 \(f^{-1}(V)\) 是 \(x\) 的邻域，故 \(n\) 充分大时 \(x_n\in f^{-1}(V)\)，即 \(f(x_n)\in V\)。

以下设 \(X\) 第一可数。取 \(x\) 处的可数局部基 \(\{B_n\}\)，令 \(C_n=B_1\cap\cdots\cap B_n\)；则 \(\{C_n\}\) 仍为局部基，且 \(C_{n+1}\subseteq C_n\)。若 \(A\) 不闭，取 \(x\in\overline A\setminus A\)，则每个 \(C_n\) 与 \(A\) 相交；取 \(x_n\in A\cap C_n\)。对 \(x\) 的任一邻域 \(N\)，存在 \(m\) 使 \(B_m\subseteq N\)，从而 \(n\ge m\) 时 \(x_n\in C_n\subseteq B_m\subseteq N\)，故 \(x_n\to x\)。这证明 3 中“闭蕴含序列闭”的逆否命题；另一方向由开集 \(X\setminus A\) 是极限点的邻域立即得到。同理，若 \(f\) 在 \(x\) 不连续，则由命题 1.4.2(5) 存在 \(f(x)\) 的邻域 \(V\)，使对每个 \(n\) 都有 \(x_n\in C_n\) 而 \(f(x_n)\notin V\)：这是因为 \(f^{-1}(V)\) 不是 \(x\) 的邻域，故不包含任何 \(C_n\)。此时 \(x_n\to x\) 但 \(f(x_n)\not\to f(x)\)，证明 2 的必要性；充分性由 1 及 1.4.2(3) 得到。

:::ex 例 2.1.3
设 \(X\) 为不可数集。
1. 取**余可数拓扑**：\(U\) 是开集当且仅当 \(U=\varnothing\) 或 \(X\setminus U\) 可数。这是 \(T_1\) 空间，但任意两个非空开集的补集之并可数，因而它们必相交，故不是 Hausdorff 的。若 \(x_n\to x\)，则序列必从某项起恒等于 \(x\)：否则可取子列 \(y_k=x_{n_k}\ne x\)，集合 \(C=\{y_k\}\) 可数，\(X\setminus C\) 是 \(x\) 的开邻域，却不含任何 \(y_k\)，矛盾。于是每个收敛序列唯一稳定于其极限。现在取 \(A=X\setminus\{x\}\)；显然 \(x\in\overline A\)，但 \(A\) 中任一收敛序列的极限在 \(A\) 中，不可能为 \(x\)。这说明在第一可数性不成立时，闭包不能只用序列刻画。
2. 在**余有限拓扑**下，若 \((x_n)\) 的项两两不同，则它收敛于每一点：任取 \(x\) 的邻域 \(U\)，其补集有限，而序列中每项至多出现一次，故只有有限多个指标满足 \(x_n\notin U\)。特别地，序列极限可以不唯一。
:::

## 2.2 滤子

:::def 定义 2.2.1（滤子）
集合 \(X\) 上的一个**滤子**是非空族 \(\mathcal F\subseteq\mathcal P(X)\)，满足：
1. \(\varnothing\notin\mathcal F\)；
2. 若 \(A\in\mathcal F\) 且 \(A\subseteq B\subseteq X\)，则 \(B\in\mathcal F\)；
3. 若 \(A,B\in\mathcal F\)，则 \(A\cap B\in\mathcal F\)。

本册的滤子一律指真滤子。若 \(\mathcal F\subseteq\mathcal G\)，称 \(\mathcal G\) 比 \(\mathcal F\) **细**。由定义 \(X\in\mathcal F\)。
:::

:::ex 例 2.2.2
1. 对 \(x\in X\)，邻域系 \(\mathcal N(x)\) 是滤子：它非空，对超集与有限交封闭，且不含空集。
2. 若 \(X\) 无限，集合
\[
\mathcal F_{\mathrm{cof}}=\{A\subseteq X:X\setminus A\ \text{有限}\}
\]
是滤子，称为**余有限滤子**（在 \(\mathbb N\) 上亦称 Fréchet 滤子）。
3. 对任意 \(x\in X\)，\(\{A\subseteq X:x\in A\}\) 是滤子，称为 \(x\) 处的**主滤子**；对非空 \(A\subseteq X\)，\(\{B\subseteq X:A\subseteq B\}\) 称为由 \(A\) 生成的主滤子。
:::

:::def 定义 2.2.3（滤子基）与生成滤子
非空族 \(\mathcal B\subseteq\mathcal P(X)\) 称为**滤子基**，若 \(\varnothing\notin\mathcal B\)，且对任意 \(B_1,B_2\in\mathcal B\)，存在 \(B_3\in\mathcal B\) 使 \(B_3\subseteq B_1\cap B_2\)。此时
\[
\mathcal F(\mathcal B)=\{A\subseteq X:\ \exists B\in\mathcal B,\ B\subseteq A\}
\]
是滤子，称为由 \(\mathcal B\) 生成的滤子，且它是包含 \(\mathcal B\) 的最粗滤子。
:::

事实上，\(\mathcal B\) 非空故 \(\mathcal F(\mathcal B)\) 非空；若 \(A\) 包含某 \(B\in\mathcal B\) 且 \(A\subseteq A'\)，则 \(B\subseteq A'\)；若 \(A_i\supseteq B_i\)（\(i=1,2\)），取 \(B_3\subseteq B_1\cap B_2\)，则 \(B_3\subseteq A_1\cap A_2\)。最后 \(\varnothing\notin\mathcal F(\mathcal B)\) 等价于 \(\mathcal B\) 中不含空集。由定义它包含 \(\mathcal B\)，而任何包含 \(\mathcal B\) 的滤子对超集封闭，必包含 \(\mathcal F(\mathcal B)\)。

滤子的例子可由基给出：点 \(x\) 的开球族 \(\{B(x,1/n):n\ge1\}\) 生成 \(\mathcal N(x)\)；集合 \(\{E_n:n\ge1\}\)，其中 \(E_n=\{m\in\mathbb N:m\ge n\}\)，生成 \(\mathbb N\) 上的余有限滤子。

:::def 定义 2.2.4（收敛与聚点）
设 \(\mathcal F\) 为 \(X\) 上的滤子，\(x\in X\)。
1. 若 \(\mathcal N(x)\subseteq\mathcal F\)，称 \(\mathcal F\) **收敛**于 \(x\)，记 \(\mathcal F\to x\)，称 \(x\) 为 \(\mathcal F\) 的一个**极限**。
2. 若对每个 \(A\in\mathcal F\) 都有 \(x\in\overline A\)，称 \(x\) 为 \(\mathcal F\) 的一个**聚点**。
:::

等价地，\(x\) 是 \(\mathcal F\) 的聚点当且仅当对 \(x\) 的每个邻域 \(U\) 与每个 \(A\in\mathcal F\)，有 \(U\cap A\ne\varnothing\)（由命题 1.3.4(5)）。显然 \(\mathcal N(x)\to x\)，且若 \(\mathcal F\to x\)、\(\mathcal F\subseteq\mathcal G\)，则 \(\mathcal G\to x\)。收敛的滤子以 \(x\) 为聚点。

:::prop 命题 2.2.5（用滤子刻画连续性）
设 \(f:X\to Y\)，\(x\in X\)。对滤子 \(\mathcal F\)，令 \(f(\mathcal F)\) 为由滤子基 \(\{f(A):A\in\mathcal F\}\) 生成的滤子。则 \(f\) 在 \(x\) 连续，当且仅当对每个满足 \(\mathcal F\to x\) 的滤子 \(\mathcal F\)，都有 \(f(\mathcal F)\to f(x)\)。
:::

事实上，若 \(f\) 在 \(x\) 连续且 \(\mathcal F\to x\)，任取 \(f(x)\) 的邻域 \(V\)，由连续性 \(f^{-1}(V)\) 是 \(x\) 的邻域，故 \(f^{-1}(V)\in\mathcal F\)，于是 \(f(f^{-1}(V))\subseteq V\)，即 \(V\in f(\mathcal F)\)。反之，若 \(f\) 在 \(x\) 不连续，取 \(f(x)\) 的邻域 \(V\)，使 \(f^{-1}(V)\) 不是 \(x\) 的邻域。对每个 \(x\) 的邻域 \(U\)，\(U\not\subseteq f^{-1}(V)\)，故 \(f(U)\not\subseteq V\)。于是 \(V\) 不可能包含任何 \(f(U)\)，即 \(V\notin f(\mathcal N(x))\)，所以 \(f(\mathcal N(x))\not\to f(x)\)，而 \(\mathcal N(x)\to x\)。

:::def 定义 2.2.6（超滤子）
极大滤子（按包含关系）称为**超滤子**。
:::

:::prop 命题 2.2.7（超滤子的判别）
滤子 \(\mathcal U\) 是超滤子，当且仅当对每个 \(A\subseteq X\)，必有 \(A\in\mathcal U\) 或 \(X\setminus A\in\mathcal U\)。
:::

事实上，设 \(\mathcal U\) 为超滤子且 \(A\notin\mathcal U\)。考察 \(\mathcal U\cup\{X\setminus A\}\)。若 \(B\in\mathcal U\)，则 \(B\cap(X\setminus A)\ne\varnothing\)，否则 \(B\subseteq A\)，由上封闭性得 \(A\in\mathcal U\)，矛盾。因此 \(\mathcal U\cup\{X\setminus A\}\) 具有有限交性质，从而由有限交组成的基生成一个真滤子；它包含 \(\mathcal U\)，由极大性等于 \(\mathcal U\)，故 \(X\setminus A\in\mathcal U\)。反之，若对每个 \(A\)，\(A\) 与 \(X\setminus A\) 至少一个属于 \(\mathcal U\)，而 \(\mathcal V\supsetneq\mathcal U\) 是滤子，取 \(A\in\mathcal V\setminus\mathcal U\)，则 \(X\setminus A\in\mathcal U\subseteq\mathcal V\)，于是 \(A\cap(X\setminus A)=\varnothing\in\mathcal V\)，矛盾。故 \(\mathcal U\) 极大。

:::thm 定理 2.2.8（超滤子引理）
每个滤子都包含于某个超滤子。若 \(X\) 为无限集，则 \(X\) 上存在非主超滤子。
:::

事实上，设 \(\mathcal F\) 为滤子，\(\mathfrak F\) 为所有包含 \(\mathcal F\) 的真滤子之集，按包含排序；它非空。任取链 \(\{\mathcal F_i\}\)，令 \(\mathcal F'=\bigcup_i\mathcal F_i\)。它非空、不含空集；对超集封闭；若 \(A,B\in\mathcal F'\)，取 \(i,j\) 使 \(A\in\mathcal F_i\)、\(B\in\mathcal F_j\)，线性序保证某个 \(\mathcal F_k\) 同时包含 \(A,B\)，故 \(A\cap B\in\mathcal F_k\subseteq\mathcal F'\)。因此 \(\mathcal F'\) 是 \(\mathcal F\) 中的上界。由 Zorn 引理存在极大元 \(\mathcal U\)，它就是包含 \(\mathcal F\) 的超滤子。

若 \(X\) 无限，取余有限滤子 \(\mathcal F_{\mathrm{cof}}\) 并把它扩充为超滤子 \(\mathcal U\)。若某个单点集 \(\{x\}\in\mathcal U\)，则 \(X\setminus\{x\}\in\mathcal F_{\mathrm{cof}}\subseteq\mathcal U\)，于是 \(\varnothing=\{x\}\cap(X\setminus\{x\})\in\mathcal U\)，矛盾。故 \(\mathcal U\) 不含任何单点集，是非主超滤子。

:::prop 命题 2.2.9（闭包的滤子刻画）
设 \(A\subseteq X\)。则 \(x\in\overline A\) 当且仅当存在 \(X\) 上的滤子 \(\mathcal F\)，使得 \(A\in\mathcal F\) 且 \(\mathcal F\to x\)。
:::

事实上，若 \(x\in\overline A\)，则 \(\mathcal N(x)\cup\{A\}\) 中任意有限交形如 \(U\cap A\)（\(U\in\mathcal N(x)\)），由闭包的邻域刻画非空；故它生成一个滤子，包含 \(A\) 与 \(\mathcal N(x)\)，从而收敛于 \(x\)。反之，若 \(A\in\mathcal F\) 且 \(\mathcal F\to x\)，则对每个 \(x\) 的邻域 \(U\)，有 \(U\in\mathcal F\)，从而 \(U\cap A\in\mathcal F\)，特别地非空；于是 \(x\in\overline A\)。

:::note 说明（网）
序列的指标集可替换为任一**有向集**，即非空偏序集，其中任意两个元素都有上界。从有向集 \(D\) 到 \(X\) 的映射 \(d\mapsto x_d\) 称为**网**；若对 \(x\) 的每个邻域 \(U\)，存在 \(d_0\in D\)，使 \(d\ge d_0\) 时 \(x_d\in U\)，则称 \(x_d\to x\)。网与滤子描述同一收敛理论：网给出“尾集”滤子；滤子 \(\mathcal F\) 可由有向集 \(\{(a,A):A\in\mathcal F,\ a\in A\}\)（按第二分量反向包含排序）构造网。本册的证明不使用网。
:::

## 2.3 分离公理

:::def 定义 2.3.1（T\(_0\)、T\(_1\) 与 Hausdorff 空间）
设 \(X\) 为拓扑空间，\(x,y\in X\) 互异。
1. 若存在开集恰好包含 \(x,y\) 中的一个，称 \(X\) 为 **T\(_0\) 空间**（Kolmogorov 空间）。
2. 若存在开集 \(U\) 使 \(x\in U\)、\(y\notin U\)，称 \(X\) 为 **T\(_1\) 空间**。
3. 若存在开集 \(U,V\) 使 \(x\in U\)、\(y\in V\) 且 \(U\cap V=\varnothing\)，称 \(X\) 为 **Hausdorff 空间**或 **T\(_2\) 空间**。
:::

:::prop 命题 2.3.2（分离性的等价刻画）
1. \(X\) 为 T\(_1\) 空间，当且仅当每个单点集是闭集。
2. \(X\) 为 Hausdorff 空间，当且仅当对角线 \(\Delta=\{(x,x):x\in X\}\) 在 \(X\times X\) 中是闭集。
3. \(X\) 为 Hausdorff 空间，当且仅当 \(X\) 上每个滤子至多收敛于一点。
4. 有蕴含关系 T\(_2\Rightarrow\) T\(_1\Rightarrow\) T\(_0\)。
:::

事实上，1：若 \(X\) 为 T\(_1\)，则对 \(y\ne x\)，取开集 \(U\) 含 \(y\) 不含 \(x\)，于是 \(X\setminus\{x\}=\bigcup_{y\ne x}U\) 为开集，故 \(\{x\}\) 闭。反之若单点集闭，则 \(X\setminus\{y\}\) 是含 \(x\) 而不含 \(y\) 的开集。

2：若 \(X\) Hausdorff，\((x,y)\notin\Delta\) 时 \(x\ne y\)，取不交开邻域 \(U\ni x\)、\(V\ni y\)，则 \(U\times V\) 是 \((x,y)\) 的与 \(\Delta\) 不交的开邻域；故 \(\Delta\) 的补集开。反之若 \(\Delta\) 闭且 \(x\ne y\)，\((x,y)\) 有基本开邻域 \(U\times V\) 与 \(\Delta\) 不交；于是 \(U,V\) 为不交开邻域。

3：若 \(X\) Hausdorff 且 \(\mathcal F\to x\)、\(\mathcal F\to y\)（\(x\ne y\)），取不交开邻域 \(U\ni x\)、\(V\ni y\)，则 \(U,V\in\mathcal F\)，故 \(\varnothing=U\cap V\in\mathcal F\)，矛盾。反之，若 \(x\ne y\) 不能被不交开邻域分离，则对任意 \(U\in\mathcal N(x)\)、\(V\in\mathcal N(y)\) 有 \(U\cap V\ne\varnothing\)，故 \(\mathcal N(x)\cup\mathcal N(y)\) 生成的滤子存在，且同时收敛于 \(x\) 与 \(y\)，矛盾。4 是定义的直接比较。

:::ex 例 2.3.3
1. 度量空间是 Hausdorff 的：若 \(x\ne y\)，取 \(r=d(x,y)/2\)，则 \(B(x,r)\cap B(y,r)=\varnothing\)；因而单点集闭。
2. 无限集上的余有限拓扑是 T\(_1\) 而非 Hausdorff 的。T\(_1\) 来自有限集闭；非 Hausdorff 是因为两个非空开集的补集都有限，它们的并仍有限，不可能覆盖无限集，故两开集必相交。
3. Sierpiński 空间 \(\{\varnothing,\{1\},\{0,1\}\}\) 是 T\(_0\) 而非 T\(_1\) 的：开集 \(\{1\}\) 把 \(1\) 与 \(0\) 分开，但含 \(0\) 的开集只有全空间，不能把 \(0\) 与 \(1\) 分开。
:::

:::def 定义 2.3.4（正则、正规与 T\(_3\)、T\(_4\)）
设 \(X\) 为拓扑空间。
1. 若对每个闭集 \(F\) 与 \(x\notin F\)，存在不交开集 \(U,V\) 使 \(x\in U\)、\(F\subseteq V\)，称 \(X\) 为**正则空间**。正则且 T\(_1\) 的空间称为 **T\(_3\) 空间**。
2. 若对任意两个不交闭集 \(E,F\)，存在不交开集 \(U,V\) 使 \(E\subseteq U\)、\(F\subseteq V\)，称 \(X\) 为**正规空间**。正规且 T\(_1\) 的空间称为 **T\(_4\) 空间**。
:::

本册把 T\(_1\) 从正则、正规的定义中分出，以便在 Urysohn 引理中使用不加 T\(_1\) 的正规性；读其他文献时需注意约定可能不同。

:::prop 命题 2.3.5（分离公理的层次）
有蕴含关系
\[
\text{T}_4\Longrightarrow\text{T}_3\Longrightarrow\text{T}_2\Longrightarrow\text{T}_1\Longrightarrow\text{T}_0.
\]
:::

事实上，T\(_4\) 蕴含 T\(_3\)：若 \(F\) 闭、\(x\notin F\)，则 \(\{x\}\) 是闭集且与 \(F\) 不交，正规性给出不交开集分离它们。T\(_3\) 蕴含 T\(_2\)：若 \(x\ne y\)，则 \(\{y\}\) 闭且 \(x\notin\{y\}\)，正则性给出不交开集 \(U\ni x\)、\(V\supseteq\{y\}\)，于是 \(y\in V\)。最后两步由命题 2.3.2(4) 给出。

:::prop 命题 2.3.6（度量空间是正规的）
每个度量空间都是正规的；特别地，度量空间是 T\(_4\) 空间。
:::

事实上，对非空 \(E\subseteq X\)，令 \(d(x,E)=\inf_{e\in E}d(x,e)\)。对任意 \(x,y\in X\)，由三角不等式
\[
d(x,E)\le d(x,y)+d(y,E),\qquad d(y,E)\le d(y,x)+d(x,E),
\]
故 \(|d(x,E)-d(y,E)|\le d(x,y)\)，从而 \(x\mapsto d(x,E)\) 连续。设 \(E,F\) 为不交闭集（其中一个为空时结论显然），令
\[
U=\{x:d(x,E)<d(x,F)\},\qquad V=\{x:d(x,F)<d(x,E)\}.
\]
它们是连续实值函数 \(d(\,\cdot\,,E)-d(\,\cdot\,,F)\) 所定义的开集的原像，因而开，且显然不交。若 \(x\in E\)，则 \(d(x,E)=0\)。又 \(x\notin F\) 且 \(F\) 闭：若 \(d(x,F)=0\)，取 \(y_n\in F\) 使 \(d(x,y_n)\to0\)，则 \(x\in\overline F=F\)，矛盾。故 \(d(x,F)>0\)，即 \(x\in U\)；同理 \(F\subseteq V\)。因此 \(X\) 正规。由例 2.3.3(1)，度量空间 T\(_1\)，故它是 T\(_4\)。

## 2.4 Urysohn 引理、Tietze 延拓与度量化

本节三个定理的证明较长；为保持主线清晰，只给出证明思路并明确标注。它们不作为后续章节主干论证的已证前提；其中 Tietze 与度量化定理的证明思路会引用 Urysohn 引理，度量化还引用标准事实“正则 Lindelöf 空间正规”。

:::thm 定理 2.4.1（Urysohn 引理，证明思路）
设 \(X\) 为正规空间，\(A,B\) 为不交闭集。则存在连续函数 \(f:X\to[0,1]\)，使 \(A\subseteq f^{-1}(0)\)、\(B\subseteq f^{-1}(1)\)。
:::

证明思路：先由正规性取开集 \(U_0\) 使 \(A\subseteq U_0\subseteq\overline{U_0}\subseteq X\setminus B\)。对二进有理数 \(r\in[0,1]\)，递归选取开集 \(U_r\)，使 \(r<s\) 时 \(\overline{U_r}\subseteq U_s\)；递归步使用“闭集 \(F\) 含于开集 \(O\) 时，存在开集 \(V\) 使 \(F\subseteq V\subseteq\overline V\subseteq O\)”这一正规性推论。然后定义
\[
f(x)=\inf\bigl(\{r\in\mathbb D:x\in U_r\}\cup\{1\}\bigr),
\]
其中 \(\mathbb D=[0,1]\cap\mathbb Z[1/2]\)。由 \(\overline{U_r}\subseteq U_s\)（\(r<s\)）可得 \(f^{-1}((a,\infty))\) 与 \(f^{-1}((-\infty,a))\) 为开集，故 \(f\) 连续；而 \(A\subseteq U_0\) 给出 \(f|_A=0\)，\(B\cap U_1=\varnothing\)（可取 \(U_1=X\setminus B\)）给出 \(f|_B=1\)。

:::thm 定理 2.4.2（Tietze 延拓定理，证明思路）
设 \(X\) 为正规空间，\(A\subseteq X\) 为闭集，\(f:A\to[a,b]\) 连续。则存在连续函数 \(F:X\to[a,b]\)，使 \(F|_A=f\)。
:::

证明思路：仿射变换把 \([a,b]\) 化为 \([-1,1]\)。取 \(s_0=0\)、\(c_0=1\)。若已构造连续函数 \(s_{n-1}:X\to\mathbb R\)，使残差 \(f-s_{n-1}|_A\) 的绝对值不超过 \(c_{n-1}\)，将 \(A\) 上满足残差 \(\ge c_{n-1}/3\) 与 \(\le-c_{n-1}/3\) 的点集（它们在 \(A\) 中闭，因 \(A\) 闭而在 \(X\) 中闭）用 Urysohn 引理分离，得到连续函数 \(h_n:X\to[-c_{n-1}/3,c_{n-1}/3]\)，使 \(s_n:=s_{n-1}+h_n\) 满足新残差在 \(A\) 上绝对值不超过 \(2c_{n-1}/3=:c_n\)。于是 \(|h_n(x)|\le\frac13(2/3)^{n-1}\)，级数 \(\sum h_n\) 在 \(X\) 上一致收敛，故其和 \(F\) 连续，且由 \(A\) 上残差趋于 \(0\) 得 \(F|_A=f\)；又 \(|F(x)|\le\sum\frac13(2/3)^{n-1}=1\)。一般 \([a,b]\) 由仿射变换回到原区间。

:::thm 定理 2.4.3（Urysohn 度量化定理，证明思路）
每个第二可数的正则 T\(_1\) 空间都是可度量的。
:::

证明思路：第二可数蕴含 Lindelöf 性质，而正则 Lindelöf 空间是正规的；故 \(X\) 正规且可取可数基 \(\{B_n\}\)。对每一对满足 \(\overline{B_n}\subseteq B_m\) 的指标，用 Urysohn 引理取连续函数 \(f_{nm}:X\to[0,1]\)，使 \(f_{nm}=0\) 于 \(\overline{B_n}\)、\(f_{nm}=1\) 于 \(X\setminus B_m\)。由正则性，这族函数足以把每一点与不含它的任一闭集分开：给定 \(x\) 与开邻域 \(U\ni x\)，取 \(m\) 使 \(x\in B_m\subseteq U\)，再取 \(n\) 使 \(x\in B_n\) 且 \(\overline{B_n}\subseteq B_m\)，则 \(f_{nm}(x)=0\)，而 \(f_{nm}=1\) 于 \(X\setminus B_m\supseteq X\setminus U\)。于是
\[
e:X\longrightarrow[0,1]^{\mathbb N},\qquad
x\longmapsto\bigl(f_{nm}(x)\bigr)_{(n,m)}
\]
是连续单射，并且它把 \(X\) 同胚地映到其像上：像中每点的基本邻域都可选得包含于某个 \(e(U)\)。最后，\([0,1]^{\mathbb N}\) 的积拓扑可由度量
\[
\rho(a,b)=\sum_{j=1}^{\infty}2^{-j}|a_j-b_j|
\]
诱导，故其子空间 \(e(X)\) 可度量化，从而 \(X\) 可度量化。

## 本章要点

- 第一可数空间中序列足以刻画连续与闭包；一般空间应使用滤子。滤子基生成滤子，收敛滤子刻画连续性与闭包。
- 超滤子由补集二分性质刻画；每个滤子可扩充为超滤子（AC/Zorn）。
- T\(_1\) 等价于单点集闭，Hausdorff 等价于对角线闭或滤子极限唯一；T\(_4\Rightarrow\)T\(_3\Rightarrow\)T\(_2\Rightarrow\)T\(_1\Rightarrow\)T\(_0\)，度量空间是 T\(_4\)。
- Urysohn 引理、Tietze 延拓定理与 Urysohn 度量化定理只给证明思路，不作为后续章节主干论证的已证前提；证明思路之间可互相引用。
