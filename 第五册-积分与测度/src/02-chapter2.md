# 第 2 章　测度与 Lebesgue 测度

> Lebesgue 的构造分为两步：先由“用盒子覆盖”定义外测度，再用 Carathéodory 的分裂条件筛出可测集。筛出的集合族是 σ-代数，限制在其上的外测度是可数可加的测度。对 \(\mathbb R^d\)，这一测度就是体积的推广；它平移不变、完备、在箱体上等于体积。Cantor 集与 Vitali 集分别揭示“零测度”“不可数”与“不可测”之间的微妙边界。

## 2.1 σ-代数、测度与完备化

:::def 定义 2.1.1（σ-代数、可测空间与 Borel σ-代数）
设 \(X\) 为非空集合。子集族 \(\mathcal A\subseteq\mathcal P(X)\) 称为 **σ-代数**，若：

1. \(X\in\mathcal A\)；
2. \(A\in\mathcal A\Rightarrow X\setminus A\in\mathcal A\)；
3. 若 \(A_1,A_2,\dots\in\mathcal A\)，则 \(\bigcup_{n=1}^\infty A_n\in\mathcal A\)。

此时称 \((X,\mathcal A)\) 为**可测空间**，\(\mathcal A\) 中的集合称为**可测集**。由 1、2 得 \(\varnothing\in\mathcal A\)；由 De Morgan 律，\(\mathcal A\) 对可数交也封闭。

给定子集族 \(\mathcal C\subseteq\mathcal P(X)\)，包含 \(\mathcal C\) 的最小 σ-代数记作 \(\sigma(\mathcal C)\)，称为由 \(\mathcal C\) **生成**的 σ-代数。若 \(X\) 是拓扑空间，由全体开集生成的 σ-代数记作 \(\mathcal B(X)\)，称为 **Borel σ-代数**，其元素称为 Borel 集。
:::

:::def 定义 2.1.2（测度、有限测度与 σ-有限测度）
设 \((X,\mathcal A)\) 为可测空间。映射 \(\mu:\mathcal A\to[0,\infty]\) 称为**测度**，若：

1. \(\mu(\varnothing)=0\)；
2. 对两两不交的 \(A_1,A_2,\dots\in\mathcal A\)，有
\[
\mu\left(\bigcup_{n=1}^\infty A_n\right)=\sum_{n=1}^\infty\mu(A_n).
\]
称 \((X,\mathcal A,\mu)\) 为**测度空间**。若 \(\mu(X)<\infty\)，称 \(\mu\) **有限**；若存在 \(A_n\in\mathcal A\) 使 \(X=\bigcup_nA_n\) 且 \(\mu(A_n)<\infty\)，称 \(\mu\) **σ-有限**；若 \(\mu(X)=1\)，称 \(\mu\) 为**概率测度**。
:::

:::prop 命题 2.1.3（测度的基本性质）
设 \((X,\mathcal A,\mu)\) 为测度空间。则：

1. 若 \(A,B\in\mathcal A\) 且 \(A\subseteq B\)，则 \(\mu(A)\le\mu(B)\)；若还有 \(\mu(B)<\infty\)，则 \(\mu(B\setminus A)=\mu(B)-\mu(A)\)。
2. 对任意可数族 \(A_n\in\mathcal A\)，
\[
\mu\left(\bigcup_nA_n\right)\le\sum_n\mu(A_n).
\]
3. 若 \(A_n\in\mathcal A\) 且 \(A_n\uparrow A:=\bigcup_nA_n\)，则 \(\mu(A)=\lim_n\mu(A_n)\)。
4. 若 \(A_n\in\mathcal A\) 且 \(A_n\downarrow A:=\bigcap_nA_n\)，并且 \(\mu(A_1)<\infty\)，则 \(\mu(A)=\lim_n\mu(A_n)\)。
:::

事实上，1：若 \(A\subseteq B\)，则 \(B=A\sqcup(B\setminus A)\)，由有限可加性（把空集补入可数不交族即可得）知 \(\mu(B)=\mu(A)+\mu(B\setminus A)\)，故 \(\mu(B)\ge\mu(A)\)；当 \(\mu(B)<\infty\) 时移项即得第二式。

2：令 \(B_1=A_1\)，\(B_n=A_n\setminus\bigcup_{k<n}A_k\)。则 \(B_n\) 两两不交、均可测，且 \(\bigcup_nA_n=\bigcup_nB_n\)。由可数可加性与单调性，
\[
\mu\left(\bigcup_nA_n\right)=\sum_n\mu(B_n)\le\sum_n\mu(A_n).
\]
3：仍取 \(B_1=A_1\)，\(B_n=A_n\setminus A_{n-1}\)（\(n\ge2\)）。则 \(B_n\) 两两不交，\(\bigcup_{k\le n}B_k=A_n\)，故由可数可加性
\[
\mu(A)=\sum_n\mu(B_n)=\lim_{n\to\infty}\sum_{k=1}^n\mu(B_k)=\lim_n\mu(A_n).
\]
4：令 \(C_n=A_1\setminus A_n\)，则 \(C_n\uparrow A_1\setminus A\)，由 3 得 \(\mu(C_n)\to\mu(A_1\setminus A)\)。由 1（\(\mu(A_1)<\infty\)）有 \(\mu(C_n)=\mu(A_1)-\mu(A_n)\) 与 \(\mu(A_1\setminus A)=\mu(A_1)-\mu(A)\)，移项取极限即得结论。

:::def 定义 2.1.4（零测集与完备测度）
设 \((X,\mathcal A,\mu)\) 为测度空间。若 \(A\in\mathcal A\) 且 \(\mu(A)=0\)，称 \(A\) 为 **\(\mu\)-零测集**（或零测集）。若零测集的每个子集都属于 \(\mathcal A\)，则称 \(\mu\) 是**完备的**（或 \((X,\mathcal A,\mu)\) 完备）。
:::

例如，Lebesgue 测度将是完备的；但对任意测度，零测集的子集不一定预先属于 \(\mathcal A\)。下面的构造把这类子集补进 σ-代数。

:::prop 命题 2.1.5（测度的完备化）
设 \((X,\mathcal A,\mu)\) 为测度空间。令
\[
\mathcal A^\mu:=\{A\cup N: A\in\mathcal A,\ N\subseteq Z\text{ 对某个 }Z\in\mathcal A\text{ 且 }\mu(Z)=0\}.
\]
则：

1. \(\mathcal A^\mu\) 是包含 \(\mathcal A\) 的最小的完备 σ-代数；
2. 公式 \(\bar\mu(A\cup N):=\mu(A)\) 良定义，且 \(\bar\mu\) 是 \(\mathcal A^\mu\) 上的完备测度，满足 \(\bar\mu|_{\mathcal A}=\mu\)。

称 \((X,\mathcal A^\mu,\bar\mu)\) 为 \((X,\mathcal A,\mu)\) 的**完备化**。
:::

事实上，先验证 \(\mathcal A^\mu\) 对补集与可数并封闭。若 \(B=A\cup N\)，其中 \(A\in\mathcal A\)，\(N\subseteq Z\)，\(\mu(Z)=0\)，则
\[
X\setminus B=(X\setminus(A\cup Z))\cup\bigl((X\setminus A)\cap(Z\setminus N)\bigr),
\]
第一项属于 \(\mathcal A\)，第二项是 \(Z\) 的子集，故 \(X\setminus B\in\mathcal A^\mu\)。若 \(B_n=A_n\cup N_n\) 且 \(N_n\subseteq Z_n\)，则
\[
\bigcup_nB_n=\Bigl(\bigcup_nA_n\Bigr)\cup\Bigl(\bigcup_nN_n\Bigr),
\qquad \bigcup_nN_n\subseteq\bigcup_nZ_n,
\]
而 \(\mu(\bigcup_nZ_n)\le\sum_n\mu(Z_n)=0\)，故 \(\bigcup_nB_n\in\mathcal A^\mu\)。显然 \(\mathcal A\subseteq\mathcal A^\mu\)。若一个完备 σ-代数包含 \(\mathcal A\)，它必包含每个零测集的所有子集，因而包含每个 \(A\cup N\)，这就证明了最小性。

再证 \(\bar\mu\) 良定义。若 \(A_1\cup N_1=A_2\cup N_2\)，其中 \(N_i\subseteq Z_i\)、\(\mu(Z_i)=0\)，则 \(A_1\setminus A_2\subseteq Z_1\cup Z_2\)、\(A_2\setminus A_1\subseteq Z_1\cup Z_2\)。由 \(A_1\setminus A_2\) 可测且包含于零测集，得 \(\mu(A_1\setminus A_2)=0\)；同理 \(\mu(A_2\setminus A_1)=0\)。于是
\[
\mu(A_1)=\mu(A_1\cap A_2)+\mu(A_1\setminus A_2)=\mu(A_1\cap A_2)
=\mu(A_2\cap A_1)+\mu(A_2\setminus A_1)=\mu(A_2).
\]
故 \(\bar\mu\) 良定义。若 \(B_n=A_n\cup N_n\) 两两不交，则 \(A_n\subseteq B_n\) 也两两不交，且
\[
\bigcup_n B_n=\Bigl(\bigcup_nA_n\Bigr)\cup\Bigl(\bigcup_nN_n\Bigr),\qquad
\bigcup_nN_n\subseteq Z:=\bigcup_nZ_n,
\]
其中 \(\mu(Z)=0\)。于是
\[
\bar\mu\Bigl(\bigcup_nB_n\Bigr)
=\mu\Bigl(\bigcup_nA_n\Bigr)
=\sum_n\mu(A_n)=\sum_n\bar\mu(B_n),
\]
所以 \(\bar\mu\) 是可数可加的。最后，若 \(\bar\mu(B)=0\) 且 \(C\subseteq B\)，写 \(B=A\cup N\)，则 \(\mu(A)=0\)，\(C=(C\cap A)\cup(C\cap N)\)，其中 \(C\cap A\subseteq A\)、\(C\cap N\subseteq Z\)，故 \(C\in\mathcal A^\mu\)；完备性成立。

:::ex 例 2.1.6（计数测度与 Dirac 测度）
(i) 在 \((X,\mathcal P(X))\) 上定义 \(\#(A)\) 为 \(A\) 的元素个数（有限时为非负整数，无限时为 \(+\infty\)）。则 \(\#\) 是测度：两两不交集合的基数相加即得可数可加性。它总是完备；它 σ-有限当且仅当 \(X\) 至多可数。

(ii) 对固定 \(x\in X\)，定义
\[
\delta_x(A):=\begin{cases}1,&x\in A,\\0,&x\notin A.\end{cases}
\]
则 \(\delta_x\) 是概率测度，称为 **Dirac 测度**。在 \(\mathbb R\) 上，\(\delta_x\) 不是由任何密度函数关于 Lebesgue 测度积分得到的。

(iii) 若 \(\mu\) 是测度、\(c\ge0\)，则 \(c\mu\) 是测度；有限个测度的非负线性组合仍是测度。
:::

## 2.2 外测度与 Carathéodory 可测集

:::def 定义 2.2.1（外测度）
映射 \(\mu^*:\mathcal P(X)\to[0,\infty]\) 称为**外测度**，若：

1. \(\mu^*(\varnothing)=0\)；
2. \(A\subseteq B\Rightarrow\mu^*(A)\le\mu^*(B)\)；
3. 对任意可数族 \(A_n\subseteq X\)，
\[
\mu^*\left(\bigcup_nA_n\right)\le\sum_n\mu^*(A_n).
\]
:::

外测度对一切子集有定义，但只满足次可加性，一般不具有可数可加性。Carathéodory 用“分裂一切集合”的条件选出其中可加的部分。

:::thm 定理 2.2.2（Carathéodory 可测集构成 σ-代数）
设 \(\mu^*\) 是 \(X\) 上的外测度，令
\[
\mathcal M:=\bigl\{A\subseteq X:\ \mu^*(E)=\mu^*(E\cap A)+\mu^*(E\setminus A)\ \text{对一切 }E\subseteq X\bigr\}.
\]
则 \(\mathcal M\) 是 σ-代数。称 \(\mathcal M\) 中的集合为 **\(\mu^*\)-可测集**。
:::

事实上，\(\varnothing\) 与 \(X\) 显然满足条件，且定义关于补集对称，故 \(\mathcal M\) 对补集封闭。

先证 \(A,B\in\mathcal M\Rightarrow A\cup B\in\mathcal M\)。任取 \(E\subseteq X\)。由 \(A\in\mathcal M\) 及 \(B\in\mathcal M\)，
\[
\begin{aligned}
\mu^*(E)&=\mu^*(E\cap A)+\mu^*(E\setminus A)\\
&=\mu^*(E\cap A\cap B)+\mu^*(E\cap(A\setminus B))\\
&\quad+\mu^*(E\cap(B\setminus A))+\mu^*(E\setminus(A\cup B)).
\end{aligned}
\]
前三个集合的并是 \(E\cap(A\cup B)\)，由外测度次可加性，
\[
\mu^*(E\cap(A\cup B))\le \mu^*(E\cap A\cap B)+\mu^*(E\cap(A\setminus B))+\mu^*(E\cap(B\setminus A)).
\]
结合前式即得
\[
\mu^*(E)\ge\mu^*(E\cap(A\cup B))+\mu^*(E\setminus(A\cup B)).
\]
反向不等式由次可加性直接成立，故 \(A\cup B\in\mathcal M\)。有限并封闭随之成立。

再证可数并。设 \(A_n\in\mathcal M\)，令 \(B_1=A_1\)，\(B_n=A_n\setminus\bigcup_{k<n}A_k\)（\(n\ge2\)）。则 \(B_n\in\mathcal M\)、两两不交，且 \(\bigcup_nA_n=\bigcup_nB_n\)。对任意 \(E\subseteq X\)，由可测性定义与有限并的已证结论，归纳得
\[
\mu^*(E)=\sum_{k=1}^n\mu^*(E\cap B_k)+\mu^*\Bigl(E\setminus\bigcup_{k=1}^nB_k\Bigr)
\ge\sum_{k=1}^n\mu^*(E\cap B_k)+\mu^*\Bigl(E\setminus\bigcup_{k=1}^\infty B_k\Bigr).
\]
令 \(n\to\infty\)，并用外测度的可数次可加性
\[
\mu^*\Bigl(E\cap\bigcup_{k=1}^\infty B_k\Bigr)
\le\sum_{k=1}^\infty\mu^*(E\cap B_k),
\]
得
\[
\mu^*(E)\ge\mu^*\Bigl(E\cap\bigcup_kB_k\Bigr)+\mu^*\Bigl(E\setminus\bigcup_kB_k\Bigr).
\]
反向不等式仍由次可加性给出，故 \(\bigcup_kB_k=\bigcup_kA_k\in\mathcal M\)。

:::thm 定理 2.2.3（Carathéodory 测度）
设 \(\mathcal M\) 如上，令 \(\mu:=\mu^*|_{\mathcal M}\)。则 \((X,\mathcal M,\mu)\) 是测度空间。
:::

事实上，\(\mu(\varnothing)=0\) 由外测度定义。只需验证可数可加性。先设 \(A,B\in\mathcal M\) 不交；对任意 \(E\subseteq X\)，在可测性定义中取 \(E\cap(A\cup B)\)，有
\[
\mu^*(E\cap(A\cup B))
=\mu^*(E\cap A)+\mu^*(E\cap B).
\]
特别取 \(E=A\cup B\)（此时 \(A,B\) 不交）得 \(\mu(A\cup B)=\mu(A)+\mu(B)\)。再对两两不交的 \(A_n\in\mathcal M\) 用归纳，
\[
\mu\Bigl(\bigcup_{k=1}^nA_k\Bigr)=\sum_{k=1}^n\mu(A_k).
\]
由单调性，\(\mu(\bigcup_kA_k)\ge\sum_{k=1}^n\mu(A_k)\)；令 \(n\to\infty\) 得 \(\mu(\bigcup_kA_k)\ge\sum_k\mu(A_k)\)。另一方面，外测度的可数次可加性给出反向不等式。故
\[
\mu\Bigl(\bigcup_kA_k\Bigr)=\sum_k\mu(A_k).
\]
于是 \(\mu\) 是测度。

:::prop 命题 2.2.4（零外测度集可测）
在定理 2.2.2 的记号下，若 \(\mu^*(N)=0\)，则 \(N\in\mathcal M\)。因此，由外测度限制得到的测度 \(\mu\) 是完备的。
:::

事实上，对任意 \(E\subseteq X\)，
\[
\mu^*(E)\le\mu^*(E\cap N)+\mu^*(E\setminus N)\le\mu^*(N)+\mu^*(E\setminus N)
\le\mu^*(E),
\]
中间第一个不等式来自次可加性，最后一个来自单调性。于是等号处处成立，\(N\in\mathcal M\)。若 \(C\subseteq N\) 且 \(\mu^*(N)=0\)，单调性给 \(\mu^*(C)=0\)，故 \(C\in\mathcal M\)；完备性得证。

## 2.3 欧氏空间上的 Lebesgue 测度

以下把 \(\mathbb R^d\) 中的**箱体**理解为
\[
I=\prod_{j=1}^d(a_j,b_j],\qquad a_j<b_j,
\]
并称 \(\operatorname{vol}(I):=\prod_{j=1}^d(b_j-a_j)\) 为其体积。

:::def 定义 2.3.1（Lebesgue 外测度）
对 \(A\subseteq\mathbb R^d\)，令
\[
m_d^*(A):=\inf\left\{\sum_{n=1}^\infty\operatorname{vol}(I_n):\ A\subseteq\bigcup_{n=1}^\infty I_n,\ I_n\text{ 为箱体}\right\}.
\]
称 \(m_d^*\) 为 \(\mathbb R^d\) 上的 **Lebesgue 外测度**。它显然单调、可数次可加，且 \(m_d^*(\varnothing)=0\)。由定理 2.2.2，其 \(\mathcal M\)-可测集构成 σ-代数；称这些集合为 **Lebesgue 可测集**，并称限制
\[
m_d:=m_d^*|_{\mathcal M}
\]
为 \(\mathbb R^d\) 上的 **Lebesgue 测度**。当 \(d=1\) 时常简记 \(m\)。
:::

:::lem 引理 2.3.2（箱体的覆盖不等式）
若箱体 \(I\) 被可数个箱体 \(I_1,I_2,\dots\) 覆盖，则
\[
\operatorname{vol}(I)\le\sum_{n=1}^\infty\operatorname{vol}(I_n).
\]
:::

事实上，若 \(I\) 体积为零则平凡。设 \(\operatorname{vol}(I)>0\)，任给 \(\varepsilon>0\)。把每个 \(I_n\) 略微放大为开箱体 \(U_n\)，使
\[
\operatorname{vol}(U_n)\le\operatorname{vol}(I_n)+\varepsilon\,2^{-n}.
\]
取闭长方体 \(K=\prod_{j=1}^d[\alpha_j,\beta_j]\subset I\)，使 \(\operatorname{vol}(I\setminus K)<\varepsilon\)（将左端点略向右移即可）。于是 \(K\) 是被 \(\{U_n\}\) 覆盖的紧集；存在有限子覆盖 \(U_1,\dots,U_N\)。由紧度量空间有限开覆盖的 Lebesgue 数引理，存在 \(\delta>0\)，使 \(K\) 中直径小于 \(\delta\) 的子集必含于某个 \(U_n\) 中。取 \(M\) 充分大，把 \(K\) 的每个坐标区间等分成 \(M\) 份，得到 \(M^d\) 个全等小长方体 \(C\)，其直径小于 \(\delta\)。每个 \(C\) 含于某个 \(U_{n(C)}\)，而 \(C\) 两两至多在边界相交（边界对体积无贡献），且在固定 \(n\) 下的那些 \(C\) 都包含于 \(U_n\)。于是
\[
\operatorname{vol}(K)=\sum_C\operatorname{vol}(C)
\le\sum_{n=1}^N\sum_{C:n(C)=n}\operatorname{vol}(C)
\le\sum_{n=1}^N\operatorname{vol}(U_n)
\le\sum_{n=1}^\infty\operatorname{vol}(I_n)+\varepsilon.
\]
再用 \(\operatorname{vol}(I)\le\operatorname{vol}(K)+\varepsilon\) 得 \(\operatorname{vol}(I)\le\sum_{n=1}^\infty\operatorname{vol}(I_n)+2\varepsilon\)。令 \(\varepsilon\to0^+\)，即得结论。

:::thm 定理 2.3.3（Borel 集可测与箱体的测度）
在 \(m_d^*\) 下：

1. 每个箱体都是 Carathéodory 可测的；因而每个 Borel 集都是 Lebesgue 可测的。
2. 对每个箱体 \(I\)，有 \(m_d(I)=\operatorname{vol}(I)\)。
3. \(( \mathbb R^d,\mathcal M,m_d)\) 是σ-有限的完备测度空间。
:::

事实上，1：固定箱体 \(B\)，任取 \(E\subseteq\mathbb R^d\) 及覆盖 \(E\subseteq\bigcup_nI_n\) 的一列箱体（可使 \(\sum_n\operatorname{vol}(I_n)<\infty\)，否则无需论证）。把每个 \(I_n\) 按各坐标相对 \(B\) 的端点分成有限个两两不交的箱体：其中一块是 \(I_n\cap B\)，其余各块组成 \(I_n\setminus B\)，体积之和为 \(\operatorname{vol}(I_n)\)。于是
\[
\sum_n\operatorname{vol}(I_n)
=\sum_n\operatorname{vol}(I_n\cap B)+\sum_n\sum_{J\subset I_n\setminus B,\,J\text{ 箱体}}\operatorname{vol}(J)
\ge m_d^*(E\cap B)+m_d^*(E\setminus B).
\]
对覆盖取下确界得 \(m_d^*(E)\ge m_d^*(E\cap B)+m_d^*(E\setminus B)\)；反向不等式由次可加性成立，故 \(B\) 可测。由于开箱体由端点有理的箱体可数并生成，故全体 Borel 集可测。

2：由 \(I\) 自身是一个覆盖，得 \(m_d^*(I)\le\operatorname{vol}(I)\)；由引理 2.3.2 得反向不等式，故 \(m_d(I)=\operatorname{vol}(I)\)。

3：可数个箱体覆盖 \(\mathbb R^d\)，例如 \((-n,n]^d\)（\(n\ge1\)），每个测度有限，故 \(\sigma\)-有限。若 \(A\) 是零测度集，则 \(m_d^*(A)=0\)；由命题 2.2.4，\(A\) 的每个子集可测，所以 \(m_d\) 完备。此外，有限并、可数并下可测集的类已由 Carathéodory 定理给出。

:::thm 定理 2.3.4（平移不变性与伸缩公式）
对任意可测集 \(A\in\mathcal M\) 及 \(h\in\mathbb R^d\)、\(\lambda\in\mathbb R\setminus\{0\}\)，
\[
m_d(A+h)=m_d(A),\qquad m_d(\lambda A)=|\lambda|^d\,m_d(A).
\]
更一般地，对每个平移 \(x\mapsto x+h\) 与伸缩 \(x\mapsto\lambda x\)，可测集仍变为可测集。
:::

事实上，对 \(A\subseteq\mathbb R^d\)，若 \(\{I_n\}\) 覆盖 \(A\)，则 \(\{I_n-h\}\) 覆盖 \(A+h\)，且体积不变，故 \(m_d^*(A+h)\le m_d^*(A)\)；以 \(A+h\) 代替 \(A\) 得反向不等式，故 \(m_d^*(A+h)=m_d^*(A)\)。若 \(A\) 可测，对任意 \(E\subseteq\mathbb R^d\)，
\[
m_d^*(E)=m_d^*(E-h)=m_d^*\bigl((E-h)\cap A\bigr)+m_d^*\bigl((E-h)\setminus A\bigr)
\]
给出 \(m_d^*(E)=m_d^*(E\cap(A+h))+m_d^*(E\setminus(A+h))\)，故 \(A+h\) 可测。伸缩的情形同理：\(\operatorname{vol}(\lambda I)=|\lambda|^d\operatorname{vol}(I)\)，两边用覆盖定义取确界，并将 \(\lambda\) 换为 \(\lambda^{-1}\)，即得等式；可测性由 Carathéodory 条件在伸缩下的不变性得到。

:::thm 定理 2.3.5（正则性）
设 \(m=m_d\) 为 \(\mathbb R^d\) 上的 Lebesgue 测度。则：

1. 对任意 \(A\subseteq\mathbb R^d\)，\(m^*(A)=\inf\{m(U): A\subseteq U,\ U\text{ 为开集}\}\)。特别地，若 \(A\) 可测，则可用开集从外逼近。
2. 若 \(A\subseteq\mathbb R^d\) 可测，则
\[
m(A)=\sup\{m(K): K\subseteq A,\ K\text{ 为紧集}\}.
\]
并且当 \(A\) 有界时，可要求 \(A\subseteq U\) 的开集 \(U\) 有界。
:::

事实上，1：由单调性，任意覆盖 \(A\subseteq U\) 的开集都满足 \(m^*(A)\le m(U)\)。反之给定 \(\varepsilon>0\)，取箱体 \(I_n\) 覆盖 \(A\) 使 \(\sum_n\operatorname{vol}(I_n)<m^*(A)+\varepsilon\)。把每个 \(I_n\) 略微放大为开箱体 \(U_n\)，使 \(\operatorname{vol}(U_n)\le\operatorname{vol}(I_n)+\varepsilon2^{-n}\)，再令 \(U=\bigcup_nU_n\)。则 \(U\) 开，且
\[
m(U)\le\sum_nm(U_n)\le\sum_n\operatorname{vol}(U_n)<m^*(A)+2\varepsilon.
\]
令 \(\varepsilon\to0^+\) 即得。

2：先设 \(m(A)<\infty\)。取有界可测集 \(A_k:=A\cap B(0,k)\)，则 \(m(A_k)\uparrow m(A)\)，故可取 \(k\) 使 \(m(A\setminus A_k)<\varepsilon/2\)。固定这个 \(A_k\)，取包含 \(A_k\) 的闭箱体 \(X\)，并注意 \(X\setminus A_k\) 可测且有限测度。由 1，取开集 \(V\supseteq X\setminus A_k\) 使
\[
m(V)<m(X\setminus A_k)+\varepsilon/2.
\]
令 \(K:=X\setminus V\)。则 \(K\) 是紧集，\(K\subseteq A_k\subseteq A\)，且
\[
m(K)=m(X)-m(V\cap X)\ge m(X)-m(V)
=m(A_k)-\bigl(m(V)-m(X\setminus A_k)\bigr)
>m(A_k)-\varepsilon/2.
\]
因此 \(m(K)>m(A)-\varepsilon\)；令 \(\varepsilon\to0^+\) 得到所证上确界。若 \(m(A)=\infty\)，取 \(A_k=A\cap B(0,k)\)，则 \(m(A_k)\to\infty\)；对每个有限的 \(A_k\) 应用已证结论，得到紧集 \(K_k\subseteq A_k\) 使 \(m(K_k)>m(A_k)-1\)，于是 \(m(K_k)\to\infty\)。最后，若 \(A\) 有界，取有界开箱体 \(X\supseteq A\)；第 1 条构造的开集 \(U\) 可用 \(U\cap X\) 代替，仍为包含 \(A\) 的开集，且测度不增，故可从外部用有界开集逼近。

## 2.4 Cantor 集与不可测集

:::def 定义 2.4.1（Cantor 集）
从 \(C_0=[0,1]\) 出发，递归定义：对每个 \(n\ge1\)，把 \(C_{n-1}\) 的每个闭区间三等分，删去中间的开三分之一，剩下 \(2^n\) 个闭区间，其并为 \(C_n\)。令
\[
C:=\bigcap_{n=0}^\infty C_n\subseteq[0,1].
\]
称 \(C\) 为 **Cantor 集**（三分集）。
:::

:::prop 命题 2.4.2（Cantor 集的性质）
Cantor 集 \(C\) 满足：

1. \(C\) 是非空紧集，没有内点，每个点都是聚点（即 \(C\) 是无处稠密的完美集）；
2. \(m(C)=0\)；
3. \(C\) 与 \(\mathbb R\) 等势，因而是不可数集。

此外，\(C\) 的边界等于 \(C\)。
:::

事实上，1：每个 \(C_n\) 是有限个闭区间之并，从而是紧集；\(C\) 是闭集的交，且 \(0,1\in C\)，故非空紧。下面的 3 将说明 \(C\) 与 \(\{0,1\}^{\mathbb N}\) 双射；改动充分靠后的一位下标，便得到与给定点任意接近的另一点，所以 \(C\) 没有孤立点。

\(C\) 无内点：若某个非空开区间含于 \(C\)，则其长度为正，于是 \(m(C)\) 为正；而第 2 条将给出 \(m(C)=0\)。也可直接由 \(C\subseteq C_n\) 及 \(C_n\) 是有限个长 \(3^{-n}\) 的区间得出。

2：\(C\subseteq C_n\)，且 \(C_n\) 由 \(2^n\) 个互不相交的闭区间组成，每个长度为 \(3^{-n}\)，故
\[
m(C)\le m(C_n)=2^n3^{-n}=(2/3)^n\longrightarrow0,
\]
于是 \(m(C)=0\)。

3：每个 \(x\in C\) 都有只含数字 \(0,2\) 的三进制展开
\[
x=\sum_{n=1}^\infty a_n3^{-n},\qquad a_n\in\{0,2\}.
\]
反之，这样的和必属于每个 \(C_n\)，故属于 \(C\)。只含 \(0,2\) 的展开是唯一的；于是映射
\[
\Phi:\{0,1\}^{\mathbb N}\to C,\qquad (\varepsilon_n)\mapsto\sum_{n=1}^\infty 2\varepsilon_n3^{-n}
\]
是双射。因此 \(|C|=2^{\aleph_0}=\mathfrak c\)（第一册 2.5–2.6 的基数算术），特别是 \(C\) 不可数。

最后，\(C\) 是闭集，由无内点知其边界不含内部点；又 \(C\) 为闭集且非空，故 \(\partial C=C\)。

:::thm 定理 2.4.3（不可测集的存在：Vitali）
由选择公理（AC），存在 \(\mathbb R\) 的 Lebesgue 不可测子集。
:::

事实上，在 \([0,1]\) 上定义关系
\[
x\sim y\quad\Longleftrightarrow\quad x-y\in\mathbb Q.
\]
这是等价关系（自反、对称、传递分别来自 \(0\in\mathbb Q\)、\(-(x-y)\in\mathbb Q\)、两有理数之差仍为有理数）。每个等价类与 \([0,1]\) 有交：若 \(x\in[0,1]\)，它自身就在交中。由 AC，从每个等价类中选取一个代表，记这些代表组成的集合为 \(V\subseteq[0,1]\)。

对 \(q\in\mathbb Q\cap[-1,1]\)，令 \(V+q:=\{v+q:v\in V\}\)。若 \(V+q\) 与 \(V+q'\) 有公共点 \(v+q=v'+q'\)，其中 \(v,v'\in V\)，则
\[
v-v'=q'-q\in\mathbb Q,
\]
故 \(v,v'\) 在同一等价类中。由代表的选取知 \(v=v'\)，进而 \(q=q'\)。所以族 \(\{V+q:q\in\mathbb Q\cap[-1,1]\}\) 两两不交。

另一方面，对任意 \(x\in[0,1]\)，存在 \(v\in V\) 使 \(x-v\in\mathbb Q\cap[-1,1]\)，于是 \(x\in V+(x-v)\)。因此
\[
[0,1]\subseteq\bigcup_{q\in\mathbb Q\cap[-1,1]}(V+q)\subseteq[-1,2].
\]
若 \(V\) 可测，记 \(a:=m(V)\)，则 \(0\le a\le1\)。由平移不变性，每个 \(V+q\) 可测且测度为 \(a\)；由可数可加性，
\[
1\le m\Bigl(\bigcup_{q}(V+q)\Bigr)=\sum_{q\in\mathbb Q\cap[-1,1]}a\le3.
\]
若 \(a=0\)，则中间的级数为 \(0\)，与左边 \(1\le0\) 矛盾；若 \(a>0\)，则无穷多个正数 \(a\) 相加为无穷大，与右边 \(\le3\) 矛盾。故 \(V\) 不可测。

:::rem 注 2.4.4（选择公理的角色）
定理 2.4.3 用 AC 从每个等价类中选取代表；没有这一选择，不可测集的存在性不能由 ZF 证明。在 ZF 的模型中，可以相容地假设“每个实数集都是 Lebesgue 可测的”（Solovay 型模型）。本册在 ZFC 中工作，故默认不可测集存在；但此后构造的测度与积分都只在已选定的可测集上进行，不再直接使用这条存在性定理。
:::

## 本章要点
- σ-代数、测度及测度完备化；测度具有单调性、次可加性与上下连续性。
- Carathéodory 可测集构成 σ-代数，外测度限制于其上为测度；Lebesgue 测度由箱体覆盖构造，Borel 集可测，且在箱体上等于体积。
- \(m_d\) 平移不变、伸缩齐次、σ-有限、完备且正则。
- Cantor 集测度为零而不可数；在 AC 下存在 Lebesgue 不可测集（Vitali 构造）。
