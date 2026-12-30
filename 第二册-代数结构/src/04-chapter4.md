# 第 4 章　域的特征与扩张

> 域上的线性代数（第 3 章）一旦与乘法结构结合，就产生域扩张的度数理论。本章讨论域的特征与素域、扩张次数与塔律、代数元与极小多项式，并把不可约多项式与域扩张的构造联系起来。

## 4.1 特征与素域

:::def 定义 4.1.1（特征）
设 \(K\) 是域。考虑环同态
\[
\chi:\mathbb Z\to K,\qquad n\mapsto n\cdot1_K.
\]
若 \(\ker\chi=\{0\}\)，称 \(K\) 的**特征**为 \(0\)，记 \(\operatorname{char}K=0\)；否则 \(\ker\chi=n\mathbb Z\) 对唯一正整数 \(n\) 成立（因为 \(\mathbb Z\) 的理想皆形如 \(n\mathbb Z\)，2.4 节），称 \(n\) 为 \(K\) 的特征，记 \(\operatorname{char}K=n\)。
:::

:::prop 命题 4.1.2（特征为 0 或素数）
域 \(K\) 的特征只能是 \(0\) 或素数。
:::

事实上，\(\chi:\mathbb Z\to K\) 的核是 \(\mathbb Z\) 的理想，因此为 \(\{0\}\) 或 \(n\mathbb Z\)。若 \(n>1\) 为合数，写 \(n=ab\) 且 \(1<a,b<n\)。则 \(0=\chi(n)=\chi(a)\chi(b)=(a\cdot1_K)(b\cdot1_K)\)；因 \(K\) 是域故无零因子，\(\chi(a)=0\) 或 \(\chi(b)=0\)，与 \(n\) 的最小性（核为 \(n\mathbb Z\)）矛盾。故 \(n\) 为素数。

:::prop 命题 4.1.3（素子域）
设 \(K\) 是域，令 \(P\) 为 \(K\) 的全体子域之交，称为 \(K\) 的**素子域**。则：

1. 若 \(\operatorname{char}K=0\)，则 \(P\cong\mathbb Q\)；
2. 若 \(\operatorname{char}K=p\) 为素数，则 \(P\cong\mathbb F_p:=\mathbb Z/p\mathbb Z\)，且 \(P=\{0,1,2\cdot1,\dots,(p-1)\cdot1\}\)。
:::

事实上，\(\chi(\mathbb Z)\subseteq P\)；它是 \(K\) 的子环，其分式域即 \(P\)。若特征 0，则 \(\chi\) 单射，\(\chi(\mathbb Z)\cong\mathbb Z\)，其分式域为 \(\mathbb Q\)。若特征 \(p\)，则 \(\ker\chi=p\mathbb Z\)，故 \(\chi(\mathbb Z)\cong\mathbb Z/p\mathbb Z\)；由于 \(\mathbb Z/p\mathbb Z\) 已是域（\(p\) 为素数），它没有真子域，等于 \(P\)。\(P\) 中元素正是 \(0,1,\dots,(p-1)\cdot1\)。

:::prop 命题 4.1.4（特征 \(p\) 时的 Frobenius 映射）
设 \(\operatorname{char}K=p>0\)。则对任意 \(a,b\in K\)，
\[
(a+b)^p=a^p+b^p,\qquad (ab)^p=a^pb^p.
\]
因而映射 \(F:K\to K\)，\(F(x):=x^p\) 是域的自同态（称为 Frobenius 映射）；若 \(K\) 有限，则 \(F\) 是自同构。
:::

事实上，二项式定理给出
\[
(a+b)^p=\sum_{k=0}^p\binom pk a^kb^{p-k}.
\]
对 \(1\le k\le p-1\)，素数 \(p\) 整除 \(\binom pk=\frac{p!}{k!(p-k)!}\)（组合意义下 \(\binom pk k!(p-k)!=p!\)，等式两边模 \(p\) 得 \(k!\binom pk\equiv0\pmod p\)，而 \(k!\) 不被 \(p\) 整除）；在特征 \(p\) 域中这些中间项系数为 \(0\)，故得第一式。第二式由乘法交换直接得到。\(F\) 保持加法与乘法；\(F(1)=1\)。若 \(K\) 有限，\(F\) 是有限集上的单射（\(x^p=0\Rightarrow x=0\)），故为双射，从而是自同构。

## 4.2 域扩张与次数

:::def 定义 4.2.1（域扩张与次数）
设 \(F,K\) 是域且 \(F\subseteq K\)（即 \(F\) 是 \(K\) 的子域，且 \(1_F=1_K\)）。则称 \(K\) 为 \(F\) 的**扩张**，记作 \(K/F\)，并把 \(K\) 看作 \(F\)-向量空间。定义
\[
[K:F]:=\dim_F K\in\mathbb N\cup\{\infty\},
\]
称为扩张 \(K/F\) 的**次数**。若 \([K:F]<\infty\)，称 \(K/F\) 为**有限扩张**。当 \(K=F\) 时 \([K:F]=1\)。
:::

:::thm 定理 4.2.2（塔律）
设 \(F\subseteq K\subseteq L\) 是域。则
\[
[L:F]=[L:K]\,[K:F],
\]
其中等式按基数乘法理解：若各因子有限，即为整数相乘；一般而言 \([L:F]\) 有限当且仅当 \([L:K]\) 与 \([K:F]\) 都有限。
:::

事实上，设 \((e_i)_{i\in I}\) 是 \(K\) 作为 \(F\)-向量空间的一组基，\((f_j)_{j\in J}\) 是 \(L\) 作为 \(K\)-向量空间的一组基。断言乘积族
\[
(e_i f_j)_{(i,j)\in I\times J}
\]
是 \(L\) 作为 \(F\)-向量空间的基。先证张成：任取 \(x\in L\)，写 \(x=\sum_{j\in J_{\!0}}a_j f_j\)，其中 \(a_j\in K\) 且 \(J_0\) 有限；每个 \(a_j=\sum_{i\in I_{\!0}}b_{ij}e_i\)，其中 \(b_{ij}\in F\) 且 \(I_0\) 有限；合并得 \(x=\sum_{i,j}b_{ij}e_i f_j\)。再证线性无关：若 \(\sum_{i,j}b_{ij}e_i f_j=0\)（有限和），写 \(a_j:=\sum_i b_{ij}e_i\in K\)，则 \(\sum_j a_j f_j=0\)，由 \(f_j\) 在 \(K\) 上无关得 \(a_j=0\) 对每个 \(j\)；再由 \(e_i\) 在 \(F\) 上无关得 \(b_{ij}=0\) 对一切 \(i,j\)。故该乘积族是基，\([L:F]=|I\times J|=|I|\,|J|=[K:F][L:K]\)。无限情形的基数版本同理。

:::cor 推论 4.2.3（次数的整除性）
若 \(F\subseteq K\subseteq L\) 且 \(L/F\) 有限，则 \(K/F\) 与 \(L/K\) 都有限，并且 \([K:F]\) 与 \([L:K]\) 都整除 \([L:F]\)。
:::

事实上，由塔律 \([L:F]=[L:K][K:F]\)。左边有限；若任一因子无限则乘积无限，故两者有限；整数乘积等式给出整除性。

:::ex 例 4.2.4
\([\mathbb C:\mathbb R]=2\)：\(\{1,i\}\) 是 \(\mathbb C\) 的 \(\mathbb R\)-基，因为任一复数 \(a+bi\) 唯一表为 \(a\cdot1+b\cdot i\)。\([\mathbb R:\mathbb Q]=\infty\)（\(\mathbb R\) 不是有限维 \(\mathbb Q\)-向量空间；例如元素 \(1,\alpha,\alpha^2,\dots\) 对超越数 \(\alpha\) 线性无关，或在有限扩张中每个元素代数，而 \(\mathbb R\) 中有超越数）。对有限域扩张 \(\mathbb F_{p^n}/\mathbb F_p\)，次数为 \(n\)（见 4.4）。
:::

## 4.3 代数元与极小多项式

以下固定域扩张 \(K/F\) 与元素 \(\alpha\in K\)。考虑取值同态
\[
\operatorname{ev}_\alpha:F[x]\to K,\qquad f(x)\mapsto f(\alpha).
\]
它是环同态（由多项式环泛性质 2.3.2）。其核 \(\ker\operatorname{ev}_\alpha\) 是 \(F[x]\) 的理想。

:::def 定义 4.3.1（代数元、超越元与极小多项式）
若 \(\ker\operatorname{ev}_\alpha=\{0\}\)，称 \(\alpha\) 在 \(F\) 上**超越**；否则称 \(\alpha\) 在 \(F\) 上**代数**。若 \(\alpha\) 代数，令 \(p_\alpha\) 为 \(\ker\operatorname{ev}_\alpha\) 的唯一首一生成元，称为 \(\alpha\) 在 \(F\) 上的**极小多项式**。
:::

:::prop 命题 4.3.2（极小多项式是不可约的）
设 \(\alpha\in K\) 在 \(F\) 上代数，\(p=p_\alpha\)。则 \(p\) 不可约且满足 \(p(\alpha)=0\)；反之，任何首一不可约多项式 \(q\in F[x]\) 若满足 \(q(\alpha)=0\)，则 \(q=p_\alpha\)。因此极小多项式是在 \(F[x]\) 中以 \(\alpha\) 为根的首一不可约多项式，且唯一。
:::

事实上，\(\ker\operatorname{ev}_\alpha\) 非零理想。由于 \(F[x]\) 是 PID（推论 2.4.6），存在 \(p\) 使该核为 \((p)\)；以首一生成元唯一化即 \(p_\alpha\)。若 \(p=gh\) 且 \(\deg g,\deg h>0\)，则 \(0=p(\alpha)=g(\alpha)h(\alpha)\)；在域 \(K\) 中一因子为零，故 \(g\in\ker\operatorname{ev}_\alpha=(p)\) 或 \(h\in(p)\)，这意味着 \(p\mid g\) 或 \(p\mid h\)，与正次数且次数小于 \(\deg p\) 矛盾，故 \(p\) 不可约。若 \(q\) 不可约首一且 \(q(\alpha)=0\)，则 \(q\in\ker\operatorname{ev}_\alpha=(p)\)，故 \(p\mid q\)；由两者首一且 \(q\) 不可约得 \(q=p\)。

:::thm 定理 4.3.3（单代数扩张的结构）
设 \(\alpha\in K\) 在 \(F\) 上代数，\(p=p_\alpha\)，\(d:=\deg p\)。则

1. 映射 \(\operatorname{ev}_\alpha\) 诱导一个 \(F\)-代数同构
\[
F[x]/(p)\cong F[\alpha]:=\operatorname{im}(\operatorname{ev}_\alpha),\qquad \overline{f(x)}\mapsto f(\alpha).
\]
2. \(F[\alpha]\) 是域，且等于包含 \(F\) 与 \(\alpha\) 的最小子域 \(F(\alpha)\)；因此
\[
[F(\alpha):F]=d,
\]
且 \(1,\alpha,\dots,\alpha^{d-1}\) 是 \(F(\alpha)\) 作为 \(F\)-向量空间的一组基。
:::

事实上，1 由第一同构定理直接得到；\(\operatorname{im}\operatorname{ev}_\alpha=F[\alpha]\) 是含 \(F\) 与 \(\alpha\) 的最小子环。2：\((p)\) 是 \(F[x]\) 的极大理想。验证：若 \((p)\subseteq I\subsetneq F[x]\)，写 \(I=(q)\)；则 \(p=qr\)，因 \(p\) 不可约，\(q\) 与 \(p\) 相伴或 \(r\) 是单位；前者 \(I=(p)\)，后者 \(q\) 是单位，\(I=F[x]\)，均与严格包含矛盾。因此 \(F[x]/(p)\) 是域，故 \(F[\alpha]\) 是域。它包含 \(F\) 与 \(\alpha\)；而任何包含 \(F,\alpha\) 的子域必须包含所有 \(F[x]\) 中多项式在 \(\alpha\) 的值，即包含 \(F[\alpha]\)，故 \(F[\alpha]=F(\alpha)\)。多项式除法给出 \(F[x]=F[x]_{\deg<d}\oplus(p)\)：每个 \(f\) 可唯一写 \(f=q p+r\)，\(\deg r<d\)。故 \(F[\alpha]\) 中元素唯一写成 \(\sum_{i=0}^{d-1}a_i\alpha^i\)，即 \(1,\alpha,\dots,\alpha^{d-1}\) 是基，维数为 \(d\)。

:::cor 推论 4.3.4（由不可约多项式构造扩张）
设 \(p\in F[x]\) 是首一不可约多项式，\(d=\deg p\)。则存在域扩张 \(L/F\) 与元素 \(\alpha\in L\)，使 \([L:F]=d\) 且 \(p(\alpha)=0\)；具体地，取 \(L:=F[x]/(p)\)，令 \(\alpha:=x+(p)\)。
:::

事实上，因为 \(p\) 不可约，(p) 是极大理想，故 \(F[x]/(p)\) 是域；自然嵌入 \(F\to F[x]/(p)\) 是单同态，使 \(L\) 成为 \(F\) 的扩域。令 \(\alpha=x+(p)\)，则 \(p(\alpha)=p(x)+(p)=0+(p)=0\)。由 4.3.3 的同一论证，\(\{1,\alpha,\dots,\alpha^{d-1}\}\) 是 \(F\)-基，故 \([L:F]=d\)。

:::ex 例 4.3.5
(i) 在 \(\mathbb Q\) 上，\(x^2-2\) 不可约（二次多项式无有理根），由推论 4.3.4，
\[
\mathbb Q[x]/(x^2-2)\cong\mathbb Q(\sqrt2)=\{a+b\sqrt2:a,b\in\mathbb Q\},
\]
次数为 2；映射为 \(x+(x^2-2)\mapsto\sqrt2\)。(ii) \(x^3-2\) 由 Eisenstein 判别法（\(p=2\)）不可约，因此 \(\mathbb Q(\sqrt[3]{2})\) 次数为 3，基为 \(1,\sqrt[3]{2},\sqrt[3]{4}\)。(iii) \(\mathbb R[x]/(x^2+1)\cong\mathbb C\)，次数为 2；此构造把“虚数 \(i\)”实现为域扩张，而不再依赖几何直观。
:::

:::prop 命题 4.3.6（有限扩张的元素都是代数的）
若 \([K:F]<\infty\)，则 \(K\) 中每个元素在 \(F\) 上都是代数的。
:::

事实上，设 \([K:F]=n\)，任取 \(\alpha\in K\)。元素 \(1,\alpha,\alpha^2,\dots,\alpha^n\) 共 \(n+1\) 个，而 \(K\) 是 \(n\) 维 \(F\)-向量空间，故存在不全为零的 \(a_0,\dots,a_n\in F\) 使 \(\sum_{i=0}^n a_i\alpha^i=0\)；于是非零多项式 \(p(x)=\sum a_ix^i\in F[x]\) 满足 \(p(\alpha)=0\)，即 \(\alpha\) 在 \(F\) 上代数。

:::def 定义 4.3.7（代数扩张与超越扩张）
扩张 \(K/F\) 称为**代数扩张**，若 \(K\) 的每个元素在 \(F\) 上代数；否则称为超越扩张。若 \(K\) 作为 \(F\)-域由有限个元素生成，即 \(K=F(\alpha_1,\dots,\alpha_n)\)，称 \(K/F\) 为有限生成扩张。
:::

由命题 4.3.6，有限扩张必为代数扩张。反之，代数扩张不一定有限（例如 \(\overline{\mathbb Q}\) 在 \(\mathbb Q\) 上代数但次数无限）；本册只在有限情形使用次数计算。

## 4.4 有限域初探

:::thm 定理 4.4.1（有限域的阶与乘法群）
设 \(K\) 是有限域，\(\operatorname{char}K=p\)。则存在正整数 \(n\) 使
\[
|K|=p^n,\qquad n=[K:\mathbb F_p],
\]
其中 \(\mathbb F_p\cong\mathbb Z/p\mathbb Z\) 是素子域。并且乘法群 \(K^\times=K\setminus\{0\}\) 是阶为 \(p^n-1\) 的循环群。
:::

事实上，\(\mathbb F_p\subseteq K\) 是子域；由于 \(K\) 有限，\(K\) 是有限维 \(\mathbb F_p\)-向量空间，设维数为 \(n\)，则作为向量空间 \(K\cong\mathbb F_p^n\)，所以 \(|K|=p^n\)。下面给乘法群 \(G:=K^\times\) 循环性的初等证明；记 \(m:=|G|=p^n-1\)。

对每个正整数 \(d\mid m\)，令
\[
G[d]:=\{g\in G:g^d=1\},\qquad \psi(d):=\#\{g\in G:\operatorname{ord}(g)=d\},
\]
并令 \(\varphi(d)\) 为不超过 \(d\) 且与 \(d\) 互素的正整数个数（Euler 函数）。由命题 2.3.5，多项式 \(X^d-1\) 在域 \(K\) 中至多有 \(d\) 个根，故
\[
|G[d]|\le d.
\]
另一方面，\(G[d]\) 中的元素恰按阶 \(e\mid d\) 分类，故
\[
\sum_{e\mid d}\psi(e)=|G[d]|\le d.
\]
利用初等恒等式 \(\sum_{e\mid d}\varphi(e)=d\)，对 \(d\mid m\) 归纳：假设对一切真因子 \(e\mid d\)（\(e<d\)）已有 \(\psi(e)\le\varphi(e)\)，则
\[
\psi(d)\le d-\sum_{\substack{e\mid d\\ e<d}}\varphi(e)=\varphi(d).
\]
（\(d=1\) 时 \(\psi(1)=1=\varphi(1)\) 显然。）因此对一切 \(d\mid m\)，\(\psi(d)\le\varphi(d)\)。但
\[
\sum_{d\mid m}\psi(d)=|G|=m=\sum_{d\mid m}\varphi(d),
\]
故每个 \(\psi(d)=\varphi(d)\)。特别地 \(\psi(m)=\varphi(m)\ge1\)（注意 \(\varphi(m)>0\) 对一切 \(m\ge1\) 成立），存在阶为 \(m\) 的元素；该元素生成整个 \(G\)。于是 \(K^\times\) 是阶为 \(p^n-1\) 的循环群。

:::rem 注 4.4.2（有限域的存在唯一性）
对每个素数 \(p\) 与正整数 \(n\)，存在一个有 \(p^n\) 个元素的有限域，从而记为 \(\mathbb F_{p^n}\)；任意两个有 \(p^n\) 个元素的有限域同构。存在性可由计数论证得到：\(\mathbb F_p[x]\) 中首一不可约 \(n\) 次多项式的个数为
\[
\frac1n\sum_{d\mid n}\mu(d)p^{n/d}>0,
\]
其中 \(\mu\) 为 Möbius 函数；取一个这样的不可约多项式 \(f\)，由推论 4.3.4，\(\mathbb F_p[x]/(f)\) 是 \(p^n\) 元域。唯一性由“有限域 \(K\) 的每个元素满足 \(x^{p^n}-x=0\)”以及分裂域理论得到；本册只记录这一经典结论，其完整证明属于域论后续内容。
:::

:::prop 命题 4.4.3（Frobenius 自同构的固定域）
设 \(K=\mathbb F_{p^n}\)。Frobenius 映射 \(F(x)=x^p\) 是 \(K\) 的域自同构，阶为 \(n\)；其固定域为素域 \(\mathbb F_p\)：若 \(x^p=x\)，则 \(x\) 是 \(x^p-x\) 的根，而该多项式恰有 \(p\) 个根，正好是 \(\mathbb F_p\)。
:::

事实上，由命题 4.1.4，\(F\) 是自同构；\(F^n(x)=x^{p^n}=x\) 对一切 \(x\in K\)（由 \(K^\times\) 的阶为 \(p^n-1\) 及 \(0\) 的显然性）。\(F\) 的阶恰为 \(n\)：若 \(F^k=\operatorname{id}\) 对 \(0<k<n\)，则 \(x^{p^k}=x\) 对所有 \(x\in K\) 成立；多项式 \(x^{p^k}-x\) 在域中至多有 \(p^k\) 个根，但 \(K\) 有 \(p^n>p^k\) 个元素，矛盾。固定域：\(x^p=x\) 的根集恰为 \(\mathbb F_p\) 的 \(p\) 个元素，且 \(x^p-x\) 的次数为 \(p\)，故无其他根；另一方面固定域中每个 \(x\) 满足 \(F(x)=x\)，所以固定域 \(=\mathbb F_p\)。

## 本章要点

- 域的特征为 \(0\) 或素数 \(p\)；素子域在同构意义下为 \(\mathbb Q\)（特征 0）或 \(\mathbb F_p=\mathbb Z/p\mathbb Z\)（特征 \(p\)）。特征 \(p\) 时 Frobenius 映射 \(x\mapsto x^p\) 是域自同态；有限时为自同构。
- 域扩张 \(K/F\) 的次数为 \([K:F]=\dim_F K\)，满足塔律 \([L:F]=[L:K][K:F]\)；有限扩张中中间域次数整除总次数。
- 代数元有唯一的首一不可约极小多项式 \(p_\alpha\)；\(F(\alpha)\cong F[x]/(p_\alpha)\)，次数等于 \(\deg p_\alpha\)，基为 \(1,\alpha,\dots,\alpha^{d-1}\)；不可约多项式可通过商环构造含其根的扩张。
- 有限扩张中的每个元素都是代数的；有限域有 \(p^n\) 个元素，乘法群 \(K^\times\) 是阶为 \(p^n-1\) 的循环群；Frobenius 自同构的阶为 \(n\)，固定域为 \(\mathbb F_p\)。
