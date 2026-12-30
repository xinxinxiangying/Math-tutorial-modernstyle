# 第 5 章　微分、积分与测度

> Riemann 积分的基本定理断言连续函数的积分是它的原函数；Lebesgue 积分的基本定理则必须面对两个新问题：几乎处处可导性，以及“积分再求导”只对绝对连续函数普遍成立。本章以 Lebesgue 微分定理为主干，证明 Hardy–Littlewood 极大不等式，讨论有界变差函数与绝对连续函数，最后用 Lebesgue–Stieltjes 测度把分布函数、跳跃与奇异连续部分统一起来。5.2 节与 5.3 节中若干经典的可微性定理只作陈述，证明从略之处会在正文明确标注。

## 5.1 Lebesgue 微分定理

:::def 定义 5.1.1（局部可积、Lebesgue 点与极大函数）
称可测函数 \(f:\mathbb R^d\to[-\infty,\infty]\) **局部可积**，记 \(f\in L^1_{\mathrm{loc}}(\mathbb R^d)\)，若对每个紧集 \(K\) 有 \(\int_K|f|\,dm_d<\infty\)。例如 \(L^1_{\mathrm{loc}}\) 包含所有 \(L^p\) 函数（在有限测度球上）与所有连续函数。

设 \(f\in L^1_{\mathrm{loc}}(\mathbb R^d)\)，\(x\in\mathbb R^d\) 且 \(f(x)\) 有限。称 \(x\) 为 \(f\) 的 **Lebesgue 点**，若
\[
\lim_{r\to0^+}\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)-f(x)|\,dm_d(y)=0.
\]
对可测集 \(E\subseteq\mathbb R^d\)，若 \(x\in E\) 且
\[
\lim_{r\to0^+}\frac{m_d(E\cap B(x,r))}{m_d(B(x,r))}=1,
\]
则称 \(x\) 为 \(E\) 的 **密度点**。定义 \(f\) 的 **Hardy–Littlewood 极大函数**为
\[
(Mf)(x):=\sup_{r>0}\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)|\,dm_d(y).
\]
:::

:::lem 引理 5.1.2（有限 Vitali 覆盖引理）
设 \(\mathcal B\) 是 \(\mathbb R^d\) 中的有限族球。则存在两两不交的球 \(B_1,\dots,B_k\in\mathcal B\)，使得 \(\mathcal B\) 中每个球都包含于某个 \(5B_i\)；这里 \(5B_i\) 表示与 \(B_i\) 同心、半径为 \(B_i\) 半径五倍的球。
:::

事实上，对球的个数作归纳。若 \(\mathcal B\) 非空，取其中半径最大的一个球 \(B_1\)。把它加入所选族，并删去 \(\mathcal B\) 中所有与 \(B_1\) 相交的球。若被删去的球为 \(B'\)，其半径 \(r'\le r_1\)，球心距离 \(d(c',c_1)\le r'+r_1\)，于是对 \(y\in B'\)，
\[
|y-c_1|\le |y-c'|+|c'-c_1|\le r'+r'+r_1\le3r_1,
\]
故 \(B'\subseteq3B_1\subseteq5B_1\)。对余下（与 \(B_1\) 不交的）球族应用归纳假设，即得结论。

:::thm 定理 5.1.3（Hardy–Littlewood 极大不等式）
设 \(f\in L^1(\mathbb R^d)\)，\(\lambda>0\)。则
\[
m_d(\{Mf>\lambda\})\le\frac{5^d}{\lambda}\int_{\mathbb R^d}|f|\,dm_d.
\]
:::

事实上，集合 \(E:=\{Mf>\lambda\}\) 是开集：每个平均函数 \(x\mapsto\int_{B(x,r)}|f|\) 连续，而 \(E\) 是这些连续函数的“上水平集”的可数并（先取有理数 \(r\)，再令 \(r\) 逼近）；故 \(E\) 可测。由正则性（定理 2.3.5），\(m_d(E)=\sup\{m_d(K):K\subseteq E\text{ 紧}\}\)。固定紧集 \(K\subseteq E\)。对每个 \(x\in K\)，由 \(Mf(x)>\lambda\) 可取半径 \(r_x>0\)，使
\[
\frac1{m_d(B(x,r_x))}\int_{B(x,r_x)}|f|\,dm_d>\lambda.
\]
开球 \(B(x,r_x)\) 覆盖紧集 \(K\)，故有有限子覆盖。对这有限族球应用引理 5.1.2，得到两两不交的球 \(B_i\)（它们也是覆盖族中的球），使 \(K\subseteq\bigcup_i5B_i\)。于是
\[
m_d(K)\le\sum_i m_d(5B_i)=5^d\sum_i m_d(B_i)
\le\frac{5^d}{\lambda}\sum_i\int_{B_i}|f|\,dm_d
\le\frac{5^d}{\lambda}\int_{\mathbb R^d}|f|\,dm_d,
\]
其中第二个不等号来自每个 \(B_i\) 的平均值大于 \(\lambda\)，最后一步来自 \(B_i\) 两两不交。对紧集 \(K\) 取上确界即得所证不等式。

:::thm 定理 5.1.4（Lebesgue 微分定理）
设 \(f\in L^1_{\mathrm{loc}}(\mathbb R^d)\)。则对 \(m_d\)-几乎处处的 \(x\in\mathbb R^d\)，
\[
\lim_{r\to0^+}\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)-f(x)|\,dm_d(y)=0.
\]
特别地，\(f(x)\) 有限且
\[
\lim_{r\to0^+}\frac1{m_d(B(x,r))}\int_{B(x,r)}f(y)\,dm_d(y)=f(x).
\]
:::

事实上，先设 \(f\in L^1(\mathbb R^d)\)。对 \(\varepsilon>0\)，由定理 4.2.5，取 \(g\in C_c(\mathbb R^d)\) 使 \(\|f-g\|_1<\varepsilon\)。令 \(h:=f-g\)。对每个 \(x\)，
\[
\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)-f(x)|\,dm_d(y)
\le \frac1{m_d(B(x,r))}\int_{B(x,r)}|h(y)|\,dm_d(y)
+\frac1{m_d(B(x,r))}\int_{B(x,r)}|g(y)-g(x)|\,dm_d(y)+|h(x)|.
\]
令
\[
F(x):=\limsup_{r\to0^+}\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)-f(x)|\,dm_d(y).
\]
由 \(g\) 连续，第二项当 \(r\to0^+\) 时趋于 \(0\)；第一项被 \(Mh(x)\) 控制。因此 \(F(x)\le Mh(x)+|h(x)|\)。对任意 \(\lambda>0\)，
\[
m_d(\{F>\lambda\})
\le m_d(\{Mh>\lambda/2\})+m_d(\{|h|>\lambda/2\})
\le\frac{2\cdot5^d}{\lambda}\|h\|_1+\frac{2}{\lambda}\|h\|_1
\le\frac{C}{\lambda}\varepsilon,
\]
其中 \(C:=2\cdot5^d+2\)；这里用了定理 5.1.3 与 Markov 不等式。由于 \(\varepsilon>0\) 任意，\(m_d(\{F>\lambda\})=0\)。对 \(\lambda=1/n\) 取并，得 \(F=0\) a.e.，即所证的极限。对 \(f\in L^1_{\mathrm{loc}}\)，在每个有界球上把 \(f\) 截断为 \(L^1\) 函数并把半径趋于无穷；利用 \(\mathbb R^d\) 是可数个有界球的并，取可数并即得一般结论。由
\[
\left|\frac1{m_d(B(x,r))}\int_{B(x,r)}f(y)\,dm_d(y)-f(x)\right|
\le\frac1{m_d(B(x,r))}\int_{B(x,r)}|f(y)-f(x)|\,dm_d(y)
\]
即得平均收敛到 \(f(x)\)。

:::cor 推论 5.1.5（密度点与不定积分的导数）
(i) 设 \(E\subseteq\mathbb R^d\) 可测。则 \(m_d\)-几乎处处的 \(x\in E\) 是 \(E\) 的密度点，而 \(m_d\)-几乎处处的 \(x\notin E\) 满足
\[
\lim_{r\to0^+}\frac{m_d(E\cap B(x,r))}{m_d(B(x,r))}=0.
\]
(ii) 设 \(g\in L^1_{\mathrm{loc}}(\mathbb R)\)，固定 \(a\in\mathbb R\)，令 \(G(x):=\int_a^x g(t)\,dt\)（积分取 Lebesgue 积分）。则 \(G\) 在 \(\mathbb R\) 上几乎处处可导，且
\[
G'(x)=g(x)\qquad\text{对 a.e. }x\in\mathbb R.
\]
:::

事实上，(i)：对 \(1_E\in L^1_{\mathrm{loc}}\) 应用定理 5.1.4。若 \(x\in E\) 且为 Lebesgue 点，则被积函数 \(|1_E(y)-1_E(x)|=1-1_E(y)\) 的平均值趋于 \(0\)，即 \(1-m_d(E\cap B(x,r))/m_d(B(x,r))\to0\)；若 \(x\notin E\)，则平均值为 \(m_d(E\cap B(x,r))/m_d(B(x,r))\to0\)。

(ii)：对 \(h>0\)，
\[
\frac{G(x+h)-G(x)}{h}-g(x)
=\frac1h\int_x^{x+h}\bigl(g(t)-g(x)\bigr)\,dt.
\]
取的绝对值并用 \(B(x,h)\) 覆盖 \([x,x+h]\)（Lebesgue 测度下 \(m(B(x,h))=2h\)），得
\[
\left|\frac{G(x+h)-G(x)}h-g(x)\right|
\le\frac1h\int_{B(x,h)}|g(t)-g(x)|\,dt
=2\cdot\frac1{2h}\int_{B(x,h)}|g(t)-g(x)|\,dt.
\]
由定理 5.1.4，在 \(g\) 的几乎处处 Lebesgue 点 \(x\)，右端随 \(h\to0^+\) 趋于 \(0\)；对 \(h<0\) 同理（用 \(B(x,|h|)\)）。故 \(G'(x)=g(x)\) a.e.

## 5.2 有界变差函数再论

:::def 定义 5.2.1（变差函数）
设 \(f\in BV([a,b])\)。定义
\[
V_f(x):=\operatorname{Var}_{[a,x]}(f)\quad(a<x\le b),\qquad V_f(a):=0.
\]
称 \(V_f\) 为 \(f\) 的**变差函数**。
:::

由第 1 章的论证，\(V_f\) 有限且单调不减。事实上，若 \(a\le x<y\le b\)，则 \([a,y]\) 的任一分划插入 \(x\) 后，其变差和不超过 \([a,x]\) 与 \([x,y]\) 的变差和之和；反过来，把 \([a,x]\)、\([x,y]\) 的任一分划合并，得 \([a,y]\) 的分划。因此
\[
V_f(y)-V_f(x)=\operatorname{Var}_{[x,y]}(f)\ge |f(y)-f(x)|.
\]
由此 \(f=(V_f+f)/2-(V_f-f)/2\) 给出第 1 章的 Jordan 分解。

:::prop 命题 5.2.2（变差函数与 Jordan 分解）
设 \(f\in BV([a,b])\)，\(V=V_f\)。则：

1. \(V\) 单调不减，\(V(a)=0\)，且 \(V(b)=\operatorname{Var}_{[a,b]}(f)\)；
2. 对 \(a\le x<y\le b\)，有 \(V(y)-V(x)=\operatorname{Var}_{[x,y]}(f)\)；
3. \(f_1:=(V+f)/2\)，\(f_2:=(V-f)/2\) 都单调不减，\(f=f_1-f_2\)，且对 \(a\le x<y\le b\)，
\[
V(y)-V(x)=(f_1(y)-f_1(x))+(f_2(y)-f_2(x)).
\]
4. \(V_f\) 本身是有界变差函数。
:::

事实上，1、2 已在定义之后说明；3 中 \(V\pm f\) 的单调性来自 \(V(y)-V(x)\ge|f(y)-f(x)|\)。4：由 1，\(V\) 单调不减，故 \(V\in BV([a,b])\)，且其全变差为 \(V(b)-V(a)=V(b)\)。

:::thm 定理 5.2.3（有界变差函数的几乎处处可微性）
设 \(f\in BV([a,b])\)。则：

1. \(f\) 在 \([a,b]\) 上几乎处处可导，\(f'\in L^1([a,b],m)\)；
2. 若 \(f\) 单调不减，则 \(f'\ge0\) a.e.，并且
\[
\int_a^b f'\,dm\le f(b)-f(a);
\]
3. 一般地，
\[
\int_a^b|f'|\,dm\le\operatorname{Var}_{[a,b]}(f).
\]
:::

证明从略：先对单调不减函数证明几乎处处可导（标准的 Dini 导数与 Vitali 覆盖论证），再用 Jordan 分解把结论推广到有界变差函数；积分估计由单调函数情形的积分不等式与 Jordan 分解得到。本册只陈述此定理；5.3 节中的若干定理在陈述中引用它，因而同样是条件性的陈述。

:::ex 例 5.2.4（Cantor 函数）
存在连续、单调不减的函数 \(\varphi:[0,1]\to[0,1]\)，使 \(\varphi(0)=0\)、\(\varphi(1)=1\)，而 \(\varphi\) 在 \([0,1]\setminus C\) 的每个构成区间上为常数（\(C\) 为 Cantor 集）。这样的 \(\varphi\) 称为 **Cantor 函数**（或 Cantor–Lebesgue 函数）。它满足 \(\varphi'=0\) a.e.，因而是有界变差函数，但
\[
\int_0^1\varphi'\,dm=0\ne1=\varphi(1)-\varphi(0).
\]
:::

事实上，可用三进制展开具体定义：若 \(x=\sum_{n\ge1}a_n3^{-n}\)（\(a_n\in\{0,1,2\}\)），令 \(N:=\inf\{n:a_n=1\}\)（无数字 \(1\) 时 \(N:=\infty\)），定义
\[
\varphi(x):=\begin{cases}
\displaystyle\sum_{n<N}\frac{a_n}{2}\,2^{-n}+2^{-N},&N<\infty,\\[1ex]
\displaystyle\sum_{n=1}^\infty\frac{a_n}{2}\,2^{-n},&N=\infty.
\end{cases}
\]
此定义与三进制展开中“以 \(1\) 结尾”与“以 \(0\) 结尾”的歧义无关，所得 \(\varphi\) 连续、单调不减，且在每个被删去的中间三分之一区间上为常数。由于这些区间的并测度为 \(1\)，且 \(m(C)=0\)，\(\varphi'=0\) a.e.。另一方面，若 \(x\notin C\)，则 \(x\) 落在某个被删区间的内部，\(\varphi\) 在该区间为常数，故 \(\varphi'(x)=0\)；于是 \(\varphi'=0\) 在 \([0,1]\setminus C\) 上成立，而这是全测集。最后，\(\varphi\) 单调不减，故有界变差；上述积分等式说明连续单调不减函数不一定满足 Newton–Leibniz 公式。5.3 节将说明 \(\varphi\) 不绝对连续（其证明从略）。

## 5.3 绝对连续函数与 Newton–Leibniz 公式

:::def 定义 5.3.1（绝对连续函数）
设 \(f:[a,b]\to\mathbb R\)。称 \(f\) **绝对连续**，若对每个 \(\varepsilon>0\)，存在 \(\delta>0\)，使得对任意有限个两两不交的开区间 \((a_i,b_i)\subseteq[a,b]\)（\(i=1,\dots,n\)），只要
\[
\sum_{i=1}^n(b_i-a_i)<\delta,
\]
便有
\[
\sum_{i=1}^n|f(b_i)-f(a_i)|<\varepsilon.
\]
绝对连续函数全体记作 \(AC([a,b])\)。
:::

:::prop 命题 5.3.2（绝对连续函数的基本性质）
(i) 若 \(f\in AC([a,b])\)，则 \(f\) 连续且 \(f\in BV([a,b])\)。
(ii) 若 \(f\) 在 \([a,b]\) 上 Lipschitz，则 \(f\in AC([a,b])\)；若 \(f\in C^1([a,b])\)，则 \(f\in AC([a,b])\)。
(iii) \(AC([a,b])\) 是线性空间，并且对乘法封闭；更具体地，若 \(f,g\in AC([a,b])\)，则 \(fg\in AC([a,b])\)。
:::

事实上，(i) 取 \(\varepsilon=1\)，得到对应的 \(\delta\)。对 \(|x-y|<\delta\) 取单个区间 \([x,y]\)，即得一致连续性，故连续。把 \([a,b]\) 等分成 \(N\) 段，每段长度小于 \(\delta\)。在任一段 \([u,v]\) 上，任何总长小于 \(\delta\) 的有限不交区间族，其 \(f\)-增量的绝对值之和小于 \(1\)；故 \(\operatorname{Var}_{[u,v]}(f)\le1\)。把这些段的变差相加得 \(f\in BV([a,b])\)，且 \(\operatorname{Var}_{[a,b]}(f)\le N\)。

(ii) 若 \(|f(x)-f(y)|\le L|x-y|\)，对不交区间族取 \(\delta=\varepsilon/(L+1)\)（\(L=0\) 时取 \(\delta=1\)），则增量之和不超过 \(L\delta<\varepsilon\)。若 \(f\in C^1\)，其导数在紧区间上有界，由中值定理 \(f\) 是 Lipschitz 的，故绝对连续。

(iii) 线性性直接由定义。对乘积，先由 (i) 知 \(f,g\) 在 \([a,b]\) 上有界，记 \(M:=\max(\|f\|_\infty,\|g\|_\infty)\)。对不交区间族，
\[
\sum_i|f(b_i)g(b_i)-f(a_i)g(a_i)|
\le M\sum_i|g(b_i)-g(a_i)|+M\sum_i|f(b_i)-f(a_i)|.
\]
给定 \(\varepsilon>0\)，对 \(f,g\) 分别取绝对连续性定义中的 \(\delta_f,\delta_g\) 对应于测度 \(\varepsilon/(4(M+1))\)，并取公共的 \(\delta\le\delta_f,\delta_g\) 且 \(\delta<\varepsilon/(4(M+1))\)，则乘积的增量之和小于 \(\varepsilon\)。故 \(fg\in AC([a,b])\)。

:::thm 定理 5.3.3（绝对连续的 Newton–Leibniz 公式）
设 \(f\in AC([a,b])\)。则 \(f\) 在 \([a,b]\) 上几乎处处可导，\(f'\in L^1([a,b],m)\)，并且对一切 \(x\in[a,b]\)，
\[
f(x)-f(a)=\int_a^x f'(t)\,dt.
\]
:::

证明从略：由命题 5.3.2，\(f\in BV([a,b])\)；由定理 5.2.3（陈述），\(f'\) 存在 a.e. 且 \(f'\in L^1\)。令 \(F(x):=f(x)-f(a)-\int_a^x f'(t)\,dt\)。由推论 5.1.5，\(F'=0\) a.e.；而 \(F\) 是绝对连续函数（两个绝对连续函数之差，见 5.3.4 中对不定积分的验证），由零导数引理（绝对连续且导数 a.e. 为 0 的函数为常数，其证明用 Vitali 覆盖）得 \(F\equiv0\)。本册不展开上述两个引理的证明；本定理与依赖它的结论均为条件性陈述。

:::thm 定理 5.3.4（绝对连续性的积分刻画）
设 \(f:[a,b]\to\mathbb R\)。则 \(f\in AC([a,b])\) 当且仅当存在 \(g\in L^1([a,b],m)\) 与常数 \(c\) 使
\[
f(x)=c+\int_a^x g(t)\,dt\qquad(x\in[a,b]).
\]
此时 \(g=f'\) a.e.，且 \(c=f(a)\)。
:::

证明从略（其中“若”方向可由命题 3.3.2 的绝对连续性直接验证：有限不交区间的增量之和不超过 \(\int_{\bigcup_i[a_i,b_i]}|g|\,dm\)，故绝对连续；“仅若”方向由定理 5.3.3 取 \(g=f'\) 得到）。本册只把它作为陈述；5.4.4 关于绝对连续与密度的陈述会引用它。特别地，Cantor 函数 \(\varphi\)（例 5.2.4）不绝对连续：若它绝对连续，则由定理 5.3.3 将有 \(\varphi(1)-\varphi(0)=\int_0^1\varphi'\,dm=0\)，矛盾。

:::ex 例 5.3.5（绝对连续但不 \(C^1\) 的函数）
令
\[
f(x)=\begin{cases}x^2\sin\dfrac1x,&0<x\le1,\\ 0,&x=0.\end{cases}
\]
则 \(f\in AC([0,1])\)，但 \(f'\) 在 \(0\) 处不连续。另一方面，例 5.2.4 的 Cantor 函数连续、单调，却不绝对连续。
:::

事实上，\(f\) 在 \(0\) 处连续，且对 \(x\ne0\)，
\[
f'(x)=2x\sin\frac1x-\cos\frac1x,\qquad f'(0)=0.
\]
在 \((0,1]\) 上 \(|f'(x)|\le3\)，在 \(0\) 处 \(f'(0)=0\)，故 \(f'\left.\right|_{[0,1]}\) 有界。由中值定理，\(f\) 在 \([0,1]\) 上 Lipschitz（对任意 \(x<y\)，\(|f(y)-f(x)|\le3|y-x|\)）；故 \(f\in AC([0,1])\)。但 \(f'(1/(2k\pi))=-1\to-1\)，而 \(f'\) 在 \(0\) 的值为 \(0\)，故 \(f'\) 在 \(0\) 不连续。Cantor 函数不绝对连续已由定理 5.3.4 后的说明给出。

## 5.4 有界变差与 Lebesgue–Stieltjes 测度

:::thm 定理 5.4.1（Lebesgue–Stieltjes 测度的存在唯一性）
设 \(F:\mathbb R\to\mathbb R\) 单调不减且右连续。则存在唯一的 Borel 测度 \(\mu_F\) 定义在 \(\mathcal B(\mathbb R)\) 上，使得：

1. 对一切 \(a<b\)，\(\mu_F((a,b])=F(b)-F(a)\)；
2. \(\mu_F\) 在每个紧区间上取有限值；
3. 对每个 \(x\in\mathbb R\)，\(\mu_F(\{x\})=F(x)-F(x-)\)，其中 \(F(x-):=\lim_{t\uparrow x}F(t)\)。特别地，\(F\) 连续当且仅当 \(\mu_F\) 没有原子（即每个单点集的测度为 \(0\)）。

并且 \(\mu_F\) 是正则的：对每个 Borel 集 \(A\)，\(\mu_F(A)=\inf\{\mu_F(U):U\supseteq A,\ U\text{ 开}\}\)；对 \(\mu_F(A)<\infty\) 的 \(A\)，\(\mu_F(A)=\sup\{\mu_F(K):K\subseteq A,\ K\text{ 紧}\}\)。
:::

证明从略：先对区间的有限并组成的代数定义可加集函数，再按 2.2 节的覆盖构造外测度并用 Carathéodory 可测集限制到 \(\mathcal B(\mathbb R)\)；右连续性与单调性保证可数可加性；正则性由构造直接得到（参见定理 2.3.5 的论证）。本册只把此定理作为陈述；下文关于 \(\mu_F\) 的结论均在它的基础上展开。

:::def 定义 5.4.2（有界变差函数的 Lebesgue–Stieltjes 测度）
设 \(F:\mathbb R\to\mathbb R\) 在每个有界区间上是有界变差函数且右连续。对 \(x\ge0\) 令 \(V_F(x):=\operatorname{Var}_{[0,x]}(F)\)，对 \(x<0\) 令 \(V_F(x):=-\operatorname{Var}_{[x,0]}(F)\)。则 \(V_F\) 单调不减、右连续，且对 \(x<y\) 有
\[
V_F(y)-V_F(x)=\operatorname{Var}_{[x,y]}(F).
\]
令
\[
F_1:=\frac{V_F+F}{2},\qquad F_2:=\frac{V_F-F}{2},
\]
则 \(F_1,F_2\) 单调不减且右连续，且 \(F=F_1-F_2\)。定义有界 Borel 集上的带符号集函数
\[
\mu_F:=\mu_{F_1}-\mu_{F_2},
\]
其中 \(\mu_{F_j}\) 是定理 5.4.1 给出的测度。称 \(\mu_F\) 为 \(F\) 的 **Lebesgue–Stieltjes 测度**（带符号形式）。每个 \(\mu_{F_j}\) 在每个有界区间上有限，故 \(\mu_F\) 是局部有限的带符号测度（只在有界 Borel 集上定义；非有界集合上两测度可能同时为 \(+\infty\)，不作差）。
:::

改变基点 \(0\) 只会给 \(V_F\) 加上一个常数，从而给 \(F_1,F_2\) 同加一个常数；常数不影响由定理 5.4.1 确定的测度，故 \(\mu_F\) 与基点的选取无关。上述由变差函数给出的分解就是 \(F\) 的 Jordan 分解；每个有界 Borel 集上两测度都有限，故 \(\mu_F\) 在其上有定义。

:::prop 命题 5.4.3（测度的原子与总变差）
设 \(F:\mathbb R\to\mathbb R\) 在每个有界区间上有界变差且右连续，\(\mu_F\) 为其 Lebesgue–Stieltjes 测度。

1. 对每个 \(x\in\mathbb R\)，\(\mu_F(\{x\})=F(x)-F(x-)\)；因而 \(\mu_F\) 无原子当且仅当 \(F\) 连续。
2. 设 \(V_F\) 为定义 5.4.2 中的变差函数，\(F_1=(V_F+F)/2\)、\(F_2=(V_F-F)/2\)。则 \(\mu_{F_1}\) 与 \(\mu_{F_2}\) 分别是 \(\mu_F\) 的正、负变差测度，且总变差测度为
\[
|\mu_F|=\mu_{V_F}.
\]
特别地，对 \(a<b\)，\(|\mu_F|((a,b])=\operatorname{Var}_{[a,b]}(F)\)。
:::

事实上，1：先设 \(F\) 单调不减。由 \(\mu_F((x-1/n,x])\to\mu_F(\{x\})\)（测度的上连续性，因小区间测度有限）及
\[
\mu_F((x-1/n,x])=F(x)-F(x-1/n)\to F(x)-F(x-)
\]
得到。对一般 \(F=F_1-F_2\)，用线性性并把两侧的跳跃相减即得。若 \(F\) 连续，则对每个 \(x\) 有 \(\mu_F(\{x\})=0\)。反之，若对每个 \(x\) 有 \(F(x)=F(x-)\)，则由 1 得原子为零；因右连续，\(F\) 连续。

2：令 \(V=V_F\)，\(F_1=(V+F)/2\)，\(F_2=(V-F)/2\)，则 \(F_1,F_2\) 单调不减右连续，且 \(F=F_1-F_2\)、\(V=F_1+F_2\)。按定义 \(\mu_F=\mu_{F_1}-\mu_{F_2}\)、\(\mu_V=\mu_{F_1}+\mu_{F_2}\)。\(\mu_{F_1}\) 与 \(\mu_{F_2}\) 分别由 \(F\) 的正、负变差产生，并且相互奇异（一个集中在 \(F\) 上升的部分，一个集中在下降的部分；可由 Jordan 分解的极小性得到），故它们正是 \(\mu_F\) 的 Jordan 分解，于是 \(|\mu_F|=\mu_{F_1}+\mu_{F_2}=\mu_V\)。最后，由定理 5.4.1 的区间公式，\(\mu_V((a,b])=V(b)-V(a)=\operatorname{Var}_{[a,b]}(F)\)。

:::rem 注 5.4.4（绝对连续与密度的关系）
设 \(F\) 在 \(\mathbb R\) 的每个有界区间上有界变差且右连续。则 \(F\) 绝对连续（在每个有界区间上）当且仅当 \(\mu_F\ll m\)（关于 Lebesgue 测度绝对连续）。此时存在 \(f\in L^1_{\mathrm{loc}}(\mathbb R)\) 使
\[
d\mu_F=f\,dm,\qquad f=F'\ \text{a.e.},
\]
而 \(F\) 是 \(f\) 的不定积分：对一切 \(a<b\)，
\[
F(b)-F(a)=\int_a^b F'(x)\,dx.
\]
:::

这是定理 5.3.3、定理 5.3.4 与 Radon–Nikodym 定理的结合（对有限区间上的有限测度应用 Radon–Nikodym，再用定理 5.4.1 的区间公式恢复 \(F\)）。本册只作陈述，不将其用于其他编号定理的证明。特别地，Cantor 函数对应的 Cantor 测度集中在零测集 \(C\) 上，故不关于 \(m\) 绝对连续；这与 Cantor 函数不绝对连续相容。

:::ex 例 5.4.5（跳跃测度与 Cantor 测度）
(i) 取有限个 \(t_k\in\mathbb R\) 与 \(c_k\ge0\)，令
\[
F(x):=\sum_{k=1}^N c_k1_{[t_k,\infty)}(x).
\]
则 \(F\) 单调不减、右连续，且
\[
\mu_F=\sum_{k=1}^N c_k\delta_{t_k}.
\]
这是纯原子测度的典型例子。

(ii) 将例 5.2.4 的 Cantor 函数 \(\varphi\) 按 \(x<0\) 取 0、\(x>1\) 取 1 延拓到 \(\mathbb R\)（在 \([0,1]\) 上不变）。由定理 5.4.1，存在唯一的概率测度 \(\mu_\varphi\) 满足 \(\mu_\varphi((a,b])=\varphi(b)-\varphi(a)\)。称它为 **Cantor 测度**。它满足
\[
\mu_\varphi(C)=1,\qquad m(C)=0,
\]
故 \(\mu_\varphi\) 关于 \(m\) 奇异；又因 \(\varphi\) 连续，它没有原子，是**奇异连续**测度的典型例子。
:::

事实上，(i) 直接由 \(\mu_F((a,b])=F(b)-F(a)\) 与 Dirac 测度的定义看出：每个 \(t_k\) 处的跳跃高度为 \(c_k\)，其余位置没有跳跃。(ii)：\(\varphi\) 在每个被删去的中间三分之一区间上为常数，故 \(\mu_\varphi\) 在每个这样的区间上测度为 \(0\)；而这些区间的并测度为 \(1\)，所以 \(\mu_\varphi(\mathbb R\setminus C)=0\)，从而 \(\mu_\varphi(C)=1\)。由于 \(m(C)=0\)，\(\mu_\varphi\perp m\)。又 \(\varphi\) 连续，由定理 5.4.1 或命题 5.4.3 知 \(\mu_\varphi\) 无原子。

## 本章要点
- Hardy–Littlewood 极大不等式与 Lebesgue 微分定理：\(L^1_{\mathrm{loc}}\) 函数几乎处处是 Lebesgue 点；从而密度定理与 \(\frac{d}{dx}\int_a^xg=g(x)\) a.e. 成立。
- 有界变差函数有可加的变差函数 \(V_f\)，且几乎处处可导（本册陈述）。绝对连续函数连续、有界变差，满足 Newton–Leibniz 公式；反之，绝对连续函数恰为不定 Lebesgue 积分（本册陈述）。Cantor 函数连续、单调但不绝对连续。
- 单调不减右连续函数 \(F\) 唯一确定 Lebesgue–Stieltjes 测度 \(\mu_F\)；跳跃对应原子；Cantor 函数对应无原子的奇异连续测度。绝对值连续对应 \(\mu_F\ll m\)（本册陈述）。
