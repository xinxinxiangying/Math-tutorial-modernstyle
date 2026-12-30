# 第 1 章　Riemann–Stieltjes 积分

> 本章先把“高乘底”的和写成严格定义，再把底边的长度换成有界变差函数的增量。Darboux 判别法把可积性化为一列振幅和趋于零；Jordan 分解把有界变差积分器化为两个单调积分器之差；分部积分则说明这种推广并不脱离经典微积分。章末的例子指出经典可积函数类对逐点极限不封闭，为测度论的构造留下动机。

## 1.1 分划、上和与下和

以下固定闭区间 \([a,b]\)（\(a<b\)），并约定函数 \(f:[a,b]\to\mathbb R\) 有界。先设积分器 \(\alpha:[a,b]\to\mathbb R\) 单调不减；一般有界变差积分器留到 1.3 节。

:::def 定义 1.1.1（分划、加细与标签）
区间 \([a,b]\) 的一个**分划**是有限点列
\[
P: a=x_0<x_1<\cdots<x_n=b.
\]
记 \(\Delta x_i:=x_i-x_{i-1}\)，并称 \(\|P\|:=\max_{1\le i\le n}\Delta x_i\) 为分划的**网眼**。若 \(P\subseteq P'\)（作为有限点集），称 \(P'\) 为 \(P\) 的**加细**。若在每个小区间上另取一点 \(\xi_i\in[x_{i-1},x_i]\)，则称 \((P,\xi)\) 为一个**带标签分划**。
:::

:::def 定义 1.1.2（Riemann–Stieltjes 和、可积性）
设 \(\alpha\) 在 \([a,b]\) 上单调不减。对分划 \(P\) 及每个 \(i=1,\dots,n\)，记
\[
\Delta\alpha_i:=\alpha(x_i)-\alpha(x_{i-1})\ge 0,\qquad
m_i:=\inf_{[x_{i-1},x_i]}f,\qquad M_i:=\sup_{[x_{i-1},x_i]}f.
\]
定义 \(f\) 关于 \(\alpha\) 在 \(P\) 上的**下和**与**上和**为
\[
L(f,P,\alpha):=\sum_{i=1}^n m_i\,\Delta\alpha_i,\qquad
U(f,P,\alpha):=\sum_{i=1}^n M_i\,\Delta\alpha_i.
\]
若
\[
\sup_P L(f,P,\alpha)=\inf_P U(f,P,\alpha)
\]
（上确界与下确界取遍所有分划），则称 \(f\) 关于 \(\alpha\) **Riemann–Stieltjes 可积**，记共同值为
\[
\int_a^b f(x)\,d\alpha(x):=\int_a^b f\,d\alpha,
\]
并称使 \(f\) 可积的 \(\alpha\) 为**积分器**。当 \(\alpha(x)=x\) 时，这就是通常的 Riemann 积分 \(\int_a^b f\)，也称 \(f\) **Riemann 可积**。
:::

若 \(\alpha\) 为常数，则所有 \(\Delta\alpha_i=0\)，从而任意有界 \(f\) 都可积且积分为 \(0\)。下文说到非平凡情形时总假定 \(\alpha\) 非常数。

:::lem 引理 1.1.3（加细不等式）
设 \(\alpha\) 单调不减，\(P'\) 为 \(P\) 的加细。则
\[
L(f,P,\alpha)\le L(f,P',\alpha)\le U(f,P',\alpha)\le U(f,P,\alpha).
\]
:::

事实上，只需讨论 \(P'\) 比 \(P\) 多点 \(c\in(x_{i-1},x_i)\) 的情形；多次重复即得一般加细。记 \(m_1=\inf_{[x_{i-1},c]}f\)，\(m_2=\inf_{[c,x_i]}f\)，则 \(m_1,m_2\ge m_i\)，而 \(M_1,M_2\le M_i\)。于是
\[
m_1(\alpha(c)-\alpha(x_{i-1}))+m_2(\alpha(x_i)-\alpha(c))
\ge m_i(\alpha(x_i)-\alpha(x_{i-1})),
\]
因为 \(\alpha(c)-\alpha(x_{i-1})\) 与 \(\alpha(x_i)-\alpha(c)\) 均非负。对 \(M\) 的不等式方向相反，给出 \(U(f,P',\alpha)\le U(f,P,\alpha)\)。在中间插入 \(c\) 的分划上显然有 \(L\le U\)，故结论成立。

:::prop 命题 1.1.4（Darboux 判别法）
设 \(\alpha\) 单调不减，\(f\) 有界。则下述等价：

1. \(f\) 关于 \(\alpha\) Riemann–Stieltjes 可积；
2. 对每个 \(\varepsilon>0\)，存在分划 \(P\) 使
\[
U(f,P,\alpha)-L(f,P,\alpha)<\varepsilon.
\]

并且，若 \(P_0\) 使 \(U(f,P_0,\alpha)-L(f,P_0,\alpha)<\varepsilon\)，则 \(P_0\) 的每个加细 \(P\) 也满足此不等式。
:::

事实上，记 \(I^-:=\sup_P L(f,P,\alpha)\)，\(I^+:=\inf_P U(f,P,\alpha)\)。由引理 1.1.3 知 \(I^-\le I^+\)。若 \(I^-=I^+\)，对给定 \(\varepsilon>0\)，取 \(P_1\) 使 \(L(f,P_1,\alpha)>I^--\varepsilon/2\)，取 \(P_2\) 使 \(U(f,P_2,\alpha)<I^++\varepsilon/2\)。令 \(P=P_1\cup P_2\)，由加细不等式，\(U(f,P,\alpha)-L(f,P,\alpha)<\varepsilon\)。反之，若对每个 \(\varepsilon>0\) 存在 \(P\) 使 \(U-L<\varepsilon\)，则
\[
0\le I^+-I^-\le U(f,P,\alpha)-L(f,P,\alpha)<\varepsilon,
\]
令 \(\varepsilon\to0^+\) 得 \(I^-=I^+\)。最后的断言直接来自加细不等式：加细后 \(L\) 不减、\(U\) 不增。

:::prop 命题 1.1.5（连续函数的 Riemann 和）
设 \(f\in C([a,b])\)，\(\alpha\) 在 \([a,b]\) 上单调不减。则 \(f\) 关于 \(\alpha\) Riemann–Stieltjes 可积；并且对每个 \(\varepsilon>0\)，存在 \(\delta>0\)，使得每个网眼小于 \(\delta\) 的带标签分划 \((P,\xi)\) 都满足
\[
\left|\sum_{i=1}^n f(\xi_i)\,\Delta\alpha_i-\int_a^b f\,d\alpha\right|<\varepsilon.
\]
:::

事实上，若 \(\alpha\) 为常数，则一切和与积分均为 \(0\)，结论显然。设 \(\alpha(b)>\alpha(a)\)。由 \(f\) 在紧区间上一致连续，对给定 \(\varepsilon>0\)，取 \(\delta>0\) 使 \(|x-y|<\delta\) 时
\[
|f(x)-f(y)|<\frac{\varepsilon}{\alpha(b)-\alpha(a)+1}.
\]
取任意网眼小于 \(\delta\) 的分划 \(P\)，则每个 \(M_i-m_i<\varepsilon/(\alpha(b)-\alpha(a)+1)\)，于是
\[
U(f,P,\alpha)-L(f,P,\alpha)
=\sum_{i=1}^n(M_i-m_i)\Delta\alpha_i
<\varepsilon\frac{\alpha(b)-\alpha(a)}{\alpha(b)-\alpha(a)+1}
<\varepsilon.
\]
由 Darboux 判别法，\(f\) 关于 \(\alpha\) 可积。又对任意标签 \(\xi_i\)，有 \(L(f,P,\alpha)\le \sum_i f(\xi_i)\Delta\alpha_i\le U(f,P,\alpha)\)，而积分 \(I\) 同样介于 \(L\) 与 \(U\) 之间，故 Riemann 和与 \(I\) 的距离不超过 \(U-L<\varepsilon\)。

## 1.2 有界变差函数

:::def 定义 1.2.1（全变差与有界变差）
设 \(f:[a,b]\to\mathbb R\)。对分划 \(P:a=x_0<\cdots<x_n=b\)，令
\[
V_f(P):=\sum_{i=1}^n|f(x_i)-f(x_{i-1})|,\qquad
\operatorname{Var}_{[a,b]}(f):=\sup_P V_f(P)\in[0,\infty].
\]
称 \(\operatorname{Var}_{[a,b]}(f)\) 为 \(f\) 在 \([a,b]\) 上的**全变差**。若它有限，则称 \(f\) 为**有界变差函数**，记作 \(f\in BV([a,b])\)。
:::

全变差可以看作函数在区间上来回摆动的总幅度；单调函数的总变差就是端点的函数值之差。

:::prop 命题 1.2.2（有界变差函数的代数性质）
(i) 若 \(f\in BV([a,b])\)，则 \(f\) 有界，且对 \(x\in[a,b]\)，
\[
|f(x)|\le |f(a)|+\operatorname{Var}_{[a,b]}(f).
\]
(ii) 单调函数有界变差；若 \(f\) 单调，则 \(\operatorname{Var}_{[a,b]}(f)=|f(b)-f(a)|\)。若 \(f\) 在 \([a,b]\) 上 \(L\)-Lipschitz，则 \(\operatorname{Var}_{[a,b]}(f)\le L(b-a)\)。
(iii) \(BV([a,b])\) 是线性空间，且
\[
\operatorname{Var}_{[a,b]}(f+g)\le \operatorname{Var}_{[a,b]}(f)+\operatorname{Var}_{[a,b]}(g),\qquad
\operatorname{Var}_{[a,b]}(cf)=|c|\operatorname{Var}_{[a,b]}(f).
\]
(iv) 若 \(f,g\in BV([a,b])\)，则 \(fg\in BV([a,b])\)，且
\[
\operatorname{Var}_{[a,b]}(fg)
\le \|f\|_\infty\operatorname{Var}_{[a,b]}(g)
+\|g\|_\infty\operatorname{Var}_{[a,b]}(f),
\]
其中 \(\|f\|_\infty=\sup_{[a,b]}|f|\)。
:::

事实上，(i) 取只含 \(a\) 与 \(x\) 的分划得 \(|f(x)-f(a)|\le\operatorname{Var}_{[a,b]}(f)\)。(ii) 对单调函数，分划上的和等于端点差，故 \(\operatorname{Var}=|f(b)-f(a)|\)；对 \(L\)-Lipschitz 函数，
\[
\sum_{i=1}^n|f(x_i)-f(x_{i-1})|\le L\sum_{i=1}^n(x_i-x_{i-1})=L(b-a),
\]
取上确界即得。(iii) 对任意分划，
\[
\sum_i|(f+g)(x_i)-(f+g)(x_{i-1})|
\le\sum_i|f(x_i)-f(x_{i-1})|+\sum_i|g(x_i)-g(x_{i-1})|,
\]
取上确界并用上确界对加法次可加，即得第一式；第二式同理。(iv) 对任意分划，
\[
|(fg)(x_i)-(fg)(x_{i-1})|
\le |f(x_i)|\,|g(x_i)-g(x_{i-1})|
+|g(x_{i-1})|\,|f(x_i)-f(x_{i-1})|.
\]
求和并取上确界，再用 (i) 知 \(\|f\|_\infty<\infty\)、\(\|g\|_\infty<\infty\)，即得结论。

:::thm 定理 1.2.3（Jordan 分解）
设 \(f:[a,b]\to\mathbb R\)。则 \(f\in BV([a,b])\) 当且仅当存在两个单调不减函数 \(f_1,f_2:[a,b]\to\mathbb R\) 使
\[
f=f_1-f_2.
\]
进一步，若记 \(V(x):=\operatorname{Var}_{[a,x]}(f)\)（\(V(a)=0\)），则
\[
f_1=\frac{V+f}{2},\qquad f_2=\frac{V-f}{2}
\]
均为单调不减函数，且 \(f=f_1-f_2\)。
:::

事实上，若 \(f=f_1-f_2\)，则 \(f_1,f_2\) 单调，故有界变差，而 \(BV([a,b])\) 是线性空间，所以 \(f\in BV\)。反之设 \(f\in BV\)，定义 \(V(a)=0\)，\(V(x)=\operatorname{Var}_{[a,x]}(f)\)。对 \(a\le x<y\le b\)，任何 \([a,x]\) 的分划与 \([x,y]\) 的分划之并给出 \([a,y]\) 的分划，故
\[
V(x)+\operatorname{Var}_{[x,y]}(f)\le V(y).
\]
反过来，任取 \([a,y]\) 的分划并插入点 \(x\)，得到的分划上的变差和不小于原分划上的和，因此
\[
V(y)\le V(x)+\operatorname{Var}_{[x,y]}(f).
\]
所以 \(V(y)-V(x)=\operatorname{Var}_{[x,y]}(f)\ge |f(y)-f(x)|\)。于是
\[
(V+f)(y)-(V+f)(x)\ge0,\qquad
(V-f)(y)-(V-f)(x)\ge0,
\]
即 \(f_1=(V+f)/2\) 与 \(f_2=(V-f)/2\) 都单调不减，且 \(f_1-f_2=f\)。这里 \(V(y)<\infty\) 来自 \(V(y)\le\operatorname{Var}_{[a,b]}(f)\)。

:::prop 命题 1.2.4（左右极限与间断点）
设 \(f\in BV([a,b])\)。则：

1. 对每个 \(x\in(a,b)\)，左极限 \(f(x-)\) 与右极限 \(f(x+)\) 都存在；在端点处相应的单侧极限存在。
2. \(f\) 的不连续点至多可数。

此外，单调函数与有界变差函数都是 Borel 可测的。
:::

事实上，先设 \(f\) 单调不减。对 \(x\in(a,b]\)，\(f(x-):=\sup_{t<x}f(t)\) 为有限数且 \(f(t)\to f(x-)\)（\(t\uparrow x\)）；对 \(x\in[a,b)\)，\(f(x+):=\inf_{t>x}f(t)\) 同理。\(f\) 在 \(x\) 不连续当且仅当 \(f(x-)<f(x+)\)（端点作类似解释）。若 \(x<y\)，在 \(x\) 与 \(y\) 之间取一点，则 \(f(x+)\le f(y-)\)，故非空开区间 \((f(x-),f(x+))\) 两两不交。每个这样的区间含有一个有理数，而有理数集可数，故不连续点至多可数。对一般 \(f\in BV\)，由 Jordan 分解 \(f=f_1-f_2\)，两个单调函数之差在两者都连续的点连续；所以 \(f\) 的间断点集包含于 \(f_1,f_2\) 的间断点集之并，因而可数。单调函数的不连续点集可数，其余点连续，故单调函数 Borel 可测；于是 BV 函数是 Borel 可测的。

:::ex 例 1.2.5（连续但不是有界变差）
令
\[
f(x)=\begin{cases}x\sin\dfrac1x,&0<x\le1,\\ 0,&x=0.\end{cases}
\]
则 \(f\) 在 \([0,1]\) 上连续，但 \(\operatorname{Var}_{[0,1]}(f)=\infty\)。
:::

事实上，由 \(|f(x)|\le |x|\to0\) 知 \(f\) 在 \(0\) 连续。取 \(a_k=1/(k\pi+\pi/2)\)（\(k\ge0\)），则 \(f(a_k)=(-1)^ka_k\)。分划 \(0<a_M<\cdots<a_N\le1\) 的变差和至少为
\[
\sum_{k=N}^{M-1}|f(a_{k+1})-f(a_k)|=\sum_{k=N}^{M-1}(a_{k+1}+a_k).
\]
由于 \(a_k\sim1/(k\pi)\)，右边随 \(M\to\infty\) 发散，故全变差为无穷大。

## 1.3 Riemann–Stieltjes 积分

:::thm 定理 1.3.1（连续函数关于有界变差积分器的可积性）
设 \(f\in C([a,b])\)，\(\alpha\in BV([a,b])\)。取 \(\alpha\) 的 Jordan 分解 \(\alpha=\alpha_1-\alpha_2\)，其中 \(\alpha_1,\alpha_2\) 单调不减。则 \(f\) 关于 \(\alpha_1\) 与 \(\alpha_2\) 都 Riemann–Stieltjes 可积，并且
\[
\int_a^b f\,d\alpha_1-\int_a^b f\,d\alpha_2
\]
与 Jordan 分解的选取无关。定义
\[
\int_a^b f\,d\alpha:=\int_a^b f\,d\alpha_1-\int_a^b f\,d\alpha_2,
\]
称它为 \(f\) 关于 \(\alpha\) 的 **Riemann–Stieltjes 积分**。
:::

事实上，先设 \(\beta\) 单调不减。由 \(f\) 一致连续，像命题 1.1.5 的证明那样对任意 \(\varepsilon>0\) 取网眼充分小的分划，即可使 \(U(f,P,\beta)-L(f,P,\beta)<\varepsilon\)；故 \(f\) 关于 \(\beta\) 可积。并且对单调不减的 \(\beta,\gamma\)，由 Darboux 和的可加性，
\[
L(f,P,\beta+\gamma)=L(f,P,\beta)+L(f,P,\gamma),\qquad
U(f,P,\beta+\gamma)=U(f,P,\beta)+U(f,P,\gamma),
\]
取上下确界即得
\[
\int_a^b f\,d(\beta+\gamma)=\int_a^b f\,d\beta+\int_a^b f\,d\gamma.
\]
若另有分解 \(\alpha=\beta_1-\beta_2\)（\(\beta_1,\beta_2\) 单调不减），则
\[
\alpha_1+\beta_2=\alpha_2+\beta_1
\]
是两个单调不减函数之间的等式。对两边关于 \(f\) 积分，利用刚证明的加性：
\[
\int f\,d\alpha_1+\int f\,d\beta_2
=\int f\,d\alpha_2+\int f\,d\beta_1,
\]
移项即得所定义的积分值相同。

:::prop 命题 1.3.2（线性性、区间可加性与估计）
设 \(f,g\in C([a,b])\)，\(\alpha,\beta\in BV([a,b])\)，\(c\in\mathbb R\)。则：

1. \(\displaystyle\int_a^b(af+bg)\,d\alpha=a\int_a^b f\,d\alpha+b\int_a^b g\,d\alpha\)（\(a,b\in\mathbb R\)）。
2. \(\displaystyle\int_a^b f\,d(\alpha+\beta)=\int_a^b f\,d\alpha+\int_a^b f\,d\beta\)，且 \(\displaystyle\int_a^b f\,d(c\alpha)=c\int_a^b f\,d\alpha\)。
3. 对 \(a<c<b\)，\(\displaystyle\int_a^b f\,d\alpha=\int_a^c f\,d\alpha+\int_c^b f\,d\alpha\)，其中右端积分取相应子区间上的限制。
4. \(\displaystyle\left|\int_a^b f\,d\alpha\right|\le \|f\|_\infty\,\operatorname{Var}_{[a,b]}(\alpha)\)。
:::

事实上，1、2 均可先对单调不减的积分器由 Darboux 和直接验证，再用 Jordan 分解推广到有界变差情形。以 1 为例：对单调不减的 \(\beta\)，由
\[
L(f,P,\beta)\le\int f\,d\beta\le U(f,P,\beta),
\]
对上和与下和分别作线性组合，并用同一分划夹逼，即得积分的线性性；一般 \(\alpha\) 用定理 1.3.1 的定义拆成两个单调积分器即可。

对 3，先设 \(\alpha\) 单调不减。任取分划 \(P\)；若 \(c\) 不在 \(P\) 中，就添加 \(c\)，由引理 1.1.3 知这不改变取上确界或下确界所得的值。在含 \(c\) 的分划上，\([a,b]\) 的上下和等于 \([a,c]\) 与 \([c,b]\) 的上下和之和；先取 \(\varepsilon\)-近似的最优分划，再合并就得到积分可加。一般 \(\alpha\) 再由 Jordan 分解得到。对 4，取由变差函数给出的 Jordan 分解 \(\alpha=\alpha^+-\alpha^-\)，其中
\[
\alpha^\pm(x)=\frac{V_\alpha(x)\pm\alpha(x)}2,\qquad V_\alpha(a)=0.
\]
两者单调不减，且
\[
(\alpha^+(b)-\alpha^+(a))+(\alpha^-(b)-\alpha^-(a))=V_\alpha(b)=\operatorname{Var}_{[a,b]}(\alpha).
\]
于是
\[
\left|\int_a^b f\,d\alpha\right|
\le\|f\|_\infty\bigl[(\alpha^+(b)-\alpha^+(a))+(\alpha^-(b)-\alpha^-(a))\bigr]
=\|f\|_\infty\operatorname{Var}_{[a,b]}(\alpha).
\]

:::thm 定理 1.3.3（分部积分）
设 \(f,\alpha\in C([a,b])\cap BV([a,b])\)。则
\[
\int_a^b f\,d\alpha+\int_a^b \alpha\,df
=f(b)\alpha(b)-f(a)\alpha(a).
\]
:::

事实上，对 \([a,b]\) 的任一含端点分划 \(P:a=x_0<\cdots<x_n=b\)，有恒等式
\[
f(b)\alpha(b)-f(a)\alpha(a)
=\sum_{i=1}^n\bigl[f(x_i)\alpha(x_i)-f(x_{i-1})\alpha(x_{i-1})\bigr].
\]
把每一项写成
\[
f(x_i)\alpha(x_i)-f(x_{i-1})\alpha(x_{i-1})
=f(x_i)\bigl(\alpha(x_i)-\alpha(x_{i-1})\bigr)
+\alpha(x_{i-1})\bigl(f(x_i)-f(x_{i-1})\bigr).
\]
由命题 1.1.5，因 \(f\) 连续而 \(\alpha\) 有界变差，第一项之和当网眼趋于 \(0\) 时趋于 \(\int f\,d\alpha\)；同理，因 \(\alpha\) 连续而 \(f\) 有界变差，第二项之和趋于 \(\int\alpha\,df\)。注意命题 1.1.5 虽对单调积分器陈述，对有界变差积分器可用 Jordan 分解逐项相减得到相同结论。令网眼趋于 \(0\)，即得公式。

:::ex 例 1.3.4（三个基本积分器）
(i) 取 \(\alpha(x)=x\)，则 \(\int_a^b f\,d\alpha=\int_a^b f(x)\,dx\)，这就是通常的 Riemann 积分。

(ii) 在 \([0,n]\) 上取 \(\alpha(x)=\lfloor x\rfloor\)（整数值阶梯函数）。这是单调不减函数，且对连续 \(f\) 有
\[
\int_0^n f\,d\alpha=\sum_{k=1}^n f(k).
\]

(iii) 取 \(a<c<b\)，令 \(\alpha(x)=0\)（\(x<c\)）而 \(\alpha(x)=1\)（\(x\ge c\)）。则对连续 \(f\)，\(\int_a^b f\,d\alpha=f(c)\)。

:::

前三条可直接由定义或阶梯函数的有限和验证：在 (ii) 中，每个跳跃间断 \(k\) 贡献 \(f(k)\cdot1\)；在 (iii) 中，唯一的单位跳跃位于 \(c\)，连续函数在 \(c\) 的取值给出积分。

## 1.4 限制与不足

:::thm 定理 1.4.1（一致极限）
设 \(\alpha\) 在 \([a,b]\) 上单调不减，\(f_n\) 关于 \(\alpha\) Riemann–Stieltjes 可积，且 \(f_n\) 在 \([a,b]\) 上一致收敛于 \(f\)。则 \(f\) 关于 \(\alpha\) 可积，并且
\[
\int_a^b f_n\,d\alpha\longrightarrow\int_a^b f\,d\alpha.
\]
若 \(\alpha\) 仅为有界变差而 \(f_n\) 都连续，则结论同样成立。
:::

事实上，先设 \(\alpha\) 单调不减。记 \(M=\sup_n\|f_n-f\|_\infty\)；对任一分划 \(P\)，由和与积分的单调性，
\[
|U(f,P,\alpha)-U(f_n,P,\alpha)|\le \|f-f_n\|_\infty\,\bigl(\alpha(b)-\alpha(a)\bigr),
\]
下和也满足同样估计。给定 \(\varepsilon>0\)，先取 \(n\) 使 \(\|f-f_n\|_\infty(\alpha(b)-\alpha(a))<\varepsilon/3\)；再取分划 \(P\) 使 \(U(f_n,P,\alpha)-L(f_n,P,\alpha)<\varepsilon/3\)。于是
\[
U(f,P,\alpha)-L(f,P,\alpha)<\varepsilon.
\]
由 Darboux 判别法，\(f\) 可积。进一步，因为对每个 \(n\)，积分与 \(f_n\) 的积分都夹在同一分划的下和与上和之间，故
\[
\left|\int f\,d\alpha-\int f_n\,d\alpha\right|
\le \|f-f_n\|_\infty(\alpha(b)-\alpha(a))\to0.
\]
若 \(\alpha\in BV\) 而 \(f_n\) 都连续，则 \(f\) 是连续函数的极限，仍连续；由定理 1.3.1，\(f\) 与 \(f_n\) 关于 \(\alpha\) 的积分都有定义。用 Jordan 分解 \(\alpha=\alpha_1-\alpha_2\)，对每个单调不减的 \(\alpha_j\) 应用前面的结论再相减，即得结论。

:::ex 例 1.4.2（Dirichlet 函数不可积）
在 \([0,1]\) 上令 \(D(x)=1\)（\(x\in\mathbb Q\)）而 \(D(x)=0\)（\(x\notin\mathbb Q\)）。则 \(D\) 不是 Riemann 可积的。
:::

事实上，对任意分划 \(P\)，每个小区间都含有有理数与无理数，故 \(m_i=0\)、\(M_i=1\)。于是
\[
L(D,P,x)=0,\qquad U(D,P,x)=\sum_{i=1}^n(x_i-x_{i-1})=1.
\]
上下和不能夹逼到同一数值，故 \(D\) 不 Riemann 可积。

:::ex 例 1.4.3（单调极限的失败）
把 \([0,1]\cap\mathbb Q\) 排成一列 \(q_1,q_2,\dots\)，令 \(f_n=1_{\{q_1,\dots,q_n\}}\)。则每个 \(f_n\) 都是 Riemann 可积的，\(\int_0^1 f_n=0\)；但 \(f_n\uparrow D\)（逐点单调收敛于例 1.4.2 的 Dirichlet 函数），而 \(D\) 不 Riemann 可积。
:::

事实上，\(f_n\) 只有有限个不连续点，且可取总长度任意小的有限个小区间覆盖这些点，故 \(f_n\) Riemann 可积。在任一小区间内，除去有限个 \(q_k\) 后总可取到无理点，所以下和为 \(0\)，积分为 \(0\)。令 \(n\to\infty\)，对每个 \(x\) 都有 \(f_n(x)\uparrow D(x)\)。积分值恒为 \(0\)，但极限函数不可积；这同时说明单调收敛定理对 Riemann 积分不成立，可积函数类对单调极限不封闭。

:::rem 注 1.4.4（为什么需要 Lebesgue 积分）
上述例子说明，即使函数有界、积分值一致有界，逐点极限也可能逃出 Riemann 可积类；因而 Riemann 积分不能在“取极限”下运算。另一方面，Riemann–Stieltjes 积分虽能表示 Cantor 分布（取 Cantor 函数为连续单调的有界变差积分器），但可积函数类仍受限制，也不能在一般测度空间上使用可数可加性。第 2、3 章将把“积分”重新建立在可数可加的测度之上：先度量集合，再对函数值分层。这样得到的 Lebesgue 积分不仅包含 Riemann 积分作为特例，而且有单调收敛、Fatou 与控制收敛这些稳定的极限定理。
:::

## 本章要点
- Darboux 判别法：有界函数关于单调积分器可积当且仅当上下和之差可任意小；连续函数关于有界变差积分器可积。
- 有界变差函数是两单调函数之差（Jordan 分解），不连续点至多可数；积分对函数与积分器线性、对区间可加，满足 \(\left|\int f\,d\alpha\right|\le\|f\|_\infty\operatorname{Var}(\alpha)\) 与分部积分公式；取 \(\alpha(x)=x\) 回到 Riemann 积分。
- 一致极限保持可积性；Dirichlet 函数与 \(1_{\{q_1,\dots,q_n\}}\) 说明逐点（甚至单调）极限可以不可积。
