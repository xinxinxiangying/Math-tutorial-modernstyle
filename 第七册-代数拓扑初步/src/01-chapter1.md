# 第 1 章　同伦与基本群

> 空间之间的映射可以连续变形：这是同伦的直观来源。本章把这个直观精确化为映射空间上的等价关系，并在一点处把环路按“端点固定同伦”分类。所得基本群是代数拓扑的第一个不变量；它在同伦等价下保持不变，并且非交换，因而比后文的同调承载更多信息。

## 1.1 同伦与同伦等价

:::def 定义 1.1.1（同伦）
设 \(X,Y\) 为拓扑空间，\(I=[0,1]\)。连续映射 \(f_0,f_1:X\to Y\) 之间的一个**同伦**是一个连续映射
\[
H:X\times I\to Y,\qquad H(x,0)=f_0(x),\quad H(x,1)=f_1(x).
\]
称 \(f_0\) 与 \(f_1\) **同伦**，记作 \(f_0\simeq f_1\)。若 \(A\subseteq X\) 且对一切 \(a\in A\)、\(t\in I\) 有 \(H(a,t)=f_0(a)=f_1(a)\)，则称 \(H\) 是相对于 \(A\) 的同伦，记作 \(f_0\simeq_A f_1\)。当 \(A=\{x_0\}\) 时，也称**基点固定同伦**或**保基点同伦**。
:::

同伦可以理解为在 \(Y\) 中连续地滑动映射 \(f_0\) 的像，直到变成 \(f_1\) 的像；参数 \(t\) 是滑动的时间。要求 \(H(a,t)\) 与 \(t\) 无关，就是要求 \(A\) 上的点全程不动。

:::prop 命题 1.1.2（同伦是等价关系，且与复合相容）
对固定的一对空间 \(X,Y\)，同伦关系 \(\simeq\) 是 \(\operatorname{Map}(X,Y)\) 上的等价关系；相对于固定子空间 \(A\) 的关系 \(\simeq_A\) 也是等价关系。并且同伦与映射复合相容：若 \(f_0\simeq f_1:X\to Y\)、\(g_0\simeq g_1:Y\to Z\)，则
\[
g_0\circ f_0\simeq g_1\circ f_1.
\]
:::

事实上，自反性取常值同伦 \(H(x,t)=f(x)\)；对称性把 \(H(x,t)\) 换为 \(H(x,1-t)\)；传递性把 \(X\times[0,1]\) 在 \(t=\tfrac12\) 处分成两段，定义
\[
H(x,t)=\begin{cases}H_1(x,2t),&0\le t\le \tfrac12,\\ H_2(x,2t-1),&\tfrac12\le t\le1,\end{cases}
\]
它在闭集 \(X\times[0,\tfrac12]\) 与 \(X\times[\tfrac12,1]\) 上分别连续，故连续，且相对 \(A\) 的同伦在同一公式下仍相对 \(A\)。最后，若 \(F:X\times I\to Y\) 是 \(f_0\simeq f_1\) 的同伦、\(G:Y\times I\to Z\) 是 \(g_0\simeq g_1\) 的同伦，则
\[
\widetilde H(x,t)=G\bigl(F(x,t),t\bigr)
\]
是从 \(g_0\circ f_0\) 到 \(g_1\circ f_1\) 的同伦；它由连续映射的复合得到。相对版本同理。

:::def 定义 1.1.3（同伦等价与可缩空间）
连续映射 \(f:X\to Y\) 称为**同伦等价**，若存在连续映射 \(g:Y\to X\) 使
\[
g\circ f\simeq\operatorname{id}_X,\qquad f\circ g\simeq\operatorname{id}_Y.
\]
这样的 \(g\) 称为 \(f\) 的**同伦逆**。若存在同伦等价 \(X\to Y\)，称 \(X\) 与 \(Y\) **同伦等价**，记作 \(X\simeq Y\)，并把所有彼此同伦等价的空间归为同一**同伦型**。与单点空间同伦等价的空间称为**可缩空间**。
:::

:::prop 命题 1.1.4（空间同伦型是等价关系）
同伦等价关系 \(\simeq\) 是空间之间的等价关系。
:::

事实上，\(\operatorname{id}_X\) 是 \(X\) 到自身的同伦等价；同伦等价的定义关于 \(f\) 与 \(g\) 对称，故 \(\simeq\) 对称；若 \(f:X\to Y\)、\(h:Y\to Z\) 分别是同伦等价，取同伦逆 \(g,h'\)，则 \(g\circ h':Z\to X\) 是 \(h\circ f\) 的同伦逆。例如由命题 1.1.2，
\[
(h\circ f)\circ(g\circ h')\simeq h\circ (f\circ g)\circ h'
\simeq h\circ h'\simeq\operatorname{id}_Z,
\]
另一方面同理得 \((g\circ h')\circ(h\circ f)\simeq\operatorname{id}_X\)。故 \(\simeq\) 传递。

:::ex 例 1.1.5
(i) \(\mathbb R^n\) 中任意非空凸集 \(C\) 可缩：取 \(x_0\in C\)，同伦 \(H(x,t)=(1-t)x+tx_0\) 满足 \(H(x,1)=x_0\)，且由凸性 \(H(x,t)\in C\)。(ii) \(\mathbb R^n\setminus\{0\}\simeq S^{n-1}\)：设 \(i:S^{n-1}\hookrightarrow\mathbb R^n\setminus\{0\}\)，\(r(x)=x/|x|\)，则 \(r\circ i=\operatorname{id}\)，且
\[
H(x,t)=(1-t)x+t\,\frac{x}{|x|}
\]
给出 \(i\circ r\simeq\operatorname{id}_{\mathbb R^n\setminus\{0\}}\)；对 \(0\le t\le1\)，\(H(x,t)\) 是 \(x\) 与 \(x/|x|\) 的正系数组合，故不为零。(iii) 任意开区间 \((a,b)\)、闭区间 \([a,b]\) 都与单点同伦等价，因而可缩。
:::

:::def 定义 1.1.6（收缩核与形变收缩核）
设 \(A\subseteq X\)，\(i:A\hookrightarrow X\) 为包含映射。连续映射 \(r:X\to A\) 称为一个**收缩**，若 \(r\circ i=\operatorname{id}_A\)；此时称 \(A\) 为 \(X\) 的**收缩核**。若还有同伦 \(H:i\circ r\simeq\operatorname{id}_X\) 满足 \(H(a,t)=a\)（\(a\in A,t\in I\)），则称 \(A\) 为 \(X\) 的**形变收缩核**，\(r\) 为对应形变收缩。
:::

:::prop 命题 1.1.7（形变收缩给出同伦等价）
若 \(A\) 是 \(X\) 的形变收缩核，\(r:X\to A\) 是形变收缩、\(i:A\hookrightarrow X\) 是包含映射，则 \(r\circ i=\operatorname{id}_A\) 且 \(i\circ r\simeq\operatorname{id}_X\)。于是 \(r\) 与 \(i\) 都是同伦等价，特别地 \(X\simeq A\)。
:::

事实上，由定义 \(r\circ i=\operatorname{id}_A\) 成立，而同伦 \(i\circ r\simeq\operatorname{id}_X\) 正由形变收缩给出，因此 \(i\) 与 \(r\) 互为同伦逆。例如 \(\mathbb R^n\) 可缩，故 \(\mathbb R^n\setminus\{0\}\simeq S^{n-1}\) 也说明 \(S^{n-1}\) 的同伦型可由“挖去一个点”的补空间体现；下一节将看到这种平移不变量的更精细形式。

## 1.2 道路、环路与基本群

:::def 定义 1.2.1（道路与道路连通）
拓扑空间 \(X\) 中的一条**道路**是连续映射 \(\alpha:[0,1]\to X\)；\(\alpha(0)\) 与 \(\alpha(1)\) 称为它的起点与终点。称 \(X\) **道路连通**，若任意两点都可由一条道路连接。在 \(X\) 上定义 \(x\sim y\) 当且仅当存在连接 \(x\) 与 \(y\) 的道路；这是一个等价关系，其等价类称为**道路连通分支**。道路连通的空间必连通，但逆命题不成立。
:::

事实上，若 \(X=\bigcup_i U_i\) 是道路连通分支的并，则每个 \(U_i\) 道路连通从而连通，且不同分支不能有公共点；于是道路连通分支是极大道路连通子集。若 \(X\) 道路连通而 \(\varnothing\neq U\subsetneq X\) 既开又闭，取 \(x\in U,y\notin U\) 及连接它们的道路 \(\alpha\)，则 \(\alpha^{-1}(U)\) 是 \([0,1]\) 的非空真闭开子集，与 \([0,1]\) 连通矛盾。

:::def 定义 1.2.2（道路复合、逆与端点固定同伦）
设 \(\alpha\) 从 \(x\) 到 \(y\)，\(\beta\) 从 \(y\) 到 \(z\)。定义**乘积**
\[
(\alpha*\beta)(t)=\begin{cases}\alpha(2t),&0\le t\le\tfrac12,\\ \beta(2t-1),&\tfrac12\le t\le1,\end{cases}
\]
它是从 \(x\) 到 \(z\) 的道路；定义**逆道路** \(\alpha^{-1}(t)=\alpha(1-t)\)，以及常值道路 \(e_x(t)=x\)。若两个具有相同端点的道路之间的同伦相对于 \(\{0,1\}\) 固定端点，就称它们**端点固定同伦**。特别地，当 \(\alpha\) 的起点与终点都是 \(x_0\) 时，称其为 \(X\) 中基于 \(x_0\) 的**环路**。
:::

:::prop 命题 1.2.3（道路乘积的同伦性质）
设下列道路的端点相容。则：
1. 若 \(\alpha_0,\alpha_1\) 从 \(x\) 到 \(y\) 端点固定同伦，\(\beta_0,\beta_1\) 从 \(y\) 到 \(z\) 端点固定同伦，则 \(\alpha_0*\beta_0\) 与 \(\alpha_1*\beta_1\) 从 \(x\) 到 \(z\) 端点固定同伦。
2. 结合律：\((\alpha*\beta)*\gamma\simeq \alpha*(\beta*\gamma)\)（端点固定）。
3. 单位律：\(e_x*\alpha\simeq\alpha\)，\(\alpha*e_y\simeq\alpha\)（端点固定）。
4. 逆律：\(\alpha*\alpha^{-1}\simeq e_x\)，\(\alpha^{-1}*\alpha\simeq e_y\)（端点固定）。
:::

事实上，1：设 \(F\) 是 \(\alpha_0\simeq\alpha_1\) 的端点固定同伦，\(G\) 是 \(\beta_0\simeq\beta_1\) 的端点固定同伦，定义
\[
K(t,u)=\begin{cases}F(2t,u),&0\le t\le\tfrac12,\\ G(2t-1,u),&\tfrac12\le t\le1.\end{cases}
\]
在 \(t=\tfrac12\) 处两式都等于 \(y\)，故 \(K\) 连续；易见 \(K(t,0)=(\alpha_0*\beta_0)(t)\)、\(K(t,1)=(\alpha_1*\beta_1)(t)\)，且端点固定。2：两边都按顺序走 \(\alpha,\beta,\gamma\)，只是把 \([0,1]\) 切成三段的断点不同；分段线性地移动断点即得所需同伦。例如以 \((0,\tfrac14,\tfrac12,1)\) 为断点的参数化可用 \(u\in[0,1]\) 线性插值到 \((0,\tfrac12,\tfrac34,1)\) 的断点。3：\(e_x*\alpha\) 走完后不动，将不动段连续地缩短为一点；\(\alpha*e_y\) 同理。4：\(\alpha*\alpha^{-1}\) 先沿 \(\alpha\) 走到 \(y\)，再原路返回；令 \(\sigma(t)=\max(1-|2t-1|,0)\)，则
\[
K(t,u)=\alpha\bigl((1-u)\sigma(t)\bigr)
\]
满足 \(K(t,0)=(\alpha*\alpha^{-1})(t)\)、\(K(t,1)=x\)、\(K(0,u)=K(1,u)=x\)，给出所需求的同伦；\(\alpha^{-1}*\alpha\) 相同。以上只用到 \([0,1]\) 上的连续性，故都是端点固定同伦。

:::def 定义 1.2.4（基本群）
设 \(X\) 是拓扑空间，\(x_0\in X\)。令
\[
\pi_1(X,x_0):=\{\text{基于 }x_0\text{ 的环路}\}/\simeq_{\{0,1\}} .
\]
对两个同伦类 \([\alpha],[\beta]\)，定义
\[
[\alpha]\cdot[\beta]:=[\alpha*\beta],
\]
并取 \([e_{x_0}]\) 为单位元、\([\alpha]^{-1}=[\alpha^{-1}]\)。称 \(\pi_1(X,x_0)\) 为 \(X\) 在基点 \(x_0\) 处的**基本群**（或第一同伦群）。
:::

由命题 1.2.3，上述乘法与逆在等价类上良定义；下面验证群公理。

:::thm 定理 1.2.5（基本群是群）
对任意拓扑空间 \(X\) 与 \(x_0\in X\)，\(\pi_1(X,x_0)\) 在定义 1.2.4 的运算下是一个群。
:::

事实上，结合律、单位律与逆律分别就是命题 1.2.3 的 2、3、4；乘法封闭由环路乘积仍为基于 \(x_0\) 的环路得到。因此 \(\pi_1(X,x_0)\) 是一个群。它一般非交换；当 \(X\) 可缩时，\(\pi_1(X,x_0)\) 是平凡群（见推论 1.2.11）。

:::prop 命题 1.2.6（基点的改变）
设 \(\gamma\) 是从 \(x_0\) 到 \(x_1\) 的道路。则
\[
\gamma_\#:\pi_1(X,x_0)\to\pi_1(X,x_1),\qquad [\alpha]\mapsto[\gamma^{-1}*\alpha*\gamma]
\]
是群同构，其逆为 \((\gamma^{-1})_\#\)。若 \(\gamma,\delta\) 都是从 \(x_0\) 到 \(x_1\) 的道路，令 \(\beta=\gamma^{-1}*\delta\)，则
\[
\delta_\#([\alpha])=[\beta]^{-1}\,\gamma_\#([\alpha])\,[\beta].
\]
因此当 \(\pi_1(X,x_0)\) 交换时，\(\gamma_\#\) 与基点无关；当 \(X\) 道路连通时，不同基点处的基本群彼此同构。
:::

事实上，\(\gamma_\#\) 保持乘积：由结合律与逆律，
\[
\gamma^{-1}*(\alpha*\beta)*\gamma
\simeq (\gamma^{-1}*\alpha*\gamma)*(\gamma^{-1}*\beta*\gamma)
\]
的右边需补充 \((\gamma*\gamma^{-1})\) 段并用单位律化简；形式计算为
\((\gamma^{-1}\alpha\gamma)(\gamma^{-1}\beta\gamma)\simeq\gamma^{-1}\alpha(\gamma\gamma^{-1})\beta\gamma\simeq\gamma^{-1}\alpha\beta\gamma\)。
类似地，\((\gamma^{-1})_\#\circ\gamma_\#=\operatorname{id}\) 与 \(\gamma_\#\circ(\gamma^{-1})_\#=\operatorname{id}\) 由逆律得到，故为同构。共轭公式由 \(\delta\simeq\gamma*\beta\) 与结合律直接展开。最后一句由“同构”与“内自同构不改变同构类型”得到。

:::thm 定理 1.2.7（诱导同态及其函子性）
设 \(f:X\to Y\) 连续，\(f(x_0)=y_0\)。定义
\[
f_*:\pi_1(X,x_0)\to\pi_1(Y,y_0),\qquad f_*([\alpha])=[f\circ\alpha].
\]
则 \(f_*\) 是群同态，并且
\[
(\operatorname{id}_X)_*=\operatorname{id}_{\pi_1(X,x_0)},\qquad (g\circ f)_*=g_*\circ f_*
\]
（在基点相容时）。若 \(f_0\simeq f_1\) 保基点同伦，则 \((f_0)_*=(f_1)_*\)。
:::

事实上，\(f\circ\alpha\) 是 \(Y\) 中基于 \(y_0\) 的环路；若 \(H\) 是 \(\alpha\) 与 \(\alpha'\) 的端点固定同伦，则 \(f\circ H\) 是 \(f\circ\alpha\) 与 \(f\circ\alpha'\) 的端点固定同伦，故 \(f_*\) 良定义。保持乘积由 \(f\circ(\alpha*\beta)=(f\circ\alpha)*(f\circ\beta)\) 得到；保持单位元与逆元由 \(f\circ e_{x_0}=e_{y_0}\) 与 \(f\circ\alpha^{-1}=(f\circ\alpha)^{-1}\) 得到。函子性等式逐点由映射复合的结合律得到；保基点同伦 \(H\) 直接给出 \(f_0\circ\alpha\) 与 \(f_1\circ\alpha\) 的端点固定同伦，故诱导同态相等。

:::def 定义 1.2.8（单连通）
称拓扑空间 \(X\) 是**单连通**的，若 \(X\) 道路连通且存在 \(x_0\in X\) 使 \(\pi_1(X,x_0)\) 为平凡群。由命题 1.2.6，若 \(X\) 道路连通，则一个基点处的平凡性推出所有基点处的平凡性。
:::

:::prop 命题 1.2.9（单连通的路径刻画）
设 \(X\) 道路连通，固定 \(x_0\in X\)。则以下命题等价：
1. \(X\) 单连通；
2. 每一条基于 \(x_0\) 的环路都端点固定零伦于常值环路；
3. \(X\) 中任意两条具有相同端点的道路都端点固定同伦；
4. \(X\) 中每条环路都零伦于常值环路（同伦不必保基点）。
:::

事实上，(1)\(\Leftrightarrow\)(2) 由定义。先用一个标准引理：若基于一点 \(x\) 的环路 \(\omega\) 自由零伦（同伦过程中基点可以移动），则 \(\omega\) 保基点零伦于常值环路。证明是把自由零伦的方形参数与基点轨迹、常值环路拼合，得到边界固定的方形同伦（同伦扩张的初等情形）。

(2)\(\Rightarrow\)(4)：任意环路 \(\alpha\) 从 \(x_1\) 出发，取从 \(x_0\) 到 \(x_1\) 的道路 \(\eta\)，则 \(\eta*\alpha*\eta^{-1}\) 是基于 \(x_0\) 的环路，由 (2) 保基点零伦。将其与 \(\eta^{-1}\) 左乘、\(\eta\) 右乘，利用结合律与 \(\eta^{-1}*\eta\simeq e_{x_1}\)，得 \(\alpha\) 保基点零伦于常值环路，特别自由零伦。

(4)\(\Rightarrow\)(3)：若 \(\alpha,\beta\) 从 \(x\) 到 \(y\)，则 \(\alpha*\beta^{-1}\) 是基于 \(x\) 的环路，由 (4) 自由零伦；由上面的引理它保基点零伦。右乘 \(\beta\) 并用结合律与消去 \(\beta^{-1}*\beta\)，得 \(\alpha\simeq\beta\)（端点固定）。(3)\(\Rightarrow\)(2)：取 \(\beta\) 为常值环路 \(e_{x_0}\) 即可。

:::thm 定理 1.2.10（基本群的同伦不变性）
设 \(f:X\to Y\) 是同伦等价，\(x_0\in X\)。则
\[
f_*:\pi_1(X,x_0)\longrightarrow \pi_1(Y,f(x_0))
\]
是群同构。特别地，同伦等价的空间具有同构的基本群。
:::

事实上，先记录一个一般不保基点的公式：若 \(H:f_0\simeq f_1\) 且 \(f_i(x_0)=y_i\)，令 \(\gamma(t)=H(x_0,t)\)，则
\[
(f_1)_*=\gamma_\#\circ(f_0)_*.
\]
证明与命题 1.2.3 的 4 相同：对环路 \(\alpha\)，\(H(\alpha(s),t)\) 给出边界；等价地，对每个 \(s\)，路径 \(t\mapsto H(\alpha(s),t)\) 把 \(f_0\circ\alpha\) 与 \(f_1\circ\alpha\) 连接起来，沿 \(\gamma\) 移动基点即得公式。现取同伦逆 \(g:Y\to X\)，设 \(H:g\circ f\simeq\operatorname{id}_X\)。令 \(\delta(t)=H(x_0,t)\)，它是从 \(g(f(x_0))=g(y_0)\) 到 \(x_0\) 的道路。由上述公式，
\[
\operatorname{id}_{\pi_1(X,x_0)}=\delta_\#\circ(g\circ f)_*,
\]
故 \((g\circ f)_*\) 是同构，特别地 \(f_*\) 单射。对称地，由 \(f\circ g\simeq\operatorname{id}_Y\) 得 \(g_*\) 单射。为证 \(f_*\) 满射，取 \(\beta\in\pi_1(Y,y_0)\)，令 \(z=g(y_0)=g(f(x_0))\)，则 \(\delta\) 是从 \(z\) 到 \(x_0\) 的道路。置
\[
\alpha=\delta^{-1}*(g_*\beta)*\delta\in\pi_1(X,x_0).
\]
由 \(\operatorname{id}_*= \delta_\#\circ(g\circ f)_*\) 得 \((g\circ f)_*(\alpha)=\delta_\#^{-1}(\alpha)=\delta*\alpha*\delta^{-1}=g_*\beta\)。于是 \(g_*(f_*\alpha)=g_*\beta\)；因 \(g_*\) 单射，\(f_*\alpha=\beta\)。故 \(f_*\) 满射，从而是同构。

:::cor 推论 1.2.11（可缩空间的基本群）
若 \(X\) 可缩（即 \(X\simeq\{\ast\}\)），则对任意 \(x_0\in X\)，\(\pi_1(X,x_0)\) 是平凡群。因此 \(\mathbb R^n\)、\(D^n\) 及任意非空凸集都是单连通的。
:::

事实上，单点空间的基本群是平凡群；由定理 1.2.10，可缩空间的基本群与之同构。

:::ex 例 1.2.12
\(S^1\) 不是单连通的，因而不是可缩的；这一点将在下一节用覆叠严格证明。更一般地，\(S^n\) 对 \(n\ge2\) 单连通，而 \(S^1\) 的基本群为 \(\mathbb Z\)；这些结论在后续章节给出。单连通只排除一维的洞，并不推出空间可缩。
:::

## 1.3 圆周的基本群与二维不动点定理

:::def 定义 1.3.1（单位圆周与指数覆叠）
令
\[
S^1=\{z\in\mathbb C:|z|=1\},\qquad p:\mathbb R\to S^1,\quad p(t)=e^{2\pi i t}.
\]
称 \(p\) 为**指数映射**。对每个 \(z\in S^1\)，存在开弧 \(U\ni z\)，使 \(p^{-1}(U)\) 是互不相交的开区间之并，且 \(p\) 在每个区间上是从该区间到 \(U\) 的同胚。
:::

:::lem 引理 1.3.2（路径提升）
设 \(f:[0,1]\to S^1\) 连续，\(t_0\in p^{-1}(f(0))\)。则存在唯一的连续映射 \(\widetilde f:[0,1]\to\mathbb R\) 使
\[
p\circ\widetilde f=f,\qquad \widetilde f(0)=t_0.
\]
称 \(\widetilde f\) 为 \(f\) 的以 \(t_0\) 为起点的**提升**。
:::

事实上，取 \(S^1\) 的一族开弧 \(U_z\)（\(z\in S^1\)），使 \(p^{-1}(U_z)\) 是互不相交的开区间之并且 \(p\) 在每个区间上为同胚。由 \([0,1]\) 的紧性，存在连续函数 \(f\) 关于覆盖 \(\{f^{-1}(U_z)\}\) 的 Lebesgue 数 \(\delta>0\)：若 \(s,s'\in[0,1]\) 且 \(|s-s'|<\delta\)，则 \(f(s),f(s')\) 同属某个 \(U_z\)。取等分 \(0=s_0<\cdots<s_N=1\)，使每段落在某个 \(U_z\) 中。从 \(\widetilde f(s_0)=t_0\) 出发，在 \(p^{-1}(U_z)\) 的区间中选包含 \(\widetilde f(s_{i-1})\) 的那个区间，并在其上取 \(p\) 的局部逆延拓；逐步得到提升。唯一性：若 \(\widetilde f,\widetilde g\) 都是提升，则集合 \(\{s:\widetilde f(s)=\widetilde g(s)\}\) 包含 \(0\)；又在每点附近 \(p\) 为同胚，故该集合开且闭，从而等于整个 \([0,1]\)。

:::lem 引理 1.3.3（同伦提升）
设 \(H:[0,1]\times[0,1]\to S^1\) 连续，且 \(H_0:[0,1]\to\mathbb R\) 是 \(H(\,\cdot\,,0)\) 的一个提升。则存在唯一的连续映射 \(\widetilde H:[0,1]\times[0,1]\to\mathbb R\) 使
\[
p\circ\widetilde H=H,\qquad \widetilde H(s,0)=H_0(s)\quad(0\le s\le1).
\]
:::

事实上，取 \(S^1\) 的局部弧覆盖，并把正方形 \([0,1]^2\) 等分为小矩形，使每个小矩形在 \(H\) 下的像含于某个这样的弧 \(U\)。先在底边 \(t=0\) 上使用已给提升；再按 \(s\) 方向逐列、按 \(t\) 方向逐行把 \(H\) 的提升延拓到这些矩形上：在每个小矩形内，由引理 1.3.2 的局部单值性唯一确定。相邻矩形在公共边上的两个提升都等于已经构造的那一个，故由唯一性一致，拼起来即得整体提升。唯一性由边界的唯一性逐块推出。

:::prop 命题 1.3.4（绕数）
设 \(\gamma:[0,1]\to S^1\) 是基于 \(1\) 的环路（\(\gamma(0)=\gamma(1)=1\)），取提升 \(\widetilde\gamma\) 使 \(\widetilde\gamma(0)=0\)。则 \(\widetilde\gamma(1)\in\mathbb Z\)；记
\[
\operatorname{wind}(\gamma):=\widetilde\gamma(1).
\]
则 \(\operatorname{wind}\) 只依赖 \(\gamma\) 的端点固定同伦类，且满足
\[
\operatorname{wind}(\gamma_1*\gamma_2)=\operatorname{wind}(\gamma_1)+\operatorname{wind}(\gamma_2),\qquad
\operatorname{wind}(\gamma^{-1})=-\operatorname{wind}(\gamma).
\]
:::

事实上，因 \(\gamma(1)=\gamma(0)=1\)，故 \(e^{2\pi i\widetilde\gamma(1)}=1\)，即 \(\widetilde\gamma(1)\in\mathbb Z\)。若 \(H\) 是端点固定同伦，则引理 1.3.3 给出提升 \(\widetilde H\)，使 \(t\mapsto\widetilde H(0,t)\) 是常数 \(0\) 的提升、从而恒为 \(0\)；而 \(t\mapsto\widetilde H(1,t)\) 是环路 \(\gamma(1)=1\) 的提升，其起点为 \(\widetilde H(1,0)=\widetilde\gamma_0(1)\)，故终点也为 \(\widetilde\gamma_0(1)\)。这同时说明 \(\widetilde\gamma_1(1)=\widetilde\gamma_0(1)\)，即绕数在同伦下不变。若环路 \(\gamma_2\) 从 \(0\) 的提升是 \(\widetilde\gamma_2\)，则 \(\gamma_1*\gamma_2\) 的提升在第二段从 \(\widetilde\gamma_1(1)\) 出发，把 \(\widetilde\gamma_2\) 加上常数 \(\widetilde\gamma_1(1)\) 即得，于是绕数相加。逆环路的提升为 \(\widetilde\gamma(1)-\widetilde\gamma(t)\)，绕数为负数。

:::thm 定理 1.3.5（圆周的基本群）
取基点 \(x_0=1\in S^1\)。映射
\[
\Phi:\pi_1(S^1,1)\to\mathbb Z,\qquad [\gamma]\mapsto\operatorname{wind}(\gamma)
\]
是群同构，故 \(\pi_1(S^1,1)\cong\mathbb Z\)。
:::

事实上，命题 1.3.4 说明 \(\Phi\) 良定义，并且是群同态。满射：对 \(n\in\mathbb Z\)，\(\gamma_n(t)=e^{2\pi i n t}\) 的提升为 \(t\mapsto nt\)，故 \(\operatorname{wind}(\gamma_n)=n\)。单射：若 \(\operatorname{wind}(\gamma)=0\)，取提升 \(\widetilde\gamma\)，则 \(\widetilde\gamma(0)=\widetilde\gamma(1)=0\)，故 \(\widetilde\gamma\) 是 \(\mathbb R\) 中的回路；令
\[
K(s,t)=(1-t)\widetilde\gamma(s),
\]
则 \(K\) 是从 \(\widetilde\gamma\) 到常值道路 \(0\) 的端点固定同伦（因 \(\widetilde\gamma(0)=\widetilde\gamma(1)=0\)），于是 \(p\circ K\) 是 \(\gamma\) 到常值环路 \(1\) 的端点固定同伦。故 \([\gamma]=1\)。因此 \(\Phi\) 是双射同态，从而是同构。

:::cor 推论 1.3.6
\(S^1\) 不是单连通的，也不是可缩的：恒等环路 \(t\mapsto e^{2\pi i t}\) 的绕数为 \(1\)，故不零伦。
:::

事实上，若 \(S^1\) 可缩，则由推论 1.2.11 其基本群平凡，与定理 1.3.5 矛盾。

:::thm 定理 1.3.7（二维 Brouwer 不动点定理）
每个连续映射 \(f:D^2\to D^2\) 都有不动点：存在 \(x\in D^2\) 使 \(f(x)=x\)。等价地，不存在连续收缩 \(r:D^2\to S^1\)。
:::

事实上，先设存在收缩 \(r:D^2\to S^1\)。包含映射 \(i:S^1\hookrightarrow D^2\) 满足 \(r\circ i=\operatorname{id}_{S^1}\)。由函数性 \(r_*\circ i_*=\operatorname{id}_{\mathbb Z}\)，故 \(i_*:\mathbb Z\to\pi_1(D^2)\) 必须单射。但 \(D^2\) 可缩，由推论 1.2.11 有 \(\pi_1(D^2)=0\)，而 \(\pi_1(S^1)\cong\mathbb Z\)，矛盾。故不存在收缩。现设 \(f\) 无不动点。对 \(x\in D^2\)，向量 \(x-f(x)\neq0\)；从 \(f(x)\) 出发沿 \(x-f(x)\) 方向的射线交 \(S^1\) 于唯一的前向交点 \(r(x)\)。它由
\[
r(x)=f(x)+\lambda(x)(x-f(x)),\qquad
\lambda(x)=\frac{-\langle f(x),x-f(x)\rangle+\sqrt{\langle f(x),x-f(x)\rangle^2+(1-|f(x)|^2)|x-f(x)|^2}}{|x-f(x)|^2}
\]
给出，其中 \(\lambda(x)\ge0\)。该公式连续（分母不为零），且 \(r(x)\in S^1\)；当 \(x\in S^1\) 时 \(r(x)=x\)，故 \(r\) 是收缩，矛盾。于是 \(f\) 有不动点。

:::ex 例 1.3.8（映射次数）
对整数 \(n\ge1\)，映射 \(f_n:S^1\to S^1\)，\(f_n(z)=z^n\) 把恒等环路变为 \(t\mapsto e^{2\pi i n t}\)，其绕数为 \(n\)；因此 \((f_n)_*:\pi_1(S^1)\to\pi_1(S^1)\) 是乘以 \(n\) 的自同态。若用加法记号 \(\pi_1(S^1)\cong\mathbb Z\)，这就是 \(\times n\)。
:::

:::rem 注 1.3.9（一般覆叠的预告）
定理 1.3.5 的证明只用了指数映射的局部同胚性与提升的唯一性。把这两条性质抽象化，就得到下一章的覆叠空间理论：路径提升与同伦提升对任意覆叠成立；当总空间 \(E\) 单连通时，甲板变换群将同构于底空间的基本群。届时 \(\pi_1(S^1)\cong\mathbb Z\)、\(\pi_1(T^2)\cong\mathbb Z^2\) 与 \(\pi_1(\mathbb{RP}^n)\cong\mathbb Z/2\)（\(n\ge2\)）都将由同一原理得到。
:::

## 本章要点

- 同伦是映射之间的等价关系，同伦等价是空间之间的等价关系；可缩空间与单点同伦等价。形变收缩核与原空间同伦等价。
- 道路的端点固定同伦类在乘积 \(*\) 下组成基本群 \(\pi_1(X,x_0)\)；基点变换 \(\gamma_\#\) 是同构，差一个内自同构。连续映射诱导同态 \(f_*\)；同伦等价诱导同构，保基点同伦的映射诱导相同同态。
- 单连通等价于道路连通且每条环路可缩；\(\mathbb R^n,D^n\) 与凸集单连通。
- 指数映射 \(p(t)=e^{2\pi it}\) 的路径提升与同伦提升给出绕数 \(\operatorname{wind}:\pi_1(S^1)\to\mathbb Z\)，它是同构；恒等环路的绕数为 \(1\)，故 \(S^1\) 不单连通、不可缩。
- 若 \(D^2\) 可收缩到 \(S^1\)，则基本群给出矛盾；由此用射线构造证明二维 Brouwer 不动点定理。
