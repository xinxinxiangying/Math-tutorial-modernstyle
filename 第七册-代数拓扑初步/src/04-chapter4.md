# 第 4 章　单纯复形与单纯同调

> 基本群用环路记录一维信息，但一般非交换，也不便直接推广到高维。本章把有限单纯复形的单形形式地生成自由阿贝尔群，以边缘算子联系相邻维数，得到各维同调群。边缘算子的平方为零，使“闭链模边缘”有意义；同伦不变性与 Mayer–Vietoris 序列则是计算的基本工具。

## 4.1 单纯复形及其几何实现

:::def 定义 4.1.1（抽象单纯复形）
设 \(V\) 为有限集。\(V\) 的一族非空有限子集 \(K\) 若满足：\(\sigma\in K\) 且 \(\varnothing\neq\tau\subseteq\sigma\) 时必有 \(\tau\in K\)，则称 \(K\) 为顶点集 \(V\) 上的**抽象单纯复形**。\(K\) 中的元素称为**单形**，\(\sigma\) 的维数为 \(|\sigma|-1\)；\(V\) 中的元素称为顶点。\(K\) 的维数是其中单形的最大维数。若 \(\tau\in K\) 且 \(\tau\subseteq\sigma\)，称 \(\tau\) 是 \(\sigma\) 的**面**；一维单形也称边。
:::

:::def 定义 4.1.2（几何实现）
设 \(K\) 是有限抽象单纯复形，顶点集为 \(V\)。在 \(\mathbb R^V\) 中取标准基 \(\{e_v:v\in V\}\)，对 \(\sigma\in K\) 令
\[
|\sigma|=\Bigl\{\sum_{v\in\sigma}t_ve_v:\ t_v\ge0,\ \sum_{v\in\sigma}t_v=1\Bigr\}.
\]
定义
\[
|K|=\bigcup_{\sigma\in K}|\sigma|\subseteq\mathbb R^V
\]
并赋予子空间拓扑，称 \(|K|\) 为 \(K\) 的**几何实现**。每个 \(|\sigma|\) 称为一个闭单形；其顶点为各 \(e_v\)。
:::

:::ex 例 4.1.3
（i）设 \(\Delta^n\) 为由 \(n+1\) 个顶点的全部非空子集组成的单纯复形，则 \(|\Delta^n|\) 是 \(n\) 维标准单形；仍记作 \(\Delta^n\)。标准 \(n\)-单形的边界 \(\partial\Delta^n\) 是全体真面组成的子复形，\(|\partial\Delta^{n+1}|\cong S^n\)：它是 \(n\)-球面的一个三角剖分。（ii）有限离散点集是 \(0\) 维单纯复形；它的几何实现就是有限离散空间。（iii）一维单纯复形的几何实现是有限图；反之每个有限图都可细分为这样的复形。（iv）\(n\) 维环面、实射影平面与克莱因瓶都可三角剖分，因而可以用有限单纯复形的同调来计算；第 5 章将用 Mayer–Vietoris 序列具体计算。
:::

:::def 定义 4.1.4（三角剖分与多面体）
若拓扑空间 \(X\) 同胚于某个有限单纯复形 \(K\) 的几何实现，则称 \(X\) 是（有限）**多面体**，\(K\) 称为 \(X\) 的一个**三角剖分**。本书也称 \(|K|\) 为 \(K\) 的多面体。
:::

:::def 定义 4.1.5（子复形、骨架与单纯映射）
设 \(K\) 为单纯复形。若 \(L\subseteq K\) 本身是单纯复形，称 \(L\) 为 \(K\) 的**子复形**。集合
\[
K^{(n)}:=\{\sigma\in K:\dim\sigma\le n\}
\]
是子复形，称为 \(K\) 的 \(n\)-骨架。设 \(K,L\) 为单纯复形；映射 \(f_0:V(K)\to V(L)\) 称为**单纯映射**，若对每个 \(\sigma\in K\)，集合 \(f_0(\sigma)\) 是 \(L\) 中的单形（允许不同的顶点映到同一点）。此时把 \(f_0\) 简记为 \(f:K\to L\)。
:::

:::prop 命题 4.1.6（单纯映射的几何实现）
设 \(f:K\to L\) 是单纯映射。则存在唯一的连续映射 \(|f|:|K|\to|L|\) 在每个单形 \(|\sigma|\) 上为仿射映射，并把顶点 \(e_v\) 送到 \(e_{f(v)}\)。且 \(|gf|=|g|\circ|f|\)，\(|\operatorname{id}_K|=\operatorname{id}_{|K|}\)。
:::

事实上，对 \(\sigma=\{v_0,\dots,v_n\}\in K\)，\(f(\sigma)\) 是 \(L\) 的单形；在 \(|\sigma|\) 上按重心坐标定义 \(|f|(\sum t_ie_{v_i})=\sum t_ie_{f(v_i)}\)。若 \(f\) 在 \(\sigma\) 上不是单射，该公式仍是良定义的，只是落在维数更低的单形上。不同单形上的定义在公共面上一致；有限闭覆盖的粘贴引理给出连续性。唯一性由 \(|f|\) 在顶点上的值及仿射性得到；复合与恒等的等式逐单形验证。

## 4.2 链群、边缘算子与同调群

:::def 定义 4.2.1（有向单形与链群）
设 \(\sigma=\{v_0,\dots,v_n\}\in K\)。顶点的一个排列 \((v_0,\dots,v_n)\) 连同符号称为 \(\sigma\) 的一个**定向**，记作 \([v_0,\dots,v_n]\)；两个排列相差偶置换时视为同一个有向单形，相差奇置换时视为相反。若排列中有重复顶点，约定 \([v_0,\dots,v_n]=0\)。对 \(n\ge0\)，令 \(C_n(K)\) 为由全部有向 \(n\)-单形生成的自由阿贝尔群，称为 \(K\) 的 **\(n\)-维链群**；并约定 \(C_n(K)=0\)（\(n<0\)）。有向单形与其反向差一个负号，故每个无向单形在 \(C_n(K)\) 中给出两个互反的基元。
:::

:::def 定义 4.2.2（边缘算子）
对 \(n\ge1\) 与有向单形 \([v_0,\dots,v_n]\)，定义
\[
\partial_n[v_0,\dots,v_n]=\sum_{i=0}^{n}(-1)^i[v_0,\dots,\widehat v_i,\dots,v_n],
\]
其中 \(\widehat v_i\) 表示删去该顶点；并令 \(\partial_0=0\)。把 \(\partial_n\) 线性延拓为 \(C_n(K)\to C_{n-1}(K)\)，称为**边缘算子**。
:::

:::lem 引理 4.2.3（边缘算子的平方为零）
对一切 \(n\ge1\)，\(\partial_{n-1}\circ\partial_n=0\)。
:::

事实上，对 \([v_0,\dots,v_n]\) 连续使用两次边缘算子，所得 \((n-2)\)-单形可按删去的两个顶点 \(v_i,v_j\)（\(i<j\)）分类。固定 \(i<j\)，先删 \(v_i\) 再删 \(v_j\) 的系数为 \((-1)^i(-1)^{j-1}\)，先删 \(v_j\) 再删 \(v_i\) 的系数为 \((-1)^j(-1)^i\)；两者互为相反数，相加为 \(0\)。故 \(\partial^2=0\)。

:::def 定义 4.2.4（闭链、边缘与同调群）
设 \(K\) 为单纯复形。称 \(z\in C_n(K)\) 为**闭链**，若 \(\partial_nz=0\)；称 \(b\in C_n(K)\) 为**边缘**，若存在 \(c\in C_{n+1}(K)\) 使 \(b=\partial_{n+1}c\)。由 \(\partial^2=0\)，边缘包含于闭链。定义
\[
Z_n(K):=\ker\partial_n,\qquad B_n(K):=\operatorname{im}\partial_{n+1},\qquad
H_n(K):=Z_n(K)/B_n(K),
\]
称为 \(K\) 的 **\(n\)-维同调群**（整系数）。若 \(n>\dim K\)，则 \(H_n(K)=0\)。闭链在 \(H_n(K)\) 中的类记作 \([z]\)。
:::

:::def 定义 4.2.5（约化同调）
设 \(K\neq\varnothing\)。定义增广映射
\[
\varepsilon:C_0(K)\to\mathbb Z,\qquad \varepsilon\Bigl(\sum_v a_vv\Bigr)=\sum_v a_v.
\]
它满足 \(\varepsilon\circ\partial_1=0\)，故 \(\operatorname{im}\partial_1\subseteq\ker\varepsilon\)。定义约化链群
\[
\widetilde C_n(K)=\begin{cases}C_n(K),&n>0,\\ \ker\varepsilon,&n=0,\end{cases}
\]
及**约化同调群** \(\widetilde H_n(K)=H_n(\widetilde C_\bullet(K))\)。于是 \(\widetilde H_n(K)=H_n(K)\)（\(n>0\)），且由 \(C_0(K)=\ker\varepsilon\oplus\mathbb Zv\)（\(v\) 为任一顶点）得 \(H_0(K)\cong\widetilde H_0(K)\oplus\mathbb Z\)。
:::

:::def 定义 4.2.6（链复形与链映射）
一个**链复形**是一列阿贝尔群与同态
\[
\cdots\to C_{n+1}\xrightarrow{d_{n+1}}C_n\xrightarrow{d_n}C_{n-1}\to\cdots
\]
满足 \(d_nd_{n+1}=0\)；此时可同样定义 \(H_n(C)=\ker d_n/\operatorname{im}d_{n+1}\)。设 \(C,D\) 为链复形，链映射是一族同态 \(f_n:C_n\to D_n\) 使 \(d^D_nf_n=f_{n-1}d^C_n\) 对一切 \(n\) 成立。此时 \(f_n\) 把闭链送到闭链、边缘送到边缘，故诱导同态
\[
f_*:H_n(C)\to H_n(D),\qquad [z]\mapsto[f_n(z)].
\]
:::

:::prop 命题 4.2.7（诱导同态的函子性）
链映射诱导的同调同态满足 \((g\circ f)_*=g_*\circ f_*\) 与 \((\operatorname{id})_*=\operatorname{id}\)。
:::

事实上，\(f_n\) 与边缘算子交换，故 \([z]\) 的像的类与代表元的选取无关；复合与恒等逐链验证。

:::def 定义 4.2.8（单纯映射诱导的链映射）
设 \(f:K\to L\) 为单纯映射。定义 \(f_\#:C_n(K)\to C_n(L)\) 为
\[
f_\#[v_0,\dots,v_n]=[f(v_0),\dots,f(v_n)],
\]
若右边的顶点有重复则取 \(0\)。定义 \(f_*:H_n(K)\to H_n(L)\) 为 \(f_\#\) 诱导的同调同态。直接展开边缘算子可见 \(f_\#\partial=\partial f_\#\)，故 \(f_\#\) 是链映射；由命题 4.2.7，\((gf)_*=g_*\circ f_*\)、\((\operatorname{id})_*=\operatorname{id}\)。
:::

:::thm 定理 4.2.9（同伦不变性）
设 \(K,L\) 为有限单纯复形。
1. 若单纯映射 \(f,g:K\to L\) 的几何实现同伦，则 \(f_*=g_*:H_n(K)\to H_n(L)\) 对一切 \(n\) 成立。
2. 更一般地，连续映射 \(f:|K|\to|L|\) 通过单纯逼近诱导同调同态 \(f_*:H_n(K)\to H_n(L)\)；同伦的连续映射诱导相同的同态。因此同伦等价的有限多面体具有同构的同调群。
:::

事实上，1 的证明使用标准的棱柱算子：取同伦 \(H:|K|\times I\to|L|\)，把乘积作充分细的单纯剖分，使 \(H\) 在每个小棱柱上由单纯映射给出；对每个 \(n\)-单形定义 \(P([v_0,\dots,v_n])\) 为若干小棱柱的带符号的和，可得链同伦
\[
\partial P+P\partial=f_\#-g_\#,
\]
故两者在闭链上相差一个边缘，诱导相同的同调同态。2 用单纯逼近定理：对连续映射与同伦，把定义域作足够多次重心重分后，可用单纯映射逼近，并且相邻的逼近之间由棱柱算子联系；再验证所得同调同态与逼近的选取无关。完整证明属于标准的单纯逼近理论，超出本章范围，此处只述证明思路。第 5 章将用 2 于球面的收缩论证与带子、柱面的同调；其显式计算本身另行给出。

## 4.3 零维同调、图的一维同调与 Hurewicz 定理

:::thm 定理 4.3.1（零维同调）
设 \(K\) 为非空有限单纯复形，其几何实现有 \(c\) 个连通分支（有限多面体局部道路连通，故连通分支即道路连通分支）。则
\[
H_0(K)\cong\mathbb Z^c,\qquad \widetilde H_0(K)\cong\mathbb Z^{c-1}.
\]
:::

事实上，\(\partial_1[u,v]=v-u\)。故 \(H_0(K)=C_0(K)/\operatorname{im}\partial_1\) 由顶点生成，并且同一连通分支中的两个顶点 \(u,v\) 沿一条边路相连，沿路相加得到 \(v-u\in\operatorname{im}\partial_1\)，故它们的类相等。不同分支之间没有边缘联系，故各分支独立贡献一个 \(\mathbb Z\)。把每个分支中所有顶点等同于一个生成元即得 \(H_0(K)\cong\mathbb Z^c\)；约化版本由 \(\widetilde H_0(K)\oplus\mathbb Z\cong H_0(K)\) 或增广映射的核直接得到。

:::thm 定理 4.3.2（图的一维同调）
设 \(\Gamma\) 是有限连通图（一维单纯复形），顶点数为 \(V\)，边数为 \(E\)。则
\[
H_1(\Gamma)\cong\mathbb Z^{E-V+1}.
\]
:::

事实上，\(C_2(\Gamma)=0\)，故 \(H_1(\Gamma)=\ker\partial_1\)。由 \(\partial_1[u,v]=v-u\)，像 \(\operatorname{im}\partial_1\) 由各条边的端点差生成。取极大树 \(T\)，其 \(V-1\) 条边的端点差线性无关（否则会出现非平凡的有向圈上的系数关系，从而有圈），且张成全部顶点差：任意边的两个端点由树中唯一的道路连接，该边之差是树上边之差的和。故 \(\operatorname{rank}\operatorname{im}\partial_1=V-1\)。于是
\[
\operatorname{rank}H_1(\Gamma)=\dim C_1-\operatorname{rank}\partial_1=E-(V-1)=E-V+1.
\]
又 \(H_1(\Gamma)=\ker\partial_1\) 是自由阿贝尔群（作为自由群的子群），故 \(H_1(\Gamma)\cong\mathbb Z^{E-V+1}\)。

:::ex 例 4.3.3
\(S^1=\partial\Delta^2\) 是一维连通复形，\(V=E=3\)，故 \(H_1(S^1)\cong\mathbb Z\)；\(H_0(S^1)\cong\mathbb Z\)。更一般地，\(r\) 个圆周的楔和的 \(1\)-骨架有一个顶点与 \(r\) 条边，故 \(H_1(\vee_r S^1)\cong\mathbb Z^r\)。树（\(E=V-1\)）的一维同调为 \(0\)。
:::

:::thm 定理 4.3.4（低维 Hurewicz 定理）
设 \(K\) 是连通有限单纯复形，\(x_0\in|K|\)。则存在自然同构
\[
H_1(K)\cong \pi_1(|K|,x_0)^{\mathrm{ab}}:=\pi_1(|K|,x_0)/[\pi_1,\pi_1].
\]
:::

事实上，证明思路如下：对环路 \(\gamma\) 作充分细分后，把它看成一条由边组成的闭链，并令 \(\Phi([\gamma])=[\gamma]\in H_1(K)\)。同伦的正方形可细分为二维链，说明 \(\Phi\) 与同伦类无关；又 \(\Phi\) 是群同态，故交换子群落在核中，从而下降为 \(\pi_1^{\mathrm{ab}}\to H_1(K)\)。满射性：任意一条闭链可看成一族有向闭边路之并；在连通空间中用道路把各闭边路的基点接到 \(x_0\)，即得一个环路，其在 \(H_1\) 中的类等于原闭链。单射性：若一个环路在 \(H_1(K)\) 中为零，则它是一族二维边缘之和；这些边缘对应的关系可逐步把环路分解为交换子，故其交换化类为零。完整的论证只需对链作有限次的“添加道路、交换端点”操作；本书只述此思路。后文不使用该定理；它说明第 3 章的非交换不变量在阿贝尔化后正好回到一维同调。

:::rem 注 4.3.5
同调是阿贝尔不变量，因此不能区分具有同构阿贝尔化的不同基本群。例如 \(F_2\) 的交换化是 \(\mathbb Z^2\)，与 \(\pi_1(T^2)\) 相同，但 \(F_2\) 与 \(\mathbb Z^2\) 不同构。另一方面，Hurewicz 定理说明一维同调确实是基本群的交换化；高维同调则不再由基本群决定。
:::

## 4.4 正合列与 Mayer–Vietoris 序列

:::lem 引理 4.4.1（短正合列的长正合列）
设
\[
0\to C'_\bullet\xrightarrow{i}C_\bullet\xrightarrow{p}C''_\bullet\to0
\]
是链复形的短正合列。则存在连接同态 \(\delta_n:H_n(C'')\to H_{n-1}(C')\)，使
\[
\cdots\to H_n(C')\xrightarrow{i_*}H_n(C)\xrightarrow{p_*}H_n(C'')\xrightarrow{\delta_n}H_{n-1}(C')\to\cdots
\]
正合。
:::

事实上，定义 \(\delta_n\) 如下：取 \(z\in Z_n(C'')\)，由 \(p\) 满射取 \(c\in C_n\) 使 \(p(c)=z\)。因 \(p(\partial c)=\partial z=0\)，有唯一的 \(b\in C_{n-1}'\) 使 \(i(b)=\partial c\)；又 \(i(\partial b)=\partial^2c=0\)，故 \(\partial b=0\)。令 \(\delta_n[z]=[b]\)。若 \(z\) 换成相差一个边缘的代表，或 \(c\) 换成另一个提升，则 \(b\) 只相差一个边缘；故 \(\delta_n\) 良定义。正合性逐项作交换图追踪：
\[
\ker p_*=\operatorname{im}i_*,\qquad \ker\delta_n=\operatorname{im}p_*,\qquad
\ker i_*=\operatorname{im}\delta_n
\]
（指标按上述长正合列理解）；这些等式均由上述提升构造直接验证。

:::thm 定理 4.4.2（Mayer–Vietoris 序列）
设 \(K\) 为有限单纯复形，\(K_1,K_2\subseteq K\) 为子复形，\(K=K_1\cup K_2\)，且 \(K_0=K_1\cap K_2\neq\varnothing\)。则存在长正合列
\[
\cdots\to\widetilde H_n(K_0)\xrightarrow{\alpha_n}\widetilde H_n(K_1)\oplus\widetilde H_n(K_2)\xrightarrow{\beta_n}\widetilde H_n(K)\xrightarrow{\delta_n}\widetilde H_{n-1}(K_0)\xrightarrow{\alpha_{n-1}}\cdots,
\]
其中 \(\alpha_n([z])=([z],-[z])\)（两个分量分别经包含 \(K_0\subseteq K_1\)、\(K_0\subseteq K_2\) 诱导），\(\beta_n([u],[v])=[u]+[v]\)（经包含 \(K_1,K_2\subseteq K\) 后相加）。若使用非约化同调，同样的序列对一切 \(n\ge0\) 成立（约定 \(H_{-1}=0\)）。
:::

事实上，有链群的短正合列
\[
0\to \widetilde C_\bullet(K_0)\xrightarrow{\,c\mapsto(c,-c)\,}
\widetilde C_\bullet(K_1)\oplus\widetilde C_\bullet(K_2)\xrightarrow{\,(u,v)\mapsto u+v\,}\widetilde C_\bullet(K)\to0.
\]
在次数 \(n>0\) 时这是显然的；在次数 \(0\)，约化链群为增广映射的核，而 \(K_0\neq\varnothing\) 保证每个约化链都可分成两个约化链之和（取 \(K_0\) 的一个顶点调整增广值）。每个单形属于 \(K_1\) 或 \(K_2\)，故第二个映射满射；若 \(u+v=0\)，则 \(u=-v\)，其支集同时在 \(K_1\) 与 \(K_2\) 中，故 \(u\in\widetilde C_\bullet(K_0)\)。因此上述序列正合。对它应用引理 4.4.1 即得结论；\(\alpha_n,\beta_n\) 的符号约定直接来自上述包含映射。非约化版本在次数 \(0\) 改用 \(C_\bullet\)、并约定 \(H_{-1}=0\)。

:::lem 引理 4.4.3（锥的同调）
设 \(K\) 是有限单纯复形，\(vK\) 是加入一个新顶点 \(v\) 后以 \(v\) 为锥顶的锥：其单形为 \(K\) 的单形以及 \(\{v\}\cup\sigma\)（\(\sigma\in K\)，含 \(\sigma=\varnothing\)）。则
\[
\widetilde H_i(vK)=0\qquad(\text{对一切 }i).
\]
:::

事实上，定义链同伦 \(h:\widetilde C_i(vK)\to\widetilde C_{i+1}(vK)\)：若单形 \(\sigma\) 不含 \(v\)，令 \(h(\sigma)=[v,\sigma]\)（即把 \(v\) 放在最前面）；若 \(\sigma\) 含 \(v\)，令 \(h(\sigma)=0\)。对不含 \(v\) 的 \(\sigma=[v_0,\dots,v_i]\)，展开得
\[
\partial h(\sigma)+h\partial(\sigma)=\sigma;
\]
对含 \(v\) 的 \(\sigma=[v,w_0,\dots,w_{i-1}]\)（必要时反转定向，可设 \(v\) 在首位），\(\partial h(\sigma)=0\) 而 \(h\partial(\sigma)=h([w_0,\dots,w_{i-1}]+\text{含 }v\text{的项})=\sigma\)。故在次数 \(>0\) 上 \(\partial h+h\partial=\operatorname{id}\)。次数 \(0\) 时，对顶点 \(w\neq v\)，\(\partial h(w)=\partial[v,w]=w-v\)；对约化 \(0\)-链执行此式得到它自身，故在约化链上同样有 \(\operatorname{id}=\partial h+h\partial\)。于是每个闭链都是边缘，\(\widetilde H_i(vK)=0\)。

:::thm 定理 4.4.4（球面的同调）
设 \(n\ge0\)。则
\[
\widetilde H_i(S^n)\cong\begin{cases}\mathbb Z,&i=n,\\0,&i\neq n.\end{cases}
\]
等价地，\(H_0(S^n)\cong\mathbb Z\)（\(n\ge1\)），\(H_n(S^n)\cong\mathbb Z\)（\(n\ge1\)），且其余同调群为 \(0\)；\(S^0\) 的 \(H_0\cong\mathbb Z^2\)。这里把 \(S^n\) 取为 \(|\partial\Delta^{n+1}|\)（与单位球面同胚）。
:::

事实上，对 \(n=0\)，\(S^0=\partial\Delta^1\) 是两个点，故 \(\widetilde H_0(S^0)\cong\mathbb Z\)，其余为零。设 \(n\ge1\)，并令 \(S^n=\partial\Delta^{n+1}\)。取 \(\Delta^{n+1}\) 的一个 \(n\)-维面 \(\tau=[v_0,\dots,v_n]\)，令 \(v=v_{n+1}\)。令 \(K_1=\tau\)（一个 \(n\)-单形），\(K_2\) 为以 \(v\) 为锥顶、以 \(\partial\tau\cong S^{n-1}\) 为底的锥。则
\[
K_1\cup K_2=\partial\Delta^{n+1}=S^n,\qquad K_0=K_1\cap K_2=\partial\tau\cong S^{n-1}.
\]
由锥引理，\(K_1,K_2\) 的约化同调全为零。把它代入 Mayer–Vietoris 序列，得
\[
\widetilde H_i(S^n)\cong\widetilde H_{i-1}(S^{n-1})\qquad(i\ge1).
\]
对 \(n\) 归纳即得结论；\(i=0\) 时 \(S^n\) 连通，约化同调为零。基始情形 \(n=0\) 已证。顺便得到，若把 \(S^n\) 取为单位球面，结果相同，因为两者同胚。由锥引理还可直接得到：单形 \(\Delta^m\) 的约化同调全为零。

:::cor 推论 4.4.5（单形的同调）
对每个 \(m\ge0\)，\(\widetilde H_i(\Delta^m)=0\) 对一切 \(i\) 成立。特别地，\(H_0(\Delta^m)\cong\mathbb Z\)，\(H_i(\Delta^m)=0\)（\(i>0\)）。
:::

事实上，\(\Delta^m\) 是它自己的锥（取任一顶点为锥顶，底面为其余顶点张成的单形）；由引理 4.4.3 即得。

:::ex 例 4.4.6（楔和的同调）
若 \(K=K_1\cup K_2\) 且 \(K_0=K_1\cap K_2\) 可缩，则由 Mayer–Vietoris 序列与 \(\widetilde H_i(K_0)=0\) 得
\[
\widetilde H_i(K)\cong\widetilde H_i(K_1)\oplus\widetilde H_i(K_2).
\]
特别地，对 \(n\ge2\)，把 \(S^n\) 与 \(S^1\) 在一点处粘合，得到
\[
\widetilde H_i(S^1\vee S^n)\cong\begin{cases}\mathbb Z,&i=1\text{ 或 }i=n,\\0,&\text{其他 }i.\end{cases}
\]
这里 \(K_0\) 是一个点，\(\widetilde H_i(K_0)=0\) 对一切 \(i\) 成立（包括 \(i=0\)，因为 \(\widetilde H_0(\text{点})=0\)）。
:::

## 本章要点

- 有限抽象单纯复形 \(K\) 有几何实现 \(|K|\)；单纯映射诱导连续映射及链映射。
- \(C_n(K)\) 以有向 \(n\)-单形为自由生成元；边缘算子 \(\partial_n[v_0,\dots,v_n]=\sum(-1)^i[v_0,\dots,\widehat v_i,\dots,v_n]\) 满足 \(\partial^2=0\)。\(H_n(K)=\ker\partial_n/\operatorname{im}\partial_{n+1}\) 是有限生成阿贝尔群。
- 同调对同伦不变；低维 Hurewicz 定理 \(H_1(K)\cong\pi_1(|K|)^{\mathrm{ab}}\) 把一维同调与基本群联系起来。
- \(H_0(K)\cong\mathbb Z^{\#\text{连通分支}}\)；连通图的一维同调是自由群 \(\mathbb Z^{E-V+1}\)；\(\widetilde H_i(S^n)\cong\mathbb Z\) 当且仅当 \(i=n\)。
- 短正合列给出连接同态与长正合列；Mayer–Vietoris 序列
  \[
  \cdots\to\widetilde H_n(K_0)\to\widetilde H_n(K_1)\oplus\widetilde H_n(K_2)\to\widetilde H_n(K)\to\widetilde H_{n-1}(K_0)\to\cdots
  \]
  是计算球面与楔和同调的基本工具；锥的约化同调全为零。
