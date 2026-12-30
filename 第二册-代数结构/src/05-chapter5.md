# 第 5 章　张量积初步

> 线性映射是一元的；双线性映射同时依赖两个变元。张量积把“双线性”化为“线性”：存在一个对象 \(M\otimes_RN\) 与双线性映射 \(\otimes:M\times N\to M\otimes_RN\)，使所有双线性映射都唯一地穿过它。本章构造张量积并证明其泛性质，再给出基本恒等式、函子性与向量空间张量积的维数公式。

除非特别声明，本章的环 \(R\) 是交换环，模是 \(R\)-模；此时左、右模不作区分。记号 \(\bigoplus_{i\in I}M_i\) 表示模族的外直和，即积 \(\prod_iM_i\) 中仅有限多个分量非零的元素组成的子模；有限情形即为有限直积。

## 5.1 双线性映射

:::def 定义 5.1.1（双线性映射）
设 \(M,N,P\) 是 \(R\)-模。映射 \(b:M\times N\to P\) 称为 **\(R\)-双线性**，若它分别对两个变元是 \(R\)-线性的：对一切 \(m,m'\in M\)，\(n,n'\in N\)，\(r\in R\)，
\[
b(m+m',n)=b(m,n)+b(m',n),\qquad b(rm,n)=r\,b(m,n),
\]
\[
b(m,n+n')=b(m,n)+b(m,n'),\qquad b(m,rn)=r\,b(m,n).
\]
记 \(\operatorname{Bil}_R(M,N;P)\) 为全体这样的双线性映射组成的集合（它在逐点加法和标量乘法下是 \(R\)-模）。
:::

由定义立即得到 \(b(0,n)=b(m,0)=0\)：例如 \(b(0,n)=b(0\cdot0,n)=0\cdot b(0,n)=0\)。双线性映射的例子包括：交换环的乘法映射 \(R\times R\to R\)；向量空间上的内积；矩阵乘法 \(\operatorname{Hom}_R(V,W)\times V\to W\)，\((T,v)\mapsto T(v)\)；以及任意线性映射与标量乘法的复合。

一个直接的目标是：把 \(\operatorname{Bil}_R(M,N;P)\) 与线性映射的空间 \(\operatorname{Hom}_R(M\otimes_RN,P)\) 建立自然同构。下面的自由构造同时给出对象与同构。

## 5.2 张量积的构造与泛性质

:::def 定义 5.2.1（张量积）
设 \(M,N\) 是 \(R\)-模。令 \(F:=R^{(M\times N)}\) 为以集合 \(M\times N\) 为指标集的自由 \(R\)-模，其标准基记为 \([m,n]\)（\(m\in M,n\in N\)）。令 \(K\subseteq F\) 为由以下形式的全部元素生成的子模：
\[
[m+m',n]-[m,n]-[m',n],
\]
\[
[m,n+n']-[m,n]-[m,n'],
\]
\[
[rm,n]-r[m,n],\qquad [m,rn]-r[m,n],
\]
其中 \(m,m'\in M\)，\(n,n'\in N\)，\(r\in R\)。定义
\[
M\otimes_RN:=F/K,
\]
这是一个 \(R\)-模。记
\[
m\otimes n:=[m,n]+K\in M\otimes_RN,\qquad
\otimes:M\times N\to M\otimes_RN,\ (m,n)\mapsto m\otimes n.
\]
形如 \(m\otimes n\) 的元素称为**纯张量**；\(M\otimes_RN\) 的任意元素都是有限多个纯张量之和，但不一定本身是纯张量。
:::

定义中的 \(K\) 显然存在（有限生成子模；也可取关系集合生成的全体有限 \(R\)-线性组合之集）。由商模定义，关系
\[
(m+m')\otimes n=m\otimes n+m'\otimes n,\qquad m\otimes(n+n')=m\otimes n+m\otimes n',
\]
\[
(rm)\otimes n=r(m\otimes n)=m\otimes(rn)
\]
对一切成立；即 \(\otimes\) 是双线性映射。两条标量关系共同给出上面的等式；不能只凭其中一条推出另一条。

:::thm 定理 5.2.2（张量积的泛性质）
设 \(M,N,P\) 是 \(R\)-模。对任意 \(R\)-双线性映射 \(b:M\times N\to P\)，存在唯一 \(R\)-线性映射
\[
\widetilde b:M\otimes_RN\to P
\]
使
\[
\widetilde b(m\otimes n)=b(m,n)\qquad\text{对一切 }m\in M,\ n\in N.
\]
因此映射 \(\widetilde b\mapsto\widetilde b\circ\otimes\) 是自然双射
\[
\operatorname{Hom}_R(M\otimes_RN,P)\ \cong\ \operatorname{Bil}_R(M,N;P).
\]
:::

事实上，由自由模泛性质（命题 3.2.2），存在唯一 \(R\)-线性映射 \(b_0:F\to P\) 使 \(b_0([m,n])=b(m,n)\)。由 \(b\) 的双线性，上述 \(K\) 的每个生成元都被 \(b_0\) 送到 \(0\)：例如
\[
b_0([m+m',n]-[m,n]-[m',n])=b(m+m',n)-b(m,n)-b(m',n)=0,
\]
其余三组同理。因此 \(K\subseteq\ker b_0\)，于是 \(b_0\) 诱导唯一商模映射 \(\widetilde b:F/K\to P\)。它在 \(m\otimes n=[m,n]+K\) 上取值 \(b(m,n)\)。唯一性：纯张量 \(m\otimes n\) 生成 \(M\otimes_RN\)（因为它们是 \(F\) 中基向量的像），线性映射在生成元上的值唯一确定它。

:::cor 推论 5.2.3（张量积的同构唯一性）
若 \(T\) 连同双线性映射 \(\tau:M\times N\to T\) 满足：对任意 \(R\)-模 \(P\) 与任意双线性 \(b:M\times N\to P\)，存在唯一线性 \(\widetilde b:T\to P\) 使 \(\widetilde b\circ\tau=b\)，则存在唯一 \(R\)-模同构 \(\theta:M\otimes_RN\to T\) 使 \(\theta\circ\otimes=\tau\)。
:::

这是第一册 4.3.3 的泛性质唯一性模板：用 \(T\) 的泛性质构造 \(\theta\) 与逆映射，再以唯一性验证互逆。

## 5.3 基本性质与函子性

:::prop 命题 5.3.1（基本同构）
设 \(M,N,P\) 是 \(R\)-模。

1. \(R\otimes_RM\cong M\)，同构由 \(r\otimes m\mapsto rm\) 给出；
2. 由于 \(R\) 交换，\(M\otimes_RN\cong N\otimes_RM\)，由 \(m\otimes n\mapsto n\otimes m\) 给出；
3. \((M\otimes_RN)\otimes_RP\cong M\otimes_R(N\otimes_RP)\)，由 \((m\otimes n)\otimes p\mapsto m\otimes(n\otimes p)\) 给出；
4. \(M\otimes_R(\bigoplus_iN_i)\cong\bigoplus_i(M\otimes_RN_i)\)，由 \(m\otimes(n_i)\mapsto(m\otimes n_i)\) 给出（\(n_i\) 仅有限多个非零）。
:::

事实上，由泛性质逐一构造逆映射即可。1：由 \(R\times M\to M\) 的双线性 \((r,m)\mapsto rm\)，存在线性 \(\alpha:R\otimes M\to M\)；反之 \(\beta:M\to R\otimes M\)，\(m\mapsto1\otimes m\) 是线性映射；复合 \(\alpha\beta=\operatorname{id}_M\)，而 \(\beta\alpha(r\otimes m)=1\otimes rm=r(1\otimes m)=r\otimes m\)，故 \(\beta=\alpha^{-1}\)。2：\(m\otimes n\mapsto n\otimes m\) 给出 \(M\otimes N\to N\otimes M\)，反向由 \(n\otimes m\mapsto m\otimes n\) 给出，双方在生成元上互逆。3：对固定 \(p\in P\)，映射 \(M\times N\to M\otimes_R(N\otimes_RP)\)，\((m,n)\mapsto m\otimes(n\otimes p)\) 是双线性的，故给出线性映射 \(M\otimes_RN\to M\otimes_R(N\otimes_RP)\)；这些映射随 \(p\) 线性变化，从而得到线性映射
\[
\alpha:(M\otimes_RN)\otimes_RP\to M\otimes_R(N\otimes_RP),\qquad \alpha((m\otimes n)\otimes p)=m\otimes(n\otimes p).
\]
对称地，由 \((m\otimes n)\otimes p\mapsto m\otimes(n\otimes p)\) 在另一侧的双线性得反向线性映射 \(\beta\)。二者在生成元上互逆，故为同构。4：映射 \(M\times(\bigoplus_iN_i)\to\bigoplus_i(M\otimes_RN_i)\)，\((m,(n_i))\mapsto(m\otimes n_i)\)，是双线性的，故得线性映射 \(\alpha\)；对每个 \(i\)，由包含 \(\iota_i:N_i\hookrightarrow\bigoplus_jN_j\) 得 \(M\otimes N_i\to M\otimes\bigoplus_jN_j\)，再由直和的泛性质得反向映射 \(\beta:\bigoplus_i(M\otimes_RN_i)\to M\otimes(\bigoplus_iN_i)\)。在生成元 \(m\otimes n_i\) 上 \(\alpha,\beta\) 互逆，故为同构。

由 5.3.1 第 4 条，若 \(R^{(J)}\) 为自由模（标准基 \(e_j\)），则
\[
M\otimes_RR^{(J)}\cong\bigoplus_{j\in J}M\cong M^{(J)},
\]
其中 \(M^{(J)}\) 表示 \(J\) 个 \(M\) 的直和。这一“张量积与直和交换”的事实使向量空间张量积的维数计算成为可能。

:::def 定义 5.3.2（张量积的函子性）
设 \(f:M\to M'\)、\(g:N\to N'\) 是 \(R\)-线性映射。由双线性映射
\[
M\times N\to M'\otimes_RN',\qquad (m,n)\mapsto f(m)\otimes g(n)
\]
与定理 5.2.2，存在唯一线性映射 \(f\otimes g:M\otimes_RN\to M'\otimes_RN'\) 使
\[
(f\otimes g)(m\otimes n)=f(m)\otimes g(n).
\]
固定 \(N\) 时，\(M\mapsto M\otimes_RN\)、\(f\mapsto f\otimes\operatorname{id}_N\) 是协变函子；类似地固定 \(M\) 得 \(N\mapsto M\otimes_RN\)。并且 \((f'\circ f)\otimes(g'\circ g)=(f'\otimes g')\circ(f\otimes g)\)，\(\operatorname{id}_M\otimes\operatorname{id}_N=\operatorname{id}_{M\otimes N}\)。
:::

事实上，唯一性由纯张量生成 \(M\otimes N\) 得到。验证复合律只需在纯张量上计算：
\[
(f'\circ f)\otimes(g'\circ g)(m\otimes n)
=f'f(m)\otimes g'g(n)
=(f'\otimes g')((f\otimes g)(m\otimes n)).
\]
由线性性与纯张量张成即得一般式。

:::rem 注 5.3.3（张量积不保持单射）
张量积对每个变量都保持满射与直和，但一般**不保持单射**。例如令 \(R=\mathbb Z\)，考虑单射 \(\mu_2:\mathbb Z\to\mathbb Z\)，\(n\mapsto2n\)。张量积与 \(\mathbb Z/2\mathbb Z\) 后得到映射
\[
\mu_2\otimes\operatorname{id}_{\mathbb Z/2\mathbb Z}:\mathbb Z/2\mathbb Z\to\mathbb Z/2\mathbb Z,\qquad \overline n\mapsto\overline{2n}=0,
\]
它是零映射，不是单射。这里用到 \(\mathbb Z/2\mathbb Z\otimes_{\mathbb Z}\mathbb Z\cong\mathbb Z/2\mathbb Z\)（5.3.1 的 1）。因此“张量积是正合函子”一般不成立；它在模论中只保证右正合，其失效由 Tor 函子度量。另一个表述是：\(\mathbb Z\to\mathbb Z/2\mathbb Z\) 的张量积把非零的 \(1\otimes1\) 与 \(2\otimes1=2(1\otimes1)=0\) 混同，因此标量扩张不保持线性无关性。
:::

:::prop 命题 5.3.4（商模的张量积）
设 \(I\) 是 \(R\) 的理想，\(M\) 是 \(R\)-模。则
\[
(R/I)\otimes_RM\cong M/IM.
\]
其中 \(IM\) 是由全部 \(im\)（\(i\in I,m\in M\)）生成的子模，即显式地
\[
IM=\left\{\sum_{j=1}^n i_jm_j:n\ge1,\ i_j\in I,\ m_j\in M\right\}.
\]
张量积保持满射（若 \(M\twoheadrightarrow N\) 则 \(M\otimes P\twoheadrightarrow N\otimes P\)），但不保持单射（注 5.3.3），因此不左正合。
:::

事实上，映射 \(b:(R/I)\times M\to M/IM\)，\((r+I,m)\mapsto rm+IM\)，是良定义的双线性映射（若 \(r-r'\in I\)，则 \((r-r')m\in IM\)）。由泛性质得 \(\alpha:(R/I)\otimes M\to M/IM\)。反之定义 \(\beta:M/IM\to(R/I)\otimes M\)，\(m+IM\mapsto(1+I)\otimes m\)：若 \(m\in IM\)，写 \(m=\sum i_jm_j\)，则 \((1+I)\otimes m=\sum((i_j+I)\otimes m_j)=0\)。容易验证 \(\alpha\beta=\operatorname{id}\)（在其生成元 \(m+IM\) 上），且 \(\beta\alpha((r+I)\otimes m)= (1+I)\otimes rm=(r+I)\otimes m\)；故互逆。

:::def 定义 5.3.5（标量扩张）
设 \(\varphi:R\to S\) 是交换环同态，\(M\) 是 \(R\)-模。则 \(S\otimes_RM\) 自然成为 \(S\)-模：\(s\cdot(s'\otimes m)=(ss')\otimes m\)，称为 \(M\) 从 \(R\) 到 \(S\) 的**标量扩张**。对任意 \(S\)-模 \(N\) 与 \(R\)-线性映射 \(f:M\to N\)（这里 \(N\) 通过 \(\varphi\) 视为 \(R\)-模），存在唯一 \(S\)-线性映射 \(\widetilde f:S\otimes_RM\to N\) 使 \(\widetilde f(1\otimes m)=f(m)\)。
:::

事实上，\(S\otimes_RM\) 是 \(S\)-模：首先 \(S\) 通过 \(\varphi\) 成为 \(R\)-模，\(S\otimes_RM\) 是 \(S\)-模；结合律等由定义逐项验证。唯一性：由 \(1\otimes m\) 在 \(S\) 上生成 \(S\otimes M\) 及 \(\widetilde f\) 的 \(S\)-线性性，\(\widetilde f(s\otimes m)=s\widetilde f(1\otimes m)=sf(m)\) 被迫。存在性：映射 \(S\times M\to N\)，\((s,m)\mapsto s f(m)\)，是 \(R\)-双线性（注意 \(N\) 的 \(R\)-模结构 \(r\cdot n=\varphi(r)n\)），由泛性质得 \(S\)-线性映射（对 \(s\in S\) 的作用需验证与 \(s'\) 的乘法相容，直接由构造中的 \(S\)-模结构得到）。

## 5.4 向量空间张量积的维数

:::thm 定理 5.4.1（向量空间张量积的基与维数）
设 \(U,V\) 是域 \(K\) 上的向量空间，\((e_i)_{i\in I}\) 是 \(U\) 的基，\((f_j)_{j\in J}\) 是 \(V\) 的基。则
\[
\{e_i\otimes f_j:(i,j)\in I\times J\}
\]
是 \(U\otimes_KV\) 的基。因此当 \(U,V\) 有限维时
\[
\dim_K(U\otimes_KV)=\dim_K U\cdot\dim_K V.
\]
:::

事实上，先证张成：任意 \(u\otimes v\) 可写 \(u=\sum_i a_i e_i\)、\(v=\sum_j b_j f_j\)（有限和），由双线性性
\[
u\otimes v=\sum_{i,j}a_ib_j(e_i\otimes f_j),
\]
故所有有限和（即 \(U\otimes V\) 的所有元素）都在该集合的张成中。再证线性无关：对每个 \((p,q)\)，令 \(e_p^*\in U^*\)、\(f_q^*\in V^*\) 为对偶基（3.4.1），定义双线性映射
\[
B_{p,q}(u,v):=e_p^*(u)\,f_q^*(v)\in K.
\]
由泛性质 5.2.2，它给出线性映射 \(\Phi_{p,q}:U\otimes V\to K\) 使 \(\Phi_{p,q}(u\otimes v)=e_p^*(u)f_q^*(v)\)。若 \(\sum_{i,j}c_{ij}(e_i\otimes f_j)=0\)（有限和），两边作用 \(\Phi_{p,q}\) 得 \(c_{p,q}=0\)。故集合线性无关。无限维时坐标泛函 \(e_p^*\)（在一个基向量上取 1、其余取 0）同样存在；它们未必张成整个 \(V^*\)，但这里只需这些泛函存在。因此结论对任意基成立，有限维维数公式随即成立。

:::cor 推论 5.4.2（矩阵与张量积）
\(K^m\otimes_KK^n\cong K^{mn}\)（按基 \(e_i\otimes f_j\) 对应 \(e_{ij}\)）；对任意 \(K\)-线性映射 \(A:U\to U'\)、\(B:V\to V'\)，矩阵为 \(A\otimes B\)，其秩等于 \(\operatorname{rank}A\cdot\operatorname{rank}B\)（取基后化为 \(A\) 与 \(B\) 的 Kronecker 积）。特别地 \(\dim\operatorname{Hom}_K(U,V)=mn\)，与 \(\dim(U^*\otimes_KV)=mn\) 一致；有限维时 \(\operatorname{Hom}_K(U,V)\cong U^*\otimes_KV\)。
:::

事实上，\(K^m\otimes K^n\) 的基有 \(mn\) 个，故同构于 \(K^{mn}\)。\(A\otimes B\) 在基 \(e_i\otimes f_j\) 下的矩阵由 \(A(e_i)\otimes B(f_j)\) 的坐标给出，正是 Kronecker 积。秩等于秩的乘积：取 \(A,B\) 的秩标准形（各自基下对角单位），其张量积矩阵的秩为乘积；基变换不改变秩。最后的同构由 \(\operatorname{Hom}_K(U,V)\cong U^*\otimes_KV\) 的标准配对 \(f\otimes v\mapsto(u\mapsto f(u)v)\) 给出（有限维时维数相同且映射满，参见 3.4）。

## 5.5 对称代数与外代数（选读）

设 \(R\) 为交换环，\(M\) 为 \(R\)-模。下面内容以向量空间或自由模为主要情形，用于说明张量积如何生成更大的代数结构；一般模需额外处理挠与理想商，留待后续交换代数。

:::def 定义 5.5.1（张量代数）
定义 \(T^0M:=R\)，\(T^kM:=M^{\otimes_R k}\)（\(k\ge1\)，\(k\) 个张量积），并令
\[
T(M):=\bigoplus_{k\ge0}T^kM.
\]
对 \(x\in T^kM\)、\(y\in T^\ell M\)，定义乘法为拼接 \(x\cdot y\in T^{k+\ell}M\)。由此 \(T(M)\) 成为分次结合 \(R\)-代数，称为 \(M\) 的**张量代数**。它满足泛性质：任意 \(R\)-模同态 \(M\to A\)（\(A\) 为结合 \(R\)-代数）都唯一扩张为代数同态 \(T(M)\to A\)。
:::

:::def 定义 5.5.2（对称代数与外代数）
设 \(I_{\mathrm{sym}}\) 是由全部 \(x\otimes y-y\otimes x\)（\(x,y\in M\)）在 \(T(M)\) 中生成的双边理想，定义
\[
\operatorname{Sym}(M):=T(M)/I_{\mathrm{sym}}.
\]
设 \(I_{\mathrm{ext}}\) 是由全部 \(x\otimes x\)（\(x\in M\)）生成的双边理想，定义
\[
\bigwedge M:=T(M)/I_{\mathrm{ext}}.
\]
分别称为 \(M\) 的**对称代数**与**外代数**。它们都继承 \(T(M)\) 的分次，写成 \(\operatorname{Sym}(M)=\bigoplus_k\operatorname{Sym}^k(M)\)、\(\bigwedge M=\bigoplus_k\bigwedge^kM\)；外代数中的乘法记作 \(\wedge\)。
:::

对称代数满足“交换化”的泛性质：任意把 \(M\) 映入交换 \(R\)-代数的线性映射都唯一提升为代数同态 \(\operatorname{Sym}(M)\to A\)。外代数满足“交替化”的泛性质：若 \(A\) 是结合 \(R\)-代数且线性映射 \(f:M\to A\) 满足每个 \(f(m)\) 的平方为零，则 \(f\) 唯一提升为代数同态 \(\bigwedge M\to A\)。特别地，对每个 \(m\in M\)，其像满足 \(m\wedge m=0\)；当 \(2\neq0\) 时，对任意 \(x,y\in M\) 有 \(x\wedge y=-y\wedge x\)（由 \((x+y)\wedge(x+y)=0\) 展开并利用 \(x\wedge x=y\wedge y=0\)；一般情形在定义中直接以 \(x\wedge x=0\) 的商关系为准）。注意“平方为零”只对一次元素 \(x\in M\) 的像成立，并非对代数中所有元素成立（例如 \(1\wedge1=1\neq0\)）。本册在有 \(2\neq0\) 的域上讨论。

:::prop 命题 5.5.3（基下的显式描述）
设 \(V\) 是域 \(K\) 上的 \(n\) 维向量空间，\((e_1,\dots,e_n)\) 是基。则：

1. \(\operatorname{Sym}^k(V)\) 以 \(e_{i_1}\cdots e_{i_k}\)（\(1\le i_1\le\cdots\le i_k\le n\)）为基，维数为 \(\binom{n+k-1}{k}\)；作为代数，\(\operatorname{Sym}(V)\cong K[t_1,\dots,t_n]\)（\(t_i\) 对应 \(e_i\)）。
2. \(\bigwedge^kV\) 以 \(e_{i_1}\wedge\cdots\wedge e_{i_k}\)（\(1\le i_1<\cdots<i_k\le n\)）为基，维数为 \(\binom nk\)；特别地 \(\bigwedge^nV\) 维数为 1，\(\bigwedge^kV=0\)（\(k>n\)）。外代数的乘法由排序与重排符号 \(\operatorname{sgn}(\sigma)\) 决定：\(e_{\sigma(1)}\wedge\cdots\wedge e_{\sigma(k)}=\operatorname{sgn}(\sigma)\,e_1\wedge\cdots\wedge e_k\)。
:::

事实上，由张量代数定义，\(T^kV\) 以 \(e_{i_1}\otimes\cdots\otimes e_{i_k}\) 为基；对称代数商去交换关系后，基由非降下标的多重集代表；外代数商去 \(x\otimes x\) 后，重复下标为零、下标可反对称重排，剩下严格递增下标。维数因此分别为多重组合数与组合数。\(\operatorname{Sym}(V)\cong K[t_1,\dots,t_n]\) 由把 \(e_i\) 送到变量 \(t_i\) 的泛性质得到。

## 本章要点

- 双线性映射分别对两个变元线性；张量积 \(M\otimes_RN\) 是代表双线性映射的泛对象，\(\operatorname{Hom}_R(M\otimes N,P)\cong\operatorname{Bil}_R(M,N;P)\)。
- 构造：以自由模 \(R^{(M\times N)}\) 商去四条双线性关系；纯张量 \(m\otimes n\) 生成但不一定覆盖所有元素。同构意义下由泛性质唯一。
- 基本同构：\(R\otimes M\cong M\)、\(M\otimes N\cong N\otimes M\)（\(R\) 交换）、结合律、与直和交换、\((R/I)\otimes M\cong M/IM\)；张量积函子不保持单射。
- 向量空间张量积的基为 \(e_i\otimes f_j\)，\(\dim(U\otimes_KV)=\dim U\cdot\dim V\)；有限维时 \(\operatorname{Hom}_K(U,V)\cong U^*\otimes_KV\)。
- 张量代数 \(T(M)\)、对称代数 \(\operatorname{Sym}(M)\) 与外代数 \(\bigwedge M\) 分别是“自由结合代数”“交换化”“反对称化”的泛构造；对 \(n\) 维空间，对称代数同构于多项式代数，外代数各次维数为 \(\binom nk\)。
