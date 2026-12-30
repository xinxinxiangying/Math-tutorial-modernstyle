# 第 5 章　同调的应用

> 同调群一旦算出，就会给出关于空间与连续映射的定量结论。本章先证明 Euler–Poincaré 公式，再用 Mayer–Vietoris 序列计算闭曲面的同调，最后用球面的同调证明 Brouwer 不动点定理，并陈述 Borsuk–Ulam 定理与 Jordan 曲线定理。章末以上链复形预告上同调。

## 5.1 Euler–Poincaré 公式

:::def 定义 5.1.1（Betti 数与 Euler 示性数）
设 \(K\) 为有限单纯复形。称
\[
b_i(K):=\operatorname{rank}H_i(K)
\]
为 \(K\) 的第 \(i\) 个 **Betti 数**（即有限生成阿贝尔群 \(H_i(K)\) 的秩），并定义**Euler 示性数**
\[
\chi(K):=\sum_{i\ge0}(-1)^ib_i(K).
\]
只有有限多个 \(b_i\) 非零，故这是有限和。
:::

:::thm 定理 5.1.2（Euler–Poincaré 公式）
设 \(K\) 为有限单纯复形，\(f_i\) 为 \(K\) 中 \(i\)-维单形的个数。则
\[
\sum_{i\ge0}(-1)^i f_i=\sum_{i\ge0}(-1)^i b_i(K)=\chi(K).
\]
:::

事实上，把链复形张量到 \(\mathbb Q\)。记 \(z_i=\dim_{\mathbb Q}\ker(\partial_i\otimes\mathbb Q)\)、\(r_i=\dim_{\mathbb Q}\operatorname{im}(\partial_{i+1}\otimes\mathbb Q)\)。因 \(C_i(K)\otimes\mathbb Q\) 的维数为 \(f_i\)，由秩–零度定理
\[
f_i=z_i+r_{i-1}.
\]
又 \(H_i(K)\otimes\mathbb Q\cong H_i(K;\mathbb Q)\) 的维数等于 \(H_i(K)\) 的秩 \(b_i\)，故
\[
b_i=z_i-r_i.
\]
两式交错求和：
\[
\sum_i(-1)^if_i=\sum_i(-1)^i(z_i+r_{i-1})
=\sum_i(-1)^i(z_i-r_i)=\sum_i(-1)^ib_i,
\]
其中第二个等号只是把第二个和的指标平移后合并。公式得证。

:::cor 推论 5.1.3（Euler 示性数的拓扑不变性）
若 \(K,L\) 是有限单纯复形且 \(|K|\simeq|L|\)，则 \(\chi(K)=\chi(L)\)；特别地，\(\chi\) 与三角剖分的选取无关。对于 \(n\) 维复形，\(\chi(K)=\sum_{i=0}^{n}(-1)^i f_i=\sum_{i=0}^{n}(-1)^i b_i\)。
:::

事实上，由同伦不变性（定理 4.2.9），同伦等价的多面体有同构的同调群，故 Betti 数相同；再由公式得论断。

:::ex 例 5.1.4
（i）\(\Delta^n\) 的约化同调全为零，故 \(b_0=1\)、其余 \(b_i=0\)，于是 \(\chi(\Delta^n)=1\)；与单形计数 \(f_i=\binom{n+1}{i+1}\) 的交错和一致。（ii）由 \(\widetilde H_i(S^n)\cong\mathbb Z\)（\(i=n\)）与 \(0\)（其他），
\[
\chi(S^n)=1+(-1)^n.
\]
特别地 \(\chi(S^0)=2\)、\(\chi(S^1)=0\)、\(\chi(S^2)=2\)。（iii）对有限图 \(\Gamma\)，\(\chi(\Gamma)=V-E\)。（iv）对不交并，\(\chi(K\sqcup L)=\chi(K)+\chi(L)\)。
:::

## 5.2 闭曲面的同调

本节的曲面计算使用 4.4 中的 Mayer–Vietoris 序列。各分解中出现的曲线与区域，都取相应的充分细三角剖分，使其成为子复形；这可通过在曲线附近继续细分实现。同调群与三角剖分无关（定理 4.2.9）。

:::lem 引理 5.2.1（柱面与 Möbius 带的同调）
设 \(C=S^1\times[0,1]\) 为闭圆柱面，\(M=[0,1]\times[-1,1]/\sim\) 为 Möbius 带，其中 \((0,t)\sim(1,-t)\)。则对 \(X=C\) 或 \(M\)，
\[
H_0(X)\cong\mathbb Z,\qquad H_1(X)\cong\mathbb Z,\qquad H_n(X)=0\quad(n\ge2).
\]
此外：
1. 在 \(C\) 中，两个边界圆周 \(S^1\times\{0\}\)、\(S^1\times\{1\}\) 在 \(H_1(C)\cong\mathbb Z\) 中的类互为相反数。
2. 在 \(M\) 中，其唯一边界圆周 \(\partial M\)（由 \(t=\pm1\) 的两段边组成）在 \(H_1(M)\cong\mathbb Z\) 中的类为生成元的两倍（差一个符号）。
:::

事实上，\(C\) 和 \(M\) 都形变收缩到各自的中心圆周 \(S^1\)：对 \(C\) 用 \(H((z,t),u)=(z,(1-u)t+\tfrac u2)\)（取中心 \(t=\tfrac12\)），对 \(M\) 用 \(H([x,t],u)=[x,(1-u)t]\)。由同伦不变性（定理 4.2.9）与 \(H_1(S^1)\cong\mathbb Z\)，得到 \(H_1\) 与更高维同调；连通性给出 \(H_0\cong\mathbb Z\)。

对 \(C\)：取 \(H_1(C)\cong\mathbb Z\) 的生成元为任一水平圆周（例如中心圆周）。两个边界圆周在该生成元下的坐标都是 \(\pm1\)；又柱面的二维链以两个边界圆周之和为边缘，而 \(H_2(C)=0\)，故两个边界类之和为零，因而互为相反数。

对 \(M\)：底边 \(t=1\) 从 \(x=0\) 到 \(x=1\) 后与 \((0,-1)\) 粘合，再沿底边 \(t=-1\) 从 \(x=0\) 到 \(x=1\) 回到起点；在形变收缩下，两段都沿中心圆周正向走一周，故边界环路绕中心圆周两圈，其在 \(H_1(M)\cong\mathbb Z\) 中的类为生成元的两倍。这个绕数计算也可用显式参数化验证。

:::ex 例 5.2.2（环面的同调）
设 \(T^2=S^1\times S^1\)。则
\[
H_0(T^2)\cong\mathbb Z,\qquad H_1(T^2)\cong\mathbb Z^2,\qquad H_2(T^2)\cong\mathbb Z,
\]
其余同调群为零。
:::

事实上，把 \(T^2\) 写成两个闭柱面 \(C_1,C_2\) 之并，使它们沿两个圆周 \(\alpha,\beta\) 相交：具体地，在第二个 \(S^1\) 坐标上按上半圆与下半圆分割即可。由引理 5.2.1，\(C_1,C_2\) 的约化同调集中在 \(1\) 次，均为 \(\mathbb Z\)；而 \(K_0=\alpha\sqcup\beta\) 有 \(\widetilde H_1(K_0)=\mathbb Z^2\)、\(\widetilde H_0(K_0)=\mathbb Z\)。Mayer–Vietoris 序列的相关部分为
\[
0\to \widetilde H_2(T^2)\to \mathbb Z^2\xrightarrow{\ \varphi\ }\mathbb Z^2
\to \widetilde H_1(T^2)\to \mathbb Z\to0.
\]
其中 \(\varphi\) 把 \(\alpha,\beta\) 在 \(H_1(C_1)\oplus H_1(C_2)\) 中的类记下；由引理 5.2.1，在每个柱面中这两个边界类互为相反数，故适当选取生成元后 \(\varphi\) 的矩阵形如
\[
\begin{pmatrix}1&-1\\1&-1\end{pmatrix}\quad\text{或}\quad
\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
\]
两种情形的秩都为 \(1\)，核由 \((1,1)\) 生成，余核同构于 \(\mathbb Z\)。于是 \(\widetilde H_2(T^2)\cong\ker\varphi\cong\mathbb Z\)。此外
\[
0\to\operatorname{coker}\varphi\to\widetilde H_1(T^2)\to\mathbb Z\to0
\]
右端是自由阿贝尔群 \(\mathbb Z\)，故该扩张分裂，从而 \(\widetilde H_1(T^2)\cong\mathbb Z\oplus\mathbb Z\)。由连通性 \(H_0(T^2)=\mathbb Z\)。高维同调群由维数或 Mayer–Vietoris 序列的下一项为零得到。

:::ex 例 5.2.3（实射影平面的同调）
\[
H_0(\mathbb{RP}^2)\cong\mathbb Z,\qquad H_1(\mathbb{RP}^2)\cong\mathbb Z/2,\qquad H_2(\mathbb{RP}^2)=0.
\]
:::

事实上，\(\mathbb{RP}^2\) 是 Möbius 带 \(M\) 与闭圆盘 \(D\) 沿它们的公共边界圆周粘合而得的空间。由引理 5.2.1，\(\widetilde H_1(M)\cong\mathbb Z\)、\(\widetilde H_1(D)=0\)，边界圆周在 \(H_1(M)\) 中的类为生成元的两倍；又 \(M,D\) 的高阶约化同调为零，公共边界 \(S^1\) 连通。Mayer–Vietoris 序列给出
\[
0\to\widetilde H_2(\mathbb{RP}^2)\to\widetilde H_1(S^1)=\mathbb Z
\xrightarrow{\ \times2\ }\widetilde H_1(M)=\mathbb Z\to\widetilde H_1(\mathbb{RP}^2)\to0.
\]
故 \(\widetilde H_2(\mathbb{RP}^2)=0\)，\(\widetilde H_1(\mathbb{RP}^2)\cong\mathbb Z/2\)，而 \(H_0\cong\mathbb Z\)。这里 \(D\) 以边界圆周为边缘的二维链说明边界类在 \(D\) 中为零，故映射 \(\widetilde H_1(S^1)\to\widetilde H_1(M)\) 正是“乘以 \(2\)”。

:::ex 例 5.2.4（克莱因瓶的同调）
设 \(K\) 为克莱因瓶。则
\[
H_0(K)\cong\mathbb Z,\qquad H_1(K)\cong\mathbb Z\oplus\mathbb Z/2,\qquad H_2(K)=0.
\]
:::

事实上，克莱因瓶可写成两个 Möbius 带 \(M_1,M_2\) 沿它们的边界圆周粘合。由引理 5.2.1，\(\widetilde H_1(M_i)\cong\mathbb Z\)，每个边界圆周的类在其核心生成元下为 \(\pm2\)；其余约化同调为零。Mayer–Vietoris 序列给出
\[
0\to\widetilde H_2(K)\to \mathbb Z\xrightarrow{\ \varphi\ }\mathbb Z^2\to\widetilde H_1(K)\to0,
\]
其中 \(\varphi(1)=(\pm2,\pm2)\)。此映射单射，故 \(\widetilde H_2(K)=0\)，且
\[
\widetilde H_1(K)\cong\mathbb Z^2/\langle(2,2)\rangle\cong\mathbb Z\oplus\mathbb Z/2.
\]
再由 \(K\) 连通得 \(H_0(K)\cong\mathbb Z\)。

:::rem 注 5.2.5（定向性与挠元）
对闭连通曲面，\(H_2\) 是否为 \(\mathbb Z\) 正好区分可定向与不可定向；上面的计算给出 \(\mathbb{RP}^2\) 与克莱因瓶的 \(H_2=0\)，而环面的 \(H_2=\mathbb Z\)。此外，\(\mathbb{RP}^2\) 与克莱因瓶的 \(H_1\) 含有 \(\mathbb Z/2\) 挠元，而同调的秩分别不反映这种二阶信息。闭曲面的分类定理还给出：可定向亏格 \(g\) 的曲面 \(H_1\cong\mathbb Z^{2g}\)（\(b_1=2g\)，无挠元），不可定向亏格 \(g\) 的曲面 \(H_1\cong\mathbb Z^{g-1}\oplus\mathbb Z/2\)（\(b_1=g-1\)，恰有一个 \(\mathbb Z/2\) 挠元）。
:::

## 5.3 不动点定理与分离定理

:::thm 定理 5.3.1（Brouwer 不动点定理）
对 \(n\ge1\)，每个连续映射 \(f:D^n\to D^n\) 都有不动点。等价地，对每个连续映射 \(f:\Delta^n\to\Delta^n\)，存在 \(x\) 使 \(f(x)=x\)。
:::

事实上，\(D^n\) 同胚于 \(\Delta^n\)，故只需对欧氏闭球 \(D^n\) 证明。设 \(f:D^n\to D^n\) 没有不动点，则对每个 \(x\in D^n\)，\(u(x):=x-f(x)\neq0\)。令 \(a:=\langle f(x),u(x)\rangle\)、\(b:=|u(x)|^2>0\)、\(c:=|f(x)|^2-1\le0\)。沿射线 \(t\mapsto f(x)+t u(x)\)（\(t\ge0\)）与 \(\partial D^n\) 相交的方程是 \(bt^2+2at+c=0\)；其大根为
\[
\lambda(x):=\frac{-a+\sqrt{a^2-bc}}{b}.
\]
因为 \(t=1\) 给出 \(x\in D^n\)，而 \(t\to+\infty\) 时范数趋于 \(+\infty\)，该大根正是射线离开闭球的参数，且 \(\lambda(x)\ge1\)。判别式 \(a^2-bc\ge0\) 由 \(c\le0\) 得到；又 \(b=|x-f(x)|^2\) 在 \(D^n\) 上处处不为零，故
\[
r(x):=f(x)+\lambda(x)\bigl(x-f(x)\bigr)
\]
是连续映射，且 \(|r(x)|=1\)，即 \(r:D^n\to\partial D^n\)。若 \(x\in\partial D^n\)，则 \(t=1\) 已是方程的根；另一根之积为 \(c/b\le0\)，故另一根不大于 \(0\)，大根等于 \(1\)。于是 \(r(x)=x\)，即 \(r\circ i=\operatorname{id}_{\partial D^n}\)，其中 \(i:\partial D^n\hookrightarrow D^n\) 为包含。这与下面的同调论证矛盾，故 \(f\) 必有不动点。同胚 \(D^n\cong\Delta^n\) 把结论搬到 \(\Delta^n\)。

对约化同调，连续映射诱导同态（定理 4.2.9）。由 \(\partial\Delta^n\cong S^{n-1}\)（\(n\ge1\)；\(n=1\) 时为 \(S^0\)）与定理 4.4.4、推论 4.4.5，
\[
\widetilde H_{n-1}(\partial\Delta^n)\cong\mathbb Z,\qquad \widetilde H_{n-1}(\Delta^n)=0.
\]
于是 \(i_*:\widetilde H_{n-1}(\partial\Delta^n)\to\widetilde H_{n-1}(\Delta^n)=0\) 为零同态。另一方面，\(r_*\circ i_*=(\operatorname{id}_{\partial\Delta^n})_*=\operatorname{id}_{\mathbb Z}\) 应为恒等，矛盾。故 \(f\) 有不动点。这里连续映射诱导同调同态与同伦不变性由定理 4.2.9 提供的单纯逼近机制给出；上面的论证正是该定理的典型应用。

:::cor 推论 5.3.2（球面不是球体的收缩核）
对 \(n\ge1\)，不存在连续收缩 \(r:D^n\to S^{n-1}\)。
:::

事实上，若有这样的收缩，则由 \(\widetilde H_{n-1}(\partial\Delta^n)\cong\mathbb Z\) 与 \(\widetilde H_{n-1}(\Delta^n)=0\)，诱导映射满足 \(r_*\circ i_*=\operatorname{id}\) 而 \(i_*=0\)，矛盾。

:::thm 定理 5.3.3（Borsuk–Ulam 定理）
设 \(n\ge1\)，\(f:S^n\to\mathbb R^n\) 连续。则存在 \(x\in S^n\) 使
\[
f(x)=f(-x).
\]
等价地，不存在连续的奇映射 \(g:S^n\to S^{n-1}\)（即满足 \(g(-x)=-g(x)\) 的映射）。
:::

事实上，这是代数拓扑的标准定理，通常用上同调环或映射度证明：若 \(f(x)\neq f(-x)\) 对一切 \(x\) 成立，则
\[
g(x)=\frac{f(x)-f(-x)}{|f(x)-f(-x)|}
\]
是 \(S^n\to S^{n-1}\) 的连续奇映射；而上同调（或度数 mod 2）的计算说明这样的奇映射不存在。完整证明超出本册范围，此处只作陈述；后文不使用该定理。

:::thm 定理 5.3.4（Jordan 曲线定理）
设 \(\gamma:S^1\to\mathbb R^2\) 为连续单射。则 \(\mathbb R^2\setminus\gamma(S^1)\) 恰有两个连通分支，其中一个有界、一个无界，并且 \(\gamma(S^1)\) 是这两个分支的公共边界。
:::

事实上，这是 Jordan–Brouwer 分离定理的平面情形，标准证明用 Alexander 对偶或同调与映射度；它属于本书范围之外的更高维理论，此处只作陈述。注意结论中的“恰有两个连通分支”对任意连续曲线是实质性的：它排除了空间填充曲线等病态现象；若只假设 \(\gamma\) 连续而不单射，则结论不成立。

## 5.4 上同调的预告

把链复形的箭头反向，就得到上同调；它不仅有群结构，通常还有杯积，因而比同调保留更多信息。

:::def 定义 5.4.1（上链复形与上同调）
设 \(C_\bullet\) 为链复形。令
\[
C^n:=\operatorname{Hom}(C_n,\mathbb Z),\qquad \delta^n:=(\partial_{n+1})^*:C^n\to C^{n+1},
\]
即 \((\delta^n f)(c)=f(\partial_{n+1}c)\)。由 \(\partial^2=0\) 得 \(\delta^2=0\)，故 \(C^\bullet\) 是上链复形。定义**上同调群**
\[
H^n(C):=\frac{\ker(\delta^n:C^n\to C^{n+1})}{\operatorname{im}(\delta^{n-1}:C^{n-1}\to C^n)}.
\]
对单纯复形 \(K\)，记 \(H^n(K;\mathbb Z):=H^n(C^\bullet(K))\)。若 \(f:K\to L\) 为单纯映射，则 \((f^\#\varphi)(c)=\varphi(f_\#c)\) 给出反变的 \(f^*:H^n(L)\to H^n(K)\)。
:::

:::rem 注 5.4.2（上同调的例子与预告）
同调与上同调并不总是对方的对偶。通用系数定理给出短正合列
\[
0\to\operatorname{Ext}^1\bigl(H_{n-1}(K),\mathbb Z\bigr)\to H^n(K;\mathbb Z)
\to\operatorname{Hom}\bigl(H_n(K),\mathbb Z\bigr)\to0.
\]
例如 \(H^0\cong\mathbb Z\)（\(K\) 连通时），\(H^1(S^1)\cong\mathbb Z\)，而由 \(H_1(\mathbb{RP}^2)\cong\mathbb Z/2\) 得
\[
H^1(\mathbb{RP}^2;\mathbb Z)=0,\qquad H^2(\mathbb{RP}^2;\mathbb Z)\cong\mathbb Z/2.
\]
这说明上同调通过 \(\operatorname{Ext}\) 项记录同调中的挠元。上同调还具有杯积 \(H^p\otimes H^q\to H^{p+q}\)；例如对 \(n\ge1\)，\(H^*(S^n;\mathbb Z)\) 是只在 \(0\) 次与 \(n\) 次非零的分次环，由一个 \(n\) 次元素 \(\alpha\) 生成且 \(\alpha^2=0\)（即外代数 \(\Lambda(\alpha)\)）。上同调的完整理论、杯积与 Poincaré 对偶将在后续课程中展开；本书只需知道这一预告即可。
:::

## 本章要点

- Euler–Poincaré 公式：有限单纯复形满足 \(\sum(-1)^i f_i=\sum(-1)^i b_i=\chi(K)\)；\(\chi\) 是同伦不变量，且与三角剖分无关。\(\chi(S^n)=1+(-1)^n\)。
- 柱面 \(C\simeq S^1\)、Möbius 带 \(M\simeq S^1\)；\(H_1(C)\) 中两个边界圆周的类互为相反数，\(H_1(M)\) 中唯一边界圆周的类为生成元的两倍。
- 由 Mayer–Vietoris 序列：\(H_*(T^2)\) 在 \(0,1,2\) 次分别为 \(\mathbb Z,\mathbb Z^2,\mathbb Z\)；\(H_*(\mathbb{RP}^2)\) 为 \(\mathbb Z,\mathbb Z/2,0\)；\(H_*(K)\)（克莱因瓶）为 \(\mathbb Z,\mathbb Z\oplus\mathbb Z/2,0\)。
- Brouwer 不动点定理：\(D^n\) 的每个连续自映射都有不动点；等价地 \(S^{n-1}\) 不是 \(D^n\) 的收缩核。证明用 \(\widetilde H_{n-1}(S^{n-1})\cong\mathbb Z\) 与 \(\widetilde H_{n-1}(D^n)=0\)。
- Borsuk–Ulam 定理与 Jordan 曲线定理是更高维或更深入的标准结果，本书只作陈述；上同调由反向箭头定义，并携带杯积与挠元信息。
