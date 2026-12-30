# 第 4 章　Hilbert 空间

> Hilbert 空间是带有内积的完备赋范空间。内积带来的正交性把 Banach 空间理论中“对偶”“投影”等概念具体化：最佳逼近由正交投影实现，连续线性泛函由向量表示，紧自伴算子由特征值完全刻画。本章建立内积空间的基本几何、正交基、Riesz 表示与伴随算子，最后陈述紧自伴算子的谱定理并介绍 Hilbert–Schmidt 算子。

## 4.1 内积与正交

:::def 定义 4.1.1（内积空间与 Hilbert 空间）
设 \(H\) 是 \(\mathbb K\) 上的线性空间。映射 \(\langle\cdot,\cdot\rangle:H\times H\to\mathbb K\) 称为**内积**，若它

- 对第一个变量线性：\(\langle\alpha x+\beta y,z\rangle=\alpha\langle x,z\rangle+\beta\langle y,z\rangle\)；
- 对第二个变量共轭线性：\(\langle x,\alpha y+\beta z\rangle=\overline{\alpha}\langle x,y\rangle+\overline{\beta}\langle x,z\rangle\)；
- 正定：\(\langle x,x\rangle\ge0\)，且 \(\langle x,x\rangle=0\iff x=0\)。

称 \((H,\langle\cdot,\cdot\rangle)\) 为**内积空间**，并定义 \(\lVert x\rVert:=\sqrt{\langle x,x\rangle}\)。若 \(H\) 关于此范数完备，称 \(H\) 为 **Hilbert 空间**。
:::

:::prop 命题 4.1.2（Cauchy–Schwarz 不等式与极化恒等式）
设 \(H\) 是内积空间。则对 \(x,y\in H\)，

1. **Cauchy–Schwarz 不等式**：\(|\langle x,y\rangle|\le\lVert x\rVert\,\lVert y\rVert\)；当 \(y\ne0\) 时等号成立当且仅当 \(x\in\mathbb Ky\)。
2. \(\lVert\cdot\rVert\) 是范数，且满足**平行四边形等式**
\[
\lVert x+y\rVert^2+\lVert x-y\rVert^2=2\lVert x\rVert^2+2\lVert y\rVert^2.
\]
3. **极化恒等式**：当 \(\mathbb K=\mathbb R\) 时
\[
\langle x,y\rangle=\tfrac14\bigl(\lVert x+y\rVert^2-\lVert x-y\rVert^2\bigr);
\]
当 \(\mathbb K=\mathbb C\) 时
\[
\langle x,y\rangle=\tfrac14\bigl(\lVert x+y\rVert^2-\lVert x-y\rVert^2
+i\lVert x+iy\rVert^2-i\lVert x-iy\rVert^2\bigr).
\]
:::

事实上，若 \(y=0\) 则 1 显然。设 \(y\ne0\)，则对任意 \(\lambda\in\mathbb K\)，
\[
0\le\lVert x-\lambda y\rVert^2
=\lVert x\rVert^2-\overline{\lambda}\langle x,y\rangle
-\lambda\langle y,x\rangle+|\lambda|^2\lVert y\rVert^2.
\]
取 \(\lambda=\langle x,y\rangle/\lVert y\rVert^2\) 即得 \(|\langle x,y\rangle|^2\le\lVert x\rVert^2\lVert y\rVert^2\)。等号意味着此时 \(\lVert x-\lambda y\rVert=0\)，即 \(x\in\mathbb Ky\)；反之若 \(x=\mu y\) 直接验证等号。

由 Cauchy–Schwarz 不等式，
\[
\lVert x+y\rVert^2\le\lVert x\rVert^2+\lVert y\rVert^2+2\lVert x\rVert\,\lVert y\rVert
=(\lVert x\rVert+\lVert y\rVert)^2,
\]
故三角不等式成立；齐次性与正定性由定义直接得到，所以 \(\lVert\cdot\rVert\) 是范数。平行四边形等式与极化恒等式都可通过展开内积直接验证（在复情形，利用 \(\lVert x+iy\rVert^2=\lVert x\rVert^2+\lVert y\rVert^2+2\operatorname{Im}\langle x,y\rangle\)）。

:::ex 例 4.1.3（Hilbert 空间的例子）
1. \(\mathbb K^n\) 上取 \(\langle x,y\rangle=\sum_{j=1}^nx_j\overline{y_j}\)，是有限维 Hilbert 空间。
2. \(\ell^2\) 上取 \(\langle x,y\rangle=\sum_{n\ge1}x_n\overline{y_n}\)，是 Hilbert 空间（命题 3.1.2）。
3. 对测度空间 \((\Omega,\mu)\)，\(L^2(\Omega,\mu)\) 上取
\[
\langle f,g\rangle:=\int_\Omega f\overline g\,d\mu,
\]
由 Riesz–Fischer 定理，它是 Hilbert 空间。
4. \(C[0,1]\) 关于 \(\langle f,g\rangle=\int_0^1f\overline g\) 是内积空间，但不完备；其完备化是 \(L^2[0,1]\)。这说明“内积空间”与“Hilbert 空间”确有区别。
:::

:::prop 命题 4.1.4（内积的连续性与正交补）
内积 \(\langle\cdot,\cdot\rangle:H\times H\to\mathbb K\) 是连续映射。对任意子集 \(M\subseteq H\)，其**正交补**
\[
M^\perp:=\{x\in H:\langle x,m\rangle=0\ \text{对一切}\ m\in M\}
\]
是闭线性子空间；并且 \(M\subseteq(M^\perp)^\perp\)。
:::

事实上，由 Cauchy–Schwarz 不等式与
\[
|\langle x,y\rangle-\langle x_0,y_0\rangle|
\le\lVert x-x_0\rVert\,\lVert y\rVert+\lVert x_0\rVert\,\lVert y-y_0\rVert
\]
知内积连续。对每个固定的 \(m\)，\(x\mapsto\langle x,m\rangle\) 连续且线性，故 \(\ker(x\mapsto\langle x,m\rangle)\) 是闭线性子空间；\(M^\perp\) 是这些闭子空间的交，因此仍为闭线性子空间。包含关系 \(M\subseteq(M^\perp)^\perp\) 直接来自定义：\(m\in M\) 与每个 \(M^\perp\) 中的向量正交。

## 4.2 投影定理与正交分解

:::thm 定理 4.2.1（投影定理）
设 \(H\) 是 Hilbert 空间，\(C\subseteq H\) 是非空闭凸集。则对每个 \(x\in H\)，存在唯一的 \(y\in C\) 使
\[
\lVert x-y\rVert=\operatorname{dist}(x,C):=\inf_{z\in C}\lVert x-z\rVert.
\]
此 \(y\) 由下述变分不等式刻画：
\[
\operatorname{Re}\langle x-y,z-y\rangle\le0\qquad(z\in C).
\]
:::

事实上，令 \(d:=\operatorname{dist}(x,C)\)，取 \(y_n\in C\) 使 \(\lVert x-y_n\rVert\to d\)。由平行四边形等式，
\[
\lVert y_n-y_m\rVert^2
=2\lVert x-y_n\rVert^2+2\lVert x-y_m\rVert^2
-4\Bigl\lVert x-\frac{y_n+y_m}{2}\Bigr\rVert^2.
\]
因 \((y_n+y_m)/2\in C\)，最后一项不小于 \(4d^2\)，故 \(\lVert y_n-y_m\rVert\to0\)。\((y_n)\) 是 Cauchy 列，由 \(H\) 完备收敛于某 \(y\in H\)；由 \(C\) 闭得 \(y\in C\)，再由范数连续得 \(\lVert x-y\rVert=d\)。唯一性：若 \(y,y'\) 都使距离为 \(d\)，由同一等式（中点仍在 \(C\)）得 \(\lVert y-y'\rVert^2\le4d^2-4d^2=0\)。

再证变分不等式。对 \(z\in C\) 与 \(t\in(0,1]\)，\(y+t(z-y)\in C\)，故
\[
\lVert x-y-t(z-y)\rVert^2\ge\lVert x-y\rVert^2.
\]
展开得
\[
\lVert x-y\rVert^2-2t\operatorname{Re}\langle x-y,z-y\rangle+t^2\lVert z-y\rVert^2\ge\lVert x-y\rVert^2,
\]
除以 \(t\) 并令 \(t\downarrow0\) 即得所证。反之，若变分不等式成立，则对 \(z\in C\)
\[
\lVert x-z\rVert^2=\lVert x-y\rVert^2-2\operatorname{Re}\langle x-y,z-y\rangle+\lVert z-y\rVert^2\ge\lVert x-y\rVert^2,
\]
故 \(y\) 是最佳逼近元。

:::cor 推论 4.2.2（正交分解）
设 \(M\subseteq H\) 是闭线性子空间。则
\[
H=M\oplus M^\perp,
\]
即每个 \(x\in H\) 唯一地写成 \(x=y+z\)，其中 \(y\in M\)、\(z\in M^\perp\)。映射 \(P_Mx:=y\) 称为 \(M\) 上的**正交投影**，它满足：

1. \(P_M\) 是线性有界算子，\(P_M^2=P_M\)，\(\operatorname{im}P_M=M\)，\(\ker P_M=M^\perp\)；
2. \(\lVert x\rVert^2=\lVert P_Mx\rVert^2+\lVert x-P_Mx\rVert^2\)，从而 \(\lVert P_M\rVert=1\)（\(M\ne\{0\}\)）；
3. \(P_M\) **自伴**：\(\langle P_Mx,y\rangle=\langle x,P_My\rangle\) 对一切 \(x,y\in H\) 成立；
4. \((M^\perp)^\perp=M\)，且 \(\operatorname{dist}(x,M)=\lVert x-P_Mx\rVert\)。
:::

事实上，把定理 4.2.1 用于闭凸集 \(C=M\)。设 \(y=P_Mx\) 为最佳逼近元，变分不等式对一切 \(m\in M\) 给出 \(\operatorname{Re}\langle x-y,m\rangle\le0\)。以 \(-m\) 代替 \(m\) 得 \(\operatorname{Re}\langle x-y,m\rangle=0\)；再以 \(im\) 代替 \(m\) 比较实部与虚部，得 \(\langle x-y,m\rangle=0\) 对一切 \(m\in M\) 成立，故 \(z=x-y\in M^\perp\)。唯一性由 \(M\cap M^\perp=\{0\}\)：若 \(m\in M\cap M^\perp\)，则 \(\langle m,m\rangle=0\)，故 \(m=0\)。

线性性：若 \(x=y+z\)、\(x'=y'+z'\) 为正交分解，则 \(x+x'=(y+y')+(z+z')\) 仍是正交分解，由唯一性 \(P_M(x+x')=y+y'\)；数乘同理。由勾股等式 \(\lVert x\rVert^2=\lVert y\rVert^2+\lVert z\rVert^2\) 得 \(\lVert P_Mx\rVert\le\lVert x\rVert\)，故 \(P_M\) 有界，且 \(P_M^2=P_M\)、\(\operatorname{im}P_M=M\)、\(\ker P_M=M^\perp\)。自伴性：
\[
\langle P_Mx,y\rangle=\langle P_Mx,P_My+(I-P_M)y\rangle=\langle P_Mx,P_My\rangle
=\langle P_Mx+(I-P_M)x,P_My\rangle=\langle x,P_My\rangle,
\]
其中用了 \(P_Mx\perp(I-P_M)y\) 与 \((I-P_M)x\perp P_My\)。最后，由分解 \(H=M\oplus M^\perp\) 与 \(M\subseteq(M^\perp)^\perp\) 即得 \((M^\perp)^\perp=M\)：若 \(x\perp M^\perp\)，写 \(x=m+n\)，则
\[
0=\langle x,n\rangle=\langle m,n\rangle+\lVert n\rVert^2=\lVert n\rVert^2,
\]
故 \(n=0\)，\(x\in M\)。距离公式由最佳逼近性。

## 4.3 标准正交集与正交基

:::def 定义 4.3.1（标准正交集与正交基）
设 \(E\subseteq H\)。若对一切 \(e,e'\in E\)，
\[
\langle e,e'\rangle=\begin{cases}1,&e=e',\\0,&e\ne e',\end{cases}
\]
称 \(E\) 为**标准正交集**（或规范正交集）。若 \(E\) 是极大的标准正交集（按包含关系），则称 \(E\) 为 \(H\) 的**标准正交基**（或完备标准正交集）。这里“基”不是线性代数意义下的 Hamel 基：一般不能把 \(H\) 中每个向量写成 \(E\) 的有限线性组合，而应写成无穷级数。
:::

:::thm 定理 4.3.2（Bessel 不等式与 Fourier 系数）
设 \((e_n)_{n\ge1}\) 是 \(H\) 中的标准正交序列，\(x\in H\)。令 \(c_n:=\langle x,e_n\rangle\)。则

1. \(\sum_{n=1}^\infty|c_n|^2\le\lVert x\rVert^2\)（Bessel 不等式）；
2. 级数 \(\sum_{n=1}^\infty c_ne_n\) 在 \(H\) 中收敛；若记 \(Sx:=\sum_nc_ne_n\)，则 \(x-Sx\perp e_n\) 对一切 \(n\) 成立，且
\[
\lVert x-Sx\rVert^2=\lVert x\rVert^2-\sum_{n=1}^\infty|c_n|^2.
\]
:::

事实上，对每个 \(N\)，由标准正交性
\[
\Bigl\lVert x-\sum_{n=1}^Nc_ne_n\Bigr\rVert^2
=\lVert x\rVert^2-\sum_{n=1}^N|c_n|^2.
\]
左端非负，令 \(N\to\infty\) 即得 Bessel 不等式。又对 \(M<N\)，
\[
\Bigl\lVert\sum_{n=M+1}^Nc_ne_n\Bigr\rVert^2=\sum_{n=M+1}^N|c_n|^2\le\sum_{n=M+1}^\infty|c_n|^2\to0,
\]
故部分和是 Cauchy 列，由 \(H\) 完备，级数收敛于 \(Sx\)。固定 \(k\)，当 \(N\ge k\) 时 \(\langle x-\sum_{n\le N}c_ne_n,e_k\rangle=0\)，令 \(N\to\infty\) 并利用内积连续性得 \(\langle x-Sx,e_k\rangle=0\)。最后在展开式中令 \(N\to\infty\) 即得范数等式。

:::thm 定理 4.3.3（Parseval 等式与完备性判别）
设 \(E\) 是 \(H\) 中的标准正交集。以下条件等价（对 \(E\) 的和按有限子集上的网理解；事实上只有可数多个系数非零）：

1. \(E^\perp=\{0\}\)（即 \(E\) 极大，是标准正交基）；
2. **Parseval 等式**：对一切 \(x\in H\)，
\[
\lVert x\rVert^2=\sum_{e\in E}|\langle x,e\rangle|^2;
\]
3. 对一切 \(x\in H\)，\(x=\sum_{e\in E}\langle x,e\rangle e\)（在范数下收敛）；
4. \(\overline{\operatorname{span}E}=H\)。
:::

事实上，对有限 \(F\subseteq E\) 有
\[
\Bigl\lVert x-\sum_{e\in F}\langle x,e\rangle e\Bigr\rVert^2
=\lVert x\rVert^2-\sum_{e\in F}|\langle x,e\rangle|^2,
\]
且 \(\sum_{e\in F}|\langle x,e\rangle|^2\) 关于有限集 \(F\) 单调递增有上界 \(\lVert x\rVert^2\)，故只有可数多个系数非零。若 1 成立，令 \(S:=\sum_{e\in E}\langle x,e\rangle e\)（由 Bessel 不等式，有限和构成 Cauchy 网），则 \(x-S\perp E\)，故 \(x=S\)，即 3 成立。由 3 在有限和上取极限得 2。由 2 在有限和展开式中令 \(F\) 增大得 3（或直接由 2 与上式得 \(\lVert x-S\rVert=0\)）。3 显然蕴含 4，4 蕴含 1：若 \(x\perp E\)，则 \(x\perp\overline{\operatorname{span}E}=H\)，故 \(x=0\)。最后由 1 按前述方式得 3，故各条件等价。

:::thm 定理 4.3.4（正交基的存在性与 \(\ell^2(\Gamma)\)）
每个 Hilbert 空间都有标准正交基：由 Zorn 引理取极大标准正交集。若 \(E\) 是其标准正交基，则
\[
U:H\longrightarrow\ell^2(E),\qquad Ux:=(\langle x,e\rangle)_{e\in E}
\]
是等距同构，其中 \(\ell^2(E)=\{c:E\to\mathbb K:\sum_{e\in E}|c_e|^2<\infty\}\)。因此两个 Hilbert 空间等距同构，当且仅当它们的标准正交基有相同基数；特别地，每个可分无限维 Hilbert 空间等距同构于 \(\ell^2(\mathbb N)\)。
:::

事实上，所有标准正交集按包含关系构成偏序集；任一链的并仍是标准正交集，故 Zorn 引理给出极大标准正交集 \(E\)。由命题 4.1.4 与定理 4.3.3，\(E^\perp=\{0\}\)，于是 \(U\) 由 Parseval 等式保持内积，因而是等距的。为证满射，取 \(c\in\ell^2(E)\)。不妨设 \(c_e\ne0\) 的指标集可数，记作 \(e_1,e_2,\dots\)；部分和 \(S_N=\sum_{n=1}^Nc_ne_n\) 满足 \(\lVert S_N-S_M\rVert^2=\sum_{n=M+1}^N|c_n|^2\to0\)，故 \(S_N\) 收敛于某 \(x\in H\)。由内积连续性 \(\langle x,e_n\rangle=c_n\)，其余系数为 \(0\)，故 \(Ux=c\)。于是 \(U\) 是等距同构。基数比较与可分性陈述是直接的推论。

:::ex 例 4.3.5（三角系是 \(L^2[0,2\pi]\) 的正交基）
在复 Hilbert 空间 \(L^2([0,2\pi])\) 中，函数族
\[
e_n(t):=\frac1{\sqrt{2\pi}}e^{int}\qquad(n\in\mathbb Z)
\]
是标准正交基。等价地，实 Hilbert 空间 \(L^2_{\mathbb R}[0,2\pi]\) 有标准正交基
\[
\frac1{\sqrt{2\pi}},\quad \frac{\cos nt}{\sqrt\pi},\quad \frac{\sin nt}{\sqrt\pi}\qquad(n\ge1).
\]
因此每个 \(f\in L^2[0,2\pi]\) 有 Fourier 展开 \(f=\sum_{n\in\mathbb Z}c_ne_n\)，\(c_n=\frac1{\sqrt{2\pi}}\int_0^{2\pi}f(t)e^{-int}\,dt\)，并且 Parseval 等式成立。证明思路：由 Stone–Weierstrass 定理（或 Weierstrass 逼近定理）三角多项式在连续周期函数中一致稠密，而连续函数在 \(L^2\) 中稠密；再注意三角多项式由 \(\{e_n\}\) 有限线性生成，故用定理 4.3.3 的 4 即得完备性。
:::

## 4.4 Riesz 表示定理与伴随算子

:::thm 定理 4.4.1（Riesz 表示定理）
设 \(H\) 是 Hilbert 空间，\(\varphi\in H^*\)。则存在唯一 \(y\in H\) 使
\[
\varphi(x)=\langle x,y\rangle\qquad(x\in H),
\]
且 \(\lVert\varphi\rVert=\lVert y\rVert\)。
:::

事实上，若 \(\varphi=0\)，取 \(y=0\) 即可。以下设 \(\varphi\ne0\)。令 \(K:=\ker\varphi\)，它是闭线性子空间（\(\varphi\) 连续）。由 \(K\ne H\) 及推论 4.2.2，\(K^\perp\ne\{0\}\)。若 \(z_1,z_2\in K^\perp\)，则
\[
\varphi(z_1)z_2-\varphi(z_2)z_1\in K\cap K^\perp=\{0\},
\]
故 \(K^\perp\) 是一维的。取 \(z\in K^\perp\) 使 \(\lVert z\rVert=1\) 且 \(\varphi(z)>0\)（必要时以适当的单位向量替换）。对任意 \(x\in H\)，
\[
x-\frac{\varphi(x)}{\varphi(z)}z\in K,
\]
于是
\[
\langle x,z\rangle=\frac{\varphi(x)}{\varphi(z)}\langle z,z\rangle=\frac{\varphi(x)}{\varphi(z)},
\]
即 \(\varphi(x)=\varphi(z)\langle x,z\rangle=\langle x,\overline{\varphi(z)}z\rangle\)。令 \(y:=\overline{\varphi(z)}z\) 即得表示。唯一性：若 \(\langle x,y\rangle=\langle x,y'\rangle\) 对一切 \(x\) 成立，取 \(x=y-y'\) 得 \(\lVert y-y'\rVert^2=0\)，故 \(y=y'\)。最后，由 Cauchy–Schwarz 不等式 \(|\varphi(x)|\le\lVert y\rVert\lVert x\rVert\)，故 \(\lVert\varphi\rVert\le\lVert y\rVert\)；又取 \(x=y/\lVert y\rVert\) 得 \(\varphi(x)=\lVert y\rVert\)，故等号成立。

:::def 定义 4.4.2（伴随算子）
设 \(A\in B(H)\)。对每个 \(y\in H\)，映射 \(x\mapsto\langle Ax,y\rangle\) 是连续线性泛函，故由定理 4.4.1 存在唯一 \(A^*y\in H\) 使
\[
\langle Ax,y\rangle=\langle x,A^*y\rangle\qquad(x,y\in H).
\]
称 \(A^*\) 为 \(A\) 的**伴随算子**。若 \(A^*=A\)，称 \(A\) **自伴**；若 \(A^*A=AA^*\)，称 \(A\) **正规**；若 \(A^*A=AA^*=I\)，称 \(A\) **酉算子**（实情形称正交算子）。
:::

:::prop 命题 4.4.3（伴随算子的性质）
设 \(A,B\in B(H)\)，\(\alpha\in\mathbb K\)。则：

1. \((A+B)^*=A^*+B^*\)，\((\alpha A)^*=\overline\alpha A^*\)；
2. \((AB)^*=B^*A^*\)，\(A^{**}=A\)，\(I^*=I\)；
3. \(\lVert A^*\rVert=\lVert A\rVert\)，\(\lVert A^*A\rVert=\lVert A\rVert^2\)；
4. \(\ker A^*=(\operatorname{im}A)^\perp\)；
5. 若 \(H\) 是复 Hilbert 空间，则 \(A\) 自伴当且仅当 \(\langle Ax,x\rangle\in\mathbb R\) 对一切 \(x\in H\) 成立。酉算子 \(U\) 满足 \(\langle Ux,Uy\rangle=\langle x,y\rangle\)，且 \(\lVert U\rVert=1\)（当 \(H\ne\{0\}\)）。
:::

事实上，1、2 直接由定义与内积的共轭线性验证：例如
\[
\langle ABx,y\rangle=\langle Bx,A^*y\rangle=\langle x,B^*A^*y\rangle,
\]
故 \((AB)^*=B^*A^*\)；又 \(\langle A^*x,y\rangle=\langle x,Ay\rangle\)，故 \(A^{**}=A\)。3 的第一式：由 Cauchy–Schwarz，
\[
\lVert A^*y\rVert=\sup_{\lVert x\rVert\le1}|\langle x,A^*y\rangle|
=\sup_{\lVert x\rVert\le1}|\langle Ax,y\rangle|
\le\lVert A\rVert\,\lVert y\rVert,
\]
故 \(\lVert A^*\rVert\le\lVert A\rVert\)；以 \(A^*\) 代替 \(A\) 并用 \(A^{**}=A\) 得反向不等式。又 \(\lVert A^*A\rVert\le\lVert A^*\rVert\lVert A\rVert=\lVert A\rVert^2\)；反过来对 \(\lVert x\rVert=1\)，
\[
\lVert Ax\rVert^2=\langle Ax,Ax\rangle=\langle A^*Ax,x\rangle\le\lVert A^*A\rVert,
\]
故 \(\lVert A\rVert^2\le\lVert A^*A\rVert\)。4：\(A^*y=0\iff\langle x,A^*y\rangle=0\ \forall x\iff\langle Ax,y\rangle=0\ \forall x\iff y\perp\operatorname{im}A\)。5：以下设 \(H\) 为复 Hilbert 空间。若 \(A^*=A\)，则
\[
\overline{\langle Ax,x\rangle}=\langle x,Ax\rangle=\langle Ax,x\rangle,
\]
故 \(\langle Ax,x\rangle\in\mathbb R\)；反之，若 \(\langle Ax,x\rangle\in\mathbb R\) 对一切 \(x\) 成立，由复极化恒等式（命题 4.1.2）知 \(\langle Ax,y\rangle=\langle x,Ay\rangle\) 对一切 \(x,y\) 成立，故 \(A^*=A\)。在实 Hilbert 空间中 \(\langle Ax,x\rangle\) 恒为实数，此判据不适用。酉算子的等距性由 \(\langle Ux,Uy\rangle=\langle U^*Ux,y\rangle=\langle x,y\rangle\) 得到。

:::ex 例 4.4.4（伴随的例子）
1. 设 \((\Omega,\mu)\) 是 \(\sigma\)-有限测度空间。在 \(L^2(\Omega,\mu)\) 上，乘法算子 \(M_f\)（\(f\in L^\infty\)）的伴随为 \(M_{\overline f}\)；\(M_f\) 自伴当且仅当 \(f\) 几乎处处为实值。（非 \(\sigma\)-有限情形需按局部零测集修改“几乎处处”的含义，本册不讨论。）
2. 在 \(\ell^2\) 上，右移位 \(S(x_1,x_2,\dots)=(0,x_1,x_2,\dots)\) 的伴随是左移位 \(S^*(x_1,x_2,\dots)=(x_2,x_3,\dots)\)。有 \(S^*S=I\) 但 \(SS^*\ne I\)，故 \(S\) 是等距而非酉算子。
3. 对可测空间上的积分算子
\[
(Tf)(x)=\int_\Omega K(x,y)f(y)\,d\mu(y),
\]
在适当可积性假设下，\(T^*\) 的核为 \(\overline{K(y,x)}\)。
:::

## 4.5 紧自伴算子的谱定理与 Hilbert–Schmidt 算子

:::def 定义 4.5.1（Hilbert–Schmidt 算子）
设 \(E\) 是 \(H\) 的标准正交基，\(A\in B(H)\)。称 \(A\) 为 **Hilbert–Schmidt 算子**，若
\[
\sum_{e\in E}\lVert Ae\rVert^2<\infty.
\]
由定理 4.5.4，此条件与标准正交基 \(E\) 的选取无关；此时记
\[
\lVert A\rVert_{\mathrm{HS}}:=\Bigl(\sum_{e\in E}\lVert Ae\rVert^2\Bigr)^{1/2},
\qquad
\langle A,B\rangle_{\mathrm{HS}}:=\sum_{e\in E}\langle Ae,Be\rangle.
\]
:::

:::lem 引理 4.5.2（自伴算子的变分公式）
设 \(A\in B(H)\) 自伴。则
\[
\lVert A\rVert=\sup_{\lVert x\rVert=1}|\langle Ax,x\rangle|,\qquad
\langle Ax,x\rangle\in\mathbb R\quad(x\in H).
\]
:::

事实上，实数性已在命题 4.4.3(5) 证明。记 \(M:=\sup_{\lVert x\rVert=1}|\langle Ax,x\rangle|\)。由 Cauchy–Schwarz，\(M\le\lVert A\rVert\)。反之，对单位向量 \(x,y\)，由自伴性
\[
\langle A(x+y),x+y\rangle-\langle A(x-y),x-y\rangle=4\operatorname{Re}\langle Ax,y\rangle,
\]
故由平行四边形等式
\[
4|\operatorname{Re}\langle Ax,y\rangle|
\le M\bigl(\lVert x+y\rVert^2+\lVert x-y\rVert^2\bigr)
=2M(\lVert x\rVert^2+\lVert y\rVert^2)=4M.
\]
若 \(Ax\ne0\)，取 \(y=Ax/\lVert Ax\rVert\)，则 \(\operatorname{Re}\langle Ax,y\rangle=\lVert Ax\rVert\)，得 \(\lVert Ax\rVert\le M\)。故 \(\lVert A\rVert\le M\)，从而等号成立。

:::thm 定理 4.5.3（紧自伴算子的谱定理）
设 \(H\) 是 Hilbert 空间，\(A\in K(H)\) 自伴。则：

1. \(A\) 的非零特征值均为实数；不同特征值的特征向量彼此正交。每个非零特征值 \(\lambda\) 的特征子空间 \(E_\lambda=\ker(A-\lambda I)\) 是有限维的。非零特征值至多可数，且以 \(0\) 为唯一可能的聚点。
2. 存在由非零特征向量组成的标准正交族 \(\{e_n\}\)（有限或可数），对应特征值 \(\lambda_n\ne0\)，使得
\[
H=\ker A\oplus\overline{\operatorname{span}}\{e_n\}.
\]
对每个 \(x\in H\)，有范数收敛的展开
\[
x=P_{\ker A}x+\sum_n\langle x,e_n\rangle e_n,\qquad
Ax=\sum_n\lambda_n\langle x,e_n\rangle e_n.
\]
特别地，\(A\) 由其在特征向量上的作用完全决定；\(\lVert A\rVert=\sup_n|\lambda_n|\)。
:::

证明思路：设 \(A\ne0\)。由引理 4.5.2 及紧性，存在单位向量列 \(x_k\) 使 \(\langle Ax_k,x_k\rangle\to\lambda\)，其中 \(|\lambda|=\lVert A\rVert\)。由
\[
\lVert Ax_k-\lambda x_k\rVert^2
=\lVert Ax_k\rVert^2-2\lambda\langle Ax_k,x_k\rangle+\lambda^2
\le2\lambda^2-2\lambda\langle Ax_k,x_k\rangle\to0
\]
（用了 \(\lVert Ax_k\rVert\le\lVert A\rVert=|\lambda|\)），并取子列使 \(Ax_k\) 收敛，可得 \(x_k\) 收敛于单位向量 \(x\)，且 \(Ax=\lambda x\)。于是 \(A\) 有非零特征值；特征子空间有限维，否则在其中取标准正交序列，其像无收敛子列，与紧性矛盾。又 \(E_\lambda^\perp\) 在 \(A\) 下不变，且 \(A|_{E_\lambda^\perp}\) 仍是紧自伴算子。

在 \(E_\lambda^\perp\) 上重复上述论证；或者用 Zorn 引理取极大的由非零特征向量组成的标准正交集 \(\{e_n\}\)，并令 \(M:=\overline{\operatorname{span}}\{e_n\}\)。则 \(M^\perp\) 不变，\(A|_{M^\perp}\) 是紧自伴算子；若它非零，上述第一步给出 \(M^\perp\) 中的一个非零特征向量，与极大性矛盾。因此 \(A=0\) 于 \(M^\perp\)，即 \(H=\ker A\oplus M\)，得到 2。最后，若有无穷多个特征值满足 \(|\lambda_n|\ge\varepsilon>0\)，取对应的标准正交特征向量，则
\[
\lVert\lambda_n e_n-\lambda_m e_m\rVert^2=|\lambda_n|^2+|\lambda_m|^2\ge2\varepsilon^2,
\]
无收敛子列，与 \(A\) 紧矛盾；故非零特征值只能以 \(0\) 为聚点，且至多可数。\(\lVert A\rVert=\sup_n|\lambda_n|\) 由构造中 \(\lVert A\rVert=|\lambda|\) 及特征向量的正交展开得到。

:::thm 定理 4.5.4（Hilbert–Schmidt 算子的基本性质）
设 \(H\) 是 Hilbert 空间。

1. \(\sum_{e\in E}\lVert Ae\rVert^2\) 与标准正交基 \(E\) 的选取无关；对任意 \(A\in B(H)\)，有 \(\lVert A\rVert\le\lVert A\rVert_{\mathrm{HS}}\)（当右端有限时）。
2. Hilbert–Schmidt 算子都是紧算子，并且是有限秩算子在 \(\lVert\cdot\rVert_{\mathrm{HS}}\) 下的极限。
3. 全体 Hilbert–Schmidt 算子在 \(\langle\cdot,\cdot\rangle_{\mathrm{HS}}\) 下构成 Hilbert 空间，且 \(\lVert\cdot\rVert_{\mathrm{HS}}\) 是算子范数控制的：\(\lVert A\rVert\le\lVert A\rVert_{\mathrm{HS}}\)。
4. 若 \((\Omega,\mu)\) 是 \(\sigma\)-有限测度空间，\(k\in L^2(\Omega\times\Omega)\)，则
\[
(Tf)(x):=\int_\Omega k(x,y)f(y)\,d\mu(y)
\]
定义 \(L^2(\Omega)\) 上的 Hilbert–Schmidt 算子，且 \(\lVert T\rVert_{\mathrm{HS}}=\lVert k\rVert_{L^2}\)。特别地，\(T\) 是紧算子。
:::

事实上，1：若 \(E,F\) 是两组标准正交基，则对每个 \(e\in E\)，由 Parseval 等式
\[
\sum_{f\in F}|\langle Ae,f\rangle|^2=\lVert Ae\rVert^2,
\]
故
\[
\sum_{e\in E}\lVert Ae\rVert^2
=\sum_{e\in E}\sum_{f\in F}|\langle Ae,f\rangle|^2
=\sum_{f\in F}\sum_{e\in E}|\langle Ae,f\rangle|^2
=\sum_{f\in F}\lVert A^*f\rVert^2.
\]
固定 \(F\)，右端 \(\sum_{f\in F}\lVert A^*f\rVert^2\) 与 \(E\) 无关，故 \(\sum_{e\in E}\lVert Ae\rVert^2\) 与标准正交基的选取无关。若 \(A\) 是 Hilbert–Schmidt 算子，取 \(E\) 和任意 \(x=\sum_ec_ee\)，则
\[
\lVert Ax\rVert\le\sum_e|c_e|\,\lVert Ae\rVert
\le\Bigl(\sum_e|c_e|^2\Bigr)^{1/2}\Bigl(\sum_e\lVert Ae\rVert^2\Bigr)^{1/2}
=\lVert x\rVert\,\lVert A\rVert_{\mathrm{HS}},
\]
故 \(\lVert A\rVert\le\lVert A\rVert_{\mathrm{HS}}\)。

2：若 \(\lVert A\rVert_{\mathrm{HS}}<\infty\)，取标准正交基 \(E\)。因 \(\sum_{e\in E}\lVert Ae\rVert^2<\infty\)，集合 \(E_0:=\{e\in E:Ae\ne0\}\) 至多可数。若 \(E_0\) 有限，则 \(A\) 本身为有限秩算子（其像包含于 \(\operatorname{span}\{Ae:e\in E_0\}\)）。若 \(E_0\) 无限，枚举 \(E_0=\{e_1,e_2,\dots\}\)，令 \(F_N:=\{e_1,\dots,e_N\}\)，\(P_N\) 为到 \(\operatorname{span}F_N\) 的正交投影，则 \(AP_N\) 是有限秩算子，且
\[
\lVert A-AP_N\rVert_{\mathrm{HS}}^2=\sum_{e\notin F_N}\lVert Ae\rVert^2\to0.
\]
由 1 的范数控制，\(A\) 是有限秩算子的算子范数极限，故紧（命题 3.5.4）。这就证明了 Hilbert–Schmidt 算子都是紧算子，且是有限秩算子在 \(\lVert\cdot\rVert_{\mathrm{HS}}\) 下的极限。

3：由 1 的标准正交基计算，\(\langle\cdot,\cdot\rangle_{\mathrm{HS}}\) 是内积；完备性用标准正交基下的对角线论证得到；例如 Hilbert–Schmidt 算子在 \(\lVert\cdot\rVert_{\mathrm{HS}}\) 下的极限仍是 Hilbert–Schmidt 算子（因为这是 \(\ell^2(E\times E)\) 中的完备性）。范数控制已在 1 中证明。

4：由 Cauchy–Schwarz 与 Fubini 定理，
\[
\lVert Tf\rVert_2^2
\le\int_\Omega\Bigl(\int_\Omega|k(x,y)|^2\,d\mu(y)\Bigr)
\Bigl(\int_\Omega|f(y)|^2\,d\mu(y)\Bigr)d\mu(x)
=\lVert k\rVert_2^2\lVert f\rVert_2^2.
\]
故 \(T\in B(L^2)\) 且 \(\lVert T\rVert\le\lVert k\rVert_2\)。取 \(L^2(\Omega)\) 的标准正交基 \(\{e_j\}\)，则 \(\lVert Te_j\rVert_2^2=\int_\Omega|\int k(x,y)e_j(y)d\mu(y)|^2d\mu(x)\)；对 \(j\) 求和并用 Parseval 等式（对 \(y\mapsto k(x,y)\)）得 \(\|T\|_{\mathrm{HS}}^2=\int\int|k|^2=\lVert k\rVert_2^2\)。因此 \(T\) 是 Hilbert–Schmidt 算子，从而是紧算子。

:::ex 例 4.5.5（对角算子与紧性）
在 \(\ell^2\) 上令 \(D_\lambda e_n=\lambda_ne_n\)，其中 \(\lambda=(\lambda_n)\in\ell^\infty\)。则：

- \(D_\lambda\) 紧当且仅当 \(\lambda_n\to0\)（同例 3.5.6）；
- \(D_\lambda\) 是 Hilbert–Schmidt 算子当且仅当 \(\sum_n|\lambda_n|^2<\infty\)，此时 \(\lVert D_\lambda\rVert_{\mathrm{HS}}=(\sum_n|\lambda_n|^2)^{1/2}\)；
- \(D_\lambda\) 自伴当且仅当每个 \(\lambda_n\in\mathbb R\)；若 \(D_\lambda\) 紧且 \(\lambda_n\in\mathbb R\)，则其非零特征值恰为非零的 \(\lambda_n\)（重数按坐标计），对应的特征向量可取相应的坐标向量。
:::

## 本章要点

- 内积对第一变量线性、第二变量共轭线性；Cauchy–Schwarz 不等式给出范数、平行四边形等式与极化恒等式。内积连续，正交补 \(M^\perp\) 是闭线性子空间。
- 投影定理：Hilbert 空间中非空闭凸集有唯一最佳逼近元，且由变分不等式刻画。对闭子空间 \(M\)，\(H=M\oplus M^\perp\)，正交投影 \(P_M\) 线性有界、幂等、自伴，\(\lVert P_M\rVert=1\)（\(M\ne0\)）。
- Bessel 不等式；标准正交集完备（\(E^\perp=\{0\}\)）等价于 Parseval 等式、Fourier 展开与稠密性。由 Zorn 引理存在标准正交基；每个 Hilbert 空间等距同构于某个 \(\ell^2(E)\)。三角系是 \(L^2[0,2\pi]\) 的标准正交基。
- Riesz 表示定理：\(H^*\cong H\)，\(\varphi(x)=\langle x,y\rangle\)，\(\lVert\varphi\rVert=\lVert y\rVert\)。伴随算子 \(A^*\) 满足 \(\langle Ax,y\rangle=\langle x,A^*y\rangle\)，\(\lVert A^*\rVert=\lVert A\rVert\)，\(\lVert A^*A\rVert=\lVert A\rVert^2\)。
- 紧自伴算子谱定理：非零特征值为实数、有限重、至多可数且聚于 \(0\)；特征向量正交展开整个 Hilbert 空间；\(\lVert A\rVert\) 是最大特征值绝对值。Hilbert–Schmidt 算子是紧算子，且平方可积核的积分算子是 Hilbert–Schmidt 算子。
