# 第 1 章　运算、半群与群

> 代数结构从一个集合上的运算开始。本章先固定“运算”“同态”“子结构”“商结构”这套通用语法，再以群为例证明第一批结构定理：Lagrange 定理、同态基本定理、循环群的分类与轨道–稳定子定理。

## 1.1 二元运算与同态

:::def 定义 1.1.1（二元运算）
集合 \(A\) 上的一个**二元运算**是映射
\[
\mu:A\times A\to A,\qquad (x,y)\mapsto x*y:=\mu(x,y).
\]
也说 \(A\) 对运算 \(*\) **封闭**。若 \(A\) 上有多个运算，通常用不同符号区分，例如 \((x,y)\mapsto x+y\) 与 \((x,y)\mapsto x\cdot y\)。
:::

一个二元运算本身不要求任何公理；结合律、交换律、单位元与逆元都是随后可以附加的性质。结构正是“集合 + 运算 + 公理”的三元组。

:::def 定义 1.1.2（同态与同构）
设 \((A,*)\) 与 \((B,\circ)\) 是带二元运算的集合。映射 \(f:A\to B\) 称为**同态**，若
\[
f(x*y)=f(x)\circ f(y)\qquad\text{对一切 }x,y\in A.
\]
若 \(f\) 是双射，称 \(f\) 为**同构**；此时其逆 \(f^{-1}:B\to A\) 满足 \(f^{-1}(y\circ y')=f^{-1}(y)*f^{-1}(y')\)，故也保持运算。从 \(A\) 到自身的同态称为**自同态**，自同构则为双射自同态。
:::

由定义直接得到：恒等映射是运算的同态；两个同态的复合仍是同态；同构的逆也是同构。因此“同构”是集合加运算这一类对象之间的等价关系。

:::def 定义 1.1.3（半群、幺半群与群）
设 \(A\) 上有二元运算 \(*\)。若对一切 \(x,y,z\in A\) 有
\[
(x*y)*z=x*(y*z),
\]
则称 \((A,*)\) 为**半群**。若另有元素 \(e\in A\) 使
\[
e*x=x*e=x\qquad\text{对一切 }x\in A,
\]
称 \(e\) 为**单位元**，并称 \((A,*)\) 为**幺半群**。若幺半群中每个 \(x\in A\) 都存在 \(x^{-1}\in A\) 使
\[
x^{-1}*x=x*x^{-1}=e,
\]
则称 \((A,*)\) 为**群**。若交换律 \(x*y=y*x\) 对一切 \(x,y\) 成立，称该群为**阿贝尔群**（交换群）。群的元素个数 \(|G|\) 称为群的**阶**。
:::

:::prop 命题 1.1.4（单位元、逆元与消去律）
设 \(G\) 是群。

1. 单位元唯一；每个 \(x\in G\) 的逆元 \(x^{-1}\) 唯一。
2. 左右消去律成立：\(xz=yz\Rightarrow x=y\)，\(zx=zy\Rightarrow x=y\)。
3. 对一切 \(x,y\in G\)，\((x^{-1})^{-1}=x\)，\((xy)^{-1}=y^{-1}x^{-1}\)，\((xy)^{-1}=x^{-1}y^{-1}\) 当且仅当 \(xy=yx\)。
4. 方程 \(ax=b\) 与 \(xa=b\) 在 \(G\) 中各有唯一解：\(x=a^{-1}b\) 与 \(x=ba^{-1}\)。
:::

事实上，1：若 \(e,e'\) 都是单位元，则 \(e=ee'=e'\)。若 \(x',x''\) 都是 \(x\) 的逆元，则
\[
x'=x'e=x'(xx'')=(x'x)x''=ex''=x''.
\]
2：若 \(xz=yz\)，右乘 \(z^{-1}\) 得 \(x=y\)；若 \(zx=zy\)，左乘 \(z^{-1}\) 得 \(x=y\)。3：由定义直接验证 \(x\) 是 \(x^{-1}\) 的逆元；又由结合律
\[
(xy)(y^{-1}x^{-1})=x(yy^{-1})x^{-1}=xx^{-1}=e,
\]
同理 \((y^{-1}x^{-1})(xy)=e\)，故 \((xy)^{-1}=y^{-1}x^{-1}\)；最后 \((xy)^{-1}=x^{-1}y^{-1}\) 与上式比较，恰好等价于 \(xy=yx\)。4：把 \(a^{-1}b\) 代入 \(ax=b\) 验证，并用消去律得唯一。

:::def 定义 1.1.5（子幺半群与子群）
设 \(G\) 是群，\(H\subseteq G\) 非空。若 \(H\) 在 \(G\) 的乘法下封闭且对逆元封闭，即
\[
x,y\in H\Rightarrow xy\in H,\qquad x\in H\Rightarrow x^{-1}\in H,
\]
则称 \(H\) 是 \(G\) 的**子群**，并沿用 \(H\le G\) 表示。同理，半群或幺半群的子集若对运算（及单位元）封闭，称为子半群或子幺半群。
:::

:::prop 命题 1.1.6（子群的判别）
设 \(G\) 是群，\(H\subseteq G\) 非空。则 \(H\le G\) 当且仅当
\[
\forall x,y\in H,\quad xy^{-1}\in H.
\]
此时 \(G\) 的单位元 \(e\in H\)，且 \(H\) 自身的单位元、逆元与 \(G\) 中一致。
:::

事实上，若 \(H\le G\)，则 \(y\in H\Rightarrow y^{-1}\in H\) 且 \(xy^{-1}\in H\)。反之，取 \(x\in H\)，由条件 \(xx^{-1}=e\in H\)；再取 \(x=e\) 得对任意 \(y\in H\) 有 \(ey^{-1}=y^{-1}\in H\)；最后对 \(x,y\in H\)，由 \(y^{-1}\in H\) 得 \(x(y^{-1})^{-1}=xy\in H\)。

:::ex 例 1.1.7
(i) \((\mathbb Z,+)\)、\((\mathbb Q,+)\)、\((\mathbb R,+)\) 是阿贝尔群；\((\mathbb Q\setminus\{0\},\cdot)\) 与 \((\mathbb R\setminus\{0\},\cdot)\) 也是阿贝尔群，但 \((\mathbb Z\setminus\{0\},\cdot)\) 不是群（多数整数不可逆）。(ii) 对任意非空集合 \(X\)，其全体双射 \(X\to X\) 在复合下组成群 \(\operatorname{Sym}(X)\)（对称群）；当 \(X=\{1,\dots,n\}\) 时记作 \(S_n\)，阶为 \(n!\)。(iii) 只有一个元素的集合在唯一运算下组成**平凡群**；\(\mathbb Z/2\mathbb Z\) 在加法下是阶为 2 的群。
:::

:::def 定义 1.1.8（群的直积与投影）
设 \(G,H\) 是群。在笛卡尔积 \(G\times H\) 上逐分量定义
\[
(g,h)(g',h'):=(gg',hh').
\]
由此得到的群称为 \(G\) 与 \(H\) 的**直积**。映射 \(\pi_G:G\times H\to G\)、\(\pi_G(g,h)=g\) 及 \(\pi_H(g,h)=h\) 称为**投影**，它们都是群同态；对任意群 \(K\) 与同态 \(f:K\to G\)、\(h:K\to H\)，映射 \(k\mapsto(f(k),h(k))\) 是唯一同态 \(K\to G\times H\) 使 \(\pi_G\circ(f,h)=f\)、\(\pi_H\circ(f,h)=h\)。这与第一册 4.3 的积的泛性质一致。
:::

## 1.2 子群、陪集与 Lagrange 定理

:::def 定义 1.2.1（左陪集、右陪集与指数）
设 \(G\) 是群，\(H\le G\)。对 \(g\in G\)，集合
\[
gH:=\{gh:h\in H\},\qquad Hg:=\{hg:h\in H\}
\]
分别称为 \(H\) 在 \(G\) 中的**左陪集**与**右陪集**。\(H\) 的不同左陪集（等价地，不同右陪集）的个数称为 \(H\) 在 \(G\) 中的**指数**，记作 \([G:H]\)；当 \(G\) 有限时，它是有穷整数。
:::

:::prop 命题 1.2.2（陪集分解）
设 \(H\le G\)。在 \(G\) 上定义
\[
x\sim y\quad:\Longleftrightarrow\quad x^{-1}y\in H.
\]
则 \(\sim\) 是等价关系，\(x\) 的等价类恰为左陪集 \(xH\)。因此 \(G\) 是互不相交的左陪集之并，且映射 \(h\mapsto xh\) 是 \(H\to xH\) 的双射，所以所有左陪集与 \(H\) 等势。特别地，\([G:H]\) 等于不同左陪集的个数，也等于不同右陪集的个数。
:::

事实上，自反性来自 \(x^{-1}x=e\in H\)，对称性来自 \(x^{-1}y\in H\Rightarrow y^{-1}x=(x^{-1}y)^{-1}\in H\)，传递性来自 \(x^{-1}y,y^{-1}z\in H\Rightarrow x^{-1}z=(x^{-1}y)(y^{-1}z)\in H\)。\(y\in xH\iff y=xh\iff x^{-1}y=h\in H\)，故等价类为左陪集。映射 \(h\mapsto xh\) 的逆为 \(xh\mapsto h\)，故为双射。右陪集论证完全对称。

:::thm 定理 1.2.3（Lagrange 定理）
设 \(G\) 是有限群，\(H\le G\)。则
\[
|G|=[G:H]\,|H|.
\]
:::

事实上，由命题 1.2.2，\(G\) 是 \([G:H]\) 个互不相交的左陪集之并，每个左陪集与 \(H\) 等势；有限集的基数与不交并相容（第一册 2.6.1），故公式成立。特别地，子群的阶与指数都整除 \(|G|\)。

:::cor 推论 1.2.4（元素阶与素数阶群）
设 \(g\in G\)，定义 \(g\) 的**阶** \(\operatorname{ord}(g)\) 为使 \(g^n=e\) 的最小正整数 \(n\)（若不存在则称阶为无穷）。由 \(g\) 生成的循环子群 \(\langle g\rangle=\{g^n:n\in\mathbb Z\}\) 的阶等于 \(\operatorname{ord}(g)\)；当 \(G\) 有限时，\(\operatorname{ord}(g)\mid |G|\)。若 \(|G|=p\) 为素数且 \(G\neq\{e\}\)，则 \(G\) 是循环群。
:::

事实上，循环子群的阶等于使 \(g^n=e\) 的最小正 \(n\)（见 1.3.2），故由 Lagrange 定理它整除 \(|G|\)。若 \(|G|=p\) 为素数，取 \(g\neq e\)，则 \(\operatorname{ord}(g)\mid p\) 且 \(>1\)，故阶为 \(p\)，于是 \(\langle g\rangle=G\)。

:::def 定义 1.2.5（正规子群）
设 \(N\le G\)。若对一切 \(g\in G\) 有
\[
gNg^{-1}=N,
\]
等价地 \(gN=Ng\) 对一切 \(g\) 成立，则称 \(N\) 为 \(G\) 的**正规子群**，记作 \(N\trianglelefteq G\)。阿贝尔群的每个子群都正规；任何群的平凡子群 \(\{e\}\) 与 \(G\) 本身都正规。
:::

:::prop 命题 1.2.6（商群）
设 \(N\trianglelefteq G\)。在左陪集集合 \(G/N:=\{gN:g\in G\}\) 上定义
\[
(gN)(g'N):=(gg')N.
\]
则此运算良定义，且 \(G/N\) 在它下面成为群，单位元为 \(eN=N\)，\(gN\) 的逆元为 \(g^{-1}N\)。自然投影
\[
\pi:G\to G/N,\qquad \pi(g)=gN
\]
是满群同态，\(\ker\pi=N\)。若 \(N\) 不正规，则上述乘法一般不是良定义的。
:::

事实上，若 \(g_1N=g_2N\)、\(g_1'N=g_2'N\)，写 \(g_2^{-1}g_1=n\in N\)、\(g_2'^{-1}g_1'=n'\in N\)，则
\[
g_2'^{-1}g_2^{-1}g_1g_1'=g_2'^{-1}n g_2' n'=nn'\in N,
\]
这里用了 \(g_2'^{-1}Ng_2'=N\)。故 \((g_1g_1')N=(g_2g_2')N\)。结合律由 \(G\) 的结合律逐代表元验证；单位元与逆元如陈述。自然投影显然是满同态。最后，若 \(N\) 不正规，则存在 \(h\in G\)、\(n\in N\) 使 \(h n h^{-1}\notin N\)；令 \(g:=h^{-1}\)，则 \(g^{-1} n g\notin N\)。由 \(nN=N\) 得 \(gnN=gN\)，但
\[
(gnN)(gN)=(gng)N,\qquad (gN)(gN)=(g^2)N.
\]
若两者相等，则 \((g^2)^{-1}(gng)=g^{-1}ng\in N\)，与选取矛盾。这表明乘法的结果依赖第一因子的代表元，故不正规时上述商运算不是良定义的。

:::def 定义 1.2.7（群同态的核与像）
设 \(f:G\to H\) 是群同态。定义
\[
\ker f:=\{g\in G:f(g)=e_H\},\qquad \operatorname{im}f:=\{f(g):g\in G\}.
\]
则 \(\ker f\trianglelefteq G\)，\(\operatorname{im}f\le H\)。并且 \(f\) 单射当且仅当 \(\ker f=\{e_G\}\)。
:::

事实上，核是子群：\(f(e)=e\)；若 \(f(x)=f(y)=e\)，则 \(f(xy^{-1})=e\)；并且对 \(g\in G,n\in\ker f\)，\(f(gng^{-1})=f(g)e f(g)^{-1}=e\)，故核正规。像是子群：\(f(x)f(y)^{-1}=f(xy^{-1})\)。单射的判据由 \(f(x)=f(y)\iff xy^{-1}\in\ker f\) 得到。

:::thm 定理 1.2.8（群同态基本定理）
设 \(f:G\to H\) 是群同态。则存在唯一群同构
\[
\bar f:G/\ker f\longrightarrow \operatorname{im}f
\]
使 \(\bar f\circ\pi=f\)，其中 \(\pi:G\to G/\ker f\) 是自然投影；显式地，\(\bar f(g\ker f)=f(g)\)。特别地，\(G/\ker f\cong\operatorname{im}f\)。
:::

事实上，令 \(N:=\ker f\)。若 \(g_1N=g_2N\)，则 \(g_2^{-1}g_1\in N\)，故 \(f(g_1)=f(g_2)\)，于是映射 \(gN\mapsto f(g)\) 良定义。它是同态，因为
\[
\bar f((gN)(g'N))=\bar f(gg'N)=f(gg')=f(g)f(g')=\bar f(gN)\bar f(g'N).
\]
由定义像等于 \(\operatorname{im}f\)，故满射。若 \(\bar f(gN)=e\)，则 \(f(g)=e\)，故 \(g\in N\)，\(gN=N\)；所以核为平凡，\(\bar f\) 单射。因此 \(\bar f\) 是同构。唯一性：任何满足 \(\bar f\circ\pi=f\) 的映射在每个 \(gN=\pi(g)\) 上被迫取值 \(f(g)\)。

:::cor 推论 1.2.9（正规子群就是同态的核）
子群 \(N\le G\) 正规，当且仅当存在群同态 \(f:G\to H\) 使 \(N=\ker f\)。
:::

事实上，若 \(N=\ker f\)，由 1.2.7 核正规。反之若 \(N\trianglelefteq G\)，取自然投影 \(\pi:G\to G/N\)，则 \(\ker\pi=N\)。

## 1.3 循环群与生成元

:::def 定义 1.3.1（生成子群）
设 \(G\) 是群，\(S\subseteq G\)。令
\[
\langle S\rangle:=\bigcap\{H\le G:S\subseteq H\},
\]
称为由 \(S\) **生成的子群**。显然 \(\langle S\rangle\) 是包含 \(S\) 的最小子群。若存在有限集 \(S\) 使 \(G=\langle S\rangle\)，称 \(G\) 为有限生成群；当 \(S=\{g\}\) 时记 \(\langle g\rangle\)，称为**循环子群**；若 \(G=\langle g\rangle\) 对某个 \(g\) 成立，则称 \(G\) 为**循环群**。
:::

\(\langle S\rangle\) 确为子群：它是若干子群的交，任意子群族的交仍为子群（用 1.1.6 的判别验证）。当 \(S\neq\varnothing\) 时，也可以把它描述为有限乘积 \(s_1^{\pm1}\cdots s_k^{\pm1}\) 的全体；当 \(S=\varnothing\) 时 \(\langle\varnothing\rangle=\{e\}\)。

:::thm 定理 1.3.2（循环群的分类）
设 \(G=\langle g\rangle\) 是循环群。令
\[
\varphi:\mathbb Z\to G,\qquad \varphi(n)=g^n,
\]
其中负指数由 \(g^{-n}:=(g^{-1})^n\) 定义。则 \(\varphi\) 是满同态，且：

1. 若 \(\ker\varphi=\{0\}\)，则 \(\varphi\) 是同构，\(G\cong(\mathbb Z,+)\)，称 \(G\) 为无限循环群，此时 \(g\) 的阶为无穷；
2. 若 \(\ker\varphi\neq\{0\}\)，令 \(n\) 为 \(\ker\varphi\) 中的最小正整数，则 \(\ker\varphi=n\mathbb Z\)，\(\varphi\) 诱导同构
\[
G\cong\mathbb Z/n\mathbb Z,
\]
且 \(n=\operatorname{ord}(g)\)。此时称 \(G\) 为 \(n\) 阶循环群，且 \(g^n=e\)，而 \(g,g^2,\dots,g^{n-1}\neq e\)。
:::

事实上，\(\varphi(m+n)=g^{m+n}=g^mg^n\)，故是同态；显然满射，因为每个 \(g^n\) 都在像中。核是 \(\mathbb Z\) 的子群。若 \(K\le\mathbb Z\) 非零，令 \(n\) 为 \(K\) 中最小正整数；对任意 \(m\in K\)，写 \(m=qn+r\)，\(q,r\in\mathbb Z\)，\(0\le r<n\)；则 \(r=m-qn\in K\)，由 \(n\) 的最小性得 \(r=0\)，故 \(m\in n\mathbb Z\)。因此 \(K=n\mathbb Z\)。若 \(K=\{0\}\)，则 \(\varphi\) 单射，\(G\cong\mathbb Z\)。若 \(K=n\mathbb Z\)，由第一同构定理（1.2.8）
\[
G\cong \mathbb Z/n\mathbb Z,
\]
而 \(g^k=e\iff k\in\ker\varphi=n\mathbb Z\iff n\mid k\)，故 \(n\) 是使 \(g^k=e\) 的最小正整数，即 \(\operatorname{ord}(g)=n\)；同时 \(n\) 等于商群 \(\mathbb Z/n\mathbb Z\) 的阶，即 \(\langle g\rangle\) 的阶。

:::cor 推论 1.3.3（循环群的子群）
有限循环群的每个子群都是循环群；一般地，循环群的每个子群仍是循环群。若 \(G=\langle g\rangle\) 无限，则 \(G\) 的子群为 \(\langle g^n\rangle\)（\(n\in\omega\)，约定 \(n=0\) 时取 \(\{e\}\)）；若 \(G\) 为 \(n\) 阶循环群，则对 \(n\) 的每个正因子 \(d\) 存在唯一 \(d\) 阶子群，即 \(\langle g^{n/d}\rangle\)。
:::

事实上，无限情形由定理 1.3.2 的证明：\(\mathbb Z\) 的子群为 \(n\mathbb Z\)，其像为 \(\langle g^n\rangle\)。有限情形：\(\mathbb Z/n\mathbb Z\) 的子群对应于 \(\mathbb Z\) 中包含 \(n\mathbb Z\) 的子群，即 \(d\mathbb Z\)（\(d\mid n\)），其像为 \(\langle g^d\rangle\)，阶为 \(n/d\)；令 \(d=n/m\) 即得每个 \(m\mid n\) 对应的子群。唯一性由上述对应。

## 1.4 群作用与轨道–稳定子定理

:::def 定义 1.4.1（群作用）
设 \(G\) 是群，\(X\) 是非空集合。一个**左群作用**是映射
\[
\alpha:G\times X\to X,\qquad (g,x)\mapsto g\cdot x,
\]
满足
\[
(gh)\cdot x=g\cdot(h\cdot x),\qquad e\cdot x=x\qquad(\forall g,h\in G,\ x\in X).
\]
等价地，它是同态 \(G\to\operatorname{Sym}(X)\)。若 \(X\) 上还带有运算，且 \(g\in G\) 的作用自动保持该运算，则称作用为自同构作用；本章只讨论集合上的作用。
:::

例：左正则作用 \(G\times G\to G\)，\((g,x)\mapsto gx\)；共轭作用 \(G\times G\to G\)，\(g\cdot x=gxg^{-1}\)；对称群 \(S_n\) 在 \(\{1,\dots,n\}\) 上由置换作用。

:::def 定义 1.4.2（轨道与稳定子）
设群 \(G\) 作用在 \(X\) 上。对 \(x\in X\)，定义
\[
G\cdot x:=\{g\cdot x:g\in G\},\qquad G_x:=\{g\in G:g\cdot x=x\}.
\]
\(G\cdot x\) 称为 \(x\) 的**轨道**，\(G_x\) 称为 \(x\) 的**稳定子**（或迷向子群）。稳定子是子群：\(e\in G_x\)，\(g,h\in G_x\Rightarrow gh\cdot x=g\cdot x=x\)，且 \(g^{-1}\cdot x=x\)。
:::

:::thm 定理 1.4.3（轨道–稳定子定理）
设群 \(G\) 作用在 \(X\) 上，\(x\in X\)。则存在双射
\[
G/G_x\longrightarrow G\cdot x,\qquad gG_x\longmapsto g\cdot x.
\]
因此当 \(|G|<\infty\) 时，\(|G\cdot x|=[G:G_x]=|G|/|G_x|\)，且
\[
|G|=|G\cdot x|\,|G_x|.
\]
:::

事实上，若 \(gG_x=g'G_x\)，则 \(g^{-1}g'\in G_x\)，故 \(g\cdot x=g'\cdot x\)，映射良定义；若 \(g\cdot x=g'\cdot x\)，则 \(g^{-1}g'\in G_x\)，故 \(gG_x=g'G_x\)，映射单射；满射由轨道定义。有限情形用 Lagrange 定理 1.2.3 得 \(|G|=[G:G_x]|G_x|=|G\cdot x||G_x|\)。

:::thm 定理 1.4.4（Cayley 定理）
每个群 \(G\) 都同构于某个对称群的子群：由左正则作用可得到单同态
\[
G\hookrightarrow \operatorname{Sym}(G),\qquad g\mapsto\ell_g:=(\ell_g(x)=gx).
\]
特别地，有限群 \(G\) 是 \(S_{|G|}\) 的子群。
:::

事实上，\(\ell_g\circ\ell_h=\ell_{gh}\)，\(\ell_e=\operatorname{id}\)，故 \(g\mapsto\ell_g\) 是同态。若 \(\ell_g=\ell_e\)，则 \(g=g e=\ell_g(e)=e\)，故单射；像为 \(\operatorname{Sym}(G)\) 的子群。

:::rem 注 1.4.5（群作用给出的常见计数工具）
轨道–稳定子定理是最常用的群计数工具之一。例如对有限群 \(G\) 的共轭作用 \(g\cdot x=gxg^{-1}\)，轨道是共轭类，稳定子是中心化子 \(C_G(x)\)；若 \(X=G/H\) 是左陪集空间，则 \(G\) 的平移作用是传递的，且稳定子为 \(H\)，这正是定理 1.4.3 的双射 \(G/H\cong G\cdot eH\)。群的阶、子群指数与轨道大小之间的整除关系（Lagrange 定理）由此成为群论计数的骨架。
:::

## 本章要点

- 二元运算 \(*:A\times A\to A\)；半群要求结合律，幺半群另有单位元，群另要求每个元素可逆；同态保持运算，同构是双射同态。
- 群中单位元与逆元唯一，左右消去律成立，\((xy)^{-1}=y^{-1}x^{-1}\)。
- 子群 \(H\le G\) 的陪集分解给出 \(|G|=[G:H]|H|\)；正规子群 \(N\) 使商群 \(G/N\) 有良定义的乘法，且 \(N\) 是自然投影的核。
- 群同态基本定理：\(G/\ker f\cong\operatorname{im}f\)；正规子群恰好是同态的核。
- 循环群在同构意义下只有 \(\mathbb Z\) 与 \(\mathbb Z/n\mathbb Z\) 两类；循环群的子群仍循环。
- 轨道–稳定子：\(|G\cdot x|=[G:G_x]\)，有限时 \(|G|=|G\cdot x||G_x|\)；Cayley 定理把任意群嵌入到对称群。
