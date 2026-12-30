# 第 3 章　可测函数与 Lebesgue 积分

> 有了测度，就可以把函数按值域分层。本章先建立可测函数与简单函数，再用简单函数的积分定义非负可测函数的积分，证明单调收敛定理与 Fatou 引理；随后定义一般可积函数，证明控制收敛定理与 Egorov 定理，并陈述 Lusin 定理。最后比较几乎处处收敛、依测度收敛与 \(L^p\) 收敛。以下由 2.1.5，必要时先把测度完备化；零测集上的取值不影响积分，故不改变结论。

## 3.1 可测函数与简单函数

:::def 定义 3.1.1（可测函数）
设 \((X,\mathcal A,\mu)\) 为测度空间。函数 \(f:X\to[-\infty,\infty]\) 称为 **\(\mathcal A\)-可测**（或简称可测），若对每个 \(a\in\mathbb R\)，
\[
\{f>a\}:=\{x\in X:f(x)>a\}\in\mathcal A.
\]
实值可测函数指值域含于 \(\mathbb R\) 的可测函数。称两个函数几乎处处相等，若它们在一个 \(\mu\)-零测集之外相等。
:::

可测性的上述定义与“每个 Borel 集的原像可测”等价：若每个 \(\{f>a\}\) 可测，则对有理数 \(a<b\) 有 \(\{a<f\le b\}=\{f>a\}\setminus\{f>b\}\in\mathcal A\)，而开区间可用这类区间生成；反向则取 Borel 集 \((a,\infty]\) 即可。第 1 章的单调函数与有界变差函数都是 Borel 可测的，因而关于 Lebesgue 测度可测。

:::prop 命题 3.1.2（可测性的等价判据）
设 \(f:X\to[-\infty,\infty]\)。则下列各条等价：

1. \(f\) 可测；
2. 对每个 \(a\in\mathbb R\)，\(\{f\ge a\}\in\mathcal A\)；
3. 对每个 \(a\in\mathbb R\)，\(\{f<a\}\in\mathcal A\)；
4. 对每个 \(a\in\mathbb R\)，\(\{f>a\}\in\mathcal A\) 只需对 \(a\in\mathbb Q\) 验证即可。

此外，若上述任一条成立，则 \(\{f=+\infty\}=\bigcap_{n=1}^\infty\{f>n\}\) 与 \(\{f=-\infty\}=\bigcap_{n=1}^\infty\{f<-n\}\) 都可测，且对任意 Borel 集 \(B\subseteq[-\infty,\infty]\)，\(f^{-1}(B)\in\mathcal A\)。
:::

事实上，1 与 3 的等价由取补集得到；3 与 2 的等价来自
\[
\{f\ge a\}=\bigcap_{n=1}^\infty\{f>a-1/n\},\qquad
\{f<a\}=X\setminus\{f\ge a\}.
\]
若对每个有理数 \(r\) 有 \(\{f>r\}\in\mathcal A\)，则对任意实数 \(a\)，取有理数 \(r_n\downarrow a\)，有 \(\{f>a\}=\bigcup_n\{f>r_n\}\in\mathcal A\)，故 4 等价于 1。最后，\(\{f=+\infty\},\{f=-\infty\}\in\mathcal A\) 的公式已给出；对区间 \((a,b)\)、\((a,b]\) 等的原像均属于 \(\mathcal A\)，它们生成 \([-\infty,\infty]\) 的 Borel σ-代数，故对任意 Borel 集 \(B\) 有 \(f^{-1}(B)\in\mathcal A\)。

:::prop 命题 3.1.3（可测函数的代数运算与极限）
设 \(f,g:X\to\mathbb R\) 可测，\(f_n:X\to[-\infty,\infty]\) 可测（\(n\ge1\)）。则：

1. 对 \(a,b\in\mathbb R\)，\(af+bg\) 可测；\(fg\)、\(|f|\)、\(f\vee g:=\max(f,g)\)、\(f\wedge g:=\min(f,g)\) 都可测。
2. 若 \(\varphi:[-\infty,\infty]\to[-\infty,\infty]\) 是 Borel 可测的（即每个 Borel 集的原像属于 Borel σ-代数），则 \(\varphi\circ f\) 可测。
3. \(\sup_nf_n\)、\(\inf_nf_n\)、\(\limsup_nf_n\) 与 \(\liminf_nf_n\) 都可测。若 \(f_n\to f\) 处处成立，则 \(f\) 可测；若仅几乎处处收敛，则在测度完备时 \(f\) 也可测（见命题 3.1.6）。
:::

事实上，1：对 \(a\in\mathbb R\)，
\[
\{f+g>a\}=\bigcup_{r\in\mathbb Q}\bigl(\{f>r\}\cap\{g>a-r\}\bigr),
\]
证明如下：若 \(f(x)+g(x)>a\)，取有理数 \(r\) 满足 \(f(x)>r>a-g(x)\)，则 \(x\) 属于右端；反之显然。故 \(f+g\) 可测；\(cf\) 与 \(|f|\) 的可测性直接由定义或
\[
\{|f|>a\}=\{f>a\}\cup\{f<-a\}
\]
得到。乘积由
\[
fg=\frac12\bigl((f+g)^2-f^2-g^2\bigr)
\]
及平方函数连续可测得到。\(\{f\vee g>a\}=\{f>a\}\cup\{g>a\}\)，\(\{f\wedge g>a\}=\{f>a\}\cap\{g>a\}\)，故最值可测。

2：对 Borel 集 \(B\subseteq[-\infty,\infty]\)，\((\varphi\circ f)^{-1}(B)=f^{-1}(\varphi^{-1}(B))\in\mathcal A\)。

3：对 \(a\in\mathbb R\)，
\[
\{\sup_nf_n>a\}=\bigcup_n\{f_n>a\},\qquad
\{\inf_nf_n<a\}=\bigcup_n\{f_n<a\},
\]
故上下确界可测。又
\[
\limsup_nf_n=\inf_{n\ge1}\sup_{k\ge n}f_k,\qquad
\liminf_nf_n=\sup_{n\ge1}\inf_{k\ge n}f_k
\]
由已证的上下确界可测性得到。若 \(f_n\to f\) 处处成立，则 \(f=\limsup_nf_n\) 可测。

:::def 定义 3.1.4（简单函数）
形如
\[
s=\sum_{i=1}^m a_i\,1_{A_i}
\]
的函数称为**简单函数**，其中 \(a_i\in\mathbb R\)，\(A_i\in\mathcal A\) 两两不交。当所有 \(a_i\ge0\) 时，称 \(s\) 为非负简单函数。若 \(a_i\) 两两不同且 \(A_i=\{s=a_i\}\)，则称之为 \(s\) 的**标准表示**。标准表示中值为 \(0\) 的项可省略。
:::

简单函数可测当且仅当每个 \(A_i\) 可测，因为 \(s\) 在 \(A_i\) 上取常值 \(a_i\)。指标函数的可测性与集合可测性等价：对 \(a\in\mathbb R\)，\(\{1_A>a\}\) 必为 \(\varnothing\)、\(A\) 或 \(X\) 之一（视 \(a<0\)、\(0\le a<1\)、\(a\ge1\) 而定）。

:::thm 定理 3.1.5（简单函数逼近）
设 \(f:X\to[0,\infty]\) 可测。则存在非负简单函数列 \(s_n\)，使对一切 \(x\in X\)
\[
0\le s_1(x)\le s_2(x)\le\cdots\le f(x),\qquad \lim_{n\to\infty}s_n(x)=f(x).
\]
若 \(f\) 有界，则还可要求 \(s_n\to f\) 一致收敛。
:::

事实上，对 \(n\ge1\)，定义
\[
s_n(x):=\begin{cases}
\dfrac{k}{2^n},& \dfrac{k}{2^n}\le f(x)<\dfrac{k+1}{2^n},\quad 0\le k<n2^n,\\[1ex]
n,& f(x)\ge n.
\end{cases}
\]
则 \(s_n\) 只取有限个非负值，每个取值集合都是 \(f\) 的可测原像的并，故 \(s_n\) 是非负简单函数；且显然 \(s_n\le f\)。若 \(f(x)<\infty\)，取 \(n>f(x)\)，则
\[
f(x)-\frac1{2^n}\le s_n(x)\le f(x);
\]
若 \(f(x)=\infty\)，则 \(s_n(x)=n\)。由二进制细分立即可见 \(s_n(x)\le s_{n+1}(x)\)，故 \(s_n\uparrow f\)。当 \(f\) 有界且 \(n>\|f\|_\infty\) 时，上述第一段估计对一切 \(x\) 成立，于是 \(s_n\to f\) 一致。

:::prop 命题 3.1.6（几乎处处修改与几乎处处极限）
设 \(\mu\) 完备。

1. 若 \(f\) 可测，\(g:X\to[-\infty,\infty]\) 满足 \(g=f\) \(\mu\)-a.e.，则 \(g\) 可测。
2. 若 \(f_n:X\to[-\infty,\infty]\) 可测，且 \(f_n\to f\) \(\mu\)-a.e.，则 \(f\) 可测。
:::

事实上，1：设 \(N=\{g\ne f\}\) 为零测集。对 \(a\in\mathbb R\)，
\[
\{g>a\}\triangle\{f>a\}\subseteq N.
\]
右边是零测集；由完备性，其任意子集可测，故 \(\{g>a\}\in\mathcal A\)。

2：令 \(g:=\limsup_nf_n\)。由命题 3.1.3，\(g\) 可测。在极限存在的全测集上，\(g=f\)；故 \(f=g\) a.e.，由 1 知 \(f\) 可测。

:::ex 例 3.1.7（指示函数与不可测集）
(i) 子集 \(A\subseteq X\) 可测当且仅当 \(1_A\) 可测。(ii) 在 \(\mathbb R\) 上，\(1_{\mathbb Q}\) 可测，因为 \(\mathbb Q\) 是可数集，从而是 Borel 集。(iii) 若 \(V\) 是定理 2.4.3 的 Vitali 集，则 \(1_V\) 不可测。
:::

事实上，(i) 的验证已见定义 3.1.4 之后；(ii) 每个单点集是闭集，故 \(\mathbb Q\) 是可数个闭集的并，属于 Borel σ-代数；(iii) 由 (i) 与 \(V\) 不可测直接得到。

## 3.2 非负函数的积分

:::def 定义 3.2.1（简单函数的积分）
设 \(s=\sum_{i=1}^m a_i1_{A_i}\) 是非负简单函数，其中 \(a_i\ge0\)、\(A_i\) 两两不交可测。定义
\[
\int_X s\,d\mu:=\sum_{i=1}^m a_i\mu(A_i)\in[0,\infty],
\]
约定 \(0\cdot\infty=0\)。当取标准表示时，此值与表示无关。对可测集 \(A\)，定义 \(\int_A s\,d\mu:=\int_X s1_A\,d\mu\)。
:::

由于 \(A_i\) 两两不交，若把两个值相同的集合合并，上式不变；而不同表示可通过取公共加细得到，故积分良定义。接下来对非负可测函数取上确界。

:::def 定义 3.2.2（非负可测函数的积分）
设 \(f:X\to[0,\infty]\) 可测。定义
\[
\int_X f\,d\mu:=\sup\left\{\int_X s\,d\mu:\ 0\le s\le f,\ s\text{ 为非负简单函数}\right\}\in[0,\infty].
\]
对可测集 \(A\)，令 \(\int_A f\,d\mu:=\int_X f1_A\,d\mu\)。若积分有限，称 \(f\) 可积（暂限于非负函数）。
:::

:::thm 定理 3.2.3（单调收敛定理 / Beppo Levi）
设 \(f_n:X\to[0,\infty]\) 可测，且 \(0\le f_1\le f_2\le\cdots\)，\(f_n\to f\) 处处成立。则 \(f\) 可测，且
\[
\int_X f\,d\mu=\lim_{n\to\infty}\int_X f_n\,d\mu\in[0,\infty].
\]
:::

事实上，由命题 3.1.3，\(f=\sup_nf_n\) 可测。单调性给出 \(\int f_n\le\int f\) 与极限存在，且 \(\lim_n\int f_n\le\int f\)。

反向不等式：任取非负简单函数 \(s\le f\)，任取 \(c\in(0,1)\)，令
\[
E_n:=\{f_n\ge cs\}\in\mathcal A.
\]
由于 \(f_n\uparrow f\) 且 \(s\) 有限取值，集合列 \(E_n\uparrow X\)：若 \(s(x)=0\) 则 \(x\in E_n\)；若 \(s(x)>0\)，由 \(f_n(x)\to f(x)\ge s(x)>cs(x)\)，当 \(n\) 充分大时 \(f_n(x)\ge cs(x)\)。于是 \(E_n\uparrow X\)。而
\[
\int f_n\,d\mu\ge\int_{E_n}f_n\,d\mu\ge c\int_{E_n}s\,d\mu.
\]
写 \(s=\sum_i a_i1_{A_i}\)，则
\[
\int_{E_n}s\,d\mu=\sum_i a_i\mu(A_i\cap E_n)\longrightarrow\sum_i a_i\mu(A_i)=\int s\,d\mu
\]
由测度的下连续性（命题 2.1.3）得到。故
\[
\liminf_n\int f_n\,d\mu\ge c\int s\,d\mu.
\]
令 \(c\uparrow1\)，再对所有 \(s\le f\) 取上确界，得 \(\lim_n\int f_n\ge\int f\)。结合已证的反向不等式即得结论。

:::lem 引理 3.2.4（Fatou 引理）
设 \(f_n:X\to[0,\infty]\) 可测。则
\[
\int_X\liminf_{n\to\infty}f_n\,d\mu
\le\liminf_{n\to\infty}\int_X f_n\,d\mu.
\]
:::

事实上，令 \(g_n:=\inf_{k\ge n}f_k\)。则 \(g_n\) 可测，\(0\le g_1\le g_2\le\cdots\)，且 \(g_n\uparrow g:=\liminf_nf_n\)。由单调收敛定理，
\[
\int g\,d\mu=\lim_n\int g_n\,d\mu.
\]
而对每个 \(n\)，\(g_n\le f_k\) 对所有 \(k\ge n\) 成立，故
\[
\int g_n\,d\mu\le\inf_{k\ge n}\int f_k\,d\mu.
\]
取 \(n\to\infty\)，得
\[
\int g\,d\mu\le\lim_{n\to\infty}\inf_{k\ge n}\int f_k\,d\mu=\liminf_{k\to\infty}\int f_k\,d\mu.
\]

:::prop 命题 3.2.5（非负积分的基本性质）
设 \(f,g:X\to[0,\infty]\) 可测，\(a,b\ge0\)。则：

1. \(f\le g\Rightarrow\int f\le\int g\)，且 \(\int(af+bg)=a\int f+b\int g\)。
2. 对 \(t>0\)，有 Markov 不等式
\[
\mu(\{f\ge t\})\le\frac1t\int_X f\,d\mu.
\]
特别地，\(\int_X f=0\) 当且仅当 \(f=0\) a.e.；若 \(\int_X f<\infty\)，则 \(f<\infty\) a.e.
3. 记 \(\nu(A):=\int_A f\,d\mu\)（\(A\in\mathcal A\)）。则 \(\nu\) 是 \(\mathcal A\) 上的测度。特别地，对两两不交的 \(A_n\in\mathcal A\)，
\[
\int_{\bigcup_nA_n}f\,d\mu=\sum_{n=1}^\infty\int_{A_n}f\,d\mu.
\]
:::

事实上，1：单调性由定义与简单函数积分的单调性得到。线性性：先设 \(f,g\) 为简单函数，把它们的公共加细写成简单函数，按定义直接验证；一般情形用定理 3.1.5 取简单函数 \(s_n\uparrow f\)、\(t_n\uparrow g\)，由单调收敛定理
\[
\int(af+bg)=\lim_n\int(as_n+bt_n)=a\int f+b\int g.
\]
更一般地，由单调收敛定理与 \(f\le g\) 得单调性。

2：在集合 \(\{f\ge t\}\) 上有 \(t\le f\)，故
\[
t\,\mu(\{f\ge t\})=\int_{\{f\ge t\}}t\,d\mu\le\int_{\{f\ge t\}}f\,d\mu\le\int_X f\,d\mu.
\]
若 \(\int f=0\)，则对每个 \(n\) 有 \(\mu(\{f\ge1/n\})=0\)，故
\[
\mu(\{f>0\})=\mu\Bigl(\bigcup_n\{f\ge1/n\}\Bigr)=0.
\]
反之，若 \(f=0\) a.e.，则任何简单函数 \(s\le f\) 几乎处处为 \(0\)，故 \(\int s=0\)，从而 \(\int f=0\)。若 \(\int f<\infty\)，则对每个 \(n\)，\(\mu(\{f\ge n\})\le\frac1n\int f\to0\)，故 \(f<\infty\) a.e.

3：\(\nu(\varnothing)=0\)。若 \(A_n\) 两两不交，令 \(F_N:=f1_{\bigcup_{k\le N}A_k}=\sum_{k\le N}f1_{A_k}\)；由简单函数情形的加性与单调收敛定理（\(F_N\uparrow f1_{\bigcup_kA_k}\)），
\[
\nu\Bigl(\bigcup_kA_k\Bigr)=\lim_N\int F_N\,d\mu
=\lim_N\sum_{k=1}^N\nu(A_k)=\sum_{k=1}^\infty\nu(A_k).
\]
故 \(\nu\) 是测度。

:::ex 例 3.2.6（计数测度与 Dirac 测度上的积分）
(i) 在 \(\mathbb N\) 上取计数测度 \(\#\)。对非负可测 \(f:\mathbb N\to[0,\infty]\)，
\[
\int_{\mathbb N}f\,d\#=\sum_{n=0}^\infty f(n)\in[0,\infty],
\]
其中右边按上确界 \(\sup_N\sum_{n=0}^Nf(n)\) 理解。(ii) 对 Dirac 测度 \(\delta_x\)，
\[
\int_X f\,d\delta_x=f(x)\qquad (f\ge0\text{ 可测}).
\]
(iii) 若 \(\mu=\sum_{n=1}^\infty c_n\delta_{x_n}\)（\(c_n\ge0\)），则 \(\int f\,d\mu=\sum_nc_nf(x_n)\)。
:::

事实上，(i) 由单调收敛定理与有限和直接得到；(ii)、(iii) 由简单函数的定义：\(\delta_x(A)=1\) 当且仅当 \(x\in A\)，以及逐项相加的可数可加性得到。

## 3.3 可积函数与收敛定理

:::def 定义 3.3.1（可积函数与积分）
设 \(f:X\to[-\infty,\infty]\) 可测。令
\[
f^+:=\max(f,0),\qquad f^-:=\max(-f,0),
\]
则 \(f^\pm\ge0\) 可测，\(f=f^+-f^-\)，\(|f|=f^++f^-\)。若 \(\int f^+\) 与 \(\int f^-\) 不同时为 \(\infty\)，定义
\[
\int_X f\,d\mu:=\int_X f^+\,d\mu-\int_X f^-\,d\mu\in[-\infty,\infty].
\]
若两者都有限（等价于 \(\int|f|<\infty\)），则称 \(f\) **可积**，记作 \(f\in L^1(X,\mathcal A,\mu)\)，或简记 \(f\in L^1(\mu)\)。对可测集 \(A\)，令 \(\int_A f\,d\mu:=\int_X f1_A\,d\mu\)。
:::

之后遇到复值函数时，定义 \(\int f:=\int\Re f+i\int\Im f\)（须实、虚部均可积），并按实部与虚部逐条应用本节结论。以下若不作说明，函数取值于 \([-\infty,\infty]\)。

:::prop 命题 3.3.2（可积函数的基本性质）
设 \(f,g\in L^1(\mu)\)，\(a,b\in\mathbb R\)。则：

1. \(af+bg\in L^1(\mu)\)，且 \(\int(af+bg)=a\int f+b\int g\)；并且
\[
\left|\int_X f\,d\mu\right|\le\int_X|f|\,d\mu.
\]
2. 若 \(f\le g\) a.e.，则 \(\int f\le\int g\)。若 \(f=0\) a.e.，则 \(\int f=0\)。
3. 积分的绝对连续性：对每个 \(\varepsilon>0\)，存在 \(\delta>0\)，使得 \(A\in\mathcal A\)、\(\mu(A)<\delta\) 时
\[
\int_A|f|\,d\mu<\varepsilon.
\]
4. 对两两不交的 \(A_n\in\mathcal A\)，\(\int_{\bigcup_nA_n}f\,d\mu=\sum_{n=1}^\infty\int_{A_n}f\,d\mu\)（右端绝对收敛）；并且 \(A\mapsto\int_Af\,d\mu\) 是 \(A\) 上的可数可加集函数。
:::

事实上，1：先看非负情形 \(f,g\ge0\)，由命题 3.2.5 的线性性即得。一般情形把 \(f,g\) 写成正负部分之差，注意 \(|f+g|\le|f|+|g|\) 保证可积，并把正部分与负部分配对，利用 \(\int|f|<\infty,\int|g|<\infty\) 得线性性。三角不等式由
\[
\Bigl|\int f^+-\int f^-\Bigr|\le\int f^++\int f^-=\int|f|
\]
得到。

2：若 \(f\le g\)，则 \(g-f\ge0\)；由 1 得 \(\int g-\int f=\int(g-f)\ge0\)。若 \(f=0\) a.e.，则 \(f^\pm=0\) a.e.，由命题 3.2.5 得积分为 \(0\)。

3：取非负简单函数 \(0\le s\le|f|\) 使
\[
\int_X(|f|-s)\,d\mu<\frac{\varepsilon}{2}.
\]
设 \(s\le M\)。对 \(\mu(A)<\delta\)，
\[
\int_A|f|\,d\mu\le\int_A s\,d\mu+\frac{\varepsilon}{2}
\le M\mu(A)+\frac{\varepsilon}{2}.
\]
取 \(\delta:=\varepsilon/(2(M+1))\)，即得 \(\int_A|f|<\varepsilon\)。

4：由 1 知 \(f1_A\in L^1\)，且 \(\int_A f=\int f1_A\)。令 \(A=\bigcup_nA_n\)（两两不交），则
\[
f1_A=\sum_{n=1}^\infty f1_{A_n}\quad\text{a.e.},
\]
且部分和的绝对值不超过 \(|f|1_A\in L^1\)。对 \(f^+\)、\(f^-\) 分别应用单调收敛定理并相减，得
\[
\int_A f\,d\mu=\sum_{n=1}^\infty\int_{A_n}f\,d\mu,
\]
并且由
\[
\sum_{n=1}^N\Bigl|\int_{A_n}f\,d\mu\Bigr|\le\sum_{n=1}^N\int_{A_n}|f|\,d\mu\le\int_A|f|\,d\mu<\infty
\]
知右端绝对收敛。集函数的可数可加性即由此式与 \(\int_\varnothing f=0\) 给出。

:::thm 定理 3.3.3（控制收敛定理 / Lebesgue）
设 \(f_n:X\to[-\infty,\infty]\) 可测，\(f_n\to f\) \(\mu\)-a.e.，且存在 \(g\in L^1(\mu)\) 使
\[
|f_n|\le g\quad\text{a.e.}\qquad(n\ge1).
\]
则 \(f\in L^1(\mu)\)，并且
\[
\lim_{n\to\infty}\int_X f_n\,d\mu=\int_X f\,d\mu.
\]
此外，\(\int_X|f_n-f|\,d\mu\to0\)（\(L^1\) 收敛）。
:::

事实上，由命题 3.1.6 知 \(f\) 可测。在零测集外同时有 \(f_n\to f\) 与 \(|f_n|\le g\)，故 \(|f|\le g\) a.e.，从而 \(f\in L^1\)。令 \(h_n:=2g-|f_n-f|\ge0\) a.e.。由 \(f_n\to f\) a.e. 得 \(h_n\to2g\) a.e.，由 Fatou 引理，
\[
\int 2g\,d\mu\le\liminf_{n\to\infty}\int h_n\,d\mu
=2\int g\,d\mu-\limsup_{n\to\infty}\int|f_n-f|\,d\mu.
\]
因 \(\int g<\infty\)，移项得 \(\limsup_n\int|f_n-f|\le0\)，故 \(\int|f_n-f|\to0\)。再由
\[
\Bigl|\int f_n\,d\mu-\int f\,d\mu\Bigr|\le\int|f_n-f|\,d\mu
\]
得到积分的收敛。

:::cor 推论 3.3.4（有界收敛定理）
设 \(\mu(X)<\infty\)，\(f_n:X\to[-\infty,\infty]\) 可测，\(f_n\to f\) a.e.，且存在常数 \(M\ge0\) 使 \(|f_n|\le M\) a.e.。则 \(f\in L^1(\mu)\)，且 \(\int f_n\to\int f\)。
:::

事实上，取 \(g\equiv M\)，则 \(g\in L^1(\mu)\)，由控制收敛定理即得。

:::thm 定理 3.3.5（Egorov 定理）
设 \(\mu(X)<\infty\)，\(f_n,f:X\to[-\infty,\infty]\) 可测且有限 a.e.，并且 \(f_n\to f\) a.e.。则对每个 \(\varepsilon>0\)，存在可测集 \(E\subseteq X\) 使
\[
\mu(E)<\varepsilon,\qquad f_n\to f\ \text{在 } X\setminus E \text{ 上一致收敛}.
\]
:::

事实上，取零测集 \(N\) 使在 \(X\setminus N\) 上 \(f_n\to f\) 且各函数有限。记 \(X_0:=X\setminus N\)。对 \(j,k\ge1\)，令
\[
A_{j,k}:=\bigcup_{n\ge j}\bigl\{x\in X_0:\ |f_n(x)-f(x)|\ge 1/k\bigr\}.
\]
对固定 \(k\)，\(A_{j,k}\) 随 \(j\) 单调下降。若 \(x\in\bigcap_jA_{j,k}\)，则 \(x\in X_0\) 且有无穷多个 \(n\) 满足 \(|f_n(x)-f(x)|\ge1/k\)，与 \(f_n(x)\to f(x)\) 矛盾。故 \(\bigcap_jA_{j,k}=\varnothing\)。由 \(\mu(X_0)<\infty\) 与测度的上连续性，\(\mu(A_{j,k})\to0\)（\(j\to\infty\)）。取 \(j_k\) 使
\[
\mu(A_{j_k,k})<\frac{\varepsilon}{2^k}.
\]
令
\[
E:=N\cup\bigcup_{k=1}^\infty A_{j_k,k}.
\]
则 \(\mu(E)\le\sum_k\mu(A_{j_k,k})<\varepsilon\)。在 \(X\setminus E\) 上，对每个 \(k\)，当 \(n\ge j_k\) 时，由于 \(x\notin A_{j_k,k}\)，有 \(|f_n(x)-f(x)|<1/k\)。给定 \(\eta>0\)，取 \(k>1/\eta\)，则一切 \(n\ge j_k\) 都有 \(|f_n(x)-f(x)|<\eta\)，且此界与 \(x\) 无关；故 \(f_n\to f\) 在 \(X\setminus E\) 上一致。

:::thm 定理 3.3.6（Lusin 定理的陈述）
设 \(f:\mathbb R^d\to\mathbb R\) 可测、有限 a.e.，且在某有限测度集之外为 \(0\)。则对每个 \(\varepsilon>0\)，存在紧支连续函数 \(g\in C_c(\mathbb R^d)\)，使
\[
m_d\bigl(\{x\in\mathbb R^d: f(x)\ne g(x)\}\bigr)<\varepsilon.
\]
:::

证明从略：先用简单函数逼近 \(f\)；对简单函数的每个有限测度水平集，用正则性（定理 2.3.5）取紧集从内逼近、开集从外逼近，并用 Tietze 延拓定理构造连续函数；最后令支撑稍加放大并用有限和逼近。此定理本册后续不调用。事实上，\(C_c(\mathbb R^d)\) 在 \(L^p(\mathbb R^d)\) 中的稠密性（定理 4.2.5）将由正则性直接证明，不需要 Lusin 定理。

## 3.4 收敛模式与反例

:::def 定义 3.4.1（几种收敛模式）
设 \(f_n,f:X\to[-\infty,\infty]\) 可测且有限 a.e.。称：

- \(f_n\to f\) **几乎处处**（记 \(f_n\to f\) a.e.），若存在零测集 \(N\) 使在 \(X\setminus N\) 上 \(f_n(x)\to f(x)\)；
- \(f_n\to f\) **依测度**，若对每个 \(\varepsilon>0\)，
\[
\mu\bigl(\{|f_n-f|\ge\varepsilon\}\bigr)\longrightarrow0\qquad(n\to\infty);
\]
- 对 \(1\le p<\infty\)，\(f_n\to f\) **在 \(L^p\) 中**，若 \(\int|f_n-f|^p\,d\mu\to0\)；对 \(p=\infty\)，若 \(\|f_n-f\|_\infty\to0\)；
- 称在 \(X\) 上一致收敛，若 \(\sup_{x\in X}|f_n(x)-f(x)|\to0\)；称逐点收敛，若对每个 \(x\) 有 \(f_n(x)\to f(x)\)。
:::

注意一致收敛推出逐点收敛，逐点收敛推出几乎处处收敛；反向均不成立。以下将看到，依测度收敛与几乎处处收敛之间只差一个子列，而 \(L^p\) 收敛比依测度收敛强。

:::prop 命题 3.4.2（几乎处处收敛与依测度收敛）
设 \(f_n,f\) 可测且有限 a.e.。

1. 若 \(\mu(X)<\infty\) 且 \(f_n\to f\) a.e.，则 \(f_n\to f\) 依测度。
2. 若 \(f_n\to f\) 依测度，则存在子列 \(f_{n_k}\) 使 \(f_{n_k}\to f\) a.e.
:::

事实上，1：给定 \(\eta>0\)，取 \(\varepsilon=\eta\) 应用 Egorov 定理（定理 3.3.5），得到可测集 \(E\) 使 \(\mu(E)<\eta\)，且 \(f_n\to f\) 在 \(X\setminus E\) 上一致。于是对给定 \(\varepsilon>0\)，存在 \(N\) 使 \(n\ge N\) 时在 \(X\setminus E\) 上 \(|f_n-f|<\varepsilon\)，故
\[
\mu(\{|f_n-f|\ge\varepsilon\})\le\mu(E)<\eta.
\]
由 \(\eta\) 任意，\(f_n\to f\) 依测度。

2：因 \(f_n\to f\) 依测度，可取严格递增的 \(n_k\) 使
\[
\mu\bigl(\{|f_{n_k}-f|\ge2^{-k}\}\bigr)<2^{-k}.
\]
由 Borel–Cantelli 引理：若可测集 \(A_k\) 满足 \(\sum_k\mu(A_k)<\infty\)，则
\[
\mu\Bigl(\bigcap_{N=1}^\infty\bigcup_{k\ge N}A_k\Bigr)=0.
\]
实际上，对每个 \(N\)，
\[
\mu\Bigl(\bigcap_{N=1}^\infty\bigcup_{k\ge N}A_k\Bigr)
\le\mu\Bigl(\bigcup_{k\ge N}A_k\Bigr)
\le\sum_{k\ge N}\mu(A_k)\longrightarrow0\quad(N\to\infty),
\]
故其测度为 \(0\)。取 \(A_k=\{|f_{n_k}-f|\ge2^{-k}\}\)，则 \(\sum_k2^{-k}<\infty\)，故除去一个零测集后，对所有充分大的 \(k\) 都有 \(|f_{n_k}-f|<2^{-k}\)。因此 \(f_{n_k}\to f\) a.e.

:::prop 命题 3.4.3（\(L^p\) 收敛与依测度收敛）
设 \(1\le p<\infty\)，\(f_n\to f\) 在 \(L^p\) 中。则：

1. 对任意 \(t>0\)，
\[
\mu(\{|f_n-f|\ge t\})\le\frac{1}{t^p}\|f_n-f\|_p^p\longrightarrow0;
\]
故 \(f_n\to f\) 依测度，并且存在子列几乎处处收敛。
2. 当 \(p=\infty\) 时，\(\|f_n-f\|_\infty\to0\) 同样推出 \(f_n\to f\) 依测度。
:::

事实上，1：对非负可测的 \(|f_n-f|\)，由 \(t^p1_{\{|f_n-f|\ge t\}}\le|f_n-f|^p\) 积分得 Markov 不等式
\[
t^p\mu(\{|f_n-f|\ge t\})\le\int|f_n-f|^p\,d\mu.
\]
两边除以 \(t^p\) 即得。子列几乎处处收敛由命题 3.4.2 的第 2 条得到。

2：若 \(\|f_n-f\|_\infty\to0\)，则对每个 \(t>0\)，当 \(n\) 充分大时 \(|f_n-f|\le\|f_n-f\|_\infty<t\) a.e.，故 \(\mu(\{|f_n-f|\ge t\})=0\)。

:::thm 定理 3.4.4（控制收敛的 \(L^1\) 形式）
设 \(f_n\to f\) a.e.，且 \(|f_n|\le g\) a.e.（\(g\in L^1(\mu)\)）。则
\[
\|f_n-f\|_1=\int_X|f_n-f|\,d\mu\longrightarrow0.
\]
:::

事实上，这正是定理 3.3.3 证明中已经得到的结论；也可对 \(2g-|f_n-f|\ge0\) 应用 Fatou 引理重证一次。这里强调：在有限测度空间上，若 \(f_n\to f\) a.e. 且一致有界，则由有界收敛定理，\(f_n\to f\) 在 \(L^1\) 中。

:::ex 例 3.4.5（几乎处处收敛但不 \(L^1\) 收敛；Fatou 严格）
在 \(X=(0,1)\) 上取 Lebesgue 测度，令
\[
f_n(x):=n\,1_{(0,1/n)}(x).
\]
则对每个 \(x\in(0,1)\)，当 \(n>1/x\) 时 \(f_n(x)=0\)，故 \(f_n\to0\) 处处成立；但
\[
\int_{(0,1)}f_n\,dm=1\qquad(n\ge1),
\]
所以 \(f_n\) 不在 \(L^1\) 中收敛到 \(0\)。同时
\[
\int\liminf_nf_n=0<1=\liminf_n\int f_n,
\]
Fatou 引理为严格不等式。并且不存在可积函数 \(g\) 控制所有 \(f_n\)：若 \(g\ge f_n\) a.e. 对一切 \(n\) 成立，则对 a.e. \(x\in(0,1)\) 有 \(g(x)\ge\lfloor1/(2x)\rfloor\)；而右边在 \((0,1)\) 上积分发散。故控制收敛定理的条件不可省略。
:::

:::ex 例 3.4.6（\(L^1\) 收敛但不几乎处处收敛；依测度但不几乎处处收敛）
在 \([0,1]\) 上取 Lebesgue 测度。把 \(n\ge1\) 唯一写成 \(n=2^k+j\)，其中 \(k\ge0\)、\(0\le j<2^k\)，令
\[
A_n:=\Bigl[\frac{j}{2^k},\frac{j+1}{2^k}\Bigr],\qquad f_n:=1_{A_n}.
\]
则 \(\int_{[0,1]}f_n\,dm=2^{-k}\to0\)（\(k\to\infty\)），故 \(f_n\to0\) 在 \(L^1\) 中，并且由命题 3.4.3 也依测度收敛。然而对每个非二进点 \(x\in[0,1]\)，在每一层 \(k\) 中恰有一个区间 \(A_n\) 含 \(x\)，故 \(f_n(x)\) 沿该层取值为 \(1\)，而在同层的其他区间取值为 \(0\)；因此 \(f_n(x)\) 不收敛。故 \(L^1\) 收敛（以及依测度收敛）不推出几乎处处收敛。
:::

:::ex 例 3.4.7（无限测度空间上几乎处处收敛不推出依测度收敛）
在 \(\mathbb R\) 上取 Lebesgue 测度，令 \(f_n=1_{[n,\infty)}\)。则对每个 \(x\in\mathbb R\)，当 \(n>x\) 时 \(f_n(x)=0\)，所以 \(f_n\to0\) 处处成立；但对每个 \(n\)，
\[
m(\{|f_n-0|\ge1/2\})=m([n,\infty))=\infty,
\]
故 \(f_n\) 不依测度收敛于 \(0\)。这与命题 3.4.2 中 \(\mu(X)<\infty\) 的假设形成对照。
:::

## 本章要点
- 可测函数对代数运算、最值与上下确界封闭；非负可测函数是递增非负简单函数的极限。单调收敛定理与 Fatou 引理是积分论的两条基本极限定理。
- 可积函数写成 \(f^+-f^-\)；积分线性、单调、绝对连续且关于定义域可数可加。控制收敛定理、有界收敛定理与 Egorov 定理是主要收敛定理；Lusin 定理本册只陈述。
- 几乎处处收敛与依测度收敛在有限测度下相联系；依测度收敛有 a.e. 收敛子列；\(L^p\) 收敛推出依测度收敛。反例：\(n1_{(0,1/n)}\)、二进“打字机”序列、\(1_{[n,\infty)}\)。
