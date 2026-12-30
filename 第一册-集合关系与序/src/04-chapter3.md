# 第 3 章　实数作为完备全序域

> 前两章给了集合、关系、序与基数。本章在这些基础上构造实数系 \(\mathbb R\)，并说明它为什么同时承载代数、序与拓扑三种结构。Dedekind 分割是主构造，Cauchy 完备化作为对照构造；最后证明完备 Archimedes 有序域在同构意义下唯一，从而使后续各册可以放心地使用“那个实数系”。

## 3.1 有理数域

自然数 \(\omega\) 上的加法与乘法由 Peano 算术的唯一递归定义给出；这一构造的详细展开属于第 II 册。这里直接使用其标准结果：\((\omega,+,\cdot)\) 是交换半环。为构造整数，考虑 \(\omega\times\omega\) 上的关系
\[
(a,b)\sim(c,d)\quad\Longleftrightarrow\quad a+d=b+c.
\]
它显然是等价关系；等价类记作 \([a,b]\)，并以 \([a,b]+[c,d]:=[a+c,b+d]\)、\([a,b]\cdot[c,d]:=[ac+bd,ad+bc]\) 定义运算；等价类 \([a,a]\) 记作 \(0\)，\([a,b]\) 的加法逆元是 \([b,a]\)。这给出整数环 \(\mathbb Z\)。

:::def 定义 3.1.1（有理数域）
在 \(\mathbb Z\times(\mathbb Z\setminus\{0\})\) 上定义
\[
(a,b)\sim(c,d)\quad\Longleftrightarrow\quad ad=bc.
\]
等价类记作 \(\frac ab\)。定义
\[
\frac ab+\frac cd:=\frac{ad+bc}{bd},\qquad
\frac ab\cdot\frac cd:=\frac{ac}{bd},
\]
并规定 \(\frac ab\le\frac cd\) 当且仅当 \(b,d>0\) 时 \(ad\le bc\)。所得商集记作 \(\mathbb Q\)，称为**有理数域**。
:::

上述定义与代表元的选取无关，这一检验是整数运算结合律与分配律的直接推论。\(\mathbb Q\) 配备加法、乘法、零元与一元，满足域公理：加法与乘法各自交换、结合，乘法对加法分配，每个非零元素有乘法逆元。这些公理的逐条验证已包含在商结构的构造中，这里不重复。

:::def 定义 3.1.2（有序域）
一个域 \(K\) 称为**有序域**，若 \(K\) 上有一个全序 \(\le\)，满足：

1. 对任意 \(a,b,c\in K\)，\(a\le b\Rightarrow a+c\le b+c\)；
2. 对任意 \(a,b\in K\)，\(0\le a\land 0\le b\Rightarrow 0\le ab\)。

域中满足 \(x>0\) 的元素称为正，\(x<0\) 的称为负。
:::

:::prop 命题 3.1.3（\(\mathbb Q\) 是有序域）
\(\mathbb Q\) 在定义 3.1.1 的运算与序下是有序域；\(\mathbb Q\) 是 Archimedes 的，且任意两个有理数之间存在有理数（即 \(\mathbb Q\) 在自身中稠密）。
:::

事实上，序的相容性由正整数的不等式运算直接得到。Archimedes 性：对 \(q\in\mathbb Q\)，写 \(q=a/b\) 且 \(b>0\)。若 \(q<0\)，取 \(n=0\in\omega\) 即有 \(q<n\)；若 \(q\ge0\)，取 \(n=a+1\in\omega\)，则 \((a+1)b=ab+b>a\)，故 \(n>q\)。稠密性：若 \(p<q\)，则 \(p<\frac{p+q}{2}<q\)。

:::prop 命题 3.1.4（\(\sqrt2\) 非有理）
不存在 \(q\in\mathbb Q\) 满足 \(q^{2}=2\)。
:::

事实上，若 \(q=a/b\) 且 \(a,b\in\mathbb Z\)、\(b\neq0\)，可约去公因子使 \(a,b\) 互素且 \(b>0\)。由 \((a/b)^{2}=2\) 得 \(a^{2}=2b^{2}\)，故 \(a^{2}\) 为偶数，从而 \(a\) 为偶数。写 \(a=2c\)，代回得 \(4c^{2}=2b^{2}\)，即 \(b^{2}=2c^{2}\)，同样得 \(b\) 为偶数，与 \(a,b\) 互素矛盾。

:::rem 注 3.1.5（有理数的“空隙”）
集合
\[
S:=\{q\in\mathbb Q:q^{2}<2\text{ 且 }q>0\}
\]
在 \(\mathbb Q\) 中有上界（例如 \(2\)），但没有最小上界。事实上，若 \(u\in\mathbb Q\) 是 \(S\) 的上确界，则 \(u^{2}<2\) 时可在 \(u\) 与 \(2\) 之间取有理数 \(u+\delta\) 仍在 \(S\) 中（取 \(\delta>0\) 足够小使 \((u+\delta)^2<2\)），与 \(u\) 是上界矛盾；\(u^{2}>2\) 时可在 \(u\) 附近取更小的有理数仍为 \(S\) 的上界，与 \(u\) 是最小上界矛盾；而 \(u^{2}=2\) 被 3.1.4 排除。Dedekind 分割正是把这些缺口完备化。
:::

## 3.2 Dedekind 分割构造

:::def 定义 3.2.1（Dedekind 分割）
\(\mathbb Q\) 的一个 **Dedekind 分割**（简称分割）是子集 \(L\subseteq\mathbb Q\)，满足：

1. \(L\neq\varnothing\) 且 \(L\neq\mathbb Q\)；
2. 若 \(x\in L\)、\(y\in\mathbb Q\) 且 \(y<x\)，则 \(y\in L\)（向下封闭）；
3. \(L\) 没有最大元。
:::

条件 2 与 3 合起来，正的缺口的精确含义是：\(L\) 是一个非空、真、向下封闭且无最大元的下集。对 \(q\in\mathbb Q\)，令
\[
q^{*}:=\{x\in\mathbb Q:x<q\}.
\]
则 \(q^{*}\) 是分割；称它为有理分割。映射 \(q\mapsto q^{*}\) 是单射（若 \(q<r\)，由稠密性取 \(x\) 使 \(q<x<r\)，则 \(x\in r^{*}\setminus q^{*}\)）。

:::def 定义 3.2.2（实数集）
令 \(\mathbb R\) 为 \(\mathbb Q\) 的一切 Dedekind 分割所成的集合，并在 \(\mathbb R\) 上定义
\[
L\le M\quad:\Longleftrightarrow\quad L\subseteq M.
\]
元素 \(L\in\mathbb R\) 称为**实数**；为书写方便，常把分割与它代表的实数用同一个字母表示。
:::

:::prop 命题 3.2.3（序是全序）
\((\mathbb R,\le)\) 是全序集。
:::

事实上，自反与传递由包含关系得到。反对称性：若 \(L\subseteq M\) 且 \(M\subseteq L\)，则 \(L=M\)。对全序性，设 \(L,M\) 不相等且 \(L\nsubseteq M\)、\(M\nsubseteq L\)。取 \(x\in L\setminus M\)、\(y\in M\setminus L\)。由 \(L\) 向下封闭及 \(x\in L,y\notin L\)，不可能 \(y<x\)，故 \(x\le y\)；由 \(M\) 向下封闭及 \(y\in M,x\notin M\)，不可能 \(x<y\)，故 \(y\le x\)。于是 \(x=y\)，但 \(x\in L\) 而 \(y\in M\setminus L\)，矛盾。故任意两个分割可比较。

:::def 定义 3.2.4（加法与加法逆）
对 \(L,M\in\mathbb R\)，定义
\[
L+M:=\{x+y:x\in L,\ y\in M\},
\]
并定义
\[
-L:=\{q\in\mathbb Q:\exists u\in\mathbb Q\setminus L,\ q<-u\}.
\]
记 \(0^{*}:=\{q\in\mathbb Q:q<0\}\)。
:::

可以逐条验证 \(L+M\) 与 \(-L\) 仍是分割，并且
\[
L+(-L)=0^{*}.
\]
这里给出验证思路：\(L+M\) 向下封闭且非空；取 \(u\notin L,v\notin M\)，则对任意 \(x\in L,y\in M\) 有 \(x<u,y<v\)，故 \(x+y<u+v\)，于是 \(u+v\notin L+M\)，所以它是真下集；若 \(x+y\) 是其中元素，取 \(x'>x\) 仍在 \(L\) 中（\(L\) 无最大元）即得更大的元素仍在 \(L+M\) 中，故无最大元。对 \(-L\)：若 \(q\in-L\)，取 \(u\notin L\) 使 \(q<-u\)；若 \(q'<q\)，则 \(q'<-u\)，故向下封闭；非空且不等于 \(\mathbb Q\) 由 \(L\neq\varnothing,\mathbb Q\) 与 \(u\notin L\) 的存在得到；若 \(q\in-L\) 且 \(q<-u\)，取有理数 \(q'\) 使 \(q<q'<-u\)，则 \(q'\in-L\)，故无最大元。若 \(x\in L\)、\(r\in-L\)，则存在 \(u\notin L\) 使 \(r<-u\)；若 \(x\ge u\)，由向下封闭便得 \(u\in L\)，矛盾，故 \(x<u\)，于是 \(x+r<0\)，这给出 \(L+(-L)\subseteq0^{*}\)。反方向可由有理数在分割边界附近的稠密性得到：任取 \(q<0\)，在 \(L\) 的非空下集与补集之间取有理数 \(x<u\) 足够接近，使 \(u-x<-q\)，则 \(x\in L\)、\(q-x<-u\) 给出 \(q-x\in-L\)，于是 \(q=x+(q-x)\in L+(-L)\)。

:::def 定义 3.2.5（乘法）
先对非负分割 \(L,M\ge0^{*}\) 定义
\[
LM:=\{q\in\mathbb Q:q<0\}\ \cup\
\{q\in\mathbb Q:\exists x\in L,\ \exists y\in M,\ x\ge0,\ y\ge0,\ q<xy\}.
\]
对一般 \(L,M\in\mathbb R\)，规定：
\[
LM:=\begin{cases}
LM\text{（按上式为非负乘积）},& L\ge0^{*},\ M\ge0^{*},\\
-\bigl((-L)M\bigr),& L<0^{*},\ M\ge0^{*},\\
-\bigl(L(-M)\bigr),& L\ge0^{*},\ M<0^{*},\\
(-L)(-M),& L<0^{*},\ M<0^{*}.
\end{cases}
\]
:::

这里 \(-L\) 是定义 3.2.4 中的加法逆元。上述定义在非负情形可验证为分割：它向下封闭、非空（含所有负数）、无最大元（若 \(q<0\)，取更大的负数仍在集合中；若 \(q\ge0\)，取更大的 \(q'<xy\) 即得），且不等于 \(\mathbb Q\)（取上界 \(u\notin L,v\notin M\)，非负元素 \(xy\) 被 \(uv\) 严格界住）。一般情形按符号归约即可。

:::thm 定理 3.2.6（\(\mathbb R\) 是完备全序域）
\(\mathbb R\) 在上述加法、乘法与序下是有序域，并且由 \(q\mapsto q^{*}\) 嵌入 \(\mathbb Q\)。此外 \(\mathbb R\) 满足**确界原理**：每个非空有上界的子集都有上确界。
:::

事实上，加法交换群公理由 3.2.4 直接得到；乘法交换、结合及分配律在非负情形由 \(\mathbb Q\) 的相应运算与稠密性得到，再按符号分情形验证。非零分割 \(L\) 有乘法逆元：对 \(L>0^{*}\)，令
\[
L^{-1}:=\{q\in\mathbb Q:q\le0\}\ \cup\
\{q\in\mathbb Q:q>0,\ \exists u\notin L\text{ 使 }qu<1\}.
\]
直接验证 \(LL^{-1}=1^{*}\)；负的情形由符号规则归约。序与运算的相容性由 \(\mathbb Q\) 中不等式的保持性以及取上确界的单调性得到。

下面验证确界原理。设 \(S\subseteq\mathbb R\) 非空且有上界，定义
\[
L_{S}:=\{q\in\mathbb Q:\exists s\in S,\ q<s\},
\]
其中 \(q<s\) 意为 \(q^{*}<s\)，即 \(q\in s\)。逐条验证 \(L_S\) 是分割：

- \(L_S\) 非空：取 \(s_0\in S\)；由于 \(s_0\) 是非空分割，取有理数 \(q<s_0\)，则 \(q\in L_S\)；
- \(L_S\neq\mathbb Q\)：取 \(S\) 的一个上界 \(b\in\mathbb R\)，并取有理数 \(r\notin b\)（于是 \(b<r^{*}\)）。对任意 \(s\in S\)，\(s\le b\)，故 \(q\in L_S\) 蕴含 \(q<s\le b<r^{*}\) 对某个 \(s\)，从而 \(q<r\)，即 \(L_S\subseteq r^{*}\)；
- \(L_S\) 向下封闭：若 \(q\in L_S\)，取 \(s\in S\) 使 \(q<s\)，则任意 \(q'<q\) 也有 \(q'<s\)；
- \(L_S\) 无最大元：若 \(q\in L_S\)，取 \(s\in S\) 使 \(q<s\)；由于 \(s\) 是分割且无最大元，取有理数 \(q'\) 使 \(q<q'<s\)，则 \(q'\in L_S\)。

所以 \(L_S\in\mathbb R\)。对任意 \(s\in S\)，若 \(x\in s\)，则 \(x\in\mathbb Q\) 且 \(x<s\)，故 \(x\in L_S\)，即 \(s\subseteq L_S\)，所以 \(L_S\) 是 \(S\) 的上界。若 \(U\in\mathbb R\) 也是 \(S\) 的上界，则对任意 \(q\in L_S\)，有 \(q<s\) 对某个 \(s\in S\)；由 \(s\subseteq U\) 得 \(q\in U\)，故 \(L_S\subseteq U\)。因此 \(L_S\) 是最小上界，即 \(\sup S=L_S\)。

## 3.3 Cauchy 完备化（对照构造）

Dedekind 分割把实数定义为有理数的“下截”。另一条同样标准的路线，是把实数定义为有理数 Cauchy 序列的完备化。本节简述这一构造；它直接推广为后续度量空间与一致空间的完备化理论。

在 \(\mathbb Q\) 中定义绝对值
\[
|q|:=\begin{cases}q,&q\ge0,\\-q,&q<0.\end{cases}
\]

:::def 定义 3.3.1（Cauchy 序列）
\(\mathbb Q\) 中的序列 \((q_n)_{n\ge0}\) 称为 **Cauchy 序列**，若
\[
\forall\varepsilon\in\mathbb Q_{>0}\ \exists N\in\omega\ \forall m,n\ge N,\quad |q_m-q_n|<\varepsilon.
\]
:::

记 \(\mathcal C\) 为 \(\mathbb Q\) 中 Cauchy 序列全体。在 \(\mathcal C\) 上定义
\[
(q_n)\sim(q_n')\quad:\Longleftrightarrow\quad \lim_{n\to\infty}(q_n-q_n')=0,
\]
其中“极限为 \(0\)”是指：对每个有理数 \(\varepsilon>0\) 存在 \(N\)，使 \(n\ge N\) 时 \(|q_n-q_n'|<\varepsilon\)。容易验证 \(\sim\) 是等价关系（自反、对称显然；传递性用三角不等式 \(|q_n-r_n|\le|q_n-q_n'|+|q_n'-r_n|\)）。

:::prop 命题 3.3.2（Cauchy 完备化的域结构）
商集 \(\mathbb R_{\mathrm C}:=\mathcal C/\sim\) 上，逐项定义的加法与乘法
\[
[(q_n)]+[(r_n)]:=[(q_n+r_n)],\qquad [(q_n)]\cdot[(r_n)]:=[(q_nr_n)]
\]
分别良定义；零元为常值 \(0\) 序列的类。若定义正元素为满足“存在有理数 \(\varepsilon>0\) 及 \(N\)，使 \(n\ge N\) 时 \(q_n>\varepsilon\)”的类，并令 \([(q_n)]\le[(r_n)]\) 当且仅当 \([(r_n-q_n)]\) 是零或正元素，则 \(\mathbb R_{\mathrm C}\) 成为完备全序域，且常值序列的类给出 \(\mathbb Q\hookrightarrow\mathbb R_{\mathrm C}\) 的保序域嵌入。
:::

事实上，两个 Cauchy 序列的逐项和、逐项积仍是 Cauchy 序列；和的 Cauchy 性由三角不等式得到，积的 Cauchy 性由
\[
|q_nr_n-q_mr_m|\le|q_n|\,|r_n-r_m|+|r_n|\,|q_n-q_m|
\]
与 Cauchy 序列有界得到。若 \(q_n\sim q_n'\)、\(r_n\sim r_n'\)，则 \(q_n+r_n\sim q_n'+r_n'\)、\(q_nr_n\sim q_n'r_n'\)，故运算良定义。序的良定义使用基本引理：“Cauchy 序列若不属于零类，则最终同号且界于某个正有理数之上或之下”，例如若有无穷多个 \(n\) 使 \(q_n\ge\varepsilon\) 且无穷多个使 \(q_n\le-\varepsilon\)，Cauchy 性要求两项之差最终小于 \(\varepsilon\)，矛盾。于是每个非零 Cauchy 类必为正类或负类，三歧性成立；域与序公理逐条验证。

**Cauchy 完备性。** 这是标准对角线论证：给定 \(\mathbb R_{\mathrm C}\) 中的 Cauchy 列 \(([q^{(n)}_m])_n\)，对每个 \(n\) 取 \(m_n\to\infty\) 足够快，使代表项 \(q_n:=q^{(n)}_{m_n}\) 满足：对 \(n'\ge n\)，\(q_n\) 与 \(q^{(n')}_{m_{n'}}\) 的差小于 \(2^{-n}\)。于是 \((q_n)\) 是 \(\mathbb Q\) 中的 Cauchy 序列，且其类 \([q_n]\) 是原 Cauchy 列的极限。逐项估计可完成细节，此处不展开。

**Archimedes 性与上确界原理。** 任一 \(\mathbb Q\)-Cauchy 序列有有理界：由 Cauchy 性取 \(N\) 使 \(n\ge N\) 时 \(|q_n-q_N|<1\)，再取有限多个 \(|q_n|\) 的上界 \(M\in\mathbb Q\)，则最终 \(|q_n|\le M\)；于是 \([(q_n)]\) 被某个自然数（视为常值序列的类）界住。故 \(\mathbb R_{\mathrm C}\) 是 Archimedes 的。下面用二分法证上确界原理：设 \(S\subseteq\mathbb R_{\mathrm C}\) 非空上有界，取 \(s_0\in S\) 与上界 \(b_0\)，令 \(a_0=s_0-1\)（于是 \(a_0\) 不是上界）。递归取中点 \(m_n:=(a_n+b_n)/2\)：若 \(m_n\) 是 \(S\) 的上界，令 \((a_{n+1},b_{n+1})=(a_n,m_n)\)；否则令 \((a_{n+1},b_{n+1})=(m_n,b_n)\)。这样每步 \(a_n\) 不是上界而 \(b_n\) 是上界，且
\[
b_n-a_n=\frac{b_0-a_0}{2^n}\longrightarrow0
\]
（由 Archimedes 性）。于是 \((a_n)\) 是 Cauchy 列，由 Cauchy 完备性 \(a_n\to L\)；同理 \(b_n\to L\)。若存在 \(s\in S\) 使 \(s>L\)，取 \(n\) 足够大使 \(b_n<s\)，与 \(b_n\) 是上界矛盾；故 \(L\) 是上界。若 \(U\) 是任一上界，则每个 \(n\) 有 \(s_n\in S\) 使 \(s_n>a_n\)，故 \(U\ge a_n\)，令 \(n\to\infty\) 得 \(U\ge L\)。所以 \(L=\sup S\)。因此 \(\mathbb R_{\mathrm C}\) 是完备（Dedekind 完备）的 Archimedes 有序域。

由 3.6 节的唯一性定理，Dedekind 模型与 Cauchy 完备化模型作为完备 Archimedes 有序域同构；同构由“分割 \(\leftrightarrow\) 其有理逼近的 Cauchy 类”给出。本教程以 Dedekind 分割为正规定义，Cauchy 完备化作为对照。

## 3.4 实数的完备性

:::def 定义 3.4.1（上确界原理）
有序域 \(K\) 称为**完备**（或 Dedekind 完备），若每个非空且上有界的子集都有上确界；等价地，每个非空且有下界的子集都有下确界。
:::

:::thm 定理 3.4.2（\(\mathbb R\) 的完备性）
由 3.2 构造的 \(\mathbb R\) 满足上确界原理。
:::

事实上，设 \(S\subseteq\mathbb R\) 非空且有上界。定义
\[
L_S:=\{q\in\mathbb Q:\exists s\in S,\ q<s\},
\]
其中 \(q<s\) 是 \(q^{*}<s\) 的简写。逐条验证 \(L_S\) 是分割：

- \(L_S\) 非空：取 \(s_0\in S\)，因 \(s_0\) 是分割，取有理数 \(q<s_0\)，则 \(q\in L_S\)；
- \(L_S\neq\mathbb Q\)：取上界 \(b\in\mathbb R\) 及有理数 \(r\notin b\)（即 \(b<r^{*}\)），对任意 \(s\in S\) 有 \(s\le b<r^{*}\)，于是若 \(q\in L_S\)，则 \(q<s\le b\) 对某个 \(s\)，从而 \(q<r\)，即 \(L_S\subseteq r^{*}\)；
- \(L_S\) 向下封闭：若 \(q\in L_S\)，取 \(s\in S\) 使 \(q<s\)，则任意 \(q'<q\) 也有 \(q'<s\)；
- \(L_S\) 无最大元：若 \(q\in L_S\)，取 \(s\in S\) 使 \(q<s\)，由于 \(s\) 是分割且无最大元，取有理数 \(q'\) 使 \(q<q'<s\)，则 \(q'\in L_S\)。

所以 \(L_S\in\mathbb R\)。对任意 \(s\in S\)，若 \(x\in s\)，则 \(x\in\mathbb Q\) 且 \(x<s\)，故 \(x\in L_S\)，即 \(s\subseteq L_S\)，所以 \(L_S\) 是 \(S\) 的上界。若 \(U\in\mathbb R\) 也是 \(S\) 的上界，则对任意 \(q\in L_S\)，有 \(q<s\) 对某个 \(s\in S\)；由 \(s\subseteq U\) 得 \(q\in U\)，故 \(L_S\subseteq U\)。因此 \(L_S\) 是最小上界，即 \(\sup S=L_S\)。

:::thm 定理 3.4.3（完备性的等价形式）
对有序域 \(\mathbb R\)，下列命题等价：

1. 上确界原理；
2. 每个单调有界序列收敛；
3. 每个 Cauchy 序列收敛（Cauchy 完备）；
4. 每个闭区间套 \(I_0\supseteq I_1\supseteq\cdots\)（\(I_n=[a_n,b_n]\)）若长度 \(b_n-a_n\to0\)，则交集恰含一点。
:::

这里“序列收敛”采用标准的 \(\varepsilon\)-定义：\(x_n\to x\) 当且仅当 \(\forall\varepsilon>0\ \exists N\ \forall n\ge N,\ |x_n-x|<\varepsilon\)。证明思路如下。1 推出 2：设 \((x_n)\) 单调递增且有上界，令 \(x=\sup\{x_n:n\in\omega\}\)；对任意 \(\varepsilon>0\)，\(x-\varepsilon\) 不是上界，故存在 \(N\) 使 \(x_N>x-\varepsilon\)，于是 \(n\ge N\) 时 \(x-\varepsilon<x_N\le x_n\le x\)。2 推出 3：Cauchy 序列有界，由 Bolzano–Weierstrass 型峰点论证可取单调子列，单调有界子列收敛到 \(a\)，再用 Cauchy 性得整个序列收敛到 \(a\)。3 推出 1：设 \(S\) 非空上有界，用二分法构造有理端点区间套，使左端不是上界、右端是上界；区间长度趋于零，得到 Cauchy 列，其极限即为 \(S\) 的最小上界。4 与 1 等价是区间套与确界原理的互相翻译：由确界原理取交集的上确界即得唯一公共点；反之由区间套也可用二分法证明每个非空有界集有上确界。前三个方向都在第 IV 册讨论极限时以更一般的滤子语言重新证明。

:::prop 命题 3.4.4（Archimedes 性与有理数的稠密性）
在 \(\mathbb R\) 中：

1. 对任意 \(x\in\mathbb R\)，存在 \(n\in\omega\) 使 \(x<n\)；
2. 任意 \(x,y\in\mathbb R\) 且 \(x<y\) 之间，存在 \(q\in\mathbb Q\) 使 \(x<q<y\)。
:::

事实上，对 1：若 \(\omega\) 在 \(\mathbb R\) 中有上界，则由上确界原理 \(u:=\sup\omega\) 存在。\(u-1\) 不是 \(\omega\) 的上界，故存在 \(n\in\omega\) 使 \(n>u-1\)，于是 \(n+1>u\)，与 \(u\) 是 \(\omega\) 的上界矛盾。对 2：先由 Archimedes 性取 \(n\in\omega\) 使 \(n(y-x)>1\)。令
\[
m:=\min\{k\in\mathbb Z:k/n>x\};
\]
此集合非空（由 Archimedes 性）且是 \(\mathbb Z\) 的非空子集，取最小元。由最小性 \((m-1)/n\le x\)，故
\[
x<\frac mn\le x+\frac1n<x+(y-x)=y.
\]
于是 \(q=m/n\) 满足要求。

## 3.5 欧氏空间：三种结构的叠加

:::def 定义 3.5.1（欧氏空间）
对整数 \(n\ge1\)，令 \(\mathbb R^n=\mathbb R\times\cdots\times\mathbb R\)（\(n\) 个因子）。在其上定义逐分量加法与数乘
\[
x+y:=(x_1+y_1,\dots,x_n+y_n),\qquad
\lambda x:=(\lambda x_1,\dots,\lambda x_n),
\]
以及 Euclid 距离
\[
d(x,y):=\left(\sum_{i=1}^{n}(x_i-y_i)^2\right)^{1/2}.
\]
:::

这里 \(d(x,y)\ge0\) 的算术平方根在 \(\mathbb R\) 中存在；第 III 册将把 \(d\) 公理化为度量空间。下面只列出与三种母结构直接相关的事实。

:::prop 命题 3.5.2（\(\mathbb R^n\) 上的三种结构）
1. \((\mathbb R^n,+,\cdot)\) 是 \(\mathbb R\) 上的向量空间；
2. \(d\) 是 \(\mathbb R^n\) 上的度量：\(d(x,y)=0\iff x=y\)，\(d(x,y)=d(y,x)\)，且 \(d(x,z)\le d(x,y)+d(y,z)\)；
3. \(\mathbb R^n\) 上的逐分量序 \(x\le y\iff\forall i,\ x_i\le y_i\) 是偏序，当 \(n\ge2\) 时不是全序；
4. 距离 \(d\) 关于逐分量序不单调：当 \(n\ge1\) 时存在 \(x\le y\) 与 \(z\) 使 \(d(x,z)>d(y,z)\)；而逐分量加法、数乘关于 \(d\) 是连续的（“连续”的拓扑含义见第 III 册，这里指 \(\varepsilon\)-\(\delta\) 估计）。
:::

事实上，1 的向量空间公理由 \(\mathbb R\) 的域公理逐分量验证。2 的三角不等式由 Cauchy–Schwarz 不等式或直接平方展开得到。3：自反、反对称、传递逐分量成立；对 \(n\ge2\)，\(x=(1,0,\dots,0)\) 与 \(y=(0,1,0,\dots,0)\) 不可比，故不是全序。4：取 \(x=(0,0,\dots,0)\le y=(1,0,\dots,0)\)、\(z=y\)，则 \(d(x,z)=1\) 而 \(d(y,z)=0\)，故单调性 \(x\le y\Rightarrow d(x,z)\le d(y,z)\) 不成立。连续性的估计为
\[
\|(x+y)-(x'+y')\|\le\|x-x'\|+\|y-y'\|,
\]
以及标量乘法的相应估计，其中 \(\|u\|=d(u,0)\)；它由三角不等式立即得到。

这个简单反例说明了为什么后续不能把 \(\mathbb R^n\) 的拓扑简单地“从序导出”：\(\mathbb R\) 是全序域，序可以定义区间与邻域；但 \(\mathbb R^n\)（\(n\ge2\)）的逐分量序不是全序，而且距离不保持序。一般拓扑必须用开集、邻域或度量另行公理化，这正是第 III 册的出发点。

## 3.6 完备有序域的唯一性

:::thm 定理 3.6.1（唯一性）
设 \(K,K'\) 是两个完备 Archimedes 有序域。则存在唯一的保序域同构 \(\varphi:K\to K'\)；它在两个域的素子域 \(\mathbb Q\) 上是恒等映射。
:::

事实上，任何有序域都含 \(\mathbb Q\) 的典范嵌入：\(1\mapsto1\)，\(n\mapsto n\cdot1\)，\(-n\) 与 \(m/n\) 由逆元得到；保序性使这一嵌入是单射。下面分四步。

**第一步：有理数在 \(K\) 中稠密。** 对 \(x<y\)，由 Archimedes 性取 \(n\in\omega\) 使 \(n(y-x)>1\)；在整数中取最小 \(m\) 使 \(m/n>x\)，与 3.4.4 的证明相同得 \(x<m/n<y\)。

**第二步：每个 \(x\in K\) 由它的有理下截决定。** 令
\[
L_x:=\{q\in\mathbb Q:q<x\}.
\]
若 \(x<y\)，由稠密性存在有理数 \(q\) 使 \(x<q<y\)，于是 \(q\in L_y\setminus L_x\)，故 \(L_x\neq L_y\)；所以 \(x\mapsto L_x\) 是单射。

**第三步：定义 \(\varphi\)。** 对 \(x\in K\)，把 \(L_x\subseteq\mathbb Q\) 通过典范嵌入视为 \(K'\) 的子集，它非空且上有界（取有理数 \(r>x\)）；由 \(K'\) 的完备性，令
\[
\varphi(x):=\sup_{K'}L_x.
\]
若 \(x<y\)，则 \(L_x\subsetneq L_y\)，取 \(q\in L_y\setminus L_x\)，于是 \(\varphi(x)\le q<\varphi(y)\)（左边是上界，右边 \(q\) 属于集合），故 \(\varphi\) 严格保序，特别地单射。对任意 \(y\in K'\)，令 \(x:=\sup_K\{q\in\mathbb Q:q<y\}\)；同样的下截论证给出 \(\varphi(x)=y\)，故 \(\varphi\) 满射。再由上确界的保持性知 \(\varphi\) 是序同构。

**第四步：\(\varphi\) 保持加法与乘法。** 对 \(x,y\in K\)，有理数 \(r<x+y\) 当且仅当存在有理数 \(p<x,q<y\) 使 \(r=p+q\)：必要性由稠密性在 \(r-y<x\) 中取有理数 \(p\)，令 \(q=r-p\) 即得；充分性显然。于是
\[
\varphi(x+y)=\sup_{K'}\{p+q:p<x,\ q<y\}
=\sup_{K'}\{p:p<x\}+\sup_{K'}\{q:q<y\}
=\varphi(x)+\varphi(y),
\]
其中第二个等号由 \(K'\) 中上确界的可加性得到。乘法在正元素上由“对正有理数 \(r\)，\(r<xy\) 当且仅当存在正有理数 \(p<x,q<y\) 使 \(r=pq\)”以及上确界乘法保持性得到（负有理数部分作为下集自动包含，不影响上确界）；一般符号由分配律与 \(\varphi(-x)=-\varphi(x)\) 归约。因此 \(\varphi\) 是保序域同构。

**唯一性。** 若 \(\varphi\) 是任意保序域同构，则它必须固定 \(\mathbb Q\)（因为保持 \(1\) 与加乘逆）；对任意 \(x\in K\)，它在 \(\mathbb Q\) 上的作用决定了下截的像，故 \(\varphi(x)\) 被 \(L_x\) 唯一决定，与上面定义一致。故唯一。

:::cor 推论 3.6.2（两种构造同构）
Dedekind 分割模型（3.2）与 Cauchy 完备化模型（3.3）都给出完备 Archimedes 有序域，因此二者在同构意义下相同；实数系在同构意义下唯一。今后写 \(\mathbb R\) 时，可以任选其中一个模型，而一切与序和域运算有关的结论都相同。
:::

:::prop 命题 3.6.3（实数的基数）
\(|\mathbb R|=2^{\aleph_0}\)。
:::

事实上，\(\mathbb R\) 是 \(\mathcal P(\mathbb Q)\) 的子集（每个分割是 \(\mathbb Q\) 的子集），且 \(|\mathbb Q|=\aleph_0\)，故 \(|\mathbb R|\le|\mathcal P(\mathbb Q)|=2^{\aleph_0}\)。另一方面，对每个子集 \(S\subseteq\omega\)，以三进制数字 \(0,1\) 编码：令
\[
x_S:=\sup\left\{\sum_{n\in F\cap S}3^{-n}:F\subseteq\omega\text{ 有限}\right\}.
\]
此上确界在 \(\mathbb R\) 中存在（3.4）；若 \(S\neq T\)，取最小的 \(k\) 属于对称差，则两个级数在 \(k\) 位后的尾项绝对值之和至多
\[
\sum_{n>k}3^{-n}=\frac{3^{-k}}{2}<3^{-k},
\]
故 \(x_S\neq x_T\)。于是映射 \(S\mapsto x_S\) 是 \(\mathcal P(\omega)\to\mathbb R\) 的单射，得 \(2^{\aleph_0}\le|\mathbb R|\)。由 Cantor–Bernstein（2.5.2）得等号。特别地，第 2 章中的连续统假设 \(2^{\aleph_0}=\aleph_1\) 正是关于实数基数位置的断言。

## 本章要点

- \(\mathbb Q\) 是有序域但不完备；\(\sqrt2\notin\mathbb Q\) 是有理数存在“空隙”的具体证据。
- Dedekind 分割把实数定义为 \(\mathbb Q\) 的非空真、向下封闭、无最大元的下集；序为包含，加、乘用有理数的运算分情形定义，从而得到完备全序域。
- Cauchy 完备化把实数定义为 Cauchy 序列模零化序列的商；它与 Dedekind 模型同构。
- 上确界原理、单调有界序列收敛、Cauchy 完备、闭区间套等价；\(\mathbb R\) 中 \(\mathbb Q\) 稠密且 Archimedes。
- \(\mathbb R^n\) 同时有向量空间结构、逐分量偏序与 Euclid 度量，但偏序不再是全序；距离不是关于逐分量序单调的。这迫使第 III 册另行公理化一般拓扑。
- 完备 Archimedes 有序域在同构意义下唯一；\(|\mathbb R|=2^{\aleph_0}\)。
