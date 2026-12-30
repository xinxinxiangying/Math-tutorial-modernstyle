# 第 4 章　对应、泛性质与范畴语言

> 前三章给出了集合、序与实数。本章转向“如何定义对象”这一方法论问题。布尔巴基用“泛性质”统一刻画积、商、自由对象；现代范畴论把这套语言进一步形式化。本册只取最小必要部分：读者应能看出“存在且在同构意义下唯一”这类结论的证明模板，并能在后续代数与拓扑中识别它。

## 4.1 对应、截面与收缩

用关系定义的对象可以比函数更一般：关系允许一个输入对应多个输出，甚至可能没有输出。

:::def 定义 4.1.1（对应）
设 \(A,B\) 是集合。\(A\) 到 \(B\) 的一个**对应**是任意关系 \(R\subseteq A\times B\)。当 \(R\) 为单值时称为函数（1.4.2）；因此“对应”是函数的多值推广。如果 \(R\subseteq A\times B\)，其**逆关系**定义为
\[
R^{-1}:=\{(y,x)\in B\times A:(x,y)\in R\}.
\]
对 \(b\in B\)，\(R^{-1}(b)=\{a\in A:(a,b)\in R\}\) 是 \(b\) 在 \(R\) 下的全体原像。
:::

当 \(R\) 是函数 \(f:A\to B\) 时，其逆关系 \(f^{-1}\) 一般不是函数；它给出纤维 \(f^{-1}(\{b\})\)，其中可能有多个元素，也可能为空（当 \(f\) 不满射时）。只有当 \(f\) 是双射时，\(f^{-1}\) 才是从 \(B\) 到 \(A\) 的函数。这一区分是本节所有讨论的起点。

:::def 定义 4.1.2（截面与收缩）
设 \(f:A\to B\)。

- \(f\) 的**截面**（或右逆）是映射 \(s:B\to A\)，满足 \(f\circ s=\operatorname{id}_B\)；
- \(f\) 的**收缩**（或左逆）是映射 \(r:B\to A\)，满足 \(r\circ f=\operatorname{id}_A\)。
:::

:::prop 命题 4.1.3（存在截面的判据）
设 \(f:A\to B\)。

1. \(f\) 是满射，当且仅当 \(f\) 有截面（在“仅当”方向使用 AC）。
2. \(f\) 是单射，当且仅当 \(f\) 有收缩，但需假设 \(A\neq\varnothing\)；若 \(A=\varnothing\)，则 \(f=(\varnothing\to B)\) 有收缩当且仅当 \(B=\varnothing\)（此时收缩 \(r:B\to\varnothing\) 存在当且仅当 \(B=\varnothing\)）。
:::

事实上，1：若 \(f\) 有截面 \(s\)，则对任意 \(b\in B\)，\(b=f(s(b))\in\operatorname{im}f\)，故满射。反之若 \(f\) 满射，则对每个 \(b\in B\)，非空集合 \(f^{-1}(\{b\})\) 构成以 \(B\) 为指标集的非空族；由 AC 存在选择函数 \(s\)，在每个纤维中选一点，于是 \(f(s(b))=b\)。

2：若 \(r\circ f=\operatorname{id}_A\)，则 \(f(a)=f(a')\Rightarrow a=r(f(a))=r(f(a'))=a'\)，故单射。反之若 \(f\) 单射且 \(A\neq\varnothing\)，固定 \(a_0\in A\)，定义
\[
r(b):=\begin{cases}
\text{满足 }f(a)=b\text{ 的唯一 }a,&b\in\operatorname{im}f,\\
a_0,&b\notin\operatorname{im}f.
\end{cases}
\]
由单射性第一行定义良好，且对任意 \(a\in A\)，\(r(f(a))=a\)。若 \(A=\varnothing\)，映射 \(B\to\varnothing\) 存在当且仅当 \(B=\varnothing\)，结论随之。

## 4.2 泛性质

:::def 定义 4.2.1（交换图表）
一个**图表**由对象（此处暂时是集合）与箭头（映射）组成。图表**交换**，若沿任意两条从同一对象到同一对象的路径复合所得映射相等。例如，三角形“\(A\xrightarrow{f}B\xrightarrow{g}C\) 与 \(A\xrightarrow{h}C\)”交换，是指 \(h=g\circ f\)；菱形交换是指两条可能路径的复合相同。本书不依赖图形推理：每次说“图表交换”，都等价于写出一组复合等式。
:::

:::def 定义 4.2.2（泛性质）
称对象 \(P\) 连同结构映射族 \((\pi_i:P\to A_i)_{i\in I}\) 具有（关于族 \((A_i)\) 的）**泛性质**，若对任意对象 \(X\) 及任意映射族 \((f_i:X\to A_i)_{i\in I}\)，存在唯一映射 \(f\)：\(X\to P\)，使
\[
\pi_i\circ f=f_i\qquad\text{对所有 }i\in I.
\]
也就是说，每个从测试对象 \(X\) 到各 \(A_i\) 的映射族，都“唯一地分解”为 \(X\to P\) 与投影族 \(P\to A_i\)。
:::

这一定义目前专门描述“积”的泛性质；在 4.5 节把它放进范畴语言后，可以统一描述积、余积、等化子、商等概念。抽象定义的代价是初读时不易感受其意义；收益却是结构性的：由泛性质定义的对象，其内部具体构造可以完全忘记，只保留任意测试对象给出的分解关系。

:::rem 注 4.2.3（泛性质证明的两个步骤）
由泛性质证明关于对象 \(P\) 的结论，几乎总按以下两步：

1. **存在性**：对一个具体的候选测试对象与映射族，套用泛性质得到所需的映射；
2. **唯一性**：把两个可能的候选映射都代入泛性质，利用“测试对象取 \(P\) 本身、结构映射取恒等”或“取另一个对象”的技巧，得到它们相等。

下面的积的唯一性证明是这一模板的最简范例；后续群、线性空间、拓扑中的“由泛性质定义的对象在同构意义下唯一”都重复同一论证。
:::

## 4.3 积与余积

:::def 定义 4.3.1（集合族的积）
设 \((A_i)_{i\in I}\) 是集合族。定义
\[
\prod_{i\in I}A_i:=\left\{f:I\to\bigcup_{i\in I}A_i:\forall i\in I,\ f(i)\in A_i\right\}.
\]
对每个 \(j\in I\)，定义投影
\[
\pi_j:\prod_{i\in I}A_i\to A_j,\qquad \pi_j(f):=f(j).
\]
当 \(I=\{1,\dots,n\}\) 时，把 \(f\) 记作 \((f(1),\dots,f(n))\)，并写作 \(A_1\times\cdots\times A_n\)；它通过逐坐标对应的自然双射与 1.3.3–1.3.4 的迭代 Kuratowski 有限积等同（当 \(n\ge3\) 时，两种编码不是字面相同的集合，但此双射保持对应的坐标投影）。当 \(I=\varnothing\) 时，积是单点集 \(\{\varnothing\}\)。
:::

注意，\(\prod_{i\in I}A_i\) 作为集合存在：它是 \(\mathcal P(I\times\bigcup_i A_i)\) 的一个子集，用分离公理截取“对每个 \(i\in I\) 恰取 \(A_i\) 中一个元素且定义域为 \(I\)”的图。无需 AC 即可构造这个集合；AC 只用于当每个 \(A_i\neq\varnothing\) 时保证积非空（当 \(I\) 无限时，这是实质性的）。若某个 \(A_i=\varnothing\)，则积为空。

:::prop 命题 4.3.2（积的泛性质）
族 \((A_i)_{i\in I}\) 的积连同投影 \((\pi_i)\) 满足定义 4.2.2：对任意集合 \(X\) 与任意映射族 \(f_i:X\to A_i\)，存在唯一映射
\[
f:X\to\prod_{i\in I}A_i,\qquad f(x):=(f_i(x))_{i\in I}
\]
使 \(\pi_i\circ f=f_i\) 对一切 \(i\) 成立。
:::

事实上，对每个 \(x\in X\)，逐坐标定义 \(f(x)(i):=f_i(x)\)；这给出集合 \(X\) 到积的映射，且显然满足投影条件。唯一性：若 \(g:X\to\prod A_i\) 也满足所有 \(\pi_i\circ g=f_i\)，则对每个 \(x\)，\(g(x)\) 与 \(f(x)\) 在所有坐标上的取值相同；而积的元素就是函数 \(I\to\bigcup A_i\)，逐坐标相同即函数相同，故 \(g=f\)。

:::thm 定理 4.3.3（积的唯一性）
若 \((P,(\pi_i))\) 与 \((P',(\pi_i'))\) 都满足族 \((A_i)\) 的积的泛性质，则存在唯一同构 \(\theta:P\to P'\)，使
\[
\pi_i'\circ\theta=\pi_i\qquad(\forall i\in I).
\]
更一般地，由同一泛性质刻画的对象在“存在唯一同构”的意义下唯一。
:::

事实上，对 \(P'\) 用泛性质，以测试对象 \(X=P\) 和映射族 \(f_i=\pi_i:P\to A_i\)，得到唯一 \(\theta:P\to P'\) 使 \(\pi_i'\circ\theta=\pi_i\)。对称地，以 \(X=P'\)、\(f_i=\pi_i'\) 得唯一 \(\theta':P'\to P\) 使 \(\pi_i\circ\theta'=\pi_i'\)。于是 \(\theta\circ\theta':P'\to P'\) 满足 \(\pi_i'\circ(\theta\circ\theta')=\pi_i'\)，而 \(\operatorname{id}_{P'}\) 也满足同一条件，由泛性质的唯一性得 \(\theta\circ\theta'=\operatorname{id}_{P'}\)；对称地 \(\theta'\circ\theta=\operatorname{id}_P\)。所以 \(\theta:P\to P'\) 是同构，且是唯一一个满足 \(\pi_i'\circ\theta=\pi_i\) 的映射（泛性质已直接给出唯一性）。

:::def 定义 4.3.4（余积与不交并）
族 \((A_i)_{i\in I}\) 的**余积**是集合 \(\coprod_{i\in I}A_i\) 连同映射 \(\iota_i:A_i\to\coprod_iA_i\)，满足：对任意集合 \(X\) 与任意族映射 \(g_i:A_i\to X\)，存在唯一映射 \(g:\coprod_iA_i\to X\) 使 \(g\circ\iota_i=g_i\) 对一切 \(i\) 成立。
:::

:::prop 命题 4.3.5（余积的存在与唯一性）
余积存在，可取
\[
\coprod_{i\in I}A_i:=\bigcup_{i\in I}(A_i\times\{i\}),\qquad \iota_i(a):=(a,i).
\]
它在同构意义下唯一。
:::

事实上，若 \((a,i)=(a',i')\)，则 \(i=i'\) 且 \(a=a'\)，故 \(\iota_i\) 是单射。给定 \((g_i)\)，定义 \(g(a,i):=g_i(a)\)；这与代表元无关，于是 \(g\circ\iota_i=g_i\)。唯一性：若 \(h\) 也满足，则对任意 \((a,i)\in\coprod_iA_i\)，\(h(a,i)=h(\iota_i(a))=g_i(a)=g(a,i)\)，故 \(h=g\)。唯一性陈述（同构意义下）的论证与定理 4.3.3 完全对偶，不再重复。

在 \(I=\{1,\dots,n\}\) 且各 \(A_i\) 是同一个集合 \(A\) 的副本时，余积就是 \(n\) 个 \(A\) 的不交并；对任意二集合，\(A\sqcup B=(A\times\{0\})\cup(B\times\{1\})\)，这正是基数加法 2.6.1 所用的集合。注意积与余积的泛方向相反：积的泛性质给出“从任意 \(X\) 到积”的唯一映射，余积给出“从余积到任意 \(X\)”的唯一映射。这就是“极限”与“余极限”的区分在集合范畴中的原型。

## 4.4 等化子、余等化子与商

:::def 定义 4.4.1（等化子）
设 \(f,g:A\to B\) 是集合间的映射。等化子是对象 \(E\) 与映射 \(e:E\to A\)，满足 \(f\circ e=g\circ e\)，并且对任意 \(h:X\to A\) 若 \(f\circ h=g\circ h\)，则存在唯一 \(h':X\to E\) 使 \(e\circ h'=h\)。
:::

:::prop 命题 4.4.2（等化子的存在）
等化子存在，取
\[
E:=\{a\in A:f(a)=g(a)\},\qquad e:E\hookrightarrow A.
\]
它在同构意义下唯一。
:::

事实上，包含映射 \(e\) 满足 \(f\circ e=g\circ e\)。若 \(h:X\to A\) 满足 \(f\circ h=g\circ h\)，则对任意 \(x\in X\)，\(h(x)\in E\)，故可取 \(h'(x):=h(x)\) 视为 \(X\to E\) 的映射；它显然满足 \(e\circ h'=h\)。唯一性：若 \(e\circ h'_1=e\circ h'_2\)，因 \(e\) 是包含映射（单射），\(h'_1=h'_2\)。同构意义下的唯一性由泛性质按 4.3.3 的模板自动得到。

等化子在集合层面只是“方程 \(f(a)=g(a)\) 的解集”。它的重要性在于：在任意范畴中，等化子刻画“子对象”，而下面的余等化子刻画“商对象”。

:::def 定义 4.4.3（余等化子）
设 \(f,g:A\to B\)。余等化子是对象 \(Q\) 与映射 \(q:B\to Q\)，满足 \(q\circ f=q\circ g\)，并且对任意 \(h:B\to X\) 若 \(h\circ f=h\circ g\)，则存在唯一 \(h':Q\to X\) 使 \(h'\circ q=h\)。
:::

:::def 定义 4.4.4（商集与商映射）
设 \(R\subseteq A\times A\) 是等价关系。商集 \(A/R\) 的元素为等价类
\[
[a]_R:=\{b\in A:(a,b)\in R\},
\]
商映射 \(\pi:A\to A/R\) 定义为 \(\pi(a):=[a]_R\)。每个 \([a]_R\) 是 \(\mathcal P(A)\) 的非空元素，故 \(A/R\subseteq\mathcal P(A)\)（再由分离取出那些非空类），是集合。
:::

:::thm 定理 4.4.5（商的泛性质）
设 \(R\) 是 \(A\) 上的等价关系，\(\pi:A\to A/R\) 是商映射。则对任意集合 \(X\) 与任意映射 \(h:A\to X\)，存在唯一 \(h':A/R\to X\) 使 \(h'\circ\pi=h\) 当且仅当 \(h\) 在 \(R\) 上相容，即
\[
\forall a,b\in A,\quad (a,b)\in R\Rightarrow h(a)=h(b).
\]
特别地，把 \(R\subseteq A\times A\) 的两个投影记为 \(\operatorname{pr}_1,\operatorname{pr}_2:R\to A\)（\(\operatorname{pr}_1(a,b)=a\)，\(\operatorname{pr}_2(a,b)=b\)）；则 \(A/R\) 连同 \(\pi\) 是这对映射的余等化子。
:::

事实上，若这样的 \(h'\) 存在且 \((a,b)\in R\)，则 \([a]_R=[b]_R\)，故 \(h(a)=h'([a]_R)=h'([b]_R)=h(b)\)。反之若 \(h\) 与 \(R\) 相容，定义 \(h'([a]_R):=h(a)\)：若 \([a]_R=[a']_R\)，则 \((a,a')\in R\)，相容性给出 \(h(a)=h(a')\)，故定义与代表元无关；显然 \(h'\circ\pi=h\)。唯一性：任意 \(h'\) 的值在每个类 \([a]_R=\pi(a)\) 上被 \(h'\circ\pi=h\) 强制为 \(h(a)\)。最后一句：对 \(f,g:A\to B\)，令 \(R\) 为 \(B\) 上由全部关系 \(f(a)\sim g(a)\)（\(a\in A\)）生成的最小等价关系；则商映射 \(q:B\to B/R\) 满足 \(q\circ f=q\circ g\)，并且任何满足 \(h\circ f=h\circ g\) 的 \(h:B\to X\) 必在 \(R\) 上相容（因为 \(h(f(a))=h(g(a))\)，而 \(R\) 是包含这些配对的最小等价关系）。由本定理，\(h\) 唯一地穿过 \(q\)，故 \(q:B\to B/R\) 就是 \(f,g\) 的余等化子。

:::rem 注 4.4.6（子对象与商对象）
在集合范畴中，单射 \(i:S\hookrightarrow A\) 给出 \(A\) 的子对象；等化子把子对象用“等式 \(f=g\)”的泛性质刻画。满射 \(q:A\to Q\) 给出商对象；余等化子（等价地，等价关系的商）把商用“对任意相容映射唯一分解”的泛性质刻画。后续册中的子群、子空间、闭子集、商群、商空间、商拓扑都可视为这两种对象在相应范畴中的实例。
:::

## 4.5 范畴、函子与自然变换

以上反复出现的“对象—箭头—交换图—泛性质”可以统一为一个定义。本教程在 ZFC 的语言中工作，允许“类”作为元语言中的简写（如 Ord）；因此一个范畴的对象类或态射类可以是真类，但任意两个对象之间的态射全体必须是集合。

:::def 定义 4.5.1（范畴）
一个**范畴** \(\mathcal C\) 由以下数据组成：

1. 一个类 \(\operatorname{Ob}(\mathcal C)\)，其元素称为对象；
2. 对任意对象 \(X,Y\)，一个集合 \(\operatorname{Hom}_{\mathcal C}(X,Y)\)，其元素称为从 \(X\) 到 \(Y\) 的态射，记作 \(f:X\to Y\)；
3. 对任意对象 \(X\)，一个恒等态射 \(\operatorname{id}_X\in\operatorname{Hom}_{\mathcal C}(X,X)\)；
4. 对任意对象 \(X,Y,Z\)，复合映射
\[
\circ:\operatorname{Hom}_{\mathcal C}(Y,Z)\times\operatorname{Hom}_{\mathcal C}(X,Y)\to\operatorname{Hom}_{\mathcal C}(X,Z),\qquad (g,f)\mapsto g\circ f;
\]

使得：恒等律 \(f\circ\operatorname{id}_X=f=\operatorname{id}_Y\circ f\) 对一切 \(f:X\to Y\) 成立；结合律 \(h\circ(g\circ f)=(h\circ g)\circ f\) 对可复合的三元组成立。
:::

集合与函数组成范畴 \(\mathbf{Set}\)：对象为全体集合，态射为函数。所有偏序集与保序映射组成范畴 \(\mathbf{Pos}\)：对象为偏序集，态射 \(f:(P,\le)\to(Q,\le)\) 是满足 \(p\le p'\Rightarrow f(p)\le f(p')\) 的映射。注意 \(\mathbf{Set}\) 的对象类是真类，Hom 集是集合（给定 \(X,Y\)，函数 \(X\to Y\) 是 \(X\times Y\) 的子集所成的集合），故它满足上面的约定。

:::def 定义 4.5.2（同构）
范畴 \(\mathcal C\) 中的态射 \(f:X\to Y\) 称为**同构**，若存在 \(g:Y\to X\) 使 \(g\circ f=\operatorname{id}_X\) 且 \(f\circ g=\operatorname{id}_Y\)。在 \(\mathbf{Set}\) 中，同构恰为双射（命题 1.4.7）；在 \(\mathbf{Pos}\) 中，同构恰为保序且逆也保序的双射（即序同构）。
:::

:::def 定义 4.5.3（函子）
范畴 \(\mathcal C,\mathcal D\) 之间的**协变函子** \(F:\mathcal C\to\mathcal D\) 由以下数据组成：对每个对象 \(X\) 指派对象 \(F(X)\)；对每个态射 \(f:X\to Y\) 指派态射 \(F(f):F(X)\to F(Y)\)；满足
\[
F(\operatorname{id}_X)=\operatorname{id}_{F(X)},\qquad F(g\circ f)=F(g)\circ F(f).
\]
反变函子是把第二个条件改为 \(F(g\circ f)=F(f)\circ F(g)\) 且箭头反向的对应；等价地，它是从 \(\mathcal C^{\mathrm{op}}\) 出发的协变函子，其中 \(\mathcal C^{\mathrm{op}}\) 与 \(\mathcal C\) 有相同对象，而态射方向全部反转。
:::

例子：遗忘函子 \(U:\mathbf{Pos}\to\mathbf{Set}\) 把 \((P,\le)\) 送到集合 \(P\)，把保序映射送到其自身；它是协变函子。幂集函子 \(\mathcal P:\mathbf{Set}\to\mathbf{Set}\) 把集合 \(X\) 送到 \(\mathcal P(X)\)，把函数 \(f:X\to Y\) 送到直接像映射
\[
\mathcal P(f):\mathcal P(X)\to\mathcal P(Y),\qquad \mathcal P(f)(S):=f(S).
\]
它保持恒等与复合，因此是协变函子。相对地，预像映射 \(S\mapsto f^{-1}(S)\) 给出反变函子 \(\mathcal P^{\mathrm{op}}:\mathbf{Set}^{\mathrm{op}}\to\mathbf{Set}\)。

:::def 定义 4.5.4（自然变换）
设 \(F,G:\mathcal C\to\mathcal D\) 是两个函子。从 \(F\) 到 \(G\) 的**自然变换** \(\eta:F\Rightarrow G\) 是族
\[
\eta_X:F(X)\to G(X)\qquad(X\in\operatorname{Ob}\mathcal C),
\]
满足对每个态射 \(f:X\to Y\) 的交换条件
\[
G(f)\circ\eta_X=\eta_Y\circ F(f).
\]
若每个 \(\eta_X\) 都是同构，称 \(\eta\) 为**自然同构**。
:::

一个基本例子：恒等函子 \(\operatorname{Id}_{\mathbf{Set}}\) 到幂集函子 \(\mathcal P\) 有自然变换 \(\eta_X(x):=\{x\}\)。自然性要求对任意 \(f:X\to Y\)，\(\mathcal P(f)(\eta_X(x))=\eta_Y(f(x))\)，即 \(f(\{x\})=\{f(x)\}\)，由直接像定义成立。这个例子也说明：自然变换不是“某个集合上的映射”，而是对所有对象一致选择的映射族，并且与所有态射相容。

:::rem 注 4.5.5（泛性质、同构与自然同构）
在范畴语言中，积、余积、等化子、商都可在任意具有相应结构的范畴中定义；本册的集合版本只是最具体的情形。泛性质刻画的同构唯一性（如 4.3.3）在范畴中仍成立：同一泛性质给出的对象之间存在唯一同构，使结构映射相容。自然变换则比较两个函子；后续册中，模的基底变换、线性映射的路径、拓扑空间的连续变形可以通过同伦等概念联想到自然变换，但应严格按相应范畴定义，不能仅凭直觉等同。
:::

## 本章要点

- 对应是任意关系，函数是单值对应；满射有截面（需 AC），非空域上的单射有收缩。
- 泛性质把对象刻画为“任意测试对象都唯一分解到它”的结构；证明其结论的标准步骤是存在性与唯一性。
- 集合族的积是选择函数集合，余积是不交并；两者分别在存在与唯一性中给出笛卡尔积和基数加法所用的不交并。
- 等化子是方程 \(f(a)=g(a)\) 的解集；等价关系的商集以“相容映射唯一分解”的泛性质刻画；二者分别是子对象与商对象的原型。
- 范畴由对象、态射、恒等与复合组成；函子保持结构；自然变换是函子之间的态射族。三者把前面反复使用的“交换图表—泛性质—同构唯一”提升为一套统一语言。
