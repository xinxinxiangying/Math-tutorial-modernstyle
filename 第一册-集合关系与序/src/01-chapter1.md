# 第 1 章　形式框架与集合公理

> 本章先约定数学陈述的句法，再列出 Zermelo–Fraenkel 公理。此后使用的每一个集合论对象，都将被说明为由某条公理或若干公理的组合所产生，而不是来自直观的“容器”图像。

## 1.1 项、关系与公式

数学的严格性始于对“什么是一个合法的表达式”的约定。本节固定一套一阶语言 \(\mathcal{L}\)，其符号表由以下三类组成：

- **变元**：可数多个符号 \(x,y,z,\dots\)；
- **关系符号**：二元符号 \(\in\)（“属于”）与等号 \(=\)；
- **逻辑符号**：\(\neg,\wedge,\vee,\Rightarrow,\Leftrightarrow,\forall,\exists\)，以及括号与逗号。

这一语言刻意不包含函数符号与常元符号。所有后续的“构造”，例如无序对、并集、有序对、函数，都是通过 \(\in\) 与逻辑符号以定义或缩写的方式引入的，而不是添加新的原始符号。

:::def 定义 1.1.1（项）
项按以下递归规则生成：

1. 每个变元都是项；
2. 没有其他生成方式。

在本语言中，项恰为变元。以后出现的 \(\varnothing\)、\(\{x,y\}\)、\(x\cup y\)、\((x,y)\) 等表达式，严格说都不是原始项，而是在元语言中代表某个由公理保证存在的集合的缩写；我们只在能够由分离公理或替换公理消除这些缩写的地方使用它们。
:::

:::def 定义 1.1.2（公式）
公式按以下递归规则生成：

1. 若 \(x,y\) 是变元，则 \(x\in y\) 与 \(x=y\) 是公式（**原子公式**）；
2. 若 \(\varphi,\psi\) 是公式，则 \(\neg\varphi\)、\(\varphi\wedge\psi\)、\(\varphi\vee\psi\)、\(\varphi\Rightarrow\psi\)、\(\varphi\Leftrightarrow\psi\) 是公式；
3. 若 \(\varphi\) 是公式、\(x\) 是变元，则 \(\forall x\,\varphi\) 与 \(\exists x\,\varphi\) 是公式。
:::

在公式 \(\forall x\,\varphi\) 与 \(\exists x\,\varphi\) 中，\(\varphi\) 内出现的 \(x\) 称为**约束**的；未被约束的出现称为**自由**的。一个公式若不含自由变元，称为**语句**。本册列出的公理与定理都是语句。

:::def 定义 1.1.3（代入）
将公式 \(\varphi\) 中自由出现的 \(x\) 全部替换为项 \(t\)，记作 \(\varphi[t/x]\)，称为**代入**。若 \(\varphi\) 中 \(x\) 的任一自由出现都不位于量词 \(\forall y\) 或 \(\exists y\) 的辖域内（其中 \(y\) 是出现在 \(t\) 中的变元），则称 \(t\) 对 \(x\) 在 \(\varphi\) 中**自由**；此时代入不产生“捕获”。原有的充分条件“\(t\) 不含 \(\varphi\) 中受约束的变元”也保证不产生捕获，但它比标准定义更强。
:::

推理规则（同一律、\(\forall\)-引入（要求 \(x\) 不在尚未消去的假设中自由出现）与消去、\(\exists\)-引入等）与公理模式（命题逻辑重言式、\(\forall x(\varphi\Rightarrow\psi)\Rightarrow(\varphi\Rightarrow\forall x\,\psi)\)（其中 \(x\) 不在 \(\varphi\) 中自由出现）等）构成一阶逻辑的句法框架。本册只使用其中标准的、有穷可检验的规则，不逐条罗列。每一个证明都可以机械地展开为这些规则与 ZFC 公理的应用序列；这一事实是后续一切严谨性的底线。

为了书写方便，自本节起使用以下**由定义得到的缩写**：

\[
x\neq y:\equiv\neg(x=y),\qquad
x\notin y:\equiv\neg(x\in y),
\]
\[
a\subseteq b:\equiv\forall x\,(x\in a\Rightarrow x\in b),\qquad
\exists x\in a\,\varphi:\equiv\exists x\,(x\in a\wedge\varphi),
\]
\[
\forall x\in a\,\varphi:\equiv\forall x\,(x\in a\Rightarrow\varphi).
\]

在 1.2 节列出分离公理后，对任意公式 \(\varphi(x,\vec p)\) 与集合 \(a\)，表达式
\[
\{x\in a:\varphi(x,\vec p)\}
\]
表示由分离公理与替换公式所确定的唯一集合；它不是一阶语言的原始项。以后凡出现集合建构式，均可按同样的方法消除。

## 1.2 集合论公理（Zermelo–Fraenkel）

本册采用如下公理系统。外延、空集、配对、并、幂集、分离、替换、无穷、基础这九组公理合称 **ZF**；加入选择公理后记为 **ZFC**。本节所列的公理都是 ZFC 的公理；第 2 章将专门讨论选择公理的等价形式。

:::ax 公理 1.2.1（外延）
若两个集合含有相同的元素，则它们相等：
\[
\forall x\,\forall y\,\bigl(\forall z\,(z\in x\Leftrightarrow z\in y)\Rightarrow x=y\bigr).
\]
:::

:::ax 公理 1.2.2（空集）
存在不含任何元素的集合：
\[
\exists x\,\forall z\,(z\notin x).
\]
满足此性质的集合记作 \(\varnothing\)，并由外延公理唯一。
:::

:::ax 公理 1.2.3（配对）
对任意 \(x,y\)，存在集合 \(\{x,y\}\)，其元素恰为 \(x\) 与 \(y\)：
\[
\forall x\,\forall y\,\exists z\,\forall w\,(w\in z\Leftrightarrow w=x\vee w=y).
\]
:::

:::ax 公理 1.2.4（并）
对任意集合 \(x\)，存在集合 \(\bigcup x\)，其元素恰为 \(x\) 中元素的元素：
\[
\forall x\,\exists z\,\forall w\,\bigl(w\in z\Leftrightarrow\exists y\,(y\in x\wedge w\in y)\bigr).
\]
:::

:::ax 公理 1.2.5（幂集）
对任意集合 \(x\)，存在集合 \(\mathcal P(x)\)，其元素恰为 \(x\) 的子集：
\[
\forall x\,\exists z\,\forall w\,\bigl(w\in z\Leftrightarrow w\subseteq x\bigr).
\]
:::

:::ax 公理 1.2.6（分离模式）
对任意公式 \(\varphi(z,\vec p)\) 与集合 \(x\)，存在集合
\[
\{z\in x:\varphi(z,\vec p)\},
\]
其元素恰为 \(x\) 中满足 \(\varphi\) 的那些 \(z\)。
:::

:::ax 公理 1.2.7（替换模式）
若 \(\varphi(x,y,\vec p)\) 是函数式公式，即
\[
\forall x\,\forall y\,\forall y'\bigl(\varphi(x,y,\vec p)\wedge\varphi(x,y',\vec p)\Rightarrow y=y'\bigr),
\]
则对任意集合 \(a\)，存在集合 \(b\)，使得
\[
\forall y\,\bigl(y\in b\Leftrightarrow\exists x\in a\ \varphi(x,y,\vec p)\bigr).
\]
:::

:::ax 公理 1.2.8（无穷）
存在集合 \(I\)，满足 \(\varnothing\in I\)，且对任意 \(x\in I\)，\(x\cup\{x\}\in I\)。
:::

:::ax 公理 1.2.9（基础）
每个非空集合含有一个与自身不交的元素：
\[
\forall x\,\bigl(x\neq\varnothing\Rightarrow\exists y\,(y\in x\wedge y\cap x=\varnothing)\bigr).
\]
:::

:::ax 公理 1.2.10（选择，AC）
对任意由非空集合组成的集合 \(\mathcal F\)，存在**选择函数** \(f\)，使得
\[
\forall A\in\mathcal F,\qquad f(A)\in A.
\]
等价地，\(\prod_{A\in\mathcal F}A\neq\varnothing\)。
:::

在以上公理中，\(\{x\}\) 是 \(\{x,x\}\) 的缩写，\(x\cup y\) 是 \(\bigcup\{x,y\}\) 的缩写，\(x\cap y\) 是 \(\{z\in x:z\in y\}\) 的缩写；它们的唯一性由外延公理保证。此外记
\[
x^{+}:=x\cup\{x\},
\]
称为 \(x\) 的**后继**。

:::prop 命题 1.2.11（基本集合运算的存在与唯一）
(i) \(\varnothing\) 唯一；(ii) 对任意 \(x,y\)，\(\{x,y\}\)、\(\bigcup x\)、\(\mathcal P(x)\) 与 \(x\cup y\)、\(x\cap y\) 均存在且唯一；(iii) 若 \(A,B\) 是集合，则
\[
A\setminus B:=\{z\in A:z\notin B\}
\]
存在且唯一。

事实上，(i) 由空集公理给出存在，外延公理给出唯一。(ii) 存在性分别来自配对、并、幂集公理；唯一性由外延公理得到。对 \(x\cup y\)，先由配对得 \(\{x,y\}\)，再由并得 \(\bigcup\{x,y\}\)；对 \(x\cap y\)，在 \(x\) 上用分离公理截取 \(z\in y\) 的元素。(iii) 在 \(A\) 上用分离公理，公式取 \(\varphi(z,B):\equiv z\notin B\)。
:::

:::rem 注 1.2.12（基础公理的直接推论）
不存在集合 \(x\) 使 \(x\in x\)；更一般地，不存在无限下降链 \(x_0\ni x_1\ni x_2\ni\cdots\)。

事实上，对第一条，若 \(x\in x\)，则 \(x\cap\{x\}=\{x\}\neq\varnothing\)，直接违背基础公理。对第二条，若存在无限下降链，对集合 \(\{x_n:n\in\omega\}\) 用基础公理，取其中与自身不交的元素 \(x_N\)；但 \(x_{N+1}\in x_N\cap\{x_n:n\in\omega\}\)，矛盾。注意这里用到了替换公理确保 \(\{x_n:n\in\omega\}\) 是集合。
:::

:::rem 注 1.2.13（分离、替换与幂集的关系）
在已有空集、配对、并集与替换模式的系统中，分离模式可以推出：对集合 \(a\) 与公式 \(\varphi\)，在 \(a\) 上使用替换模式，把满足 \(\varphi\) 的 \(x\) 映到 \(\{x\}\)、不满足的 \(x\) 映到 \(\varnothing\)（这是函数式公式），再对像集取并，所得恰为 \(\{x\in a:\varphi(x)\}\)。本册把两者并列，是为了让“从一个已给集合中截取子集”的构造保持显式可见。分离公理产生的是已有集合的子集；替换公理产生的是把某个集合中的每个元素按函数关系换成另一个对象后所得的像。后续凡构造一个新集合，只要它不是由已有集合的并、幂、分离或替换得到，就必须另行说明来源。
:::

## 1.3 有序对与笛卡尔积

集合 \(\{x,y\}\) 是无序的：\(\{x,y\}=\{y,x\}\)。为了使“第一坐标”“第二坐标”成为有定义的构造，需要一个集合论编码。

:::def 定义 1.3.1（Kuratowski 有序对）
对任意 \(x,y\)，定义
\[
(x,y):=\{\{x\},\{x,y\}\}.
\]
:::

有序对的存在由配对公理两次应用得到；作为集合，它是 \(\mathcal P(\mathcal P(\{x,y\}))\) 的一个元素，也可由分离公理在必要时截取。下面验证它确实具有“有序”的本质特征。

:::prop 命题 1.3.2
对任意 \(x,y,x',y'\)，
\[
(x,y)=(x',y')\quad\Longleftrightarrow\quad x=x'\ \text{且}\ y=y'.
\]
:::

事实上，反方向显然。设 \((x,y)=(x',y')\)，即 \(\{\{x\},\{x,y\}\}=\{\{x'\},\{x',y'\}\}\)。

若 \(x=y\)，则左端只有一个元素 \(\{x\}\)，故右端也只有一个元素，于是 \(x'=y'\) 且 \(\{x'\}=\{x\}\)，从而 \(x=x'=y=y'\)。

若 \(x\neq y\)，则左端恰有两个不同元素：\(\{x\}\) 是单点集，\(\{x,y\}\) 是二点集。右端必须也恰有两个不同元素，因此 \(x'\neq y'\)，且 \(\{x'\}\) 是其中唯一的单点集，故 \(\{x'\}=\{x\}\)；于是 \(x'=x\)，再由二点集的相等得 \(\{x,y\}=\{x,y'\}\)，结合 \(y'\in\{x,y\}\) 且 \(y'\neq x'=x\)，得 \(y'=y\)。两种情形均完成证明。

:::def 定义 1.3.3（笛卡尔积）
对集合 \(A,B\)，定义
\[
A\times B:=\{(x,y):x\in A,\ y\in B\}.
\]
更形式地，由 1.3.1 之后的说明，有序对属于 \(\mathcal P(\mathcal P(A\cup B))\)；再用分离公理从其中截取满足“第一坐标为 \(A\) 中元素且第二坐标为 \(B\) 中元素”的元素，即得 \(A\times B\)。
:::

这一“先装入一个已知集合，再用分离公理截取”的句式，是后面所有集合构造的标准模式。我们以后不再每次重复其细节，只在构造可能超出已知集合时加以说明。

:::def 定义 1.3.4（三元组与有限积）
递归定义
\[
(x,y,z):=((x,y),z),\qquad A\times B\times C:=(A\times B)\times C,
\]
并归纳地定义 \(A_1\times\cdots\times A_n\)。为方便，约定 \(A\times B\times C\) 中的元素写作 \((x,y,z)\)，对应 \(((x,y),z)\)。
:::

## 1.4 关系与函数

:::def 定义 1.4.1（关系）
设 \(A,B\) 是集合。一个从 \(A\) 到 \(B\) 的**二元关系**是集合 \(R\subseteq A\times B\)。当 \(A=B\) 时，称 \(R\) 为 \(A\) 上的关系。记
\[
x\,R\,y:\equiv (x,y)\in R.
\]
关系 \(R\) 的**定义域**与**值域**分别定义为
\[
\operatorname{dom}R:=\{x\in A:\exists y\in B,\ xRy\},\qquad
\operatorname{im}R:=\{y\in B:\exists x\in A,\ xRy\}.
\]
:::

关系 \(R\subseteq A\times B\) 的逆关系 \(R^{-1}:=\{(y,x):(x,y)\in R\}\subseteq B\times A\) 在第 4 章会再次出现；本册在函数情形下使用其单值版本。

:::def 定义 1.4.2（函数）
关系 \(f\subseteq A\times B\) 称为从 \(A\) 到 \(B\) 的**函数**（或**映射**），若
\[
\forall x\in A\ \exists!\,y\in B,\quad (x,y)\in f.
\]
此时记 \(f:A\to B\)，并记 \(y=f(x)\)。集合 \(\operatorname{dom}f=A\)，\(\operatorname{im}f\subseteq B\)；若 \(\operatorname{im}f=B\)，称 \(f\) 为满射（见 1.4.4）。
:::

在本册中，函数的集合论定义就是“定义域为整个 \(A\) 的单值关系”。两个函数相等，当且仅当它们作为集合相等；这等价于定义域相同且每一点的取值相同。特别要注意，一个函数的“陪域”\(B\) 是定义的一部分：同一个图在扩大陪域后仍给出单值关系，但作为满射与否的结论会改变。我们以后写 \(f:A\to B\) 时，默认已指定定义域与陪域。

:::def 定义 1.4.3（复合、限制与扩张）
设 \(f:A\to B\)，\(g:B\to C\)。定义复合
\[
g\circ f:=\{(x,z)\in A\times C:\exists y\in B,\ (x,y)\in f\wedge(y,z)\in g\}.
\]
对 \(A'\subseteq A\)，定义**限制** \(f|_{A'}:=f\cap(A'\times B)\)。若 \(A\subseteq A'\)，一个函数 \(g:A'\to B\) 称为 \(f\) 的**扩张**，若 \(g|_A=f\)。当 \(A'=A\) 时取 \(g=f\)；当 \(A'\setminus A\neq\varnothing\) 且 \(B\neq\varnothing\) 时，固定 \(b_0\in B\) 并令 \(g:=f\cup((A'\setminus A)\times\{b_0\})\)，则 \(g\) 是扩张。其余退化情形（例如 \(B=\varnothing\)）按定义直接判断；即使存在，扩张也一般不唯一。
:::

:::def 定义 1.4.4（单射、满射、双射）
设 \(f:A\to B\)。

- \(f\) 是**单射**，若 \(x,x'\in A\) 且 \(f(x)=f(x')\) 蕴含 \(x=x'\)；
- \(f\) 是**满射**，若 \(B=\operatorname{im}f\)；
- \(f\) 是**双射**，若它既是单射又是满射。

若 \(f:A\to B\) 是双射，定义其**逆** \(f^{-1}:B\to A\)：对 \(y\in B\)，\(f^{-1}(y)\) 是满足 \(f(x)=y\) 的唯一 \(x\in A\)。作为集合，\(f^{-1}=\{(y,x)\in B\times A:(x,y)\in f\}\)。
:::

:::def 定义 1.4.5（恒等映射与包含映射）
对集合 \(A\)，
\[
\operatorname{id}_A:=\{(x,x):x\in A\}
\]
称为 \(A\) 上的恒等映射。若 \(A\subseteq B\)，包含映射 \(\iota:A\to B\) 定义为 \(\iota(x)=x\)；作为一个集合，\(\iota\subseteq A\times B\) 恰为
\[
\{(x,x):x\in A\}.
\]
:::

:::def 定义 1.4.6（像与纤维）
设 \(f:A\to B\)，\(C\subseteq A\)，\(D\subseteq B\)。定义
\[
f(C):=\{b\in B:\exists c\in C,\ f(c)=b\},\qquad
f^{-1}(D):=\{a\in A:f(a)\in D\}.
\]
对 \(b\in B\)，称 \(f^{-1}(\{b\})=\{a\in A:f(a)=b\}\) 为 \(b\) 的**纤维**。注意 \(f^{-1}(D)\) 总有定义；只有当 \(f\) 是双射时，\(f^{-1}\) 才表示一个从 \(B\) 到 \(A\) 的函数。
:::

:::prop 命题 1.4.7（复合与逆的基本性质）
(i) 复合满足结合律：若 \(f:A\to B\)，\(g:B\to C\)，\(h:C\to D\)，则
\[
h\circ(g\circ f)=(h\circ g)\circ f.
\]
(ii) \(f:A\to B\) 是双射，当且仅当存在 \(g:B\to A\) 使
\[
g\circ f=\operatorname{id}_A,\qquad f\circ g=\operatorname{id}_B.
\]
此时这样的 \(g\) 唯一，且 \(g=f^{-1}\)。

(iii) 对任意 \(f:A\to B\)，\(f\circ\operatorname{id}_A=f=\operatorname{id}_B\circ f\)。
:::

事实上，(i) 直接由定义逐点验证：对任意 \(x\in A\)，两边都取值 \(h(g(f(x)))\)。(ii) 若 \(f\) 是双射，取 \(g=f^{-1}\)：对任意 \(x\in A\)，\(g(f(x))\) 是使 \(f(x')=f(x)\) 的唯一 \(x'\)，由单射得 \(x'=x\)，故 \(g\circ f=\operatorname{id}_A\)；对任意 \(y\in B\)，\(y=f(g(y))\) 由满射与逆的定义成立。反之，若存在这样的 \(g\)，则 \(f(x)=f(x')\Rightarrow g(f(x))=g(f(x'))\Rightarrow x=x'\)（单射）；对任意 \(y\in B\)，\(y=f(g(y))\in\operatorname{im}f\)（满射）。唯一性：若 \(g,g'\) 都满足，则 \(g=g\circ\operatorname{id}_B=g\circ(f\circ g')=(g\circ f)\circ g'=g'\)。(iii) 逐点显然。

:::prop 命题 1.4.8（单射、满射与复合）
设 \(f:A\to B\)，\(g:B\to C\)。

1. 若 \(f,g\) 都是单射，则 \(g\circ f\) 是单射；若 \(g\circ f\) 是单射，则 \(f\) 是单射。
2. 若 \(f,g\) 都是满射，则 \(g\circ f\) 是满射；若 \(g\circ f\) 是满射，则 \(g\) 是满射。
3. 若 \(g\circ f\) 是双射，则 \(f\) 单射、\(g\) 满射；若两者还满足 \(f\) 满射或 \(g\) 单射之一，则 \(f,g\) 都是双射。
:::

事实上，1 与 2 的“若…都是”由定义直接验证；反向的单射/满射结论分别由 \(g(f(x))=g(f(x'))\Rightarrow f(x)=f(x')\) 与 \(g(f(A))=g(B)\) 得到。3 的前半由 1、2 的反向部分得到；若 \(f\) 还是满射，则 \(f\) 双射，进而由 \(g\circ f\) 满射可知 \(g\) 满射，且 \(g\) 单射（若 \(g(b)=g(b')\)，写 \(b=f(a),b'=f(a')\)，则 \(g(f(a))=g(f(a'))\)，由 \(g\circ f\) 单射得 \(a=a'\)，从而 \(b=b'\)）。另一情形对称。

## 1.5 族、并交与集合的极限

:::def 定义 1.5.1（族）
设 \(I\) 是集合，称为**指标集**；设 \(i\mapsto A_i\) 是定义在 \(I\) 上的函数，其值的全体是一族集合。则称
\[
(A_i)_{i\in I}:=\{(i,A_i):i\in I\}
\]
为以 \(I\) 为指标集的**集合族**。
:::

注意：族是“带标号的集合的集合”，它不同于无标号的集合 \(\{A_i:i\in I\}\)；同一个集合可以在族中出现多次（对应不同的指标）。族的存在性由替换公理从函数 \(i\mapsto A_i\) 得到。

:::def 定义 1.5.2（并、交、差与补）
设 \((A_i)_{i\in I}\) 是族。
\[
\bigcup_{i\in I}A_i:=\bigcup\{A_i:i\in I\}=\{x:\exists i\in I,\ x\in A_i\},
\]
\[
\bigcap_{i\in I}A_i:=\{x:\forall i\in I,\ x\in A_i\}.
\]
当 \(I\neq\varnothing\) 时第二式定义了一个集合（它是任一 \(A_{i_0}\) 的子集，可用分离公理截取）；当 \(I=\varnothing\) 时它在 ZF 中无定义，除非事先固定一个全集作为 ambient set。对集合 \(A,B\)，\(A\setminus B\) 已在 1.2.11 定义；若全集 \(X\) 已固定，记 \(A^c:=X\setminus A\)。
:::

:::prop 命题 1.5.3（De Morgan 律与分配律）
设 \((A_i)_{i\in I}\) 是集合族，\(B\) 是集合；当式子中出现空交时假设 \(I\neq\varnothing\)。则
\[
B\setminus\bigcup_{i\in I}A_i=\bigcap_{i\in I}(B\setminus A_i),\qquad
B\setminus\bigcap_{i\in I}A_i=\bigcup_{i\in I}(B\setminus A_i),
\]
\[
B\cap\bigcup_{i\in I}A_i=\bigcup_{i\in I}(B\cap A_i),\qquad
B\cup\bigcap_{i\in I}A_i=\bigcap_{i\in I}(B\cup A_i).
\]
:::

事实上，逐一用元素归属的逻辑等价展开即可。例如第一式两边都等价于
\[
x\in B\ \wedge\ \forall i\in I,\ x\notin A_i.
\]
第二式两边都等价于 \(x\in B\wedge\exists i\in I,\ x\notin A_i\)；后两式同理。

:::def 定义 1.5.4（集合序列的极限）
设 \((A_n)_{n\in\omega}\) 是集合序列（\(n\in\omega\) 即 \(n=0,1,2,\dots\)）。定义
\[
\liminf_n A_n:=\bigcup_{n\in\omega}\bigcap_{k\ge n}A_k,\qquad
\limsup_n A_n:=\bigcap_{n\in\omega}\bigcup_{k\ge n}A_k.
\]
若二者相等，称序列有**极限**，记 \(\lim_n A_n\)。
:::

直观上，\(\liminf_n A_n\) 由“最终属于所有该项之后各项”的元素组成，即从某项开始一直属于；\(\limsup_n A_n\) 由“对任意 \(n\)，都存在于 \(k\ge n\) 中”的元素组成，即无穷多次属于。这与实数列的下极限、上极限完全平行；在第 V 册讨论测度时，这两个集合将给出概率论中 Borel–Cantelli 引理所需的语言。

:::prop 命题 1.5.5（集合极限的基本性质）
对任意集合序列 \((A_n)\)：

1. \(\liminf_n A_n\subseteq\limsup_n A_n\)；
2. 若 \(A_0\subseteq A_1\subseteq\cdots\)，则 \(\liminf_n A_n=\limsup_n A_n=\bigcup_{n}A_n\)；
3. 若 \(A_0\supseteq A_1\supseteq\cdots\)，则 \(\liminf_n A_n=\limsup_n A_n=\bigcap_{n}A_n\)。
:::

事实上，对 1：若 \(x\in\liminf_n A_n\)，则存在 \(N\) 使对一切 \(k\ge N\)，\(x\in A_k\)。任取 \(n\)，取 \(k=\max(n,N)\)，则 \(x\in A_k\)，故 \(x\in\bigcup_{k\ge n}A_k\)；对一切 \(n\) 成立，所以 \(x\in\limsup_n A_n\)。对 2：递增时，对固定 \(n\)，\(\bigcap_{k\ge n}A_k=A_n\)（因为 \(A_n\subseteq A_{n+1}\subseteq\cdots\)），于是 \(\liminf=\bigcup_n A_n\)，而 \(\limsup\) 中 \(\bigcup_{k\ge n}A_k=\bigcup_k A_k\) 与 \(n\) 无关，作为交仍等于 \(\bigcup_k A_k\)。3 对偶地：递减时 \(\bigcup_{k\ge n}A_k=A_n\)，故 \(\limsup=\bigcap_n A_n\)，而 \(\bigcap_{k\ge n}A_k=\bigcap_k A_k\)。

:::rem 注 1.5.6（集合论中的“取极限”不是拓扑极限）
定义 1.5.4 完全是序与并交的构造，尚未涉及拓扑。它满足单调性和包含关系，但不能用来描述“点列的收敛”。点列的收敛属于第 III 册的拓扑结构；把两者都叫“极限”，只是因为它们共享同一套“最终”与“无穷多次”的序语言。
:::

## 本章要点

- 一阶语言的原始符号只有 \(\in,=\) 与逻辑符号；集合运算、有序对、函数都是定义出来的缩写。
- ZF 九组公理加上 AC 构成 ZFC；本册提到的集合构造必须能追溯到并、幂、分离或替换。
- 有序对的 Kuratowski 编码满足 \((x,y)=(x',y')\iff x=x'\wedge y=y'\)。
- 函数是定义域上的单值关系；双射等价于存在双边逆。
- 集合序列的上、下极限由“最终属于”与“无穷次属于”给出，且 \(\liminf\subseteq\limsup\)。
