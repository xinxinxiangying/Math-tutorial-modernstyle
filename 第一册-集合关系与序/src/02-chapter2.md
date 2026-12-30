# 第 2 章　序结构

> “大小”不是数的专利。本章把比较关系抽象为偏序、全序与良序，并由此引出序数、超限归纳、选择公理及其最常用的形态——Zorn 引理。它们是构造实数、证明泛性质存在性的共同工具。

## 2.1 偏序、全序与良序

:::def 定义 2.1.1（偏序）
集合 \(A\) 上的关系 \(\le\) 称为**偏序**，若它对一切 \(x,y,z\in A\) 满足：

1. **自反性**：\(x\le x\)；
2. **反对称性**：\(x\le y\) 且 \(y\le x\) 蕴含 \(x=y\)；
3. **传递性**：\(x\le y\) 且 \(y\le z\) 蕴含 \(x\le z\)。

此时称 \((A,\le)\) 为**偏序集**。记 \(x<y\) 表示 \(x\le y\) 且 \(x\neq y\)。若 \(x\le y\) 或 \(y\le x\)，称 \(x,y\) **可比**。
:::

:::def 定义 2.1.2（全序）
偏序集 \((A,\le)\) 称为**全序**（或线性序），若任意 \(x,y\in A\) 都可比。全序有时也称作“链序”，但本册的“链”专指偏序集的子集（定义 2.2.1）。
:::

:::ex 例 2.1.3
(i) 任意集合 \(A\) 的幂集 \((\mathcal P(A),\subseteq)\) 是偏序集；当 \(A\) 至少含两个元素时，它不是全序，因为单点集 \(\{a\}\) 与 \(\{b\}\) 不可比。(ii) 正整数集上的整除关系 \(m\mid n\) 是偏序，不是全序。(iii) 任一集合上的相等关系是偏序；它一般不是全序。
:::

:::def 定义 2.1.4（良序）
全序集 \((A,\le)\) 称为**良序**，若 \(A\) 的每个非空子集都有最小元。此时也称 \(\le\) 是 \(A\) 上的良序。
:::

由定义，良序集的每个非空子集的最小元是唯一的：若 \(a,b\) 同为最小元，则 \(a\le b\) 且 \(b\le a\)，由反对称性得 \(a=b\)。

:::prop 命题 2.1.5（良序的基本性质）
设 \((A,\le)\) 是良序集。则：

1. \(A\) 不含无限严格下降链 \(a_0>a_1>a_2>\cdots\)；
2. 若 \(B\subseteq A\) 非空，则 \(B\) 有唯一最小元。

另外，一般良序集中的元素不必有直接前驱：例如在 \(\omega\cup\{\omega\}\) 中，小于 \(\omega\) 的元素无最大者。进一步说，“每个非最小元有直接前驱”只对 \(\alpha\le\omega\) 的序数（有限序数及 \(\omega\)）成立；后继序数 \(\omega+1\) 已经把 \(\omega\) 作为非最小但无直接前驱的元素。因此它不能作为良序集的一般性质。
:::

事实上，对 1：若存在这样的无限下降链，令 \(B=\{a_n:n\in\omega\}\)。由良序性，\(B\) 有最小元 \(a_N\)；但 \(a_{N+1}<a_N\) 且 \(a_{N+1}\in B\)，矛盾。对 2：良序定义给出存在性，反对称性给出唯一性。

:::rem 注 2.1.6（最大元与极大元）
设 \((A,\le)\) 是偏序集，\(B\subseteq A\)。元素 \(u\in A\) 称为 \(B\) 的**上界**，若对一切 \(b\in B\)，\(b\le u\)；若 \(B\) 的上界全体有最小元，称为 \(B\) 的**上确界**，记 \(\sup B\)。\(B\) 可以没有上界，可以有上界而无上确界，也可以有上确界而不属于 \(B\)。

元素 \(m\in B\) 称为 \(B\) 的**极大元**，若
\[
\forall b\in B,\quad m\le b\Rightarrow b=m.
\]
类似地定义下界、下确界与极小元。注意：极大元只要求“没有严格更大的元素”，最大元要求“大于等于一切元素”。最大元若是存在则唯一；极大元可以有很多。例如在偏序集 \(A=\{a,b\}\)（规定 \(a\le a,b\le b\)，而 \(a,b\) 不可比）中，\(a,b\) 都是极大元，但没有最大元。
:::

## 2.2 选择公理与 Zorn 引理

:::def 定义 2.2.1（链）
偏序集 \((A,\le)\) 的子集 \(C\subseteq A\) 称为**链**，若 \(C\) 在诱导序下是全序。
:::

:::thm 定理 2.2.2（Zorn 引理）
设 \((P,\le)\) 是非空偏序集。若 \(P\) 的每个链在 \(P\) 中都有上界，则 \(P\) 有极大元。
:::

Zorn 引理有几个常见但容易混淆的细节。第一，上界不必属于链；第二，结论只保证**极大元**而不是**最大元**；第三，假设“每个链有上界”对空链也必须成立，而空链的上界就是 \(P\) 的任一元素，因此条件中 \(P\neq\varnothing\) 不可省。定理 2.2.2 的证明使用序数与超限递归，将在 2.4 节补出。

:::prop 命题 2.2.3（选择公理的等价形式）
在 ZF 中，以下命题等价：

1. 选择公理 AC（公理 1.2.10）；
2. Zorn 引理（定理 2.2.2）；
3. **良序定理**：每个集合都可以被良序化；
4. 任意由非空集合组成的族的笛卡尔积非空；
5. 每个满射 \(f:A\to B\) 都有右逆 \(s:B\to A\)（即 \(f\circ s=\operatorname{id}_B\)）。
:::

事实上，我们按如下顺序证明。AC 蕴含 2 的证明见 2.4 节；AC 与 4 的等价是对“选择函数”的逐字改写；AC 蕴含 5 是逐纤维取原像。

**2 蕴含 3.** 设 \(X\) 为集合。考虑所有形如 \((Y,R)\) 的对象，其中 \(Y\subseteq X\)，\(R\subseteq Y\times Y\) 是 \(Y\) 上的良序；按“序的扩张”排序：\((Y,R)\preceq(Y',R')\) 当且仅当 \(Y\subseteq Y'\)、\(R'\cap(Y\times Y)=R\) 且 \(Y\) 是 \((Y',R')\) 的初始段。这个偏序集的每个链的并仍是 \(X\) 的一个子集上的良序，因此非空且每个链有上界。由 Zorn 引理取极大元 \((Y,R)\)。若 \(Y\neq X\)，任取 \(a\in X\setminus Y\)，在 \(Y\cup\{a\}\) 上令 \(a\) 大于一切 \(Y\) 中元素；所得良序严格扩张 \((Y,R)\)，与极大性矛盾。因此 \(Y=X\)，\(X\) 可良序化。

**3 蕴含 1.** 设 \(\mathcal F\) 是一族非空集合。取 \(X=\bigcup_{A\in\mathcal F}A\) 的一个良序；对每个 \(A\in\mathcal F\)，令 \(f(A)\) 为 \(A\) 在该良序下的最小元。由 \(A\neq\varnothing\) 这是良定义的，且 \(f(A)\in A\)，故 \(f\) 是选择函数。

**1 蕴含 5.** 设 \(f:A\to B\) 满射。对每个 \(b\in B\)，纤维 \(f^{-1}(\{b\})\) 非空；由 AC 存在选择函数 \(s\) 在这些纤维中选出 \(s(b)\in f^{-1}(\{b\})\)。于是 \(f(s(b))=b\)。

**5 蕴含 1.** 设 \(\mathcal F\) 是一族非空集合。令
\[
X:=\bigcup_{A\in\mathcal F}(A\times\{A\}),\qquad \pi:X\to\mathcal F,\quad \pi(a,A)=A.
\]
则 \(\pi\) 是满射；由 5 取右逆 \(s:\mathcal F\to X\)。写 \(s(A)=(a_A,A)\)，则 \(a_A\in A\)，于是 \(A\mapsto a_A\) 是 \(\mathcal F\) 的选择函数。证毕。

:::rem 注 2.2.4（Zorn 引理的使用格式）
应用 Zorn 引理时，通常需要验证三件事：(a) 所考虑的收集是一个集合（不是真类），这是能够合法谈“偏序集”的前提；(b) 它非空，并且按包含或扩张排序时，每一链的并仍在收集之中，因而给出上界；(c) 由极大元推出目标结论时，要说明为什么“极大”就是“想要的最大”或足以推出存在性。第 (a) 点常被忽略：例如“所有集合的某个收集”如果不是从某个幂集里分离出来的，就须先用替换公理或幂集给出界。
:::

## 2.3 序数

序数是“位置”的集合论实现。它们不是从实数或几何直观中抽出的，而是由传递集与 \(\in\)-良序完全公理化。

:::def 定义 2.3.1（传递集）
集合 \(x\) 称为**传递**的，若
\[
\forall y\in x,\quad y\subseteq x.
\]
等价地，\(\bigcup x\subseteq x\)。
:::

:::def 定义 2.3.2（序数）
集合 \(\alpha\) 称为**序数**，若：

1. \(\alpha\) 是传递集；
2. \(\in\) 在 \(\alpha\) 上是良序关系，即 \(\in\) 在 \(\alpha\) 上线性序且 \(\alpha\) 的每个非空子集有 \(\in\)-最小元。
:::

由基础公理，没有集合满足 \(\alpha\in\alpha\)，所以 \(\in\) 在任意集合上是反自反的；在上述定义中“线性序”指任意两个不同元素可比较且传递。今后 \(\alpha<\beta\) 表示 \(\alpha\in\beta\)。\(\omega\) 之前的有限序数 \(0,1,2,\dots\) 分别由 \(\varnothing,\{\varnothing\},\{\varnothing,\{\varnothing\}\},\dots\) 给出。

:::lem 引理 2.3.3（序数的元素仍是序数）
若 \(\alpha\) 是序数且 \(\beta\in\alpha\)，则 \(\beta\) 也是序数。
:::

事实上，先证 \(\beta\) 传递：取 \(y\in\beta\) 与 \(z\in y\)。因 \(\alpha\) 传递且 \(\beta\subseteq\alpha\)，有 \(y\in\alpha\)；又 \(y\in\alpha\) 与 \(\alpha\) 传递给出 \(y\subseteq\alpha\)，故 \(z\in\alpha\)。于是 \(z,y,\beta\in\alpha\)，而 \(\in\) 在 \(\alpha\) 上传递，由 \(z\in y\in\beta\) 得 \(z\in\beta\)。这就证明了 \(y\subseteq\beta\)。再证 \(\in\) 在 \(\beta\) 上良序：\(\beta\subseteq\alpha\)，而 \(\alpha\) 的线性序限制到子集仍线性；任一非空 \(S\subseteq\beta\) 在 \(\alpha\) 中有 \(\in\)-最小元，该最小元属于 \(S\subseteq\beta\)。故 \(\beta\) 是序数。

:::lem 引理 2.3.4（序数的三分性）
对任意序数 \(\alpha,\beta\)，下列三种情形恰有一种成立：
\[
\alpha\in\beta,\qquad \alpha=\beta,\qquad \beta\in\alpha.
\]
:::

事实上，先注意 \(\alpha\cap\beta\) 是序数：它是传递的（传递集的交仍传递），且作为 \(\alpha\) 的子集，\(\in\) 在上面良序。若 \(\alpha\cap\beta\neq\alpha\) 且 \(\neq\beta\)，取 \(\alpha\setminus\beta\) 的最小元 \(a\) 与 \(\beta\setminus\alpha\) 的最小元 \(b\)。可以验证 \(\alpha\cap\beta=\{\xi\in\alpha:\xi<a\}=\{\xi\in\beta:\xi<b\}\)，于是 \(a=b\) 同时是两边的“第一个差”，但 \(a\notin\beta\)、\(b\notin\alpha\)，故不可能。因此 \(\alpha\subseteq\beta\) 或 \(\beta\subseteq\alpha\)。若 \(\alpha\subsetneq\beta\)，取 \(\beta\setminus\alpha\) 的最小元 \(\gamma\)；由上面对初始段的观察，\(\alpha=\gamma\)，故 \(\alpha\in\beta\)。对称地得到另一种情形。唯一性由基础公理（反对称于 \(\in\)）保证。

:::def 定义 2.3.5（后继、极限序数、自然数）
对序数 \(\alpha\)，称 \(\alpha^{+}:=\alpha\cup\{\alpha\}\) 为它的**后继**，记作 \(\alpha+1\)。序数 \(\alpha\neq 0\) 称为**极限序数**，若它不是任何序数的后继，等价地
\[
\alpha=\bigcup_{\beta<\alpha}\beta.
\]
最小的极限序数记作 \(\omega\)。它与由
\[
0:=\varnothing,\qquad n+1:=n\cup\{n\}
\]
得到的有限序数全体一致；\(\omega\) 是包含 \(0\) 且对后继封闭的最小集合。
:::

关于 \(\omega\) 的存在：由无穷公理，至少有一个归纳集 \(I\)（即包含 \(\varnothing\) 且对 \(x\mapsto x^{+}\) 封闭的集合）。定义
\[
\omega:=\{x\in I:\forall J\ (J\text{ 是归纳集}\Rightarrow x\in J)\}.
\]
这是由分离公理得到的集合；它自身归纳（因为每个归纳集都含 \(0\) 且对后继封闭），且包含于每个归纳集，因此是最小的归纳集。它也是最小的非零极限序数；这一点将在第 II 册讨论自然数算术时详细展开。

:::prop 命题 2.3.6（后继与上界）
若 \(\alpha\) 是序数，则 \(\alpha^{+}\) 是序数，且它是严格大于 \(\alpha\) 的最小序数。对任意序数集 \(A\)（非空或空），\(\bigcup A\) 是序数，且是不小于 \(A\) 中一切序数的最小序数（当 \(A\neq\varnothing\) 时为 \(\sup A\)；当 \(A=\varnothing\) 时为 \(0\)）。
:::

事实上，\(\alpha\cup\{\alpha\}\) 传递且 \(\in\) 在其上良序（良序集的末尾添一个最大元仍良序），故 \(\alpha^{+}\) 是序数。对任意序数 \(\beta>\alpha\)，三分性给出三种可能：\(\beta\in\alpha^{+}\)、\(\beta=\alpha^{+}\) 或 \(\alpha^{+}\in\beta\)。若 \(\beta\in\alpha^{+}=\alpha\cup\{\alpha\}\)，则 \(\beta\in\alpha\) 或 \(\beta=\alpha\)；前者给出 \(\beta<\alpha\)，后者给出 \(\beta=\alpha\)，都与 \(\beta>\alpha\) 矛盾。故 \(\beta\ge\alpha^{+}\)，即 \(\alpha^{+}\) 是严格大于 \(\alpha\) 的最小序数。

对并：若 \(A\) 是序数集，则 \(\bigcup A\) 传递（其元素的元素仍在某个 \(\alpha\in A\) 中，因该 \(\alpha\) 传递而仍属于 \(\alpha\subseteq\bigcup A\)），且其元素是序数，故 \(\in\) 在上面线性良序；于是 \(\bigcup A\) 是序数。对任意 \(\alpha\in A\)，\(\alpha\subseteq\bigcup A\)，所以 \(\bigcup A\) 是上界；若 \(\beta\) 是任一上界，即对一切 \(\alpha\in A\) 有 \(\alpha\subseteq\beta\)，则 \(\bigcup A\subseteq\beta\)，故 \(\bigcup A\) 最小。当 \(A=\varnothing\) 时 \(\bigcup\varnothing=0\)。

:::thm 定理 2.3.7（良序集的序型）
每个良序集 \((X,\le)\) 同构于唯一一个序数；该序数称为 \((X,\le)\) 的**序型**，记作 \(\operatorname{ot}(X,\le)\)。两个良序集同构当且仅当它们的序型相同。
:::

事实上，存在性用良基递归（这是定理 2.4.2 在一般良序集上的等价变体，证明相同：对初始段递推，若两个候选在某处不同则取最小反例）：对每个 \(x\in X\)，令
\[
F(x):=\{F(y):y<x\},
\]
即 \(F(x)\) 是 \(x\) 的所有前驱的像所成的集合。可以逐点验证 \(F(x)\) 传递，且 \(\in\) 在其上线性良序；因而每个 \(F(x)\) 是序数。映射 \(F:X\to\alpha:=F(X)\) 满足 \(x<y\iff F(x)\in F(y)\)：若 \(x<y\)，则 \(F(x)\in F(y)\) 由定义；反之若 \(F(x)\in F(y)\)，由 \(F(y)\) 的定义存在 \(y'<y\) 使 \(F(x)=F(y')\)；先用递归假设 \(F\) 在初始段上是嵌入，得 \(x=y'<y\)。故 \(F\) 是序同构。唯一性：若 \(X\cong\alpha\cong\beta\)，则 \(\alpha\cong\beta\)；序同构保持初始段，而两个不同序数由三分性总有一个是另一个的初始段，比较最小差异即得矛盾，故 \(\alpha=\beta\)。

:::lem 引理 2.3.8（Hartogs 引理）
对任意集合 \(X\)，存在一个序数 \(h(X)\)，使得不存在单射 \(h(X)\hookrightarrow X\)。
:::

事实上，令 \(W\) 为所有良序集 \((Y,R)\) 的收集，其中 \(Y\subseteq X\)、\(R\subseteq Y\times Y\)。这是集合：可把每个这样的对看作 \(\mathcal P(X)\times\mathcal P(X\times X)\) 的元素，再用分离公理截取。对每个 \((Y,R)\in W\)，由定理 2.3.7 取序型 \(\operatorname{ot}(Y,R)\)，并用替换公理令
\[
H:=\{\operatorname{ot}(Y,R):(Y,R)\in W\}.
\]
若 \(\gamma\in H\) 且 \(\beta<\gamma\)，则 \(\gamma\) 的某个代表良序集的初始段给出序型为 \(\beta\) 的良序子集，故 \(\beta\in H\)：\(H\) 传递。作为序数的集合，\(H\) 在 \(\in\) 下良序，故 \(H\) 本身是序数。若存在单射 \(f:H\hookrightarrow X\)，令 \(Y=f(H)\)（于是 \(f:H\to Y\) 是双射），并用
\[
f(\alpha)\,R\,f(\beta)\quad\Longleftrightarrow\quad \alpha\in\beta
\]
在 \(Y\) 上定义良序。则 \((Y,R)\in W\) 且其序型为 \(H\)，故 \(H\in H\)，与基础公理矛盾。因此 \(H\) 不可单射入 \(X\)，取 \(h(X):=H\)。

:::thm 定理 2.3.9（Burali-Forti）
不存在“所有序数构成的集合”。
:::

事实上，若存在这样的集合 \(\Omega\)，则它是传递集，且由三分性 \(\in\) 在 \(\Omega\) 上是全序；由基础公理它还是良序（任一非空子集取一个元素，其与集合的交有 \(\in\)-最小元）。故 \(\Omega\) 是序数，于是由“所有序数”包含它自己得 \(\Omega\in\Omega\)，与基础公理矛盾。因此“所有序数”是一个真类，只能在元语言中用类符号 \(\mathrm{Ord}\) 简写；每次使用它时，我们实际处理的是某个集合界内的序数，如 \(\{\alpha<\gamma:\dots\}\)。

## 2.4 超限归纳与超限递归

:::thm 定理 2.4.1（超限归纳）
设 \(\alpha\) 是序数，\(P(\beta)\) 是关于序数的性质。若对每个 \(\beta<\alpha\)，
\[
\bigl(\forall\gamma<\beta,\ P(\gamma)\bigr)\ \Longrightarrow\ P(\beta),
\]
则对一切 \(\beta<\alpha\)，\(P(\beta)\) 成立。
:::

事实上，若不然，集合 \(S=\{\beta<\alpha:\neg P(\beta)\}\) 非空；由 \(\alpha\) 良序，\(S\) 有最小元 \(\beta_0\)。于是每个 \(\gamma<\beta_0\) 满足 \(P(\gamma)\)，由归纳假设得 \(P(\beta_0)\)，矛盾。

:::thm 定理 2.4.2（超限递归）
设 \(\alpha\) 是序数，并假定对每个序数 \(\beta\le\alpha\) 与每个以 \(\beta\) 为定义域的函数 \(u\)，已给定一个集合 \(G(\beta,u)\)。则存在唯一满足
\[
F|_{\beta}\text{ 已定义},\qquad F(\beta)=G(\beta,F|_{\beta})\quad(\beta<\alpha)
\]
的函数 \(F:\alpha\to V\)。这里 \(V\) 表示“所有集合”的类；在 ZFC 中，对固定的 \(\alpha\)，上述唯一 \(F\) 是一个集合。
:::

事实上，唯一性由超限归纳：若 \(F,F'\) 都满足，取最小 \(\beta\) 使 \(F(\beta)\neq F'(\beta)\)；由最小性 \(F|_\beta=F'|_\beta\)，于是 \(F(\beta)=G(\beta,F|_\beta)=G(\beta,F'|_\beta)=F'(\beta)\)，矛盾。存在性对 \(\alpha\) 用超限归纳：后继阶段在已有函数上加一点 \((\beta,G(\beta,F|_\beta))\)；极限阶段取先前各段函数的并（它们在公共定义域上一致）。为了在集合论中合法地取“各段函数的并”，用替换公理形成这些函数组成的集合，再用并公理。这样得到的函数以 \(\alpha\) 为定义域，且在每点满足递归方程。

### 补证：Zorn 引理（定理 2.2.2）

现在有足够工具证明 Zorn 引理。设 \((P,\le)\) 是非空偏序集且每个链有上界。取 \(\theta:=h(P)\) 为 Hartogs 引理给出的序数（引理 2.3.8），它不能单射入 \(P\)。由 AC 取选择函数
\[
g:\mathcal P(P)\setminus\{\varnothing\}\longrightarrow P,\qquad g(S)\in S.
\]
我们用超限递归，尽量构造一个严格递增序列 \((x_\alpha)_{\alpha<\theta}\)：

- 初始：任取 \(x_0\in P\)（例如 \(g(P)\)）。
- 已定义 \(x_\beta\)（\(\beta<\alpha\)）且 \(C_\alpha:=\{x_\beta:\beta<\alpha\}\) 是链。若 \(C_\alpha\) 有严格上界，即存在 \(y\in P\setminus C_\alpha\) 是 \(C_\alpha\) 的上界，则令
\[
x_\alpha:=g\bigl(\{y\in P:y\text{ 是 }C_\alpha\text{ 的严格上界}\}\bigr);
\]
若 \(C_\alpha\) 没有严格上界，则过程在第 \(\alpha\) 步停止。

若过程对一切 \(\alpha<\theta\) 都不停止，则 \(\alpha\mapsto x_\alpha\) 是从 \(\theta\) 到 \(P\) 的单射（因为严格递增），与 \(\theta=h(P)\) 的选择矛盾。因此过程在某一步 \(\alpha\) 停止。此时 \(C_\alpha\) 有上界（由假设每个链有上界）但没有严格上界；任取上界 \(u\in P\)。若 \(u\notin C_\alpha\)，则 \(u\) 是严格上界，矛盾，故 \(u=x_\beta\) 对某个 \(\beta<\alpha\)。若 \(\alpha\geq\beta+2\) 或 \(\alpha\) 为极限序数，则 \(x_{\beta+1}\in C_\alpha\) 且 \(x_{\beta+1}>x_\beta=u\)，与 \(u\) 是上界矛盾。故必 \(\alpha=\beta+1\)。这时 \(u=x_\beta\) 是 \(C_\alpha\) 的最大元；若存在 \(y>u\)，则 \(y\) 是 \(C_\alpha\) 的严格上界，与停止条件矛盾。所以 \(u\) 是 \(P\) 的极大元。证毕。

:::rem 注 2.4.3（超限递归为什么会“停”）
证明的关键不是选择函数 \(g\) 本身，而是 Hartogs 序数给出了一个不能注入 \(P\) 的“长度上限”。若没有这个上限，直观上的“不断取更大元”可能无休无止；公理集合论正是通过 Hartogs 引理把这种“无休止”变成与替换公理的矛盾。
:::

## 2.5 基数与 Cantor–Bernstein

:::def 定义 2.5.1（等势与基数）
集合 \(A,B\) **等势**，记 \(A\sim B\)，若存在双射 \(A\to B\)。由选择公理与良序定理（命题 2.2.3），每个集合都与某个序数等势；这样的序数一般不唯一（例如 \(\omega\sim\omega+\omega\)）。所有与 \(A\) 等势的序数构成一个集合，因为这样的序数若为 \(\alpha\)，则 \(\alpha\) 可单射入 \(A\)，故 \(\alpha<h(A)\)（引理 2.3.8）。序数的序是良序，因此其中存在唯一最小元；这个最小序数称为 \(A\) 的**基数**，记作 \(|A|\)。于是若 \(\alpha\) 是序数且 \(A\sim\alpha\)，则 \(|A|\le\alpha\)。
:::

一个基数是初始序数：它不能与其任一真初始段等势。有限集的基数就是自然数 \(0,1,2,\dots\)；最小的无限基数是 \(\aleph_0:=|\omega|\)。

:::thm 定理 2.5.2（Cantor–Bernstein）
若存在单射 \(f:A\to B\) 与单射 \(g:B\to A\)，则存在双射 \(h:A\to B\)，从而 \(|A|=|B|\)。
:::

事实上，以下构造给出一个显式双射。令
\[
C_0:=A\setminus g(B),\qquad C_{n+1}:=g\bigl(f(C_n)\bigr)\quad(n\in\omega),\qquad C:=\bigcup_{n\in\omega}C_n.
\]
（由替换公理与并公理，\(C\) 是集合。）对 \(a\in A\)，定义
\[
h(a):=\begin{cases}
f(a),& a\in C,\\[2pt]
g^{-1}(a),& a\notin C,
\end{cases}
\]
其中 \(g^{-1}:g(B)\to B\) 是 \(g\) 的逆双射。这是良定义的：若 \(a\notin C\)，特别 \(a\notin C_0=A\setminus g(B)\)，故 \(a\in g(B)\)，于是 \(g^{-1}(a)\) 唯一存在。

**\(h\) 是单射。** 若 \(a,a'\in C\)，由 \(f\) 单射得；若 \(a,a'\notin C\)，由 \(g^{-1}\) 在 \(g(B)\) 上单射得。若 \(a\in C\) 而 \(a'\notin C\)，设 \(h(a)=h(a')\)，即 \(f(a)=g^{-1}(a')\)。两边用 \(g\) 作用得 \(g(f(a))=a'\)。写 \(a\in C_n\)（某个 \(n\)），则 \(a'=g(f(a))\in C_{n+1}\subseteq C\)，矛盾。另一混合情形对称。

**\(h\) 是满射。** 取 \(b\in B\)，令 \(a=g(b)\)。若 \(a\notin C\)，则 \(h(a)=g^{-1}(a)=g^{-1}(g(b))=b\)。若 \(a\in C\)，则因 \(a\in g(B)\)，必有 \(a\notin C_0\)，所以 \(a\in C_{n+1}\) 对某个 \(n\)；由 \(C_{n+1}=g(f(C_n))\) 取 \(c\in C_n\subseteq C\) 使 \(a=g(f(c))\)。由 \(g\) 单射及 \(g(b)=g(f(c))\) 得 \(b=f(c)\)，而 \(c\in C\)，故 \(h(c)=f(c)=b\)。于是 \(h\) 满射，从而是双射。

:::thm 定理 2.5.3（Cantor）
对任意集合 \(A\)，不存在满射 \(A\to\mathcal P(A)\)，从而 \(|A|<|\mathcal P(A)|\)。
:::

事实上，若 \(\varphi:A\to\mathcal P(A)\) 是满射，令
\[
D:=\{a\in A:a\notin\varphi(a)\}\in\mathcal P(A).
\]
由满射性，存在 \(d\in A\) 使 \(\varphi(d)=D\)。于是
\[
d\in D\iff d\notin\varphi(d)=D,
\]
矛盾。因此没有满射。另一方面 \(a\mapsto\{a\}\) 是从 \(A\) 到 \(\mathcal P(A)\) 的单射，故 \(|A|<|\mathcal P(A)|\)（在基数的序中，\(|A|\le|\mathcal P(A)|\) 而等号不成立）。

:::rem 注 2.5.4（基数比较）
在 AC 下，任意两个基数都可以比较：\(|A|\le|B|\) 当且仅当存在单射 \(A\to B\)。结合 Cantor–Bernstein，这给出反称性，而三分性来自基数作为序数的三分性。若不用 AC，仍可证明 Cantor–Bernstein 定理，但“基数比较必可比较”与“每个集合可良序化”等价于 AC。
:::

## 2.6 基数算术

:::def 定义 2.6.1（基数运算）
设 \(\kappa=|A|,\lambda=|B|\)。定义
\[
\kappa+\lambda:=|(A\times\{0\})\cup(B\times\{1\})|,\qquad
\kappa\cdot\lambda:=|A\times B|,\qquad
\kappa^{\lambda}:=|A^{B}|,
\]
其中 \(A^{B}\) 表示 \(B\to A\) 的函数全体（指数是定义域，底数是陪域；因此若 \(|A|=\kappa,|B|=\lambda\)，则 \(|A^{B}|=\kappa^{\lambda}\)）。这些定义与代表元的选取无关：等势集之间的双射诱导相应集合之间的双射。为方便，也把 \((A\times\{0\})\cup(B\times\{1\})\) 记作 \(A\sqcup B\)，称为不交并。
:::

:::prop 命题 2.6.2（无限基数的基本算术）
设 AC 成立，\(\kappa,\lambda\) 是基数。

1. 若 \(\kappa,\lambda\) 有限，则上述运算与通常的自然数算术一致；
2. 若 \(\kappa\) 无限，则 \(\kappa+\kappa=\kappa\) 且 \(\kappa\cdot\kappa=\kappa\)；
3. 对任意基数 \(\kappa\)，\(\kappa<2^{\kappa}\)，其中 \(2^{\kappa}=|\mathcal P(\kappa)|=|\{0,1\}^{\kappa}|\)。
:::

事实上，1 是有限集计数的标准事实（对自然数归纳）。2 的证明使用 AC 与良序：设 \(\kappa\) 为初始序数。先对 \(\omega\) 直接构造配对函数（例如将 \(\omega\times\omega\) 按第一坐标与第二坐标之和、再按第一坐标的字典序排列，所得序型为 \(\omega\)），得 \(\aleph_0\cdot\aleph_0=\aleph_0\)，再加入加法项不改变基数。对一般无限初始序数作良序归纳，可得 \(\kappa\times\kappa\) 上的任一良序都可嵌入某个序数，比较初始段即得 \(|\kappa\times\kappa|=\kappa\)；\(\kappa+\kappa=\kappa\) 由 \(\kappa\) 包含两个不交的 \(\kappa\) 副本再用 Cantor–Bernstein 得。3 即 Cantor 定理 2.5.3。

:::prop 命题 2.6.3（指数运算律）
对任意基数 \(\kappa,\lambda,\mu\)（约定 \(0^0=1\)）：
\[
\kappa^{\lambda+\mu}=\kappa^{\lambda}\cdot\kappa^{\mu},\qquad
(\kappa^{\lambda})^{\mu}=\kappa^{\lambda\cdot\mu}.
\]
:::

事实上，设有集合 \(K,L,M\)。第一式是双射 \((K^{L\sqcup M})\to K^L\times K^M\)，把函数限制到两个不交部分；第二式是双射 \((K^L)^M\to K^{L\times M}\)，把 \(F:M\to K^L\) 送到 \((l,m)\mapsto F(m)(l)\)。这两个双射都是直接逐点验证的集合论构造，不依赖 AC。

:::rem 注 2.6.4（连续统假设）
连续统假设（CH）断言
\[
2^{\aleph_0}=\aleph_1.
\]
在 ZFC 中，CH 不可判定：Gödel（1938/1940）证明若 ZFC 相容，则 ZFC+CH 相容；Cohen（1963）用力迫法证明若 ZFC 相容，则 ZFC+\(\neg\)CH 相容。因此本教程不把 CH 当作公理或默认事实；凡使用 CH 的地方，都会显式指出。我们将在 3.6 节看到 \(|\mathbb{R}|=2^{\aleph_0}\)，所以 CH 正是“实数比 \(\aleph_0\) 只多一个基数层级”的断言。
:::

## 本章要点

- 偏序在“自反、反对称、传递”下定义；全序要求任意可比；良序进一步要求每个非空子集有最小元，因而没有无限严格下降链。
- Zorn 引理、良序定理、AC 与“满射有右逆”在 ZF 中彼此等价；Zorn 引理保证极大元，但不保证最大元。
- 序数是由传递集与 \(\in\)-良序公理化出来的标准位置体系；每个良序集同构于唯一序数。
- 超限归纳模仿自然数归纳，用序数的良序性取最小反例；超限递归逐层构造函数，是 2.4 节 Zorn 引理证明与后续所有“按复杂度定义对象”的模板。
- Hartogs 引理给出不可单射入给定集合的序数，正是 Zorn 引理的“终止机制”。
- Cantor–Bernstein 由“根与后代”的轨道分解给出显式双射；Cantor 定理给出严格不等式 \(|A|<|\mathcal P(A)|\)；连续统假设独立于 ZFC。
