# 第 1 章　拓扑空间与连续映射

> 拓扑空间的全部信息都在“哪些子集是开的”之中。本章先给出开集公理与基本例子，再建立基、邻域、闭包等基本语汇；随后讨论连续映射与同胚，以及子空间、积、商、初拓扑与终拓扑这些构造。这些构造都由开集的原像刻画，因而在任意拓扑空间中通行。

## 1.1 拓扑与基本例子

:::def 定义 1.1.1（拓扑与拓扑空间）
设 \(X\) 为集合。\(X\) 上的一个**拓扑**是子集族 \(\tau\subseteq\mathcal P(X)\)，满足：
1. \(\varnothing,X\in\tau\)；
2. 若 \(\{U_i\}_{i\in I}\subseteq\tau\)，则 \(\bigcup_{i\in I}U_i\in\tau\)；
3. 若 \(U,V\in\tau\)，则 \(U\cap V\in\tau\)。

称 \((X,\tau)\) 为**拓扑空间**，\(\tau\) 的元素称为**开集**。若 \(\tau_1\subseteq\tau_2\)，称 \(\tau_2\) 比 \(\tau_1\) **细**，\(\tau_1\) 比 \(\tau_2\) **粗**。
:::

由归纳法，开集对任意有限交封闭。开集的补集称为闭集；本章 1.3 节将专门讨论它们。一个集合上可以给出许多不同的拓扑，下面是几个最基本的例子。

:::ex 例 1.1.2
设 \(X\) 为非空集合。
1. **离散拓扑** \(\tau_{\mathrm{disc}}=\mathcal P(X)\)：每个子集都是开集。
2. **平凡拓扑** \(\tau_{\mathrm{triv}}=\{\varnothing,X\}\)：只有空集与全空间是开集。
3. **余有限拓扑**：当 \(X\) 为无限集时，令
\[
\tau_{\mathrm{cf}}=\{U\subseteq X: U=\varnothing\ \text{或}\ X\setminus U\ \text{为有限集}\}.
\]
它满足拓扑公理：任意并的补集是相应补集的交，有限交的补集是有限并。有限集上余有限拓扑就是离散拓扑。
4. **Sierpiński 空间**：令 \(X=\{0,1\}\)，\(\tau=\{\varnothing,\{1\},X\}\)。它是只有两个点的非离散、非平凡拓扑。
5. 任一度量空间 \((X,d)\) 上的开球所给出的**度量拓扑**，见命题 1.1.3。
:::

:::prop 命题 1.1.3（度量拓扑）
设 \((X,d)\) 为度量空间，\(B(x,r)=\{y\in X:d(x,y)<r\}\)。令
\[
\tau_d=\{U\subseteq X:\ \forall x\in U\ \exists r>0\ \text{使}\ B(x,r)\subseteq U\}.
\]
则 \(\tau_d\) 是 \(X\) 上的拓扑，称为**度量拓扑**；每个开球 \(B(x,r)\) 都是开集。
:::

事实上，\(\varnothing\in\tau_d\) 是空真命题，\(X\in\tau_d\) 可取任意正半径。若 \(U,V\in\tau_d\) 且 \(x\in U\cap V\)，取 \(r,s>0\) 使 \(B(x,r)\subseteq U\)、\(B(x,s)\subseteq V\)，则 \(B(x,\min\{r,s\})\subseteq U\cap V\)，故 \(U\cap V\in\tau_d\)；任意并显然封闭。最后，若 \(y\in B(x,r)\)，令 \(s=r-d(x,y)>0\)，则由三角不等式 \(B(y,s)\subseteq B(x,r)\)，所以开球是开集。

## 1.2 基、子基与邻域

拓扑常常不能直接列出全部开集，而可由较少的“基本开集”生成。度量空间的开球、序拓扑中的区间都是这种基本开集。

:::def 定义 1.2.1（拓扑的基）
设 \((X,\tau)\) 为拓扑空间。子族 \(\mathcal B\subseteq\tau\) 称为 \(\tau\) 的一个**基**，若每个 \(U\in\tau\) 都是 \(\mathcal B\) 中某些元素的并；等价地，对每个 \(U\in\tau\) 与每个 \(x\in U\)，存在 \(B\in\mathcal B\) 使 \(x\in B\subseteq U\)。
:::

:::prop 命题 1.2.2（基的判别与生成）
设 \(X\) 为集合，\(\mathcal B\subseteq\mathcal P(X)\)。则 \(\mathcal B\) 是 \(X\) 上某个拓扑的基，当且仅当
\[
X=\bigcup_{B\in\mathcal B}B,\qquad
\forall B_1,B_2\in\mathcal B\ \forall x\in B_1\cap B_2\ \exists B_3\in\mathcal B:\ x\in B_3\subseteq B_1\cap B_2.
\]
此时这个拓扑唯一，等于
\[
\tau(\mathcal B)=\Bigl\{\bigcup_{B\in\mathcal B'}B:\ \mathcal B'\subseteq\mathcal B\Bigr\},
\]
其中空并取 \(\varnothing\)。
:::

事实上，若 \(\mathcal B\) 是拓扑 \(\tau\) 的基，则 \(X\in\tau\) 给出第一个条件；若 \(x\in B_1\cap B_2\)，由 \(B_1\cap B_2\in\tau\) 及基的定义得第二个条件。反之，设两个条件成立。按上式定义的子集族包含 \(\varnothing\)（空并）与 \(X\)，对任意并封闭；若 \(U=\bigcup_iB_i\)、\(V=\bigcup_jC_j\)，则对每个 \(x\in U\cap V\)，可取 \(B_i\ni x\) 与 \(C_j\ni x\)，再由第二个条件取 \(D\in\mathcal B\) 使 \(x\in D\subseteq B_i\cap C_j\)，故 \(U\cap V\) 是 \(\mathcal B\) 中元素的并。于是该族是拓扑。按定义每个开集都是 \(\mathcal B\) 中元素的并，故 \(\mathcal B\) 是它的基；若 \(\tau'\) 以 \(\mathcal B\) 为基，则 \(\tau'\) 中的每个集合都是 \(\mathcal B\) 中元素的并，反之每个 \(B\in\mathcal B\) 是 \(\tau'\) 的开集，故 \(\tau'=\tau(\mathcal B)\)。

:::def 定义 1.2.3（子基）
设 \(X\) 为集合，\(\mathcal S\subseteq\mathcal P(X)\)。由 \(\mathcal S\) 中元素的有限交所组成的族（包括空交 \(X\)）满足命题 1.2.2 的条件，因而生成一个拓扑；称它为**由 \(\mathcal S\) 生成的拓扑**，称 \(\mathcal S\) 为它的一个**子基**。
:::

确实，两个有限交的交仍是有限交，而 \(X\) 是空交。等价地，由 \(\mathcal S\) 生成的拓扑是包含 \(\mathcal S\) 的最粗拓扑：任何包含 \(\mathcal S\) 的拓扑必包含其有限交与任意并。

:::def 定义 1.2.4（邻域与局部基）
设 \((X,\tau)\) 为拓扑空间，\(x\in X\)。若存在 \(U\in\tau\) 使 \(x\in U\subseteq N\)，则称 \(N\subseteq X\) 为 \(x\) 的一个**邻域**；\(x\) 的全部邻域记为 \(\mathcal N(x)\)。子族 \(\mathcal B_x\subseteq\mathcal N(x)\) 称为 \(x\) 处的一个**局部基**（或邻域基），若每个 \(N\in\mathcal N(x)\) 都包含某个 \(B\in\mathcal B_x\)。若每一点都有可数局部基，称 \(X\) 是**第一可数的**。
:::

每个 \(\mathcal N(x)\) 都是非空的：\(X\in\mathcal N(x)\)；它对有限交封闭、对超集封闭，并且每个邻域都包含一个开邻域。这些性质正是第 2 章滤子概念的原型。

:::prop 命题 1.2.5（局部基决定拓扑）
设拓扑空间 \(X\) 在每一点 \(x\) 给定局部基 \(\mathcal B_x\)。则
\[
U\subseteq X\ \text{是开集}\quad\Longleftrightarrow\quad
\forall x\in U\ \exists B\in\mathcal B_x:\ B\subseteq U.
\]
不同拓扑若有相同的局部基族，则它们相等。
:::

事实上，若 \(U\) 开且 \(x\in U\)，则 \(U\in\mathcal N(x)\)，故有 \(B\in\mathcal B_x\) 使 \(B\subseteq U\)。反之，若条件成立，则对每个 \(x\in U\)，由 \(B\in\mathcal N(x)\) 可取开集 \(O_x\) 使 \(x\in O_x\subseteq B\subseteq U\)，于是 \(U=\bigcup_{x\in U}O_x\) 开。若两个拓扑有相同的局部基族，上述判别给出相同的开集族。

## 1.3 闭集、闭包与内部

:::def 定义 1.3.1（闭集）
拓扑空间 \(X\) 的子集 \(F\) 称为**闭集**，若 \(X\setminus F\) 是开集。
:::

:::prop 命题 1.3.2（闭集的基本性质）
在拓扑空间中，空集与全空间是闭集；有限个闭集之并是闭集；任意多个闭集之交是闭集。
:::

事实上，这些结论由开集对有限交、任意并的封闭性及 de Morgan 律
\[
X\setminus\Bigl(\bigcup_iA_i\Bigr)=\bigcap_i(X\setminus A_i),\qquad
X\setminus\Bigl(\bigcap_iA_i\Bigr)=\bigcup_i(X\setminus A_i)
\]
直接得到。

:::def 定义 1.3.3（内部、闭包与边界）
设 \(A\subseteq X\)。定义 \(A\) 的**内部**、**闭包**与**边界**为
\[
A^\circ=\bigcup\{U: U\ \text{开且}\ U\subseteq A\},\qquad
\overline A=\bigcap\{F: F\ \text{闭且}\ A\subseteq F\},\qquad
\partial A=\overline A\setminus A^\circ.
\]
于是 \(A^\circ\) 是含于 \(A\) 的最大开集，\(\overline A\) 是包含 \(A\) 的最小闭集。
:::

:::prop 命题 1.3.4（内部与闭包的性质）
设 \(A,B\subseteq X\)。
1. \(A^\circ\subseteq A\subseteq\overline A\)，且 \(A\) 开当且仅当 \(A^\circ=A\)，\(A\) 闭当且仅当 \(\overline A=A\)。
2. \(X\setminus A^\circ=\overline{X\setminus A}\)，\(X\setminus\overline A=(X\setminus A)^\circ\)。
3. \(A\subseteq B\) 蕴含 \(A^\circ\subseteq B^\circ\) 与 \(\overline A\subseteq\overline B\)。
4. \(\overline{\overline A}=\overline A\)，\((A^\circ)^\circ=A^\circ\)，\(\overline{A\cup B}=\overline A\cup\overline B\)，\((A\cap B)^\circ=A^\circ\cap B^\circ\)。
5. \(x\in\overline A\) 当且仅当 \(x\) 的每个邻域都与 \(A\) 相交；\(x\in A^\circ\) 当且仅当 \(A\) 是 \(x\) 的邻域；\(x\in\partial A\) 当且仅当 \(x\) 的每个邻域都同时与 \(A\) 和 \(X\setminus A\) 相交。
:::

事实上，1–3 直接由定义及 de Morgan 律得到。4 中闭包与内部的幂等性来自“最小闭集”“最大开集”的刻画；\(\overline{A\cup B}\) 是包含 \(A\cup B\) 的最小闭集，而 \(\overline A\cup\overline B\) 是包含 \(A\cup B\) 的闭集，故 \(\overline{A\cup B}\subseteq\overline A\cup\overline B\)，反向包含由单调性得到。内部交的等式同理，或取补集后由闭包并的等式推出。5 的第一式：若 \(x\in\overline A\) 而某邻域 \(N\) 与 \(A\) 不交，取开集 \(O\) 使 \(x\in O\subseteq N\)，则 \(X\setminus O\) 是包含 \(A\) 的闭集，从而 \(\overline A\subseteq X\setminus O\)，与 \(x\in\overline A\cap O\) 矛盾；反之，若 \(x\notin\overline A\)，则开集 \(X\setminus\overline A\) 是 \(x\) 的与 \(A\) 不交的邻域。第二式由内部定义直接得到。第三式：\(x\in\partial A\) 等价于 \(x\in\overline A\) 且 \(x\notin A^\circ\)，前一个条件由第一式给出；\(x\notin A^\circ\) 等价于 \(A\) 不是 \(x\) 的邻域。若 \(A\) 是 \(x\) 的邻域，则存在 \(x\) 的邻域 \(N\subseteq A\)，故 \(N\cap(X\setminus A)=\varnothing\)；反之，若存在 \(x\) 的邻域 \(N\) 与 \(X\setminus A\) 不交，则 \(N\subseteq A\)，于是 \(A\) 是 \(x\) 的邻域。因此 \(x\notin A^\circ\) 等价于 \(x\) 的每个邻域都与 \(X\setminus A\) 相交。

:::def 定义 1.3.5（稠密与无处稠密）
若 \(\overline A=X\)，称 \(A\) 在 \(X\) 中**稠密**。若 \(( \overline A)^\circ=\varnothing\)，称 \(A\) 是**无处稠密**的。
:::

由命题 1.3.4(5)，\(A\) 稠密当且仅当每个非空开集都与 \(A\) 相交。例如，\(\mathbb Q\) 在 \(\mathbb R\) 中稠密，因而不是无处稠密的（其闭包为 \(\mathbb R\)，内部非空）；\(\mathbb Z\) 在 \(\mathbb R\) 中无处稠密，因为其闭包为 \(\mathbb Z\)，内部为空。

## 1.4 连续映射与同胚

:::def 定义 1.4.1（连续映射）
设 \(X,Y\) 为拓扑空间。映射 \(f:X\to Y\) 称为**连续**的，若对每个开集 \(V\subseteq Y\)，\(f^{-1}(V)\) 是 \(X\) 的开集。称 \(f\) 在点 \(x\in X\) **连续**，若对 \(f(x)\) 的每个邻域 \(V\)，\(f^{-1}(V)\) 是 \(x\) 的邻域。
:::

:::prop 命题 1.4.2（连续性的等价刻画）
对映射 \(f:X\to Y\)，下列条件等价：
1. \(f\) 连续；
2. 对每个闭集 \(F\subseteq Y\)，\(f^{-1}(F)\) 是闭集；
3. \(f\) 在每一点连续；
4. 对每个 \(A\subseteq X\)，\(f(\overline A)\subseteq\overline{f(A)}\)；
5. 对每点 \(x\) 与 \(f(x)\) 的每个邻域 \(V\)，存在 \(x\) 的邻域 \(U\) 使 \(f(U)\subseteq V\)。
:::

事实上，1 与 2 由补集运算及 \(f^{-1}(Y\setminus F)=X\setminus f^{-1}(F)\) 等价。1 与 5：若 \(f^{-1}(V)\) 是邻域，取其内部即可；反之，对开集 \(V\) 与 \(x\in f^{-1}(V)\)，由 5 得 \(x\) 的邻域 \(U\) 使 \(f(U)\subseteq V\)，故 \(x\in U\subseteq f^{-1}(V)\)，从而 \(f^{-1}(V)\) 是每一点的邻域，从而是开集。5 与 3 只是把“\(f^{-1}(V)\) 是邻域”改写为“存在 \(U\) 使 \(f(U)\subseteq V\)”。1 蕴含 3 是定义；反过来，3 给出每个 \(x\in f^{-1}(V)\) 的邻域 \(U_x\subseteq f^{-1}(V)\)，故 \(f^{-1}(V)\) 是开集。最后，1 蕴含 4：若 \(x\in\overline A\)，任取 \(f(x)\) 的邻域 \(V\)，则 \(f^{-1}(V)\) 是 \(x\) 的邻域，与 \(A\) 相交，故 \(V\) 与 \(f(A)\) 相交，即 \(f(x)\in\overline{f(A)}\)。反之，若 4 成立且 \(F\subseteq Y\) 闭，则
\[
f\bigl(\overline{f^{-1}(F)}\bigr)\subseteq\overline{f(f^{-1}(F))}\subseteq\overline F=F,
\]
故 \(\overline{f^{-1}(F)}\subseteq f^{-1}(F)\)，即 \(f^{-1}(F)\) 闭。

:::prop 命题 1.4.3（连续映射的运算与粘贴）
1. 恒等映射与常值映射连续；连续映射的复合连续。
2. 若 \(A\subseteq X\) 为子空间（见 1.5.1），则限制 \(f|_A:A\to Y\) 连续；若 \(f:X\to Y\) 的值域包含于子空间 \(B\subseteq Y\)，则视 \(f\) 为映射 \(X\to B\) 时它与 \(X\to Y\) 的连续性等价。
3. 若 \(X=\bigcup_{i\in I}U_i\)，各 \(U_i\) 是开集且 \(f|_{U_i}\) 连续，则 \(f\) 连续。
4. 若 \(X=F_1\cup\cdots\cup F_n\)，各 \(F_i\) 是闭集且 \(f|_{F_i}\) 连续，则 \(f\) 连续。
:::

事实上，1 由原像运算与 \((g\circ f)^{-1}(V)=f^{-1}(g^{-1}(V))\) 直接得到。2 的第一部分：\((f|_A)^{-1}(V)=A\cap f^{-1}(V)\)；第二部分：若 \(i:B\hookrightarrow Y\) 为包含映射，则 \(i\circ f\) 连续当且仅当对每个开集 \(V\subseteq Y\)，\(f^{-1}(B\cap V)\) 在 \(X\) 中开；而这正是 \(f:X\to B\) 连续的条件。3：对开集 \(V\subseteq Y\)，
\[
f^{-1}(V)=\bigcup_i(f|_{U_i})^{-1}(V),
\]
每个 \((f|_{U_i})^{-1}(V)\) 在 \(U_i\) 中开，因 \(U_i\) 开而在 \(X\) 中开，故其并开。4：对闭集 \(F\subseteq Y\)，\(f^{-1}(F)=\bigcup_i(f|_{F_i})^{-1}(F)\)，每个 \((f|_{F_i})^{-1}(F)\) 在 \(F_i\) 中闭，因 \(F_i\) 闭而在 \(X\) 中闭，有限并仍闭。

:::def 定义 1.4.4（同胚与嵌入）
双射 \(f:X\to Y\) 称为**同胚**，若 \(f\) 与 \(f^{-1}\) 都连续；此时称 \(X\) 与 \(Y\) **同胚**，记 \(X\cong Y\)。连续单射 \(f:X\to Y\) 称为**嵌入**，若 \(X\to f(X)\) 是同胚，其中 \(f(X)\) 取子空间拓扑。等价地，双射 \(f\) 是同胚当且仅当它连续且把开集映为开集，也当且仅当它连续且把闭集映为闭集。
:::

“开集映为开集”的映射称为**开映射**，“闭集映为闭集”的映射称为**闭映射**；于是连续双射是同胚当且仅当它是开映射（或闭映射）。下面的例子说明，非退化开区间（即圆周去掉一点）与实轴同胚。

:::ex 例 1.4.5
1. 对数与指数给出同胚 \((0,1)\to\mathbb R\)，\(x\mapsto\log\frac{x}{1-x}\)，其逆为 \(t\mapsto\frac{e^t}{1+e^t}\)。与仿射同胚 \((a,b)\cong(0,1)\) 复合，任意非空有界开区间都与 \(\mathbb R\) 同胚。
2. 设 \(S^1=\{(x,y)\in\mathbb R^2:x^2+y^2=1\}\)，\(N=(0,1)\)。**球极投影**
\[
S^1\setminus\{N\}\longrightarrow\mathbb R,\qquad (x,y)\longmapsto \frac{x}{1-y}
\]
是同胚，其逆为 \(t\mapsto\bigl(\frac{2t}{1+t^2},\frac{t^2-1}{1+t^2}\bigr)\)。两个映射都由有理式给出且分母在定义域内不为零，故连续，直接代入可验证互逆。
:::

## 1.5 子空间、积与商

:::def 定义 1.5.1（子空间拓扑）
设 \(A\subseteq X\)。令 \(\tau_A=\{A\cap U:U\in\tau\}\)。由分配律可验证 \(\tau_A\) 是 \(A\) 上的拓扑，称为 \(A\) 的**子空间拓扑**，\((A,\tau_A)\) 称为 \(X\) 的**子空间**。
:::

:::prop 命题 1.5.2（子空间）
1. \(F\subseteq A\) 在 \(A\) 中闭，当且仅当存在 \(X\) 中闭集 \(F_0\) 使 \(F=A\cap F_0\)。
2. 若 \(B\subseteq A\)，则 \(B\) 作为 \(A\) 的子空间所得的拓扑，与 \(B\) 直接作为 \(X\) 的子空间所得的拓扑相同。
3. 包含映射 \(i:A\to X\) 连续，且 \(\tau_A\) 是 \(A\) 上使 \(i\) 连续的最粗拓扑。对任意拓扑空间 \(Z\) 与映射 \(f:Z\to A\)，\(f\) 连续当且仅当 \(i\circ f:Z\to X\) 连续。
:::

事实上，1：\(F=A\setminus(A\cap U)=A\cap(X\setminus U)\)。2：\(B\cap(A\cap U)=B\cap U\)。3：\(i^{-1}(U)=A\cap U\in\tau_A\)，故 \(i\) 连续；若 \(\tau'\) 是使 \(i\) 连续的 \(A\) 上拓扑，则每个 \(A\cap U\) 属于 \(\tau'\)，故 \(\tau_A\subseteq\tau'\)。最后，若 \(f\) 连续则 \(i\circ f\) 连续；反之若 \(i\circ f\) 连续，则对 \(A\) 中开集 \(A\cap U\)，\(f^{-1}(A\cap U)=(i\circ f)^{-1}(U)\) 开。

:::def 定义 1.5.3（积拓扑）
设 \(\{(X_i,\tau_i)\}_{i\in I}\) 为拓扑空间族，\(X=\prod_{i\in I}X_i\)，投影 \(p_i:X\to X_i\)。**积拓扑**是使所有 \(p_i\) 连续的拓扑中最粗的一个，即由子基 \(\{p_i^{-1}(U_i):i\in I,\ U_i\in\tau_i\}\) 生成的拓扑。它的基由所有
\[
\prod_{i\in I}U_i,\qquad U_i\in\tau_i,\ \text{且除有限多个 }i\text{ 外 }U_i=X_i
\]
组成；当 \(I\) 有限时，它们就是 \(U_1\times\cdots\times U_n\)。
:::

:::prop 命题 1.5.4（积的泛性质）
设 \(X=\prod_{i\in I}X_i\) 取积拓扑。
1. 每个投影 \(p_i\) 连续，且积拓扑是使所有投影连续的最粗拓扑。
2. 对任意拓扑空间 \(Z\) 与映射 \(f:Z\to X\)，\(f\) 连续当且仅当对每个 \(i\)，\(p_i\circ f:Z\to X_i\) 连续。
:::

事实上，1 由子基的定义得到。2：若 \(f\) 连续，则复合连续；反之，若所有 \(p_i\circ f\) 连续，则对开集 \(U_i\subseteq X_i\)，\(f^{-1}(p_i^{-1}(U_i))=(p_i\circ f)^{-1}(U_i)\) 开。这些集合是积拓扑的子基，而原像与并、有限交可交换，故任意开集的原像是开集。

:::def 定义 1.5.5（商拓扑与商映射）
设 \(q:X\to Y\) 为满射。\(Y\) 上使 \(q\) 连续的拓扑中最细的一个是
\[
\tau_q=\{V\subseteq Y:q^{-1}(V)\ \text{在}\ X\ \text{中开}\}.
\]
称它为**商拓扑**，称 \(q\) 为**商映射**。若 \(\sim\) 是 \(X\) 上的等价关系，\(Y=X/\sim\) 为商集，\(q\) 为自然投影，则 \((Y,\tau_q)\) 称为**商空间**。
:::

商拓扑是可行的拓扑：\(\tau_q\) 对任意并、有限交封闭，因为原像与这些运算可交换；\(q^{-1}(\varnothing)=\varnothing\)、\(q^{-1}(Y)=X\) 开。由定义 \(q\) 连续，且任何使 \(q\) 连续的拓扑均包含于 \(\tau_q\)。

:::prop 命题 1.5.6（商的泛性质）
设 \(q:X\to Y\) 为商映射。
1. 对任意拓扑空间 \(Z\) 与映射 \(f:Y\to Z\)，\(f\) 连续当且仅当 \(f\circ q:X\to Z\) 连续。
2. 若 \(q\) 是连续满射且为开映射或闭映射，则 \(q\) 是商映射。
:::

事实上，1：若 \(f\) 连续，则复合连续；反之，设 \(f\circ q\) 连续，对 \(Z\) 中开集 \(W\)，有 \(q^{-1}(f^{-1}(W))=(f\circ q)^{-1}(W)\) 开，故由商拓扑的定义 \(f^{-1}(W)\) 在 \(Y\) 中开。2：设 \(q\) 连续满射且开，\(V\subseteq Y\) 满足 \(q^{-1}(V)\) 开。由满射性 \(V=q(q^{-1}(V))\)，故由 \(q\) 开得 \(V\) 开；反之开集的原像开。闭映射的情形对补集使用同样论证：\(Y\setminus V=q(X\setminus q^{-1}(V))\)。至于商映射的复合、由商映射分解出的映射等性质，可类似地由泛性质得到；本册只在具体问题中使用上述两条。

例如，\(\mathbb R\) 模整数平移得到的商空间 \(\mathbb R/\mathbb Z\) 是圆周的一个模型；区间 \([0,1]\) 黏合端点所得商空间也与 \(S^1\) 同胚，证明见 4.4.3。由 1.5.6，若 \(q:X\to Y\) 是商映射且 \(X\) 连通或紧致，则 \(Y\) 也连通或紧致（连通性的部分见第 4 章，紧致性的部分见第 3 章）。

## 1.6 初拓扑与终拓扑

子空间、积与商的拓扑可以放在统一个框架中。给定函数族 \(f_i:X\to Y_i\)，要求所有 \(f_i\) 连续，由于连续性由原像开集的条件定义，所得的最粗拓扑是明确的。

:::def 定义 1.6.1（初拓扑）
设 \(X\) 为集合，\(\{(Y_i,\tau_i)\}_{i\in I}\) 为拓扑空间族，\(f_i:X\to Y_i\) 为映射。\(X\) 上使所有 \(f_i\) 连续的拓扑中最粗的一个称为由族 \((f_i)\) 确定的**初拓扑**。它等于由子基
\[
\mathcal S=\{f_i^{-1}(U_i): i\in I,\ U_i\in\tau_i\}
\]
生成的拓扑。
:::

:::prop 命题 1.6.2（初拓扑的泛性质）
设 \(X\) 取由 \((f_i:X\to Y_i)\) 确定的初拓扑。对任意拓扑空间 \(Z\) 与映射 \(g:Z\to X\)，\(g\) 连续当且仅当对每个 \(i\)，\(f_i\circ g\) 连续。
:::

事实上，若 \(g\) 连续，则各复合连续。反之，若所有 \(f_i\circ g\) 连续，则对每个 \(i\) 与开集 \(U_i\subseteq Y_i\)，\(g^{-1}(f_i^{-1}(U_i))=(f_i\circ g)^{-1}(U_i)\) 开。这些集合构成初拓扑的子基，而原像与并、有限交可交换，故任意开集的原像开。

:::ex 例 1.6.3
1. **子空间拓扑**：包含映射 \(A\hookrightarrow X\) 确定的初拓扑就是子空间拓扑；其泛性质即命题 1.5.2(3)。
2. **积拓扑**：投影族 \(p_i:\prod X_i\to X_i\) 确定的初拓扑就是积拓扑；其泛性质即命题 1.5.4(2)。
3. **弱拓扑**：若 \(X\) 是向量空间，\(\{f_i\}\) 是定义在 \(X\) 上的一族线性泛函，则由这些 \(f_i\) 确定的初拓扑称为**弱拓扑**。这里只把它作为初拓扑的例子，不展开其性质。
4. 由一族实值函数 \(f_i:X\to\mathbb R\) 确定的初拓扑，就是使所有 \(f_i\) 连续的最粗拓扑；它常用作逐点收敛拓扑的模型。
:::

对偶地，若要求映射 \(g_i:Y_i\to X\) 全部连续，则应取最细的拓扑，因为“连续”要求开集的原像开，开集越多条件越强。

:::def 定义 1.6.4（终拓扑）
设 \(X\) 为集合，\(\{(Y_i,\tau_i)\}_{i\in I}\) 为拓扑空间族，\(g_i:Y_i\to X\) 为映射。\(X\) 上使所有 \(g_i\) 连续的拓扑中最细的一个称为由族 \((g_i)\) 确定的**终拓扑**，即
\[
\tau_{\mathrm{fin}}=\{U\subseteq X:\ \forall i,\ g_i^{-1}(U)\in\tau_i\}.
\]
:::

容易验证 \(\tau_{\mathrm{fin}}\) 是拓扑：它对任意并、有限交封闭，因为各个 \(g_i^{-1}\) 与这些运算可交换；而 \(\varnothing,X\) 当然满足条件。它是使所有 \(g_i\) 连续的拓扑，且任何使诸 \(g_i\) 连续的拓扑 \(\tau\) 都满足：若 \(U\in\tau\)，则 \(g_i^{-1}(U)\) 开，故 \(U\in\tau_{\mathrm{fin}}\)，即 \(\tau\subseteq\tau_{\mathrm{fin}}\)。

:::prop 命题 1.6.5（终拓扑的泛性质）
设 \(X\) 取由 \((g_i:Y_i\to X)\) 确定的终拓扑。对任意拓扑空间 \(Z\) 与映射 \(f:X\to Z\)，\(f\) 连续当且仅当对每个 \(i\)，\(f\circ g_i\) 连续。
:::

事实上，若 \(f\) 连续，各复合连续。反之，设所有 \(f\circ g_i\) 连续。对 \(Z\) 中开集 \(W\)，由终拓扑的刻画，只需验证每个 \(g_i^{-1}(f^{-1}(W))=(f\circ g_i)^{-1}(W)\) 在 \(Y_i\) 中开，这由 \(f\circ g_i\) 连续得到，故 \(f^{-1}(W)\) 是 \(X\) 的开集。

商拓扑是终拓扑的最重要例子：满射 \(q:X\to Y\) 的商拓扑正是由单个映射 \(q\) 确定的终拓扑。另一个例子是不交并拓扑：令 \(X=\bigsqcup_iX_i\) 为不交并，\(g_i:X_i\to X\) 为包含映射，则由 \(\{g_i\}\) 确定的终拓扑使每个 \(X_i\) 既开又闭，且限制在其上的拓扑与原拓扑一致。

## 本章要点

- 拓扑由开集公理刻画；基、子基与局部基给出邻域的生成方式。
- 闭包、内部、边界由包含关系与邻域刻画；连续映射可由开集、闭集的原像，闭包或邻域刻画，且可粘贴。
- 子空间、积、商、初拓扑与终拓扑均由泛性质统一刻画。
