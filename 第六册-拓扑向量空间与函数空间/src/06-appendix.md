# 附录 A　术语表

| 术语 | 含义或位置 |
|---|---|
| 拓扑向量空间 | 加法与数乘连续的线性空间，定义 1.1.1 |
| 平衡集、绝对凸集 | \(\lvert\lambda\rvert\le1\) 不变；凸且平衡，定义 1.1.3 |
| 半范数 | 次可加且 \(p(\lambda x)=|\lambda|p(x)\)，定义 1.2.1 |
| 局部凸空间 | 原点有凸邻域基，定义 1.2.3 |
| Minkowski 泛函 | \(p_U(x)=\inf\{t>0:x\in tU\}\)，定理 1.2.5 |
| Fréchet 空间 | 完备可度量局部凸空间，定义 1.2.6 |
| Banach 空间 | 完备赋范空间，定义 1.2.7 |
| Hahn–Banach 定理 | 受控线性泛函的延拓，定理 2.1.2、推论 2.1.3 |
| Banach–Steinhaus 定理 | 逐点有界推出算子族一致有界，定理 2.2.1 |
| 开映射定理 | Banach 空间间满射有界线性算子为开映射，定理 2.3.1 |
| 闭图像定理 | 图像闭的线性映射连续，定理 2.3.4 |
| 对偶空间 \(X^*\) | 连续线性泛函全体，定义 2.4.1 |
| 弱拓扑、弱星拓扑 | \(\sigma(X,X^*)\)、\(\sigma(X^*,X)\)，定义 2.4.3 |
| \(\ell^p,c_0,c_{00}\) | 序列空间，定义 3.1.1 |
| 紧算子 | 单位球像相对紧的有界算子，定义 3.5.3 |
| 等度连续 | 定义 3.5.1；Arzelà–Ascoli 见定理 3.5.2 |
| 内积、Hilbert 空间 | 定义 4.1.1 |
| 正交补 \(M^\perp\) | 命题 4.1.4；分解见推论 4.2.2 |
| 标准正交集 | 两两正交的单位向量族，定义 4.3.1 |
| 伴随算子 \(A^*\) | \(\langle Ax,y\rangle=\langle x,A^*y\rangle\)，定义 4.4.2 |
| 紧自伴谱定理 | 定理 4.5.3 |
| Hilbert–Schmidt 算子 | 定义 4.5.1，性质见定理 4.5.4 |
| Banach 代数 | 定义 5.1.1 |
| 谱、预解式 | 定义 5.1.3；谱非空见定理 5.1.5 |
| Fredholm 二择一 | 定理 5.3.1（只给证明思路） |

# 附录 B　结果摘要

**第 1 章。** 拓扑向量空间的平移、伸缩是同胚，拓扑由原点邻域决定；原点有平衡邻域基。局部凸空间恰由连续半范数族刻画（Minkowski 泛函）。有限维 Hausdorff 拓扑向量空间的拓扑唯一；Riesz 引理推出无限维赋范空间单位球不紧。闭子空间的商仍为 Fréchet/Banach 空间（Fréchet 商定理 1.4.3）；每个 Hausdorff 拓扑向量空间有完备化（定理 1.4.6，证明思路）。

**第 2 章。** Hahn–Banach 延拓定理及其复形式、保范形式；推论 \(\lVert x\rVert=\max_{\lVert f\rVert\le1}|f(x)|\)。Banach–Steinhaus 一致有界原理（Baire 纲定理），开映射定理、有界逆定理、闭图像定理。弱拓扑下连续线性泛函仍为 \(X^*\)；Banach–Alaoglu 定理（注 2.4.5）。

**第 3 章。** \(\ell^p\)（\(1\le p\le\infty\)）与 \(c_0\) 是 Banach 空间，\(c_{00}\) 不完备；\(\ell^p\subsetneq\ell^q\)（\(p<q\)）。\(B(X,Y)\) 是 Banach 空间当 \(Y\) 是 Banach 空间；\(\lVert T^*\rVert=\lVert T\rVert\)。\(C(K)\) 是 Banach 空间；\(L^p\) 的完备性引用第五册 Riesz–Fischer 定理。\((\ell^p)^*\cong\ell^q\)（\(1\le p<\infty\)）、\(c_0^*\cong\ell^1\)；\(L^p\) 与 \(C(K)\) 的对偶表示只陈述。Arzelà–Ascoli 定理；紧算子的理想性质与有限维判别。

**第 4 章。** Cauchy–Schwarz 不等式、平行四边形等式、极化恒等式；投影定理与正交分解 \(H=M\oplus M^\perp\)。Bessel 不等式与 Parseval 等式；由 Zorn 引理存在标准正交基，\(H\cong\ell^2(E)\)。Riesz 表示定理 \(H^*\cong H\)；伴随算子的性质。紧自伴谱定理（定理 4.5.3，证明思路）：\(H=\ker A\oplus\overline{\operatorname{span}}\{e_n\}\)，\(Ax=\sum_n\lambda_n\langle x,e_n\rangle e_n\)。Hilbert–Schmidt 算子紧，平方可积核的积分算子是 Hilbert–Schmidt 算子。

**第 5 章。** Banach 代数的 Neumann 级数、谱非空、预解式恒等式、谱半径公式（证明思路）、多项式谱映射定理、自伴/酉算子的谱。紧算子的 Fredholm 二择一（证明思路）：无限维空间中紧算子的非零谱由有限重特征值组成；Volterra 算子谱为 \(\{0\}\)。全纯函数演算与指数 \(e^a\)（选读）。

**证明状态。** 以下结论在本册只给证明思路或只作陈述，未作为后续完整论证的前提：几何 Hahn–Banach 定理（2.1.6）、完备化（1.4.6）、Banach–Alaoglu 定理（注 2.4.5）、\(L^p\) 与 \(C(K)\) 的对偶表示（定理 3.4.2、3.4.3）、紧自伴谱定理（定理 4.5.3）、Hilbert–Schmidt 定理的部分细节（定理 4.5.4）、谱半径公式（定理 5.1.6）、Fredholm 二择一（定理 5.3.1）及条件地用于说明其后的紧算子谱定理（定理 5.3.2）、全纯函数演算（定理 5.4.1）。\(L^p\) 完备性由第五册 Riesz–Fischer 定理保证。

# 附录 C　符号索引

| 符号 | 含义 |
|---|---|
| \(\mathbb K\) | \(\mathbb R\) 或 \(\mathbb C\) |
| \(\mathcal N(0)\) | 原点的邻域滤子 |
| \(\sigma(X,X^*)\), \(\sigma(X^*,X)\) | 弱拓扑、弱星拓扑 |
| \(B(X,Y)\), \(B(X)\) | 有界线性算子空间 |
| \(X^*\), \(T^*\) | 对偶空间、共轭算子 |
| \(K(X,Y)\), \(K(X)\) | 紧算子空间 |
| \(\ell^p,\ell^\infty,c_0,c_{00}\) | 序列空间 |
| \(\operatorname{dist}(x,M)\) | 点 \(x\) 到集合 \(M\) 的距离 |
| \(M^\perp\) | 正交补 |
| \(P_M\) | 到闭子空间 \(M\) 的正交投影 |
| \(\langle x,y\rangle\), \(\lVert x\rVert\) | 内积与内积导出的范数 |
| \(A^*\) | Hilbert 空间上 \(A\) 的伴随 |
| \(\ker A\), \(\operatorname{im}A\), \(\operatorname{ran}A\) | 核、像（值域） |
| \(\sigma(a)\), \(\rho(a)\) | 谱、预解集 |
| \(R(\lambda,a)\) | 预解式 \((\lambda1-a)^{-1}\) |
| \(r(a)\) | 谱半径 |
| \(G(A)\) | Banach 代数 \(A\) 的可逆元群 |
| \(\operatorname{ind}\Gamma\) | 围道 \(\Gamma\) 的绕数 |
| \(\lVert\cdot\rVert_{\mathrm{HS}}\) | Hilbert–Schmidt 范数 |
| \(\mathcal F\) | \(C(K)\) 中的函数族（Arzelà–Ascoli 定理） |
