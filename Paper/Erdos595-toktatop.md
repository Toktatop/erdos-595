# A candidate solution to Erdős problem 595

**toktatop** · Review draft 2 · 15 December 2026

**Abstract.** We construct a graph with no four-clique in which every countable edge coloring forces a monochromatic triangle. A diagonal argument gives a monochromatic induced shift graph with a common neighbor inside an auxiliary graph. We then restrict edges using first differences of binary sequences. A partition lemma recovers a triangle in a single color after this restriction.

## 1. Statement and status

**Theorem 1.** There exists an infinite simple graph $G$ with no $K_4$ such that no countable family of triangle-free subgraphs covers its edges.

Here is a stronger local conclusion for the very same $G$. Choose any well-order of the vertices and any assignment $g$ of natural numbers to edges. There are a vertex $w$ and a number $d$ such that the **graph of $d$-edges on earlier $d$-neighbors of $w$ has uncountable chromatic number**. Equivalently, for this $w,d$, every $h:V(G)\to\mathbb N$ gives $x<y<w$ with all three edges present and

$$
 g(xy)=g(xw)=g(yw)=d,\qquad h(x)=h(y).
$$

In particular the graph $L_w(g)$ defined as follows has uncountable chromatic number. Its vertices are the earlier neighbors of $w$. An edge $xy$ with $x<y$ belongs to it when $g(xy)=g(xw)$. It contains the graph displayed above.

**Verification status.** Erdős Problem a Day rebuilt the Lean proof and checked its translation to the Formal Conjectures statement [2, 6]. Its two AI reviewers examined part of the written argument. Sections 3 to 6 have since been expanded for human review.

**Contributions.** toktatop directed this project and selected the research questions. OpenAI's ChatGPT and Codex developed the mathematical argument, drafted this manuscript and wrote and tested the Lean proofs. Independent human review is requested.

**Prior work.** Epoch AI published Lean proofs of the same formal statement by GPT-6.2 Astra on 10 December 2026 [5]. Our separate Lean development and paper became public on 14 December UTC. We make no claim of priority.

## 2. A four-element partition theorem

**Foundations.** The written proof uses only ZFC, including the axiom of choice. We use choice to well-order sets, select witnesses and partitions simultaneously, and perform infinite cardinal arithmetic. All recursions run over sets. The assertion about ZFC rests on this argument. Lean checks a separate formalization in its own type theory.

**Partition statement.** We prove the existence form of the partition result needed here. See [3] for background on partition calculus. All orders in this section are well-orders. For any target order $J$, any nonempty color set $C$ and $1\le n\le4$, there is an order $I$ in which every coloring of increasing $n$-tuples by $C$ has a constant copy of $J$. We may take $I$ nonempty. No optimal size bound is needed.

**Last-coordinate lemma.** Given $J$ and a set $A$, choose a well-ordered set $I$ too large to inject into $\mathcal P(J)\times A^J$. For each $i\in J$ a test $T_i(p,z)$ takes values in $A$, where $p$ lists points of $I$ indexed by $j<i$ and $z\in I$. For every family of tests there are a strictly increasing $f:J\to I$ and a single $u\in I$ such that

$$
 T_i(f\upharpoonright i,f(i))=T_i(f\upharpoonright i,u)\qquad(i\in J).
$$

The tests are defined on arbitrary earlier sequences, even those that are not increasing. For each $u$ construct $f_u$ recursively. With $p=f_u\upharpoonright i$, take the least $z$ having the same test value as $u$ and exceeding every $p(j)$ that is below $u$. The choice $u$ is eligible, so $f_u(i)\le u$. Record the bits $[f_u(i)<u]$ and test values $T_i(p,u)$ for all $i$. Equal records give identical sequences by induction, since the earlier points, comparison bits and required test value determine the very same least choice. If each sequence ever reached its own $u$, the records would distinguish all $u$. Indeed, the first false comparison bit locates an entry equal to $u$ in the reconstructed sequence. This contradicts the choice of $I$. Some sequence stays strictly below its $u$ throughout and is therefore strictly increasing.

**Induction on arity.** For one coordinate use $T_i(p,z)=c(z)$, which yields a constant copy. Suppose $K$ works for arity $n$ and target $J$. Apply the lemma with index order $K$ and test values in $C^{K^n}$. The test at $i$ records $c(p(j_1),\ldots,p(j_n),z)$ on $j_1<\cdots<j_n<i$ and a fixed default elsewhere. Extend the coloring arbitrarily off increasing tuples. Thin $K$ by the induction hypothesis for the coloring with last argument $u$. The displayed identity replaces $u$ by the actual last point. This proves the claimed partition theorem.

## 3. The auxiliary graph and a diagonal argument

Fix an alphabet $C$ of size $\mathfrak c=2^{\aleph_0}$. Our first graph will force a large set of vertices to share one neighbor and one edge color. Its own four-cliques cause no difficulty at this stage.

**Lemma 2.** There is a graph $H$ with well-ordered layers such that, for every coloring of its edges by $C$, there are a set $S$ and a vertex $z$ in a layer later than every layer meeting $S$ with the following properties. The induced graph $H[S]$ is triangle-free and has uncountable chromatic number. Every vertex of $S$ is adjacent to $z$, and all edges of $H[S]$ and all edges from $S$ to $z$ have one common color.

**The index order.** Put $a=2^{\mathfrak c}$ and $b=2^a$. Cantor's theorem gives $\mathfrak c<a<b$. We will use the first inequality to force a repeated color and the second to exclude unwanted edges. Let $W$ consist of successive blocks $W_0,W_1,\ldots$, each a well-order of cardinality $b$. By Section 2 choose a well-order $I$ in which every coloring of increasing quadruples with at most $\mathfrak c$ colors has a homogeneous copy of $W$.

**The graph.** By transfinite recursion along $I$, form the sets

$$
 A_i=\prod_{j<i} C^{\mathcal P(B_j)},\qquad B_i=A_i\times I.
$$

An element of $A_i$ assigns a color to every pair $(j,M)$ with $j<i$ and $M\subseteq B_j$. The empty product is a singleton. At a limit we use the entire family of earlier sets in the product. Since $I$ is a set, this recursion produces a set of layers.

Layer $i$ contains every triple $(i,p,S)$ with $p(j):I\to B_j$ for $j<i$ and $S\subseteq B_i$. Call $S$ its mask. No edges lie within a layer. For $i<k$ define

$$
 (i,p,S)\sim(k,r,T)\quad\Longleftrightarrow\quad r(i)(k)\in S. \tag{1}
$$

This specifies an undirected graph before any coloring is given. The later vertex queries the earlier mask at a point of $B_i$.

**Row lemma.** For any map $t:\mathcal P(A\times I)\to A$, there is $d\in A$ such that for every $Y\subseteq I$ some $S\subseteq A\times I$ satisfies

$$
 t(S)=d,\qquad \{j\in I:(d,j)\in S\}=Y. \tag{2}
$$

Otherwise choose for each $d$ a set $Y_d$ missing as row $d$ of every $S$ with $t(S)=d$. Take $S=\bigcup_{d\in A}(\{d\}\times Y_d)$. For $d=t(S)$ its row is exactly the forbidden $Y_d$, a contradiction. Thus $d$ can be fixed before we decide which row contents we need.

## 4. Fixing colors and removing extra adjacencies

**The incoming colors.** Fix an edge coloring $\chi$ of $H$ by $C$. Extend it to nonedges by any fixed member of $C$. We choose $d_i\in A_i$ and $q_i:I\to B_i$ recursively along $I$. At stage $i$, all $q_j$ for $j<i$ are available. Put $p_i(j)=q_j$ for these $j$ and write $u_i(S)=(i,p_i,S)$. Define $t_i:\mathcal P(B_i)\to A_i$ by

$$
 t_i(S)(j)(M)=\chi\big(u_j(M),u_i(S)\big)
 \qquad(j<i,\ M\subseteq B_j).
$$

All earlier masks occur in this formula. There is no need to have selected an individual vertex in any earlier layer.

Apply (2) to $t_i$, choose the resulting $d_i$, and set $q_i(k)=(d_i,k)$ for every $k\in I$. Retain all $u_i(S)$ with $t_i(S)=d_i$. For a retained vertex define its trace to be

$$
 F_i(S)=\{k\in I:i<k,\ q_i(k)\in S\}.
$$

Given any set $L\subseteq\{k\in I:i<k\}$, taking $Y=L$ in (2) gives a retained vertex with $F_i(S)=L$. In particular every layer has a retained vertex, as we see by taking $L=\varnothing$.

**Reading a trace.** Suppose $i<k$ and $u_i(S),u_k(T)$ are retained. Because $p_k(i)=q_i$, rule (1) gives adjacency exactly when $k\in F_i(S)$. In that case

$$
 \chi\big(u_i(S),u_k(T)\big)=t_k(T)(i)(S)=d_k(i)(S)=:c_i(S,k).
$$

Thus the earlier mask determines which later layers it meets. Within each such layer the color is independent of the retained vertex chosen there. The color may still depend on $S$ and $k$.

**Good triples.** Call $i<j<k$ good if some retained $u_i(S)$ satisfies

$$
 \{j,k\}\subseteq F_i(S),\qquad |F_i(S)|\le a,\qquad c_i(S,j)=c_i(S,k).
$$

For each $i$ and each set $L$ of $a$ later indices there is a good triple $(i,j,k)$ with $j,k\in L$. Indeed, take one retained $u_i(S)$ with trace exactly $L$. The function $k\mapsto c_i(S,k)$ on $L$ takes at most $\mathfrak c<a$ values. Two distinct arguments give the same value. Order them as $j<k$. The very same vertex witnesses goodness, since its trace has size $a$ in all of $I$, even before any restriction to a homogeneous set.

**A coloring of quadruples.** Choose once and for all one witness $x_{ijk}$ for each good triple. Let $F_{ijk}$ be its trace and $\gamma(i,j,k)$ its common color to layers $j$ and $k$. For other triples set $F_{ijk}=\varnothing$ and $\gamma(i,j,k)=\bot$, a symbol outside $C$. The witnesses are indexed by triples alone. A fourth index will test a previously fixed trace.

For $i<j<k<\ell$ use the color

$$
 \big(\gamma(i,j,k),[j\in F_{ik\ell}],[k\in F_{ij\ell}],[\ell\in F_{ijk}]\big), \tag{3}
$$

where brackets denote truth values in $\{0,1\}$. This gives at most $(\mathfrak c+1)\cdot 2^3=\mathfrak c$ colors. By the choice of $I$ there is a homogeneous copy $U$ of $W$. Write $U_n$ for its successive blocks, and $(\gamma_*,e_1,e_2,e_3)$ for its constant color.

**Every triple in $U$ is good.** Take $i\in U_0$ and choose $L\subseteq U_1$ of size $a$, possible since $|U_1|=b>a$. The count above gives a good triple $i<j<k$ in $U$. Appending any index in $U_2$ shows that $\gamma_*\ne\bot$. Every increasing triple in $U$ can be extended by a fourth index in a later block. The first entry of (3) on this extension gives $\gamma(i,j,k)=\gamma_*$.

**Eliminating all three extra incidences.** Fix $r\in U_0$, $s\in U_2$, $t\in U_4$. Inserting $u$ into each possible position after $r$ tests the same set $F_{rst}$. Substitution in (3) gives

$$
 \begin{array}{c|c|c}
 \text{range of }u & \text{quadruple} & \text{tested bit} \\ \hline
 U_1 & (r,u,s,t) & e_1=[u\in F_{rst}]\\
 U_3 & (r,s,u,t) & e_2=[u\in F_{rst}]\\
 U_5 & (r,s,t,u) & e_3=[u\in F_{rst}]
 \end{array}
$$

If any bit were $1$, an entire block of size $b=2^a$ would lie in this one trace of size at most $a$. Hence $e_1=e_2=e_3=0$. Only the strict inequality $a<b$ is needed here, with no regularity assumption.

Now take any $i<j<k$ in $U$. For $u\in U$ with $i<u$ and $u\notin\{j,k\}$, its position is before $j$, between $j$ and $k$, or after $k$. Inserting $u$ tests membership in $F_{ijk}$ by the corresponding zero bit. The trace contains no index at or before $i$ by definition and contains $j,k$ by goodness. Thus

$$
 F_{ijk}\cap U=\{j,k\}.
$$

## 5. The induced shift graph

Fix $t\in U_2$ and let $J=\{i\in U:i<t\}$. Since $J$ contains $U_0$, we have $|J|\ge b>\mathfrak c$. Choose any retained vertex $z$ in layer $t$. For each $i<j$ in $J$ take the witness

$$
 v_{ij}=x_{ijt},\qquad S=\{v_{ij}:i,j\in J,\ i<j\}.
$$

Its layer is $i$ and its trace meets $U$ in exactly $\{j,t\}$. Two pairs with different first indices give different vertices because their layers differ. With the same first index, different second indices give different traces on $U$. Thus the pairs index $S$ without repetition.

**All edges on these vertices.** Since $t$ belongs to the trace of $v_{ij}$, the edge $v_{ij}z$ exists and has color $\gamma_*$. For two vertices $v_{ij},v_{k\ell}$ with $i<k$, the test for an edge is

$$
 v_{ij}\sim v_{k\ell}
 \quad\Longleftrightarrow\quad k\in F_{ijt}\cap U
 \quad\Longleftrightarrow\quad k=j,
$$

where the last step uses $k<t$. When $k=j$ the edge has color $\gamma_*$ because $v_{k\ell}$ is retained in layer $j$. Reversing the vertices handles $k<i$, and vertices with $i=k$ are nonadjacent. The test uses membership in a trace, so it excludes every extra edge regardless of color. Thus $H[S]$ is an induced shift graph.

**Triangle-freeness.** Orient each edge of $H[S]$ from the earlier to the later layer. In a triangle all three layers would be distinct. Listing its vertices by increasing layer would give a directed path

$$
 v_{ij}\longrightarrow v_{jk}\longrightarrow v_{k\ell},
 \qquad i<j<k<\ell.
$$

The outside pair cannot be adjacent, since $j\ne k$.

**Chromatic number.** Suppose $e:S\to D$ is a proper vertex coloring with $D$ countable. For each $i\in J$ put

$$
 Q_i=\{e(v_{ij}): j\in J,\ i<j\}\subseteq D.
$$

For $i<j$ the color $e(v_{ij})$ belongs to $Q_i$. It cannot belong to $Q_j$, since every $v_{jk}$ with $j<k$ is adjacent to $v_{ij}$. This also holds if $Q_j$ is empty. Hence $i\mapsto Q_i$ injects $J$ into $\mathcal P(D)$, contradicting $|J|>\mathfrak c\ge 2^{|D|}$. This proves Lemma 2.

## 6. Preserving all records under a partition

In Section 8 we will partition a set of binary sequences by the colors of their spokes. We need a single part that still witnesses every base-edge record. The partition will depend on choices made after the set of sequences has been fixed.

Let $P=V(H)$, let $\eta=|P|$ (an infinite cardinal), and put $\tau=2^\eta$, $\kappa=\tau^+$ and $X=\{0,1\}^{\kappa}$. We identify cardinals with their initial ordinals. For a binary sequence $s$ of length $\delta<\kappa$, the cylinder $[s]$ consists of all $x\in X$ with $x\upharpoonright\delta=s$. A subcylinder may equal the original cylinder.

**Closure.** A decreasing chain of at most $\tau$ cylinders has a nonempty cylinder as its intersection. Indeed, their defining sequences extend one another. Each has domain of cardinality at most $\tau$, so the union of the domains has cardinality at most $\tau\cdot\tau=\tau$ in ZFC. This union is an ordinal below $\kappa$. The union of the sequences therefore defines a cylinder, exactly the intersection, and can be extended by zeros to a point of $X$. This works even if $\tau$ is singular.

**Lemma 3.** Suppose each $A\subseteq X$ has a set of records $\mathcal R(A)\subseteq D$ where $|D|\le\eta$, and $A\subseteq A'$ implies $\mathcal R(A)\subseteq\mathcal R(A')$. There are a cylinder $B$ and $W\subseteq B$ such that for every subcylinder $C\subseteq B$ and every map $f:W\cap C\to\tau$ some nonempty fiber $Y$ satisfies

$$
 \mathcal R(Y)=\mathcal R(W). \tag{4}
$$

In particular $W$ meets every subcylinder of $B$, as is seen by taking a constant map.

**Proof.** Suppose the conclusion fails. Then for each cylinder $E$ and each $U\subseteq E$ we can choose a subcylinder $F\subseteq E$ and a map $u:U\cap F\to\tau$ such that

$$
 \mathcal R(u^{-1}(\{i\}))\subsetneq\mathcal R(U)
 \qquad\text{whenever }u^{-1}(\{i\})\ne\varnothing.
$$

The inclusion follows from monotonicity and is strict by failure of (4). If $U$ is empty we can take $F=E$ and the empty map. Fix these choices for all pairs $(E,U)$ by the axiom of choice. A visit to $U$ will shrink the cylinder from $E$ to $F$ for every point, but will assign an index only to the points of $U\cap F$.

**Order of visits.** Run rounds $\alpha<\eta^+$. A point surviving to round $\alpha$ has received one index in $\tau$ in each earlier round. The set $\mathcal H_\alpha$ of all possible histories consists of the functions $\alpha\to\tau$. As $|\alpha|\le\eta$,

$$
 \theta_\alpha=|\mathcal H_\alpha|=\tau^{|\alpha|}
 \le (2^\eta)^\eta=2^{\eta\cdot\eta}=\tau.
$$

Fix a bijective enumeration $(h_{\alpha,\xi})_{\xi<\theta_\alpha}$ for each $\alpha$, including the unique empty history in round zero. Visit the pairs $(\alpha,\xi)$ in lexicographic order, completing all visits in a round before starting the next. There are at most $\eta^+\cdot\tau=\tau$ visits in cardinality, since $\eta^+\le 2^\eta$. Only this cardinal bound is needed for closure.

**One round.** Start with $B_0=X$. The input to round $\alpha$ is a cylinder $B_\alpha$ and functions $f_\beta:B_{\beta+1}\to\tau$ from the earlier rounds, with $B_\alpha\subseteq B_{\beta+1}$ for every $\beta<\alpha$. The history

$$
 H_\alpha(x)=(f_\beta(x))_{\beta<\alpha}\qquad(x\in B_\alpha)
$$

is therefore defined and stays fixed throughout this round. Put $C_{\alpha,0}=B_\alpha$. At visit $\xi<\theta_\alpha$ use the pair

$$
 E=C_{\alpha,\xi},\qquad
 U_{\alpha,\xi}=\{x\in C_{\alpha,\xi}:H_\alpha(x)=h_{\alpha,\xi}\}.
$$

Take $C_{\alpha,\xi+1}=F$ and retain the chosen map $u_{\alpha,\xi}=u$ for this pair. At each nonzero limit $\delta\le\theta_\alpha$ put

$$
 C_{\alpha,\delta}=\bigcap_{\xi<\delta} C_{\alpha,\xi}.
$$

Set $B_{\alpha+1}=C_{\alpha,\theta_\alpha}$. Each $x\in B_{\alpha+1}$ has a unique visit $\xi$ matching its history. It belongs both to $U_{\alpha,\xi}$ and to $C_{\alpha,\xi+1}$, so we may set $f_\alpha(x)=u_{\alpha,\xi}(x)$. No later visit changes this value.

**Limit rounds.** At each nonzero limit $\lambda\le\eta^+$ set $B_\lambda=\bigcap_{\alpha<\lambda}B_\alpha$. Both kinds of intersection are nonempty cylinders by closure. Every surviving point retains all its earlier indices, so at $\lambda<\eta^+$ its full history is available for the next round. We never require an intersection of an arbitrarily chosen chain of history cells to be nonempty.

**Counting losses.** Now choose $p\in B_{\eta^+}$. Let $W_\alpha=\{x\in B_\alpha:H_\alpha(x)=H_\alpha(p)\}$, using the same history formula at the final stage. In round $\alpha$ let $\xi$ be the visit for $H_\alpha(p)$ and put $Y_\alpha=u_{\alpha,\xi}^{-1}(\{f_\alpha(p)\})$. This fiber contains $p$. Any $x\in W_{\alpha+1}$ survived the same visit with the same new index, so

$$
 W_{\alpha+1}\subseteq Y_\alpha\subseteq U_{\alpha,\xi}\subseteq W_\alpha,
 \qquad
 \mathcal R(Y_\alpha)\subsetneq\mathcal R(U_{\alpha,\xi}).
$$

Choose $d_\alpha\in\mathcal R(U_{\alpha,\xi})\setminus\mathcal R(Y_\alpha)$. For $\alpha<\beta<\eta^+$ the histories agree with that of $p$ through round $\alpha$ on $W_\beta$. Thus $W_\beta\subseteq W_{\alpha+1}\subseteq Y_\alpha$, and monotonicity gives $d_\beta\in\mathcal R(W_\beta)\subseteq\mathcal R(Y_\alpha)$. Hence $d_\beta\ne d_\alpha$. This injects $\eta^+$ into $D$, contradicting $|D|\le\eta$ and proving Lemma 3.

## 7. A graph with no four-clique

A star on $H$ is a pair $(z,S)$ with $S\subseteq N_H(z)$ and $H[S]$ triangle-free. There are at most $\tau$ stars. Assign one star to each coordinate below $\kappa$, repeating every star cofinally often. For example, partition $\kappa$ into as many sets of size $\kappa$ as there are stars, using infinite cardinal multiplication. Each such set is unbounded in the initial ordinal $\kappa$. Assign its coordinates to the corresponding star.

The vertices of $G$ are all $(i,p)\in P\times X$. No two with identical sequences are adjacent. For two distinct sequences let $\xi$ be their first difference. Write $p$ for the sequence with bit zero there and $q$ for the one with bit one. If the star at $\xi$ is $(z,S)$, join the vertices over these two sequences by precisely the following rule

$$
 (i,p)\longrightarrow(z,q)\quad\text{for }i\in S. \tag{5}
$$

This orientation only specifies how to read an edge. Take the underlying simple graph. The choices in (5) do not depend on any edge coloring.

**Four-clique test.** Every edge projects to an edge of $H$. Given a purported four-clique, take the earliest coordinate at which its four sequences are not constant. All edges across this split use the very same star. Every vertex on the side with bit one must project to $z$. Two such vertices could not be adjacent, since $H$ is loop-free. The other three vertices therefore project to three pairwise adjacent members of $S$. This contradicts the choice of star.

**Recording a coloring.** Fix any assignment $g$ of natural numbers to edges. For $A\subseteq X$ put $(i,j,d)$ in $\mathcal R(A)$ precisely when there are $p,q\in A$ with a directed edge $(i,p)\to(j,q)$ of color $d$. This is monotone and has at most $|P\times P\times\mathbb N|=\eta$ possible entries. Apply Lemma 3 to get $B,W$ and set

$$
 D(i,j)=\{d:(i,j,d)\in\mathcal R(W)\}.
$$

Order the indices of $P$ by layers, breaking ties arbitrarily. Color each edge $i<j$ of $H$ by the entire set $D(i,j)$. There are at most $\mathfrak c$ such sets. The proof of Lemma 2 supplies a triangle-free induced shift graph on a set $S$, a later common neighbor $z$, and the same set $D$ on every shift edge and spoke.

## 8. Recovering an actual monochromatic triangle

The star $(z,S)$ is legal. Take an occurrence of it beyond the prefix defining $B$. Fix the intervening bits identically and then use the two possible bits at the chosen coordinate, obtaining subcylinders $B_L,B_R\subseteq B$. For every $i\in S$, every $p\in B_L$ and every $q\in B_R$, the edge $(i,p)\to(z,q)$ exists.

By (4) applied to a constant map, $W$ meets both subcylinders. Fix $r\in W\cap B_R$ and put $w=(z,r)$. Partition the sequences $p\in W\cap B_L$ by the vector of their spoke colors

$$
 \big(g((i,p)w):i\in S\big).
$$

There are at most $\aleph_0^{|S|}\le (2^{\aleph_0})^\eta=2^\eta=\tau$ vectors. Encode them injectively by ordinals below $\tau$. By (4) some nonempty cell $Y$ realizes all of $\mathcal R(W)$. Write $d_i$ for the spoke color at index $i$ shared by every member of $Y$. Each $d_i$ belongs to $D(i,z)$ because both sequences witnessing that spoke lie in $W$.

Since $H[S]$ is uncountably chromatic, some adjacent $i<j$ have $d_i=d_j=d$. Thus

$$
 d\in D(i,z)=D(i,j).
$$

The record $(i,j,d)$ is still realized in $Y$. Choose the witnessing edge $(i,p)\to(j,q)$ with $p,q\in Y$. Each endpoint has a spoke of color $d$ to the same $w$. These three edges form the required triangle.

**The cover and the local statement.** From a countable cover by triangle-free graphs, color each edge by the least index covering it. This contradicts the preceding conclusion, since all three edges of a monochromatic triangle would belong to one member of the cover. Conversely, an edge coloring avoiding such a triangle would itself give a cover by its triangle-free color classes. The graph is uncountable, since on a countable graph one could give each edge a distinct natural number.

For the local assertion, fix any well-order of the graph and any $g$. If for every $w,d$ the graph of $d$-edges on earlier $d$-neighbors of $w$ had a proper countable coloring $h_{w,d}$, extend each coloring arbitrarily to all vertices. Recolor $xw$ for $x<w$ by $(g(xw),h_{w,g(xw)}(x))$. This is countable. A monochromatic triangle $x<y<w$ for the new coloring would have original color $d$ and $h_{w,d}(x)=h_{w,d}(y)$, impossible. This proves Theorem 1.

## 9. Checks on the construction

**Can a later mask change an incoming color?** The vector at layer $i$ covers every mask with the previously fixed query coordinates. It therefore includes every earlier vertex that the construction may retain. The diagonal argument (2) fixes this vector while allowing every future trace. A later choice of trace cannot change an incoming color.

**Could an extra edge create a triangle in the shift graph?** Each witness has trace of size at most $a$ on the entire original order. This bound holds before the homogeneous copy is selected. If any bit of (3) were positive, the corresponding interval would put an entire block of size $b=2^a$ into the trace of one fixed witness. This would contradict Cantor's inequality.

**Could every candidate disappear at a limit?** An individual chain of arbitrary cells can have empty intersection. The proof never chooses such a chain in advance. It shrinks one cylinder common to all histories. For the final point let $W_\alpha$ be its history cell at the start of round $\alpha$, $W'$ its parent at the visit and $Y'$ its child there. Then

$$
 \mathcal R(W_{\alpha+1})\subseteq\mathcal R(Y')
 \subsetneq\mathcal R(W')\subseteq\mathcal R(W_\alpha).
$$

The history estimate uses $|\alpha|\le\eta$ and does not require $2^\eta$ to be regular. In Lean, histories are subsets of finite lists of record indices. Prefixing a list with an earlier stage code encodes the history. The coordinate order is a lexicographic product of a sufficiently long well-order and the legal stars. The required upper bounds and intersection closure are proved internally.

**Could the equal colors live on incompatible copies?** Equation (4) is applied inside the left subcylinder, with the right vertex fixed. The resulting base has both paths in the same vector cell. Its endpoints therefore inherit the two required actual colors at that fixed vertex.

## 10. Formal verification and scope

**Main file.** Erdos595.lean imports only Init. It includes a proof of the existence form of the four-element partition theorem. No earlier project modules or cached proofs are needed. Its final declarations are

* **erdos595_arrow** for existence of the graph forcing a monochromatic triangle,
* **erdos595_theorem_one** for the stronger conclusion in every well-order,
* **erdos_595** for the countable-cover question, stated directly with binary relations.

**Statement audit.** The final statement rules out an injection of the vertex set into the natural numbers. It proves symmetry and irreflexivity. A map from four indices with every distinct pair adjacent would be injective because there are no loops. The theorem excludes every countable cover by triangle-free relations, even with overlaps or extra edges. In particular it excludes equality with the union of triangle-free simple graphs.

**Mathlib translation.** With Lean 4.34.1, the file Official595.lean uses the definition and theorem signature from revision 4e127f6 of Formal Conjectures [2]. It imports the standalone proof and two Mathlib modules. It supplies its own proof in place of the upstream placeholder. CheckStatement.lean expands the union definition and checks the same conclusion at an arbitrary universe. Lean replayed all three local modules. The upstream project and its other questions are outside this check.

**Checks completed.** The standalone proof and its audit of the graph formulation compiled on Lean 4.36.0 with warnings treated as errors. The Mathlib translation used Lean 4.34.1. The reported axioms are propositional extensionality, classical choice and quotient soundness. Lean's kernel and Nanoda both accepted the exported main results. Nanoda checked 1,985 declarations. Both rejected a separate control in which the proposition itself replaced its proof. The original archive [7] includes the accepted export and logs.

**External checks.** On 15 December 2026, two AI reviewers at Erdős Problem a Day independently checked the original formal proof [6]. Both derived the public statement from the standalone result. Their review did not reconstruct Sections 3 to 5 by hand. This revision expands the written proof and leaves the Lean files unchanged. Human review of Sections 3 to 6 is requested.

**References and reproducibility**

1. Thomas Bloom, [Erdős Problem #595](https://www.erdosproblems.com/595).
2. Google DeepMind, [Formal Conjectures, Erdős 595, revision 4e127f6](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/595.lean).
3. P. Erdős and R. Rado, [A partition calculus in set theory](https://doi.org/10.1090/S0002-9904-1956-10036-0), 1956.
4. S. Shelah, [Consistency of positive partition theorems for graphs and models](https://shelah.logic.at/files/95854/289.pdf), Section 5, p. 188. This is background on the consistency result.
5. Epoch AI, [FrontierMath Erdős results for problem 595](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595), GPT-6.2 Astra, revision bc034f9, 10 December 2026.
6. Erdős Problem a Day, [formal review of draft 1](https://erdosproblemaday.com/submission/2y42b7), [comparison of the two developments](https://erdosproblemaday.com/day/595-k4-free-graph-not-countably-triangle-free-lean-proofs-rebuilt) and [verification files](https://github.com/pw/erdosproblemaday-verification/tree/6813e09c9bc29295c0a314bf4d94b298df5c911f/595/toktatop-and-epoch-astra-lean-rebuilt), 15 December 2026.
7. toktatop, [original manuscript, proof sources and build records](https://github.com/Toktatop/erdos-595/tree/7739bad1fc82188ebca0c9b35466616f830604aa), revision 7739bad, 14 December 2026 UTC.
