# A candidate solution to Erdős problem 595

**toktatop** · Review draft 1 · 15 December 2026

## 1. Statement and status

**Theorem 1.** There exists an infinite simple graph $G$ with no $K_4$ such that no countable family of triangle-free subgraphs covers its edges.

Here is a stronger local conclusion for the very same $G$. Choose any well-order of the vertices and any assignment $g$ of natural numbers to edges. There are a vertex $w$ and a number $d$ such that the **graph of $d$-edges on earlier $d$-neighbors of $w$ has uncountable chromatic number**. Equivalently, for this $w,d$, every $h:V(G)\to\mathbb N$ gives $x<y<w$ with all three edges present and

$$
 g(xy)=g(xw)=g(yw)=d,\qquad h(x)=h(y).
$$

In particular the graph $L_w(g)$ defined as follows has uncountable chromatic number. Its vertices are the earlier neighbors of $w$. An edge $xy$ with $x<y$ belongs to it when $g(xy)=g(xw)$. It contains the graph displayed above.

**Verification status.** The proof constructs the auxiliary graph and derives the partition theorem it needs. Lean checked the standalone result and a separate translation to the exact theorem signature in Formal Conjectures [2] using Mathlib. Section 10 gives the scope of these checks.

**Contributions.** toktatop directed this project and selected the research questions. OpenAI's ChatGPT and Codex developed the mathematical argument, drafted this manuscript and wrote and tested the Lean proofs. Independent human review is requested.

**Strategy.** First force a monochromatic induced shift graph with a common neighbor on an auxiliary graph that can have four-cliques. Then attach a binary sequence to each vertex. At the first disagreement, only the edges of a single star are permitted to cross. This prevents a four-clique. A partition argument lets us fix the actual colors of its spokes and still recover a base edge in the required color.

## 2. A four-element partition theorem

We give the existence form used in the formal proof. All orders in this section are well-orders. For any target order $J$, any nonempty color set $C$ and $1\le n\le4$, there is an order $I$ in which every coloring of increasing $n$-tuples by $C$ has a constant copy of $J$. No optimal size bound is needed.

**Last-coordinate lemma.** Given $J$ and a set $A$, choose a well-ordered set $I$ too large to inject into $\mathcal P(J)\times A^J$. For each $i\in J$ a test $T_i(p,z)$ takes values in $A$, where $p$ lists points of $I$ indexed by $j<i$ and $z\in I$. For every family of tests there are a strictly increasing $f:J\to I$ and a single $u\in I$ such that

$$
 T_i(f\upharpoonright i,f(i))=T_i(f\upharpoonright i,u)\qquad(i\in J).
$$

For each $u$ construct $f_u$ recursively. With $p=f_u\upharpoonright i$, take the least $z$ having the same test value as $u$ and exceeding every $p(j)$ that is below $u$. The choice $u$ is eligible, so $f_u(i)\le u$. Record the bits $[f_u(i)<u]$ and test values $T_i(p,u)$ for all $i$. Equal records give identical sequences by induction, since the earlier points, comparison bits and required test value determine the very same least choice. If each sequence ever reached its own $u$, the records would distinguish all $u$. This contradicts the choice of $I$. Some sequence stays strictly below its $u$ throughout and is therefore strictly increasing.

**Induction on arity.** For one coordinate use $T_i(p,z)=c(z)$, which yields a constant copy. Suppose $K$ works for arity $n$ and target $J$. Apply the lemma with index order $K$ and test values in $C^{K^n}$. The test at $i$ records $c(p(j_1),\ldots,p(j_n),z)$ on $j_1<\cdots<j_n<i$ and a fixed default elsewhere. Extend the coloring arbitrarily off increasing tuples. Thin $K$ by the induction hypothesis for the coloring with last argument $u$. The displayed identity replaces $u$ by the actual last point. This proves the claimed partition theorem.

## 3. The auxiliary graph and a diagonal argument

Write $\mathfrak c=2^{\aleph_0}$, $a=2^{\mathfrak c}$ and $b=2^a$. Take a target order consisting of $\omega$ successive blocks of size $b$. Choose $I$ by Section 2 for four-element subsets and at most $\mathfrak c$ colors. This $I$ is chosen before any coloring. Fix an alphabet $C$ of size $\mathfrak c$.

**Lemma 2.** There is a layered graph $H$ such that every $C$-coloring of its edges gives an induced triangle-free subgraph of uncountable chromatic number with a common later neighbor, all subgraph edges and all spokes in one color.

We build $H$ in layers indexed by $I$. Define $A_i$ and $B_i$ by recursion on $i$ using

$$
 A_i=\prod_{j<i} C^{\mathcal P(B_j)},\qquad B_i=A_i\times I.
$$

A vertex in layer $i$ is a triple $(i,p,S)$, with $p(j):I\to B_j$ for each $j<i$ and $S\subseteq B_i$. For $i<k$ the only edge rule is

$$
 (i,p,S)\sim(k,r,T)\quad\Longleftrightarrow\quad r(i)(k)\in S. \tag{1}
$$

There are no same-layer edges. This definition uses a set-length recursion and includes all possible $p,S$ before any colors are assigned.

**Row lemma.** Given any map $t:\mathcal P(A\times I)\to A$, there exists $d\in A$ such that for every subset $Y\subseteq I$ one can find $S$ with

$$
 t(S)=d,\qquad (d,j)\in S\ \Longleftrightarrow\ j\in Y\quad(j\in I). \tag{2}
$$

If this failed, for each $d$ choose one forbidden trace $Y_d$. Form $S$ with row $d$ exactly $Y_d$ for every $d$. Now $d=t(S)$ contradicts its own forbidden trace. This is the entire diagonal argument. Its quantifier order allows us to fix the incoming colors first, then prescribe the future incidences independently.

## 4. Fixing colors and removing extra adjacencies

Fix an arbitrary coloring of $H$ by $C$. Recursively choose functions $q_i:I\to B_i$ and put $p_i(j)=q_j$ for $j<i$. Write $u_i(S)=(i,p_i,S)$. At layer $i$ let $t_i(S)\in A_i$ record the colors from $u_j(M)$ to $u_i(S)$ for every $j<i$ and every $M\subseteq B_j$, padding nonedges by a default color. The earlier vectors $p_j$ are already fixed. All earlier masks $M$ are included.

Apply (2) to $t_i$ and set $q_i(k)=(d_i,k)$ for the resulting $d_i$. Retain all $u_i(S)$ with $t_i(S)=d_i$. For such a vertex its trace

$$
 F_i(S)=\{k>i:q_i(k)\in S\}
$$

can be prescribed arbitrarily by (2). By (1) it is adjacent to every retained vertex of a layer in this trace, and none on other later layers. Its color to a layer $k$ in the trace is fixed by $d_k$, independently of the retained mask chosen at $k$. Denote that color by $c_i(S,k)$.

**Good triples.** For $i<j<k$ ask for a retained vertex at $i$ whose trace contains $j,k$, has size at most $a$, and has equal colors to $j,k$. Choose one witness for each successful triple. Write $F_{ijk}$ for its trace and $\gamma(i,j,k)$ for the common color. On failure put $F_{ijk}=\varnothing$ and $\gamma(i,j,k)=\bot$, a new symbol. For any fixed $i$ any $a$ later indices contain a successful pair, by prescribing just those indices and using $a>\mathfrak c$.

Color $i<j<k<l$ by

$$
 \big(\gamma(i,j,k),[j\in F_{ikl}],[k\in F_{ijl}],[l\in F_{ijk}]\big). \tag{3}
$$

Section 2 yields a homogeneous copy $U$ of the target order. Every triple in it has a later fourth index. Its first entry is therefore constant and cannot be $\bot$. All three bits vanish. Indeed fix a triple in blocks numbered $0,2,4$. A positive bit would put the entirety of block $1$, $3$ or $5$, respectively, into its one trace of size at most $a<b$. Thus $F_{ijk}\cap U=\{j,k\}$ on every triple of $U$.

## 5. The induced shift graph

Fix an index $t$ in block $2$ of $U$. Let $J$ be the set of members of $U$ before $t$. It has size at least $b>\mathfrak c$. Choose any retained vertex $z$ in layer $t$. For $i<j$ in $J$ let $v_{ij}$ be the witness selected for $(i,j,t)$ in Section 4.

Its trace on $U$ is precisely $\{j,t\}$. In particular,

* $v_{ij}$ and $v_{ij'}$ are distinct if $j\ne j'$, because their traces differ.
* Every $v_{ij}$ is adjacent to $z$.
* For $i<k$, the vertex $v_{ij}$ is adjacent to $v_{kl}$ exactly when $j=k$.

All these edges have the same color. This follows from the constancy of $\gamma$ and the independence of the color from the retained mask at the later layer. No pair in the same layer is adjacent.

The induced graph on $S=\{v_{ij}:i<j\text{ in }J\}$ is therefore the shift graph. Two consecutive forward edges must have the form

$$
 v_{ij}\longrightarrow v_{jk}\longrightarrow v_{kl},
 \qquad i<j<k<l.
$$

There is no edge joining the outside pair, so this graph is triangle-free. For a proper coloring $e$ of its vertices with a set $D$, put

$$
 Q_i=\{e(v_{ij}):i<j\text{ in }J\}.
$$

If $i<j$, the color $e(v_{ij})$ lies in $Q_i$ but cannot lie in $Q_j$. Thus $i\mapsto Q_i$ injects $J$ into $\mathcal P(D)$. This is impossible for countable $D$. This proves Lemma 2.

**Why inducedness matters.** We need the whole of $H[S]$ to be triangle-free, including edges of any other color. The three zero bits in (3) rule out extra edges independently of their colors. This is the reason for using four-element subsets in Section 4.

## 6. Preserving all records under a partition

Let $P=V(H)$, $\eta=|P|$, $\tau=2^\eta$ and $\kappa=\tau^+$. Put $X=\{0,1\}^{\kappa}$. A cylinder consists of all sequences extending a specified initial segment of length less than $\kappa$. Every decreasing chain of at most $\tau$ cylinders has a cylinder as its intersection. This follows by taking the union of the compatible initial segments, since $\kappa$ is regular.

**Lemma 3.** Suppose each $A\subseteq X$ has a set of records $\mathcal R(A)\subseteq D$ where $|D|\le\eta$, and $A\subseteq A'$ implies $\mathcal R(A)\subseteq\mathcal R(A')$. There are a cylinder $B$ and $W\subseteq B$ such that for every subcylinder $C\subseteq B$ and every map $f:W\cap C\to\tau$ some nonempty fiber $Y$ satisfies

$$
 \mathcal R(Y)=\mathcal R(W). \tag{4}
$$

In particular $W$ meets every subcylinder of $B$.

**Proof.** Suppose the conclusion fails. Run $\eta^+$ rounds with a single shrinking cylinder, initially $X$. A point still in the cylinder has a history of fiber indices, one per completed round. At round $\alpha<\eta^+$ there are at most $\tau^{|\alpha|}\le(2^\eta)^\eta=\tau$ histories.

Visit these histories successively. At the visit for a history, let $B'$ be the current cylinder and $W'$ its points with that history. By failure of the lemma there is a subcylinder $C'\subseteq B'$ and a map from $W'\cap C'$ into $\tau$ for which every nonempty fiber loses at least one member of $\mathcal R(W')$. Replace the cylinder by $C'$ for all histories. Assign a new index to the points of the visited history that remain. Earlier assignments in the round persist where defined.

At limits intersect only the cylinders, keeping all histories of points that remain. There are at most $\eta^+\cdot\tau=\tau$ visits altogether. Choose a point $p$ in the final cylinder. In each round, the records in its cell at the start include the records at its visit. The child containing $p$ loses a record there. All future cells of $p$ are contained in that child. Thus $\eta^+$ distinct records have been lost, an impossibility. This proves Lemma 3.

## 7. A graph with no four-clique

A star on $H$ is a pair $(z,S)$ with $S\subseteq N_H(z)$ and $H[S]$ triangle-free. There are at most $\tau$ stars. Assign one star to each coordinate below $\kappa$, repeating every star cofinally often. For example, take consecutive copies of a list of the stars.

The vertices of $G$ are all $(i,p)\in P\times X$. No two with identical sequences are adjacent. For two distinct sequences let $\xi$ be their first difference. Write $p$ for the sequence with bit zero there and $q$ for the one with bit one. If the star at $\xi$ is $(z,S)$, use exactly the edges between these two sets given by

$$
 (i,p)\longrightarrow(z,q)\quad\text{for }i\in S. \tag{5}
$$

This orientation only specifies how to read an edge. Take the underlying simple graph. The choices in (5) do not depend on any edge coloring.

**Four-clique test.** Every edge projects to an edge of $H$. Given a purported four-clique, take the earliest coordinate at which its four sequences are not constant. All edges across this split use the very same star. Every vertex on the side with bit one must project to $z$. Two such vertices could not be adjacent, since $H$ is loop-free. The other three vertices therefore project to three pairwise adjacent members of $S$. This contradicts the choice of star.

**Recording a coloring.** Fix any assignment $g$ of natural numbers to edges. For $A\subseteq X$ put $(i,j,d)$ in $\mathcal R(A)$ precisely when there are $p,q\in A$ with a directed edge $(i,p)\to(j,q)$ of color $d$. This is monotone and has at most $|P\times P\times\mathbb N|=\eta$ possible entries. Apply Lemma 3 to get $B,W$ and set

$$
 D(i,j)=\{d:(i,j,d)\in\mathcal R(W)\}.
$$

Order the indices of $P$ by layers, breaking ties arbitrarily. Color each edge $i<j$ of $H$ by the entire set $D(i,j)$. There are at most $\mathfrak c$ such sets. Lemma 2 supplies a triangle-free induced shift graph on a set $S$, a later common neighbor $z$, and the same set $D$ on every shift edge and spoke.

## 8. Recovering an actual monochromatic triangle

The star $(z,S)$ is legal. Take an occurrence of it beyond the prefix defining $B$. Fix the intervening bits identically and then use the two possible bits at the chosen coordinate, obtaining subcylinders $B_0,B_1\subseteq B$. For every $i\in S$, every $p\in B_0$ and every $q\in B_1$, the edge $(i,p)\to(z,q)$ exists.

Fix $r\in W\cap B_1$ and put $w=(z,r)$. Partition the sequences $p\in W\cap B_0$ by the vector of their spoke colors

$$
 \big(g((i,p)w):i\in S\big).
$$

There are at most $\aleph_0^{|S|}\le\tau$ vectors. By (4) some nonempty cell $Y$ realizes all of $\mathcal R(W)$. Write $d_i$ for the spoke color at index $i$ shared by every member of $Y$. Each $d_i$ belongs to $D(i,z)$ because both sequences witnessing that spoke lie in $W$.

Since $H[S]$ is uncountably chromatic, some adjacent $i<j$ have $d_i=d_j=d$. Thus

$$
 d\in D(i,z)=D(i,j).
$$

The record $(i,j,d)$ is still realized in $Y$. Choose the witnessing edge $(i,p)\to(j,q)$ with $p,q\in Y$. Each endpoint has a spoke of color $d$ to the same $w$. These three edges form the required triangle.

**The cover and the local statement.** From a countable cover by triangle-free graphs, color each edge by the least index covering it. This contradicts the preceding conclusion. The graph is uncountable, since on a countable graph one could give each edge a distinct natural number.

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

**Checks completed.** The standalone proof and translation compiled with Lean 4.36.0 and warnings treated as errors. The reported axioms are propositional extensionality, classical choice and quotient soundness. Lean's kernel and Nanoda both accepted the exported main results. Nanoda checked 1,985 declarations. Both rejected a separate control in which the proposition itself replaced its proof. The archive includes the accepted export and logs.

Sections 1–8 present a set-theoretic argument in ZFC. Lean checks the encoded results in its own type theory. External acceptance and priority remain open for review.

**References**

1. Thomas Bloom, [Erdős Problem #595](https://www.erdosproblems.com/595).
2. Google DeepMind, [Formal Conjectures, Erdős 595, revision 4e127f6](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/595.lean).
3. P. Erdős and R. Rado, [A partition calculus in set theory](https://doi.org/10.1090/S0002-9904-1956-10036-0), 1956.
4. S. Shelah, [Consistency of positive partition theorems for graphs and models](https://shelah.logic.at/files/95854/289.pdf), Section 5, p. 188. This is background on the consistency result.
