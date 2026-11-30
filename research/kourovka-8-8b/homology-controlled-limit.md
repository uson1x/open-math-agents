# A two-conjugacy-class quotient of $H_5$ with infinitely generated Schur multiplier

Write $H_5=\langle a_0,\ldots,a_4\mid a_i a_{i+1}a_i^{-1}=a_{i+1}^2\ (i\bmod 5)\rangle$.

**Proposition.** There is a chain of epimorphisms starting at $G_0=H_5$ through finitely presented, torsion-free, acylindrically hyperbolic groups $G_i$ with direct limit $C$ having exactly two conjugacy classes and
$$
H_2(C;\mathbf Z)\cong\bigoplus_{\mathbf N}\mathbf Z .
$$
Each map $G_i\to G_{i+1}$ adds one relator and induces a split injection on $H_2$ with cokernel $\mathbf Z$. The kernel of $H_5\to G_i$ requires exactly $i$ normal generators.

**Consequence for Kourovka 8.8(b).** Fix the epimorphism $\pi\colon H_5\twoheadrightarrow C$ from the construction. All intermediate quotients below factor this same map. For every radius $R$ there is a finitely presented intermediate quotient $H_5\twoheadrightarrow P\twoheadrightarrow C$ in which every nonidentity word value through $R$ is conjugate to the image of $a_0$. Conversely, for each $k$ there is a radius $R_k$ at which *every* passing intermediate group requires at least $d+k$ relators in any presentation on $d$ generators. Here the radius always uses the five images of the original generators. The test may use any element of $P$ and any integral powers of that element. There is no restriction on the length of relators or on the generators used to present $P$.

These intermediates have no nontrivial periodic quotient. In a periodic quotient the orders of successive generators obey $m_{i+1}\mid 2^{m_i}-1$ by repeated conjugation, so all five orders are odd. If some order is greater than one, take the least prime $p$ dividing any of them, say $p\mid m_{i+1}$. The multiplicative order of $2$ modulo $p$ is greater than one and divides both $m_i$ and $p-1$. Any prime divisor of that order contradicts the choice of $p$.

## One conjugacy step

Suppose $G$ is perfect, finitely presented, acylindrically hyperbolic and of integral cohomological dimension at most two. Let $x,y\in G$ be nonidentity and $S\subset G$ finite. We construct $G\twoheadrightarrow Q$, injective on $S$, making $x,y$ conjugate. The quotient has the same four properties.

Finite integral cohomological dimension implies torsion-freeness. Thus the HNN extension $B=\langle G,t\mid txt^{-1}=y\rangle$ is along infinite cyclic subgroups. The HNN cohomology sequence gives $\operatorname{cd}_{\mathbf Z}B\le2$. Its abelianization is infinite cyclic on $[t]$. The HNN homology sequence, using $H_1(G;\mathbf Z)=H_2(\mathbf Z;\mathbf Z)=0$, gives
$$
0\longrightarrow H_2(G;\mathbf Z)\longrightarrow H_2(B;\mathbf Z)\longrightarrow \mathbf Z\longrightarrow0 .
$$

The subgroup $G$ is suitable in itself in Hull's sense, since it is torsion-free and admits a non-elementary acylindrical action. It remains suitable in $B$ by Hull's Proposition 6.2. Hull's Corollary 5.7 gives eighteen jointly hyperbolically embedded cyclic subgroups of $B$, with generators in $G$. Apply the final construction in the proof of Dahmani–Guirardel–Osin's Theorem 6.14 to this family. The construction uses only the jointly hyperbolically embedded cyclic subgroups and the trivial finite radical of the ambient group (here $B$ is torsion-free). It forms six products of sufficiently large powers, one product for each disjoint triple of cyclic generators. The products freely generate a rank-six group $F\le G$ hyperbolically embedded in $B$. [Hull, Proposition 6.2 and Corollary 5.7](https://ems.press/content/serial-article-files/29798?nt=1). [Dahmani–Guirardel–Osin, proof of Theorem 6.14, final part](https://arxiv.org/pdf/1111.7048).

Write this basis of $F$ as $f_1,g_1,f_2,g_2,f_3,g_3$. Apply Petrosyan–Sun's Proposition 7.4 to the single subgroup $F$ and the three elements $t,1,1$. Those elements avoid $F\setminus\{1\}$, as required, because $t$ has stable-letter exponent one and $F\le G$ has exponent zero. For a sufficiently large common positive integer $n$, the proposition gives a hyperbolically embedded $H\le B$ with free basis
$$
z=f_1^n t g_1^n,\qquad u=f_2^n g_2^n,\qquad v=f_3^n g_3^n .
$$
Fix this $n$ before choosing the filling. [Petrosyan–Sun, Proposition 7.4](https://arxiv.org/pdf/1908.01290).

For each positive integer $M$, take $W_M=\prod_{j=1}^{20}uv^{M+j}$ and $r_M=z^{-1}W_M$. The quotient $\bar H=H/\langle\!\langle r_M\rangle\!\rangle_H$ is free on the images of $u,v$, by eliminating $z$. The filling can be made sufficiently deep for both Dahmani–Guirardel–Osin's Theorem 7.19 (with the specified set $S$) and Petrosyan–Sun's Theorem 4.10. In fact, the filling kernel in $H$ eventually avoids any finite subset of $H\setminus\{1\}$. To see this, the symmetrized relator $r_M$ satisfies classical $C'(1/6)$ for large $M$. A piece formed by distinct positive cyclic shifts contains neither $z^{-1}$ nor a full $uv^{M+j}u$, since each occurs at most once in the cyclic word. Hence its length is at most $2(M+20)+1$. The same bound holds for negative shifts by inversion, and positive and negative shifts have no common initial letter. The relator length is $20M+231$. Greendlinger's lemma gives that every nontrivial freely reduced word in $\langle\!\langle r_M\rangle\!\rangle_H$ is longer than half the relator. [Dahmani–Guirardel–Osin, Theorem 7.19 in the linked version](https://arxiv.org/pdf/1111.7048). [Petrosyan–Sun, Theorem 4.10](https://arxiv.org/pdf/1908.01290).

Fix such an $M$ and put $Q=B/\langle\!\langle r_M\rangle\!\rangle_B$. The filling is injective on $S$ and embeds $\bar H$ hyperbolically in $Q$. The relation $r_M=1$ expresses $t$ as $f_1^{-n}W_Mg_1^{-n}$ in the image of $G$. Substitution in $txt^{-1}=y$ presents $Q$ over $G$ by a single relator. As a quotient of $G$, the group $Q$ is perfect. Thus the hyperbolically embedded free group $\bar H$ is proper, since $\bar H$ has nonzero abelianization. A proper infinite hyperbolically embedded subgroup implies acylindrical hyperbolicity. [Hull, Theorem 3.12](https://ems.press/content/serial-article-files/29798?nt=1).

For every $Q$-module $A$, relative cohomology excision gives $H^k(Q,\bar H;A)\cong H^k(B,H;A)$, with $A$ restricted to $B$ by pullback. The latter group vanishes for $k\ge3$ since $H^k(B;A)=H^{k-1}(H;A)=0$. As $\bar H$ is free, the pair sequence now gives $H^k(Q;A)=0$ for $k\ge3$. Thus $\operatorname{cd}_{\mathbf Z}Q\le2$, also proving torsion-freeness. [Petrosyan–Sun, Theorem 4.10(ii)](https://arxiv.org/pdf/1908.01290).

In integral homology, the maps of pairs give a map between the short exact sequences
$$
\begin{aligned}
0&\longrightarrow H_2(B)\longrightarrow H_2(B,H)
 \longrightarrow\ker(H_1(H)\to H_1(B))\longrightarrow0,\\
0&\longrightarrow H_2(Q)\longrightarrow H_2(Q,\bar H)
 \longrightarrow\ker(H_1(\bar H)\to H_1(Q))\longrightarrow0 .
\end{aligned}
$$
The middle map is an isomorphism by homological excision, the natural map of Remark 4.5, equation (13), applied to the Cohen–Lyndon triple supplied by Theorem 3.25. The right map is also an isomorphism. In the top row, the kernel has basis $[u],[v]$ since $[z]$ maps to $[t]$ and $[u],[v]$ map to zero. In the bottom row, the kernel is all of $H_1(\bar H)$, with basis the images of $[u],[v]$, since $H_1(Q)=0$. Consequently $H_2(B)\to H_2(Q)$ is an isomorphism. [Petrosyan–Sun, Theorem 3.25 and Remark 4.5](https://arxiv.org/pdf/1908.01290). The HNN sequence proves that $H_2(G)\to H_2(Q)$ is a split injection with cokernel $\mathbf Z$.

## Iteration over $H_5$

The exponent-sum matrix of the displayed presentation of $H_5$ is minus a permutation matrix. Its presentation complex thus has zero first and second integral homology. Attaching cells of dimension at least three to form a classifying space proves $H_1(H_5)=H_2(H_5)=0$. For the integral cohomological dimension, use Martin's contractible polygonal complex. The face stabilizers are trivial, the edge stabilizers are infinite cyclic, and the vertex stabilizers are $\mathrm{BS}(1,2)$, of cohomological dimension at most two by their cyclic HNN decomposition. The equivariant cellular spectral sequence for arbitrary coefficients vanishes above total degree two, since the stabilizer of each $p$-cell has cohomological dimension at most $2-p$. Finally $H_5$ is acylindrically hyperbolic by Martin's Theorem B and Corollary C. [Martin, §5](https://ems.press/content/serial-article-files/30020).

Fix $a=a_0$ and enumerate all words in the original generators. At the stage for a word, apply the conjugacy step if its current image is neither the identity nor conjugate to the current image of $a$. Take $S=\{1,a\}$ in the current group. Otherwise retain the same group. The image of $a$ remains nonidentity, and every word eventually represents the identity or an element conjugate to that image. A filtered direct limit of torsion-free groups is torsion-free. Thus $C$ is torsion-free and has exactly two conjugacy classes.

There are infinitely many active stages. Otherwise $C$ would be the last acylindrically hyperbolic stage. Such a group has an element with positive stable translation length in a non-elementary acylindrical action. That element and its square have distinct stable translation lengths and hence lie in different nonidentity conjugacy classes. Delete the inactive stages to obtain the chain in the proposition. Integral homology commutes with filtered direct limits by the bar complex and exactness of filtered colimits. The split injections yield $H_2(G_i;\mathbf Z)\cong\mathbf Z^i$ and $H_2(C;\mathbf Z)\cong\bigoplus_{\mathbf N}\mathbf Z$.

## Relator lower bounds over the fixed limit

For any quotient $H_5\twoheadrightarrow P$ with kernel $K$, the homology five-term sequence gives $H_2(P;\mathbf Z)\cong K/[H_5,K]$, since $H_1(H_5;\mathbf Z)=H_2(H_5;\mathbf Z)=0$. Every set of normal generators for $K$ maps to an abelian generating set for these coinvariants. This gives the lower bound $i$ on the number of normal generators of the kernel of $H_5\to G_i$, and the construction gives the matching upper bound. The kernel $N=\ker(H_5\to C)$ is infinitely normally generated, and $C$ is not finitely presented.

In fact, choose a word $s_j$ on the five original generators for the extra relator at each active step $G_{j-1}\to G_j$. For the first $k$ steps these $k$ words normally generate the kernel of $H_5\to G_k$. Their classes therefore generate $H_2(G_k)\cong\mathbf Z^k$ and form an integral basis. Each transition is split injective on homology, so those classes stay independent in $H_2(C)$.

The following stronger bound applies to **every** intermediate factorization $H_5\twoheadrightarrow P\twoheadrightarrow C$. For each integer $k\ge1$, take words $w_1,\ldots,w_k\in N$ whose classes in $N/[H_5,N]$ are linearly independent over $\mathbf Q$ after tensoring. Let $R$ be at least one and at least their lengths in the original generators. In particular one may take $R_k=\max(1,|s_1|,\ldots,|s_k|)$ using the words just chosen. Suppose a single element $c\in P$ has the property that every word of length at most $R$ in the images of $a_0,\ldots,a_4$ is conjugate in $P$ to a power of $c$. The word $a_0$ is covered, so the image of $c$ in the torsion-free group $C$ has infinite order. Each $w_j$ is covered and maps to the identity in $C$. Its exponent in the covering relation must therefore be zero, so $w_j=1$ in $P$. Thus $w_j\in K$. By naturality of the five-term sequence, $H_2(P)\to H_2(C)$ is the map $K/[H_5,K]\to N/[H_5,N]$, whose image contains the chosen independent classes. In particular $\operatorname{rank}H_2(P;\mathbf Z)\ge k$, and $K$ needs at least $k$ normal generators over $H_5$.

For any finite presentation of such a $P$ with $d$ generators and $s$ relators, one has $s-d\ge k$. Indeed $P$ is perfect, so the exponent-sum matrix of the presentation has rank $d$. The second integral homology of $P$ is a quotient of the second homology of its presentation complex, a free abelian group of rank $s-d$. Such intermediate groups exist at every radius since each word eventually satisfies the required conjugacy equation along the constructed chain.

The conclusion is uniform over intermediate groups above this fixed $C$, even when the test element changes with the radius. A finitely presented almost cyclic quotient of $H_5$ with a different kernel remains a possibility. The existence of a finitely presented noncyclic almost cyclic group is Kourovka 8.8(b).

## Lean scope

The companion file proves the forced vanishing of a tested kernel element, the infinite order of the Higman generators in every nontrivial quotient, and finite relative conjugacy models over a given two-class target. Its theorem `exists_radius_for_relator_bound` accepts conjugation-invariant linear coordinates on the target kernel and gives a uniform lower bound on the number of relative relators over the source. In the application above these coordinates come from projecting $N/[H_5,N]\cong\bigoplus_{\mathbf N}\mathbf Z$ onto the first $k$ coordinates and including $\mathbf Z^k$ in $\mathbf Q^k$. The construction of the target, the homology calculation, and the inequality for arbitrary presentations are proved on paper above. [Standalone Lean proof](HigmanQuotients.lean).
