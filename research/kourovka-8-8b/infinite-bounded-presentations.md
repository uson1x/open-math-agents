# Infinite groups with bounded presentations passing the radius test for Kourovka 8.8(b)

**Theorem.** For every integer $R\ge 1$ there is an infinite perfect group on three marked generators $A,B,C$, with at most **nine defining relators on these generators**, in which every nonempty freely reduced word of length at most $R$ survives and is conjugate to a power of $A$. The group is virtually free abelian and residually finite. One can also prescribe an arbitrarily large lower bound for the orders of all these word values.

More precisely, for every sufficiently large prime $p$ the group can be taken to be
$$
P_p=L\rtimes Q,\qquad Q=\operatorname{PSL}_2(\mathbb F_p),\qquad
L=\ker\left(\mathbb Z^{X}\xrightarrow{\,\sum\,}\mathbb Z\right),\quad
X=\mathbb P^1(\mathbb F_p).
$$
The presentation on the tested triple uses at most ten relators for general $p$ and nine for $p\equiv3\pmod4$. The distinguished generator has order $(p-1)/2$. The rank of the lattice is $p$.

Bartholdi and de Cornulier constructed infinite virtually abelian groups with arbitrarily large balls of torsion elements. Here the entire ball is covered by conjugates of one cyclic subgroup, the conjugators belong to the marked group, and the number of defining relations is bounded independently of the radius. [Bartholdi–de Cornulier, Proposition 1(1)](https://arxiv.org/abs/math/0510141).

## Three generators in the finite quotient

Fix $R$ and $0<\epsilon<1$. For all sufficiently large primes $p$ we can choose $a,b,c\in Q$ such that $a,b$ generate $Q$, $a$ generates a split maximal torus, and every nonempty freely reduced word through $R$ in $a,b,c$ is split regular of projective order greater than $p^{1-\epsilon}$.

To see this, let $t$ generate $\mathbb F_p^\times$ and set
$$
U=\operatorname{diag}(t,t^{-1}),\quad H=\begin{pmatrix}1&z\\1&1+z\end{pmatrix},
\quad V=HUH^{-1}.
$$
Use the projective images of $U,VUV^{-1},V^2UV^{-2}$ for $a,b,c$. The corresponding words freely generate a rank-three subgroup of the free group on $U,V$. Indeed, collecting consecutive powers of each of the three generators leaves nonzero powers of $V$ between adjacent nonzero $U$-blocks. A reduced word of length at most $R$ expands to a nontrivial free word of length at most $5R$.

We recall the requisite parameter count. After cyclic reduction a mixed word in $U,V$ has trace polynomial $T_w(z)$ of positive degree $s$, with leading coefficient $\prod_j(t^{i_j}-t^{-i_j})(t^{k_j}-t^{-k_j})$, where $i_j,k_j$ are its alternating nonzero block exponents. These coefficients are nonzero for large $p$. This follows by writing the coefficient of $z$ in $V^{k}$ as $(t^k-t^{-k})(1,1)^{\mathsf T}(1,-1)$. For the fixed list of $h$ mixed words the number of parameters making all $T_w^2-4$ nonzero squares is at least $2^{-h}p-O_R(\sqrt p)$. Expand $2^{-h}\prod_w(1+\chi(T_w^2-4))$ with the quadratic character. Products with all root multiplicities even have square leading coefficient and give nonnegative contributions. Each remaining product has character sum $O_R(\sqrt p)$ by Weil's bound. Removing roots costs $O_R(1)$. Pure powers, including their conjugates, already split. [Trace formula and simultaneous splitting proof](radius-in-sl2.md).

We also need the orders to grow almost linearly in $p$. For $m=(p-1)/2$, at most $T\tau(m)$ elements of the cyclic group of order $m$ have order at most $T$, by summing $\varphi(d)$ over its divisors $d\le T$. Here $\tau(m)=O_\eta(m^\eta)$ for every $\eta>0$. In the prime factorization of $m$, use $e+1\le 2^e\le q^{\eta e}$ for large primes $q$ and absorb $\sup_e (e+1)/q^{\eta e}$ for the finitely many small primes. Taking $T=p^{1-\epsilon}$ and $\eta=\epsilon/2$, the projective torus therefore contributes $o(p)$ excluded elements, with at most two lift traces per element. A nonconstant trace polynomial takes each excluded value at most its degree many times. Removing these parameters for all mixed words costs $o_R(p)$ with $\epsilon$ fixed. For a conjugate of a pure power the order is at least $m/(5R)>T$ for large $p$.

Finally remove the zeros of the four entries of $V$; each entry is affine with nonzero slope. Then $U$ and $VUV^{-1}$ have disjoint sets of eigenlines. Their projective orders $m>5$ exclude the exceptional subgroups. The eigenlines exclude a common Borel and a common dihedral subgroup, since elements of order greater than two in a dihedral subgroup are rotations. Dickson's list has no proper subfield case over a prime field, so $a,b$ generate $Q$. Every split regular word is conjugate to a power of $a$ inside $Q$, since an eigenbasis can be rescaled to determinant one. On $X$ each such element of order $d$ has two fixed points and $(p-1)/d$ further cycles. In an eigenbasis it acts by multiplication by a scalar of order $d$ on $\mathbb F_p^\times$. [Dickson's classification, Theorem A.1 in Guralnick–Zieve](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf).

## Choosing the two coordinates of a lattice generator

Write $e_i$ for a coordinate vector. We will mark $P_p$ by
$$
A=(0,a),\qquad B=(0,b),\qquad C=(e_i-e_j,c).
$$
For now leave $i,j$ unspecified. For each tested word $w$, its value is $(u_w,g_w)$ where $g_w$ is its projection. Every occurrence of $C$ or $C^{-1}$ contributes one term $\pm(e_{h i}-e_{h j})$ to $u_w$. For $C$, $h$ is the projected prefix before the letter. For $C^{-1}$ it is the projected prefix including that letter. Thus the list of pairs $(g_w,h)$ depends only on the finite quotient and on the words.

Let $D$ count these occurrences over all nonempty reduced words through $R$. Choose $\epsilon=1/(2\max(1,D))$ in the preceding construction. Give each point $x\in X$ a tuple whose coordinate at $(w,\text{occurrence})$ is the $g_w$-orbit of $h x$. Each coordinate takes at most $2+p^\epsilon$ values, so there are at most $(2+p^\epsilon)^D=O_R(\sqrt p)$ tuples. For all sufficiently large $p$, two distinct points $i,j$ have the same tuple.

For any permutation $g$, if $y=g^n x$ with $n\ge0$, then
$$
e_x-e_y=(1-g)\sum_{k=0}^{n-1}e_{g^k x}.
$$
The matched tuples therefore give $u_w=(1-g_w)b_w$ with $b_w\in\mathbb Z^X$. As $g_w$ fixes a point $f$, subtracting $(\sum_x b_w(x))e_f$ from $b_w$ puts it in $L$ without changing $(1-g_w)b_w$. Consequently
$$
(u_w,g_w)=(b_w,1)(0,g_w)(-b_w,1).
$$
Conjugating further inside the copy of $Q$ shows that the word is conjugate to a power of $A$. Its projective order exceeds $p^{1-\epsilon}$ and is also its order in $P_p$.

These three elements generate the entire semidirect product. The first two generate the pure copy of $Q$, so the generated group contains the translation $e_i-e_j$. The action is doubly transitive: the stabilizer of infinity contains all affine translations. Conjugation by $Q$ thus gives all differences, which generate $L$. The finite quotient $Q$ is perfect. In the coinvariants of $L$ all ordered differences have one common class $d$, and $e_i-e_j+e_j-e_k=e_i-e_k$ gives $2d=d$. Hence $P_p$ is perfect. Reduction modulo $nL$ separates elements and proves residual finiteness.

## Counting defining relations in the tested marking

Start with a two-generator three-relator presentation of $Q$. Changing to the prescribed generating pair $a,b$ costs at most two more relators: express the two new generators in the old pair, express the old pair in the new ones, and eliminate the old pair. The previously verified change-of-generators lemma gives the same count. [Zassenhaus, three defining relations](https://doi.org/10.4153/CJM-1969-032-8). [Lean change-of-generators lemma](MarkedTorus.lean).

Add a generator $D$ for $e_i-e_j$. The ordered-pair stabilizer is cyclic, as is seen by putting the pair at $0,\infty$. Impose one relator saying that a generator of this stabilizer commutes with $D$. We then have well-defined equivariant conjugates $D_{xy}$ for all ordered pairs of distinct points. Impose the following relations, one for each $Q$-orbit of triples of distinct points in each row:
$$
D_{xy}D_{yz}=D_{xz},\qquad [D_{xy},D_{xz}]=1.
$$
There are two orbits of ordered triples: $\operatorname{PGL}_2$ acts sharply triply transitively and $Q$ has index two. For $p\equiv3\pmod4$, the second row requires only one orbit. Interchanging the last two points of $(\infty,0,1)$ is effected by $x\mapsto1-x$, whose determinant $-1$ is a nonsquare. It exchanges the two orbits, and commuting is symmetric.

To verify the presentation, the first row in the orders $(x,y,z)$ and $(x,z,y)$ gives $D_{yz}D_{zy}=1$. Fix $o\in X$ and put $t_x=D_{xo}$ for $x\ne o$, $t_o=1$. The triangle relations give $D_{xy}=t_x t_y^{-1}$. Commutation at $o$ makes all $t_x$ commute, since $D_{ox}=t_x^{-1}$. The subgroup generated by all $D_{xy}$ is normal, is generated by these $p$ commuting elements, and maps onto $L$ taking the $t_x$ to its integral basis $e_x-e_o$. This map on the subgroup is therefore an isomorphism. Killing that subgroup leaves exactly $Q$, with its pure copy splitting the projection. This proves that the presentation defines $P_p$.

Finally replace $D$ by $C=Dc$, where $c$ is a word in $a,b$. This is an invertible change of one free generator, so it preserves the number of relators. The total is $5+1+2+2=10$, or $5+1+2+1=9$ for $p\equiv3\pmod4$. Such primes are unbounded.

## An exact radius-three example

Take $p=3623$, $i=155$, $j=2993$ and the projective images of
$$
a=\begin{pmatrix}5&0\\0&2174\end{pmatrix},\qquad
b=\begin{pmatrix}2593&1035\\419&3209\end{pmatrix},\qquad
c=\begin{pmatrix}1995&1364\\2827&184\end{pmatrix}=bab^{-1}.
$$
Here $5$ is primitive and $a,b$ are conjugate split matrices with disjoint fixed-point sets and projective order $1811$. The preceding generation and presentation arguments apply. All $6+30+150=186$ nonempty reduced words through radius three are conjugate to powers of $A$, with order $1811$. At length four $CBA^{-1}B^{-1}$ equals the nonzero translation $(e_{155}-e_{2993},1)$, of infinite order. The checker evaluates each word, integrates its translation component on every cycle, adjusts the resulting vector at a fixed point and checks the conjugacy equation over the integers. It also constructs a determinant-one eigenbasis and checks the resulting matrix conjugacy for every word. [Reproducible Python certificate](check-augmentation-example.py).

## Consequences for H3

In the tested marking every freely nontrivial relator has length greater than $R$. As $R$ grows these examples converge as marked groups to the free group of rank three. Controlling the number of generators and of defining relations, fixing the distinguished word, and requiring infinity and perfectness simultaneously still leaves the relator lengths uncontrolled. H3 asks for a finite pool of complete marked presentations that works for all radii.

Moreover, no nontrivial quotient of any $P_p$ can give a global example, even with a different mark. Every quotient is finitely generated virtually abelian and residually finite: the image $M$ of $L$ is finitely generated abelian of finite index, the quotients modulo $nM$ are finite, and $\bigcap_{n\ge1} nM=0$. Every nontrivial quotient therefore has a nontrivial finite image, which is perfect. A finite group covered by conjugates of one cyclic subgroup must equal that subgroup: if it had index $k>1$, its at most $k$ conjugates together would have at most $1+k(|H|-1)<k|H|$ elements. A nontrivial finite perfect group cannot satisfy this condition. In the other direction, any group mapping onto $P_p$ still maps onto the noncyclic finite group $Q$, so it also fails the global condition. For the same reason, for fixed $p$, even changing every generator and the distinguished element cannot make $P_p$ pass beyond all radii: in every marking the ball of radius $|Q|-1$ already projects onto all of $Q$, by shortest paths in its finite Cayley graph.

**Verification scope.** The uniform existence and presentation bounds are proved above on paper. Lean checks the joint choice of two coordinates for an entire finite family from the signature cardinality bound, the resulting affine conjugacy identities with integral conjugators of coordinate sum zero, and generation of the augmentation lattice by coordinate differences. The exact example uses a separate exhaustive integer computation. [Lean companion](AugmentationModels.lean).
