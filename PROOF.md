Let $G$ be a countable group whose derived series reaches the identity after finitely many steps. Let $X$ be a standard Borel space on which each $g\in G$ acts by a Borel map. We prove

$$
E_G^X=\bigcup_{n\geq 0} F_n,\qquad F_n\subseteq F_{n+1},
$$

where every $F_n$ is a Borel equivalence relation on $X$ and all its classes are finite. The equality holds everywhere. Stabilizers may be arbitrary.

The difficulty with induction on the derived length is that the space of orbits of the last abelian normal subgroup need not be standard Borel. We keep the original point and attach a countable group coordinate to it. A comparison in the quotient will supply finite lists of possible return translations upstairs. To make this work we strengthen the induction statement to one about recurrent binary records.

### 1. The stronger induction statement

Fix a symmetric subadditive integer length $\lambda$ with finite balls and an exponential upper bound on their sizes. The construction in `ProperIntegerLength.ofCountable` works for every countable group. A record at $x$ has a bit at each date $t$ and entry $j$. Entry zero is the activation bit. At an inactive date every entry is zero. The record at site $v$ is read at $v\cdot x$. Recurrence means that for every $C$ and $l$ there are arbitrarily late intervals of $l$ consecutive dates on which all sites with

$$
\lambda(v)\le C t^2
$$

are active at date $t$.

The directed comparison at denominator $N$ starts at any date $h\geq 2N$ ending an $N$-date block full on the ball of radius $N$. From a date $h$ already reached it checks, at every later date, all entries through $h$ at sites satisfying

$$
N\lambda(v)\le h^2.
$$

Whenever one of these sites is active in the first record, that later date is also reachable. The symmetric comparison $P_N$ requires both directions. Let $P$ mean $P_N$ for some positive $N$. The transport lemmas show that increasing the denominator weakens the comparison, composing two comparisons costs at most twice the larger denominator, and translating by $g$ changes $N$ to at most

$$
2N+\lambda(g).
$$

Fix a countable Borel equivalence relation with a Borel enumeration of every class, containing the given action. All root comparisons are restricted to this relation. Thus every auxiliary quantification over a root in a specified ambient class is a countable Borel operation. This is the purpose of `Ambient`.

Write $x\xrightarrow{g}y$ when the roots are ambient-related and $y\,P\,g x$. Denote by $E$ the relation obtained by allowing any $g$, and by $K_x$ the subgroup of translations returning from $x$ to $x$. We use bounded symmetric comparisons $J_p(x,g,y)$, requiring length at most $p$ and denominator $12^p$ in both directions. At $p=0$ we require equality and the identity letter. Write $U_p$ for the projection forgetting $g$. The transport estimates give

$$
J_p(x,g,y)\ \land\ J_q(y,f,z)
\quad\Longrightarrow\quad
J_{p+q}(x,fg,z).
$$

The strengthened theorem `records` gives increasing Borel equivalence relations $R_p$ with

$$
R_p\subseteq U_p,\qquad \bigcup_p R_p=E.
$$

Such a sequence is a `Sys.Tower` capturing every class. A set is called small in the formalization if some tower captures every $E$-class meeting that set. This is a closure property for the construction. It makes no reference to a measure. Small sets are closed under countable unions.

### 2. Finite observations and separation

Two ingredients allow local finite rules to produce Borel families of cells.

* **Abelian grids.** Let $A$ be an abelian normal subgroup, let $D\leq A$ be finitely generated of rational rank $d$, and fix finite move lists $F\subseteq D$ and $S\subseteq G$. Given a finite observation, `Grid.grid` produces at most
$$
(d+1)2^d
$$
auxiliary domains with representatives in $A$, and a residual domain with representatives in $D$. On each auxiliary domain the represented observations agree at pairs joined by an $S$-move. On the residual domain this holds for $F$-moves. The lists of possible representatives are finite and fixed before the observation is chosen. Every decision reads only finitely many translates. The proof uses cuts in finitely generated abelian groups, controls paths avoiding the cuts modulo locally observed periods, and colors separated centers using the packing estimate in `Packing.hasColor_bounded`. The use of periods is important for nonfree actions.
* **Transfer.** For any prescribed neighborhood, denominator and finite query list, `Sys.transfer` produces two Borel domains, ordinary readings and finite colors. One domain can be chosen Borelly at a root to contain its whole prescribed neighborhood. Tested comparisons from that domain identify the readings and colors at the corresponding query positions. Equality of the color for a move $s$ at $z$ and $s z$ implies equality of the ordinary readings there. Equal readings imply a uniformly bounded $P$-comparison. Two choices of opening parity allow the comparisons to start before the relevant readings. The proof synchronizes the successive observation dates and compares overlapping finite words.

In particular, suppose a grid uses representatives $v$ and $w$ at points related by a tested move $g$. Include in the observation the color for the move

$$
wgv^{-1}.
$$

The grid equality identifies this color at the represented points. Transfer then gives equality of their ordinary readings. Conversely, equality of readings can be transported back by the representatives, giving a uniform bound and the translation $w^{-1}v$. This turns finite observation rules into Borel cells with controlled comparisons.

### 3. Merging cells and the criterion for lifting

For a fixed stage, separation means that a tested pair in one domain must already be in one cell of that family. Each cell may be enlarged by bounded neighborhoods as long as the separation is increased accordingly.

The division argument in `Division.Plan.count` is a counting argument on a fixed pair. At a stage with $q$ families required at the following stage, form $q+1$ successive enlargements of the current families, saturating by the incoming equivalences. At each depth, use the first applicable family. If a covered pair is separated at some depth, charge that separation to the earlier winning family. Its incoming equivalence separates the pair. At the next depth the winning cell contains both endpoints, so the same family cannot receive a second charge. For pairs eventually covered and close enough, the number $s_n$ of incoming separations thus satisfies

$$
\mathbf 1_{\{\text{depth zero separates at stage }n\}}+s_{n+1}\le s_n.
$$

The depth-zero equivalences eventually agree on such a pair. Intersecting their tails gives increasing equivalences. Clipping entire classes to the allowed bounds produces a tower. In `Sys.Merge.merge` the finite requests are scheduled so that the separation tests include all earlier enlargements. The family counts must be announced before the next separation is requested. The finite rule for grids has exactly this uniformity.

Here is the resulting criterion, `Charts.criterion`. Write

$$
G^{(n+1)}=1,\qquad \pi_m:G\longrightarrow G/G^{(m)}.
$$

Suppose increasing Borel equivalences $H_j$ in the ambient relation eventually contain each $E$-pair. On each individual $H_j$-class suppose the following bounds hold on the invariant Borel set under consideration.

1. For each $g$, there is a common bound on the denominators needed when $g\in K_x$.
2. For each $m\le n$ and each $u$ in the range of $\pi_m$, there is a finite list in $G$ containing some element of $K_x$ projecting to $u$ whenever $u\in\pi_m(K_x)$.

Then this set is small. The bounds need only exist class by class. Measurable least bounds and maxima over the countably enumerated classes produce the tags used by the merger.

To see how the second condition enters, use a finite coloring of the cosets of $\pi_m(K_x)$ that distinguishes different cosets joined by a prescribed list of left multiplications. The coloring is read as a name on the group. A finite rule chooses representatives so that two outputs in one family, at names related by a tested right shift, have equal represented letters. At the trivial quotient there is just one family. Lift the rule successively through the projections with abelian kernels.

At such a lift the finite list condition supplies the translations needed to recognize equal upper cosets on a finite window. A grid in the kernel compares the corresponding slots. The packing estimate bounds the size of a preliminary palette independently of the eventual finite budget of horizontal moves. The reduction of this palette only reads a bounded neighborhood. The radius estimate in `Charts.layout` allows the neighborhood to fit in the window chosen for the construction. Equality on cosets and separation of prescribed neighbors then allow extension of the finite pattern to a valid name by greedy coloring (`Charts.extend_one`). Auxiliary grid domains supply the new families. Where all slots are residual, the old decision lifts, with a representative corrected by a kernel element. This is the induction in `Charts.descent`.

At the last level the first condition lets transfer match the colors at all pairs of sites in the same return coset. Now the finite rule and the tested ratios from step 2 give actual Borel cells, intersected with the current $H_j$-classes. `Charts.terminal` verifies separation and the bounds on the represented translations. The merger applies.

### 4. Permanent comparisons

Let $A=G^{(n)}$, an abelian normal subgroup, put $Q=G/A$, and let $\sigma$ be a section taking the identity to the identity. Use the address space $X\times Q$. The value of the slot $(x,u)$ is $\sigma(u)x$. At date $p$ consider the addresses of length at most $10(p+1)^3$.

Construct two increasing sequences $W^i_p$ of Borel equivalences on the address space, and activation bits $b^i_p$, with $i\in\{0,1\}$. The inductive properties in `Parallel.State` and `Parallel.Shift` are as follows.

* At a fixed date, related slots have roots at bounded $U$-distance, and their values are compared by a bounded $J$-test with a letter in $A$.
* The bit at date $p$ is constant on the preceding equivalence. If the bit is active at any address of $x$, then for every $J_p(x,g,y)$ we have
$$
(x,u\pi_n(g))\ W^i_p\ (y,u)
$$
whenever both addresses are in range.

Indeed the required horizontal letter lies in $A$ since it has the form

$$
\sigma(u)g\sigma(u\pi_n(g))^{-1}.
$$

Use a finitely generated subgroup containing these letters and the previous horizontal bounds. Apply the grid and transfer lemmas. Projecting auxiliary cells to the roots gives separated families, because two eligible slots over the same root have the same auxiliary label. In the residual domain keep whole old classes that are safe for the new comparison. Activation requires that all the necessary neighboring slots are safe as well. The old comparisons and the new displayed comparisons then follow from the residual test. Absorbing these cells preserves the previous equivalence.

Group dates between consecutive squares. Each step can meet an arbitrarily prescribed auxiliary separation, and the entire next block's family count is known in advance. In `Parallel.Run.rare` division is applied to the enlarged auxiliary families. Every failure of both systems to cover all the current addresses of a root puts an expanding neighborhood of that root into these families. If every sufficiently late block contains a failure, every point of that $E$-class is therefore eventually covered. This is a small set. Outside it there are arbitrarily late whole blocks in which at every date some system succeeds.

When $G$ is abelian, take $A=G$. There is only one address. One system has arbitrarily late activations at a given remaining point. Every $E$-pair from that point is eventually included in its permanent equivalences. The bounds and the countable-union property finish the base case (`Parallel.base`).

### 5. The quotient and the return tests

Assume the strengthened theorem at derived length $n$, where $n\geq1$. It applies to $Q$ acting on $X\times Q$ by left multiplication of the address. The ambient relation there compares the roots and allows all addresses.

For one system $i$ and a positive integer $k$, group the original dates into chunks

$$
ks<p\le k(s+1).
$$

At grouped date $s$ a slot is active if any date of this chunk is active there. Its entry $j+1$ is one if at some active date of the chunk test $j$ is positive there. Each original test is chosen constant on $W^i_p$ at its own date $p$.

A grouped activation on either side of a comparison establishes the permanent equivalence on all addresses in range. Every date of a later chunk therefore agrees on the activation bit and on every test at the matched addresses. The cubic address bound covers the quadratic windows used in the record comparison. In particular `Parallel.Run.forward` gives

$$
x\xrightarrow{g}y\quad\Longrightarrow\quad
(y,1)\ P\ (x,\pi_n(g))
$$

for the grouped records. Recurrence is invariant under $E$, by transferring a long full interval starting just after its first date. The sets of recurrent roots for the countably many choices of $i,k$ cover the remaining points. Indeed, if system zero has arbitrarily long runs of successes, take $k=1$ for it. Otherwise fix a length $k$ exceeding every such run. In every successful block, each whole chunk contains a success for system one. The block lengths tend to infinity. This gives the required recurrence for system one. We work separately on each invariant recurrent set, filling the other records with constant ones.

For a set $T\subseteq G$ invariant under conjugation by $A$, the test at date $p$ asks for the implication

$$
K_x\cap T\ne\varnothing\quad\Longrightarrow\quad
\exists l\in T,\ J_p(x,l,x).
$$

At every fixed root this is eventually true. At each date saturate the positive identity slots under $W^i_p$. This is Borel by the ambient enumeration. If $(x,1)$ and $(y,1)$ are related, their values are compared by some $J_b(x,c,y)$ with $c\in A$ and a common bound $b$ for the date. Conjugating a witness by $c$ gives the necessary implication at $y$ with bound $b+p+b$. The empty-intersection case is preserved by the same conjugation in reverse.

Take as tests all singletons in $A$ and all fibers of $\pi_m$ for $m\le n$. These form the countable catalog in `Parallel.Catalog`. Pull the quotient tower back along $x\mapsto(x,1)$ to obtain the increasing $H_j$. The forward implication gives eventual coverage of every $E$-pair.

Fix a root $x$, one $H_j$-class containing it and one catalog test. The tower bound gives, for every $y$ in that class, a comparison

$$
(y,1)\ P_N\ (x,v)
$$

with one denominator $N$ and $v$ in a fixed finite ball. By recurrence at $x$ choose an arbitrarily late full block long enough for an opening ending at $s$ at every one of these translates, and for activity at $s+1$. At each relevant address $v$ the original identity slot of $\sigma(v)x$ satisfies the test at all sufficiently late dates. Whenever $(x,v)$ is active at such a date, the permanent comparison with $(\sigma(v)x,1)$ supplies the positive test there. Thus the grouped test bit is one at date $s+1$ for every relevant $v$. Take $s$ large enough to include its entry index. The scan at this next date forces the same bit at $(y,1)$ simultaneously for the entire class. This is `Parallel.Run.uniform`. The finitely many dates of that one chunk give a common bound for the test upstairs.

For a fiber this bounds the length and denominator of a returning lift, giving the finite lists. For a singleton this bounds a specified horizontal return. Finally if $g\in K_y$, take a bounded lift $l\in K_y$ of $\pi_n(g)$. Then

$$
a=gl^{-1}\in A\cap K_y.
$$

There are only finitely many possible $a$ for a fixed $g$ on the class. The singleton bounds and the product estimate applied to $g=al$ bound the return of $g$. Both hypotheses of the finite-list criterion follow. Applying it and combining the countably many pieces completes the induction.

### 6. From records to the action

Use a Borel injection from $X$ into binary sequences. Make every date active and repeat the injected sequence in the positive entries at every date. In these records a comparison forces equality at the identity site. For any desired entry, take an opening late enough to include it and inspect the following date. Hence the bounded class of $x$ at stage $p$ is contained in

$$
\{g x:\lambda(g)\le p\},
$$

a finite set. Conversely every action translate is a record comparison. The tower therefore has exactly the required union.

`Orbit.of_regular` implements this specialization. `Orbit.exhaust` transports it across a universe lift so that the result holds for independent Lean universes of $G$ and $X$. The final step unfolds the increasing-union definition of `HellmanLevy.CBER.IsHyperfinite`.
