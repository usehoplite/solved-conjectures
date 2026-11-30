# Protected local quasi-kernel contraction

30 November 2026. **Support-only conditional reduction. Full SQK and weighted
sharp half-coverage remain unproved.** The coordinating lane proposed the
protected contraction; this note proves its lift and exact surplus accounting,
then supplies sharp local pairs for reciprocal-boundary kernel blocks.
It extends [incoming-uniform contraction](IN-UNIFORM-CONTRACTION.md).
There is no novelty, publication, or Lean-verification claim. The independent
review lane challenged both membership cases and the application before commit;
a source-matched final review is separate from this note.

## Definitions and hypothesis

All digraphs are finite and loopless; digons are allowed. Vertex weights are
arbitrary nonnegative reals, including zero. A complete outward quasi-kernel
is an independent set reaching every vertex within two arcs, allowing length
zero. Write

```math
C_D(Q)=Q\cup\{y:\exists q\in Q,\ q\to y\},\qquad
N_D^+(Q)=C_D(Q)\setminus Q,\qquad
s_D(Q)=w(N_D^+(Q))+\tfrac12w(Q).
```

The sharp target is a complete Q with $`s_D(Q)\ge w(V(D))/2`$.
Choose a nonempty proper M and a complete quasi-kernel $`Q_M`$ of $`D[M]`$.
Call this pair **protected** when, for every outside vertex x,

```math
(\exists q\in Q_M,\ x\to q)
\ \Longrightarrow
\bigl[(\forall m\in M,\ x\to m)
\ \text{or}\ (\exists q'\in Q_M,\ q'\to x)\bigr].
```

There is no restriction on an outside vertex pointing into M but not into
$`Q_M`$. Even a vertex pointing into $`Q_M`$ may split M if the second
alternative holds. Incoming uniformity is sufficient, not necessary.

Construct H on the outside vertices together with a new vertex c. Preserve
outside arcs, put $`x\to c`$ exactly when x points to every member of M,
and put $`c\to x`$ exactly when some member of $`Q_M`$ points to x.
Give c weight $`w(M)`$, preserve outside weights, and add no loop. The total
weight is unchanged. Do not infer that H is strongly connected.

## Lift and all path cases

For any complete quasi-kernel $`Q_H`$, let $`S=Q_H\setminus\{c\}`$ and set

```math
L(Q_H)=
\begin{cases}
S\cup Q_M,&c\in Q_H,
\\ S,&c\notin Q_H.
\end{cases}
```

**Independence.** S is independent because outside arcs are unchanged.
If c is selected, no local selected vertex points to S: such an arc would
give an arc from c to S. If some x in S pointed into $`Q_M`$, protection
would give either $`x\to c`$ or $`c\to x`$. Both contradict quotient
independence. Local independence now proves independence of the lift.
If c is unselected, there is no additional independence condition to check.

**Outside targets.** A path of length at most two from a selected vertex to
an outside target, avoiding c, remains unchanged, including length zero.
If it starts at selected c, its first arc $`c\to y`$ has a witness
$`q\to y`$ with $`q\in Q_M`$; replace that arc and retain any second arc.
If c is internal, the path is $`u\to c\to x`$ with u selected outside.
Choose a witness $`q\to x`$ for the last arc. By definition of the first
arc, u points to every member of M, so $`u\to q\to x`$ is a lifted path.
These exhaust paths to an outside target.

**Inside targets.** If c is selected, local completeness reaches each member
of M within two arcs. Otherwise a quotient path from a selected outside
vertex to c has length one or two. Its last arc $`y\to c`$ means y points
to all of M. Replace it by $`y\to m`$ for any desired target m in M.
This proves completeness without any score assumption. Only incoming arcs
actually retained at c need uniformity.

## Exact surplus formula

Put $`B=N_D^+(S)\cap M`$ and $`C_M=C_{D[M]}(Q_M)`$. Then

```math
s_D(L(Q_H))=s_H(Q_H)
+\mathbf{1}_{c\in Q_H}\bigl(s_{D[M]}(Q_M)-\tfrac12w(M)\bigr)
+\Delta,
```

where

```math
\Delta=
\begin{cases}
w(B\setminus C_M),&c\in Q_H,
\\ 0,&c\notin Q_H\ \text{and}\ c\in N_H^+(S),
\\ w(B),&c\notin Q_H\ \text{and}\ c\notin N_H^+(S).
\end{cases}
```

Outside selected membership and one-step coverage agree exactly in D and H:
selected outside arcs are unchanged, and selected c encodes exactly the
outgoing union of $`Q_M`$. Thus outside score contributions cancel.
If c is selected, independence proved above gives $`B\cap Q_M=\varnothing`$.
The contribution from M is its local score plus precisely the newly covered
vertices $`B\setminus C_M`$, replacing the selected weight $`w(M)/2`$ of c.
If c is unselected, M has no selected vertices. If S points to c, one member
of S points to all M, so $`B=M`$ and both M and c contribute $`w(M)`$.
Otherwise c contributes zero and M contributes exactly $`w(B)`$.

All three surplus terms are nonnegative. In particular a sharp local
$`Q_M`$ and a sharp $`Q_H`$ give a sharp complete lift. Ordinary local
closed half-coverage cannot replace the sharp local hypothesis.

## Strict extension and strict surplus

Take vertices a, b, x, y, with M consisting of a and b, and exactly the arcs
$`a\to b`$, $`a\to x`$, $`x\to a`$, $`x\to y`$, $`y\to a`$, $`y\to b`$.
Set $`Q_M=\{a\}`$. The local pair is protected: a points back to x,
and y points to all M. Nevertheless x points to a and not b, violating
incoming uniformity. H is the directed triangle $`c\to x\to y\to c`$.
Its complete quasi-kernel $`Q_H=\{x\}`$ lifts to x, which reaches a and y
directly and b through either. Give a weight one and all other vertices
weight zero. The local sharp score is one half, the quotient score is zero,
and the lifted score is one. Here c is not open-covered in H and
$`\Delta=w(B)=1`$: the old incoming-uniform identity would be false.
The quotient choice in this example is not claimed to meet its sharp bound;
it witnesses strictness of the general identity. In particular there is no
arc from x to c: replacing H by a digon would incorrectly retain a partial
incoming arc.

## A noncircular quantitative application: reciprocal-boundary kernel blocks

Suppose M has a reciprocal cut: for each outside x and each m in M,
$`x\to m`$ if and only if $`m\to x`$. Adjacency may vary arbitrarily with m;
no incoming-uniform condition is imposed. Suppose also that $`D[M]`$ has
an **outward kernel** K, meaning an independent set with $`C_{D[M]}(K)=M`$.
Then K is complete, is protected (the same k witnessing $`x\to k`$
witnesses $`k\to x`$), and satisfies the explicit local budget

```math
s_{D[M]}(K)=w(M)-\tfrac12w(K),\qquad
s_{D[M]}(K)-\tfrac12w(M)=\tfrac12w(M\setminus K)\ge0.
```

Thus every complete quotient quasi-kernel obeys the quantitative bound

```math
s_D(L(Q_H))\ge s_H(Q_H)
+\tfrac12\mathbf{1}_{c\in Q_H}w(M\setminus K).
```

This gives a usable class with no assumed sharp local conjecture: if all
internal arcs of M are reciprocal, any inclusion-maximal independent K is
an outward kernel. Indeed every omitted vertex is adjacent to K by maximality,
and reciprocity orients that adjacency out of K. The elementary kernel fact
is used as a dependency, not claimed as a new result. Internal symmetry and
a reciprocal cut permit arbitrary asymmetric arcs among outside vertices.
For an internally symmetric example beyond incoming uniformity, take M
consisting of a and b, an outside x, and exactly the digons between a and b
and between a and x. K consisting of a is an outward kernel and x splits M.
This is a separate example from the strict-surplus fixture, whose cut is not
reciprocal.
Additional outside vertices and arbitrary arcs between them do not alter this
local argument if the cut remains reciprocal, so this application is not
restricted to deleting a single vertex.

In particular, a least-order weighted sharp counterexample among **all**
weighted digraphs cannot contain a reciprocal-cut M with an outward kernel
and $`2\le |M|\le |V(D)|-1`$. The quotient is smaller, so minimality supplies
its sharp quasi-kernel; the explicit local budget then contradicts failure.
This is a conditional counterexample exclusion, not an unconditional sharp
bound for every graph possessing such a block. For a given graph, sharpness
of the smaller quotient remains a premise.

## Boundaries of the result

The lift includes singleton M, but then the quotient is not smaller.
Empty M is excluded; choosing all vertices would assume the desired local
solution rather than reduce the task. A nonempty M forces its complete local
quasi-kernel to be nonempty even at zero total weight. Empty and singleton
graphs satisfy the sharp target directly. Digons and zero weights do not
change any independence, path, or score case.

No protected sharp local pair has been produced in every strong digraph.
The reciprocal-boundary application does not assert universal availability,
and no strong-quotient hypothesis has been inserted into the induction.
The remaining task is to find appropriate protected pairs beyond certified
kernel blocks, or prove the sharp bound without contraction. No finite or
random screen, Lean change, or full SQK proof is claimed here.
