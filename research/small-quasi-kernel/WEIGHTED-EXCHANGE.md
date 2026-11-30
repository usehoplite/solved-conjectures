# Weighted variational exchange: a strict residual trap

Research checkpoint, 30 November 2026. **Neither universal weighted
half-coverage nor the Small Quasi-kernel Conjecture is proved here.** No Lean
verification is claimed. This note identifies a structural obstruction to a
specific variational mechanism on **complete** quasi-kernels, not a
counterexample to either conjecture.

## Scope and existing machinery

Digraphs are finite and loopless, opposite arcs are allowed, and reachability
is outward from the selected set. A complete quasi-kernel is an independent
set reaching every vertex within two arcs. Write $`C(X)=N_D^+[X]`$ and let
$`w`$ be a nonnegative vertex weighting. The target is some complete
quasi-kernel $`Q`$ with $`2w(C(Q))\ge w(V)`$.

The earlier [exchange checkpoint](GLOBAL-EXCHANGE.md), the weighted checkpoints
`0d1756e6` and `5cedc6d1` on `hoplite/syrakousai-570686e5`, and the
[prior notebook](../../docs/small-quasi-kernel-research.md) were read. In
particular, minimum-cardinality support, deterministic reciprocal selectors,
and coverage-preserving extension of an arbitrary independent set are not
available. This attempt does not assume any of them.

Relevant primary dependencies are
[Spiro, arXiv:2611.22881v1, Claims 3.5–3.6](https://arxiv.org/html/2611.22881v1)
and [Ai–Gutin–Liu–Meng, arXiv:2610.23487v1, Lemmas 2.1 and 3.1,
Theorem 1.3](https://arxiv.org/html/2610.23487v1). They supply the existing
residual-exchange and weighted-transfer framework, not universal weighted
half-coverage. The elementary lift below is in that framework; no novelty is
claimed for its existence or for tournament attachments. The diagnostic result
is a strict weighted trap for optimizing over **all complete residual
quasi-kernels**, together with its exact gain/loss formula.

## 1. A safe global residual replacement

Fix any complete quasi-kernel $`Q`$ and partition

```math
V=Q\mathbin{\dot\cup}A\mathbin{\dot\cup}F,
\qquad A=C(Q)\setminus Q,\qquad F=V\setminus C(Q).
```

For any complete quasi-kernel $`R`$ of the induced digraph $`D[F]`$, define

```math
T_R=Q\setminus N_D^+(R),\qquad Q_R=T_R\cup R.
```

**Preservation of independence.** Both pieces are independent. No arc goes
from $`Q`$ to $`F`$, by the definition of $`F`$. Every arc from $`R`$ into
$`Q`$ has its endpoint deleted from $`T_R`$. Thus there are no arcs between
the two pieces in either direction.

**Preservation of two-step completeness.** Every vertex of $`F`$ is reached
from $`R`$ within two steps inside $`D[F]`$. Every vertex of $`Q`$ is either
retained or has an incoming arc from $`R`$. For any $`x\in A`$, choose
$`q\in Q`$ with $`q\to x`$. If $`q`$ is retained, $`x`$ is reached in one
step. Otherwise $`R\to q\to x`$ gives two steps. This exhausts $`V`$.
The proof works without source-freeness and includes empty residuals.

This replacement is global within the residual: there is no bound on the size
of $`R`$, no restriction to minimum residual quasi-kernels, and no restriction
to one-for-one swaps.

### Exact weighted gain and loss

Define

```math
G_R=F\cap C(R),\qquad
L_R=A\setminus\bigl(C(R)\cup C(T_R)\bigr).
```

Then

```math
C(Q_R)\setminus C(Q)=G_R,\qquad
C(Q)\setminus C(Q_R)=L_R,
```

and consequently

```math
w(C(Q_R))-w(C(Q))=w(G_R)-w(L_R). \tag{1}
```

Indeed $`C(Q_R)=C(R)\cup C(T_R)`$, and $`C(T_R)\subseteq C(Q)`$.
Also every old selected vertex is still one-step covered: deleted ones have
an incoming arc from $`R`$. Therefore loss occurs only in $`A`$, not in
$`Q`$. Inside $`F`$, $`C(R)`$ agrees with the residual closed
out-neighborhood.

A true global weighted maximizer necessarily satisfies

```math
w(G_R)\le w(L_R)\qquad\text{for every complete }R\text{ of }D[F]. \tag{2}
```

But (2) is only a restricted necessary condition. The following example shows
that it is insufficient to conclude half-coverage, even with strict
inequalities and even if the residual's weighted half-coverage property is
already known independently.

## 2. Exact all-parameter strict trap

Let $`r\ge1`$ and let $`T`$ be the cyclic regular tournament on $`2r+1`$
vertices: vertex $`i`$ points to vertices with differences $`1,\ldots,r`$
modulo $`2r+1`$. Add vertices $`a,b`$ and precisely the cross arcs

```math
a\to b,\qquad b\to T,\qquad T\to a.
```

Give vertices the integer weights

```math
w(a)=0,\qquad w(b)=2r+3,\qquad w(t)=2\quad(t\in T).
```

This is a source-free, strongly connected tournament. Every singleton is a
complete quasi-kernel. For a tournament vertex $`t`$, cyclic differences
$`1,\ldots,r`$ are reached directly and differences $`r+1,\ldots,2r`$ in
two steps; it reaches $`a`$ directly and $`b`$ through $`a`$. Vertex $`a`$
reaches $`T`$ through $`b`$, and vertex $`b`$ reaches $`a`$ through $`T`$.
Since every independent set in a tournament has at most one vertex, these are
**all** complete quasi-kernels. They are also all inclusion-maximal
independent sets. Thus no relevant residual candidates have been discarded.

Start with $`Q=\{a\}`$. Then

```math
C(Q)=\{a,b\},\qquad F=T,\qquad
w(C(Q))=2r+3,\qquad w(V)=6r+5.
```

In particular $`2w(C(Q))\lt w(V)`$ for every $`r\ge1`$.
Every complete residual quasi-kernel has the form $`R=\{t\}`$.
Since $`t\to a`$, the safe replacement deletes $`a`$ and returns just
$`\{t\}`$. Its gain is the residual vertex $`t`$ and its $`r`$
out-neighbors, of total weight $`2r+2`$. Its loss is $`b`$, of weight
$`2r+3`$. Thus

```math
w(C(Q_R))-w(C(Q))=-1
\qquad\text{for every complete residual }R. \tag{3}
```

So $`Q`$ is a **strict local maximum** for the entire residual-replacement
family, yet has less than half the total weight covered. Any lexicographic
secondary objective subordinate to weighted coverage is powerless here:
there is no tied move to break. A finite sequence of nondecreasing residual
moves cannot even start.

By contrast, $`\{b\}`$ is a complete quasi-kernel and covers every
positive-weight vertex. The weighted conjecture is therefore satisfied very
strongly on this family. The missing improving move selects a vertex already
in $`A`$, not in $`F`$.

This uses the same cyclic tournament-attachment motif as an earlier uniform-
sampling diagnostic, but defeats a different mechanism: **exact maximization
over every completed residual output**, not uniform sampling or local pivot
scores. The example is not a claim that a true global maximizer has low
coverage. Rather it proves that the complete set of first-order inequalities
(2), by itself, does not certify what global optimality needs.

### Smallest displayed certificate

For $`r=1`$, label $`a=0,b=1`$ and the directed residual triangle $`2,3,4`$.
Outgoing bitmasks and weights are

```text
out = [2, 28, 9, 17, 5]
weights = [0, 5, 2, 2, 2]
```

The five singleton quasi-kernels have covered weights respectively
`5, 11, 4, 4, 4`. Starting at `Q={0}` gives `5/11`; every residual
replacement gives `4/11`, while `Q={1}` gives `11/11`.
No assertion of minimum possible obstruction order is intended.

## 3. The one-third boundary of this residual argument

There is a precise conditional bound explaining the trap. Suppose $`Q`$
satisfies (2), and some complete residual quasi-kernel covers at least a
$`\theta`$-fraction of the residual weight. Since $`L_R\subseteq A`$,

```math
\theta w(F)\le w(G_R)\le w(L_R)\le w(A)=w(C(Q))-w(Q).
```

Writing $`W=w(V)`$ and $`c=w(C(Q))`$ gives

```math
c\ge\frac{\theta W+w(Q)}{1+\theta}.
```

At $`\theta=1/2`$, this is

```math
c\ge\frac{W+2w(Q)}{3},
```

not the desired half bound. This is a conditional deduction, not permission
to assume weighted half-coverage of arbitrary residuals.

In the displayed family, the residual half-coverage property is established
without any conjecture: the uniform distribution on its singleton
quasi-kernels covers each residual vertex with probability
$`(r+1)/(2r+1)>1/2`$. Nevertheless the strict local maxima satisfy

```math
\frac{w(C(Q))}{w(V)}
=\frac{2r+3}{6r+5}
=\frac13+\frac{4}{18r+15}\longrightarrow\frac13.
```

Therefore no universal constant greater than one third can be deduced for
these residual-stationary sets, even when the residual admits a known
half-covering distribution. A better loss estimate or more exact optimization
within the same residual cannot by itself prove half-coverage.

## 4. Precise remaining proof obligation

For a maximum-weight complete quasi-kernel $`Q`$, the residual exchange is
safe but incomplete. A successful variational proof must add **boundary-
crossing exchanges** through $`A=C(Q)\setminus Q`$, or a different global
comparison. Such replacements must still satisfy the exact criterion in the
previous exchange checkpoint: if selected vertices $`S\subseteq Q`$ are
removed and vertices $`B`$ are added, then $`B`$ must be independent and
anticomplete to $`Q\setminus S`$, and it must two-reach every vertex lost
from the old retained set's two-step reach. Only then can a weighted
coverage gain be used to contradict maximality.

For the trap, the boundary move $`\{a\}\rightsquigarrow\{b\}`$ satisfies
both requirements, since $`b`$ reaches $`a`$ through $`T`$. In a general
graph, replacing a selected vertex by a covered neighbor need not preserve
independence or two-step completeness. Neither source-freeness nor the
inequalities (2) establish those requirements.

The next concrete lemma would have to show that a below-half *global*
maximizer admits a boundary-crossing replacement satisfying those conditions
and positive gain-minus-loss. No such lemma was obtained. Describing it as
true would merely conceal the unresolved part of the conjecture. This
checkpoint's rigorous advance is the strict all-parameter obstruction and
the exact conditional one-third limitation of the residual mechanism, not a
solution or new universal quasi-kernel bound.

## Verification

Run the dependency-free exact certificate:

```sh
python3 research/small-quasi-kernel/weighted_exchange_probe.py
```

It imports the graph representation from [exchange_probe.py](exchange_probe.py).
For $`r=1,2,3,4`$ it enumerates all complete quasi-kernels and cross-checks
against a set-based reachability implementation; verifies the tournament,
source-free and two-step properties; enumerates every complete residual
quasi-kernel for every complete original quasi-kernel; checks independence,
full reachability, the exact gain/loss identities, and strict descent at the
trap; and verifies the residual uniform-coverage marginals using rational
arithmetic. The empty residual case is included. The general statements rely
on the written proofs, not extrapolation from these finite instances.
