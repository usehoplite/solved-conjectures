# Small quasi-kernels: structural induction and exact obstructions

## Status and scope

**Research checkpoint, 30 November 2026. The full conjecture remains unresolved.**
This note tests three specific induction mechanisms. It proves the stated
reductions and obstructions on paper and supplies exact finite diagnostics in
[induction_probe.py](induction_probe.py). It does not give a counterexample to
the conjecture, a new solved-conjecture entry, or a Lean verification of these
obstruction families.

The target is every finite loopless source-free digraph, allowing opposite arcs:
there is an independent set reaching every vertex **from the set** in at most
two arcs, of size at most half the vertex count. The empty graph is included.
The [existing research notebook](../../docs/small-quasi-kernel-research.md)
contains the source audit and earlier randomized-pivot obstructions.

This lane inspected main at `f58b5be5` and research at `4dbbfd88`; their root
instructions agree, and neither contains an existing structural-induction
package. The current primary sources are
[Spiro, arXiv:2611.22881v1](https://arxiv.org/html/2611.22881v1),
[Ai–Gutin–Liu–Meng, arXiv:2610.23487v1](https://arxiv.org/html/2610.23487v1), and
[Clow, arXiv:2601.11847v1](https://arxiv.org/html/2601.11847v1).
The source cleanup below generalizes the bookkeeping of Clow's Algorithm 1;
the tournament-with-pendant-sinks construction comes from his Proposition 2.3.
The extension to *every independent seed*, the exact lift obstruction, and the
SCC interface calculations are recorded as research deductions, not claims of
literature novelty. Weighted half-coverage is not assumed proved.

## 1. Source-free-preserving deletion

### The exact lifting identity

Let $`I`$ be independent, put $`O=N_D^+(I)`$, and let
$`H=D-(I\cup O)`$. Independence makes $`I`$ and $`O`$ disjoint. For any
quasi-kernel $`Q'`$ of the induced graph $`H`$, set

```math
Q=Q'\cup\bigl(I\setminus N_D^+(Q')\bigr).
```

This is a quasi-kernel of $`D`$. There are no arcs from $`I`$ to $`Q'`$, by
the definition of $`H`$; removing the part hit by $`Q'`$ eliminates arcs in the
other direction. Both constituent sets are independent. Vertices of $`H`$ are
covered by $`Q'`$. Each removed member of $`I`$ is reached directly from
$`Q'`$, so its out-neighbors are reached in two steps. Each retained member
of $`I`$ covers itself and its out-neighbors directly.

Writing $`i=|I|`$, $`r=|O|`$, $`h=|V(H)|`$,
$`c=|I\cap N_D^+(Q')|`$, and $`d=2|Q'|-h`$, disjointness gives the **identity**

```math
|Q|=|Q'|+i-c,
\qquad
2|Q|-|V(D)|=d+i-r-2c.
```

In particular, the residual's cardinality defect cannot be silently set to
zero. If it really is source-free and induction gives
$`|Q'|\le\lfloor h/2\rfloor`$, a sufficient condition is

```math
i-r-2c\le h\bmod 2.
```

This retains the parity unit. The stronger, easier condition $`r\ge i`$ is
sufficient regardless of cancellation. Neither condition licenses applying
source-free induction to a graph with sources.

The naive union is already wrong on the directed triangle
$`0\to1\to2\to0`$: with $`I=\{0\}`$, the residual quasi-kernel is
$`Q'=\{2\}`$, and $`2\to0`$ prevents independence of their union. The corrected
lift is $`\{2\}`$.

### Obstruction: every directed odd cycle

A nonempty proper induced subgraph of a directed cycle is a disjoint union of
directed paths, so it has a source. For an odd cycle of length $`n`$, every
independent $`I`$ satisfies $`|I|\le(n-1)/2`$, and its successor set has the
same size and is disjoint from $`I`$. Thus $`N^+[I]`$ has fewer than $`n`$
vertices. For every nonempty independent seed, the residual is nonempty,
proper, and has a source. There is **no** nonempty seed making this deletion
source-free, even before imposing a cardinality budget.

### What genuinely follows for a minimal counterexample

Deleting a sink, or an entire sink strongly connected component, preserves
source-freeness of the remaining graph: a deleted vertex had no arc to a
remaining vertex. If a source-free graph has even order $`n`$ and a sink
$`x`$, induction on $`D-x`$ gives at most $`(n-2)/2`$ vertices, and the lift
adds at most one. Hence an even-order minimal counterexample has no sink.
An odd-order minimal counterexample is not excluded by this argument.

A vertex-minimal counterexample must also be weakly connected: distinct weak
components are anticomplete source-free graphs, so their small quasi-kernels
would combine. No strong-connectivity conclusion is justified.

## 2. Boundary-source cleanup with several independent pivots

### A valid conditional reduction, with all costs visible

Retain $`I,O,H`$ above. Let $`B`$ be the sources of $`H`$ and put
$`A=N_H^+(B)`$. Write $`b=|B|`$, $`a=|A|`$, and
$`c_B=|I\cap N_D^+(B)|`$.
Every quasi-kernel of $`H`$ contains $`B`$. Every original predecessor of
$`z\in B`$ belongs to $`O`$: it cannot be in $`H`$, by sourcehood, or in
$`I`$, by the definition of $`H`$. If $`D`$ is source-free, at least one such
predecessor exists. This does **not** bound the number of these boundary
sources; many can have the same predecessor.

Start with $`K=B`$ and $`F=H-(B\cup A)`$. Repeatedly do the following until
$`F`$ is source-free:

1. Discard all vertices isolated in the current $`F`$.
2. If sources remain, choose a source with positive out-degree, add it to
   $`K`$, and delete it and all its current out-neighbors.

Initial sources in $`B`$, including initial isolates, are selected, not
merely discarded. The distinction matters. The procedure terminates and
$`K`$ is independent and anticomplete to the final $`F`$. A discarded
isolate $`z`$ was not an original source of $`H`$, so it had a predecessor
in $`H`$. That predecessor cannot still be present, cannot be an earlier
discarded isolate, and cannot be in $`K`$ (which would have deleted $`z`$
directly). It was therefore an out-neighbor deleted by a member of $`K`$.
This gives a two-arc path from $`K`$ to $`z`$.
Consequently $`K\cup Q_F`$ is a quasi-kernel of $`H`$ whenever $`Q_F`$ is
a quasi-kernel of the final $`F`$.

Suppose the cleanup selects $`t`$ additional sources, deletes $`e`$ current
out-neighbors at those steps, and discards $`z`$ isolates. These deletion
sets are disjoint and $`e\ge t`$. Define

```math
\Delta=i+b-r-a-2c_B,
\qquad
\sigma=e+z-t\ge0,
\qquad
c_{\mathrm{add}}=|I\cap N_D^+(K\cup Q_F)|-c_B\ge0.
```

Applying the lift to $`Q'=K\cup Q_F`$ and counting the initial deletion of
$`i+r+b+a`$ vertices and the later deletion of $`t+e+z`$ gives

```math
2|Q|-|V(D)|
=\bigl(2|Q_F|-|V(F)|\bigr)+\Delta-\sigma-2c_{\mathrm{add}}.
```

This is another exact identity. If the smaller source-free $`F`$ has a
quasi-kernel of size at most $`\lfloor|V(F)|/2\rfloor`$, a sufficient
condition independent of its choice is

```math
\Delta\le\sigma+|V(F)|\bmod 2.
```

In particular $`\Delta\le0`$ is sufficient. For a singleton $`I`$, this is
the half-size case of Clow's initial-source budget. For larger independent
$`I`$, it accounts explicitly for all reverse arcs from $`B`$ into $`I`$.
The additional cancellation and strict savings in the final quasi-kernel
remain potentially useful, but cannot be claimed without proof.

### Obstruction to the entire independent-seed cleanup budget

Let $`T`$ be the seven-vertex Paley tournament on the residues modulo seven,
with arcs $`v\to v+1,v+2,v+4`$. Attach $`k`$ private sink leaves to each
core vertex, and call the resulting graph $`D_k`$. It is loopless,
source-free, and oriented, of order $`7(k+1)`$.

For any core $`v`$, its three in-neighbors induce a directed triangle. For
$`v=0`$, they are $`3,5,6`$, with arcs $`3\to5\to6\to3`$; translation gives
the other cases. A nonempty independent seed has exactly one of two forms:

- It consists entirely of sink leaves. Then $`O=B=A=\varnothing`$,
  $`F=D_k-I`$ is already source-free, and $`\Delta=|I|`$, $`\sigma=0`$.
- It contains one core vertex $`v`$ and leaves not attached to $`v`$.
  It cannot contain two core vertices because $`T`$ is a tournament.
  Split the selected leaves into those attached to the three out-neighbors
  and those attached to the three in-neighbors of $`v`$, of counts
  $`\ell_+`$ and $`\ell_-`$ respectively. Then

```math
i=1+\ell_++\ell_-,\qquad r=3+k,\qquad
b=3k-\ell_+,\qquad a=c_B=0.
```

The residual sources are precisely the unselected leaves whose parents were
core out-neighbors of $`v`$. Removing them leaves the in-neighbor triangle
and some of its leaves, already source-free. Thus no further cleanup is
possible and

```math
\Delta=2k-2+\ell_-,\qquad \sigma=0.
```

For every $`k\ge2`$, **every nonempty independent seed fails** the initial
nonpositive-deficit condition. For every **even** $`k\ge2`$, every seed
also fails the stronger parity-aware cleanup condition. In the core case,
$`\Delta\ge2`$. In the leaf-only case, $`|I|\ge2`$ exceeds the possible
parity unit, while $`|I|=1`$ leaves an even-order residual and has no parity
unit at all. These graphs have no alternative cleanup order to exploit.

### Stronger: every seed containing a core vertex lifts too large

Fix $`I`$ containing core $`v`$. Every quasi-kernel of $`H`$ contains the
$`3k-\ell_+`$ boundary leaves and exactly one vertex $`u`$ of the remaining
core triangle. Let $`p\to u\to s\to p`$ be that triangle. All unselected
leaves at $`p`$ must belong to $`Q'`$: their distance from $`u`$ is three,
and leaves have no outgoing arcs. The lift cancels $`v`$ and all selected
leaves at $`u`$, and cancels no other members of $`I`$.

If $`\ell_w`$ denotes the number of selected leaves at core $`w`$, the
forced contributions therefore give

```math
|Q|\ge (3k-\ell_+)+1+(k-\ell_p)
       +\ell_++\ell_u+\ell_s+\ell_p-\ell_u
     =4k+1+\ell_s\ge4k+1.
```

Equality in the first bound is attained by taking exactly the forced
residual vertices. Hence this lower bound is not an artifact of choosing a
poor residual quasi-kernel. For $`k\ge6`$ it exceeds $`7(k+1)/2`$.

Yet the true minimum quasi-kernel size of $`D_k`$ is **$`3k+1`$**. Every
global quasi-kernel contains exactly one core vertex $`v`$; all $`3k`$
leaves at its core in-neighbors are forced. Conversely, those leaves
together with $`v`$ form a quasi-kernel: every vertex of the Paley
tournament is reached from $`v`$ in two steps, and leaves at its core
out-neighbors are reached in two steps. For $`v=0`$, the missing core
vertices have paths $`0\to1\to3`$, $`0\to1\to5`$, and
$`0\to2\to6`$; translation covers all $`v`$. At $`k=6`$, the graph has 49
vertices, every core-containing seed lift has at least 25 vertices, and an
optimal quasi-kernel has 19. This refutes the proposed induction policy,
not the conjecture. Seeds containing only sinks are deliberately not
covered by this stronger assertion.

## 3. Strongly connected components need a coverage interface

A source SCC of a source-free loopless graph has at least two vertices and
is internally source-free. Other SCCs can be singleton vertices with no
internal predecessor. Deleting source SCCs can therefore create arbitrarily
many sources. The small quasi-kernel guarantee cannot simply be applied to
each residual component as if it remained source-free.

Even fixing a small quasi-kernel of a source SCC can make a half-size
extension impossible. Take $`0\to1\to2\to0`$ and attach $`m\ge2`$ private
sink leaves to vertex $`2`$. The source SCC has small quasi-kernel
$`\{0\}`$. Every global quasi-kernel containing $`0`$ must contain all
$`m`$ leaves: neither other core vertex is independent of $`0`$, and the
leaves are at distance three from it. Thus every such extension has size
$`m+1>(m+3)/2`$. Nevertheless $`\{2\}`$ is a global quasi-kernel of size
one. Arbitrary small local choices cannot be frozen.

More generally, attach $`k_v`$ private sink leaves to each vertex $`v`$ of
a source-free core $`J`$. Every global quasi-kernel intersects $`J`$ in a
quasi-kernel $`K`$ of $`J`$: leaves cannot help reach the core. A leaf can
be reached from $`K`$ in two steps exactly when its parent lies in
$`N_J^+[K]`$. All other leaves must be selected, and selecting exactly
those leaves is independent of $`K`$. Thus the minimum extension for
fixed $`K`$ is exactly

```math
|K|+\sum_{v\notin N_J^+[K]}k_v.
```

This is an exact SCC interface cost, not a theorem asserting half-coverage.
It shows why unweighted local cardinality loses the necessary information:
downstream sink multiplicities place arbitrary nonnegative integer weights
on the core's **closed out-neighborhood**, not on its two-step coverage.
This is compatible with the weighted transfer in Ai–Gutin–Liu–Meng, not an
independent proof of its unproved half-coverage premise.

For a topological SCC traversal, a valid state must distinguish the vertices
already reached directly and those reached in two steps. If previous
selected vertices are $`Q_P`$ and the next component is $`C`$, put
$`F_C=N_D^+(Q_P)\cap C`$ and $`T_C=N_D^{\le2}[Q_P]\cap C`$. An independent
$`R_C\subseteq C\setminus F_C`$ that reaches $`C\setminus T_C`$ inside
$`C`$ in two steps extends the coverage and independence invariant. There
are no arcs from $`C`$ back to previously processed SCCs. This statement
supplies **no half-size budget** for $`R_C`$; the examples above show that
such a budget cannot depend only on the local quasi-kernel sizes.

## A precise next lemma, not a completed argument

The sink reduction isolates a narrower global choice obligation. Consider
an even-order source-free digraph $`H`$ for which the minimum quasi-kernel
size is exactly $`|V(H)|/2`$. The following **tight-frontier lemma is unproved**:

> Every vertex of $`H`$ belongs to the closed out-neighborhood of some
> minimum quasi-kernel of $`H`$.

If true, it eliminates sink-containing minimal counterexamples. For a sink
$`x`$ in an odd-order candidate, $`H=D-x`$ is even and source-free. If its
minimum is strictly below half, adding $`x`$ stays within budget. Otherwise
choose any predecessor $`p`$ of $`x`$; the proposed lemma selects a minimum
quasi-kernel whose closed out-neighborhood contains $`p`$, so it already
reaches $`x`$ in two steps and needs no addition. The even-order case was
settled by parity. This would still leave the sinkless case unresolved.

Unlike the failed initial cleanup budget, this targets the choice among
completed minimum quasi-kernels. The Paley sink blowups are not
counterexamples to it: their minimum $`3k+1`$ is strictly below half.
The broader SCC route would still need a global weighted-coverage or
compatible-selection mechanism. No such mechanism is proved here.

## Reproduction and verification limits

Run:

```sh
python3 research/small-quasi-kernel/induction_probe.py
```

The checked output on 30 November 2026 is:

```text
All loopless digraphs n<=4: 4166; source-free: 2430; valid lifts: 40053; cleanup lifts: 15289.
Odd-cycle obstruction, SCC forced-extension obstruction, and pendant-leaf identity passed.
Paley7+k=2 leaves: all 45055 independent seeds fail even parity-aware cleanup budget; 86016 root-conditioned minimum lifts checked.
Paley7+k=6 leaves: 49 vertices, each tested core-seed lift has size 25; explicit global quasi-kernels have size 19.
Exact diagnostic checks passed; no full conjecture proof or counterexample is claimed.
```

The script uses integer bitsets and exact cardinalities only. It enumerates
all loopless digraphs through four vertices, including digons and the empty
graph; all residual quasi-kernels for the lifting tests; all independent
seeds in the 21-vertex Paley pendant graph; and the three possible residual
core roots for every core-containing seed there. The 49-vertex checks use
specified witnesses, not exhaustive enumeration. All-parameter assertions
rest on the written arguments, not extrapolation from these computations.

## Second bounded iteration: tight frontier and the single-sink obstruction

This iteration focuses only on the tight-frontier statement above. It does
not restart the failed cleanup or reciprocal-selection routes. The following
reductions identify exactly what a proof or counterexample would establish.
No full proof or counterexample is obtained.

### A prescribed vertex can always be covered, without a size bound

For any vertex $`p`$ of any finite loopless digraph $`H`$, a quasi-kernel
$`K`$ with $`p\in N_H^+[K]`$ exists. Apply the corrected lifting construction
with $`I=\{p\}`$ to any quasi-kernel of $`H-N_H^+[p]`$. Either $`p`$ is
retained or a selected residual vertex points to it. Existence of the
residual quasi-kernel is the ordinary Chvátal–Lovász theorem; no half-size
bound or source-free hypothesis is needed for this existence argument.

Consequently the following integer is finite:

```math
\rho_p(H)=\min\{|K|:K\text{ is a quasi-kernel of }H,
                         \ p\in N_H^+[K]\}.
```

Write $`\gamma(H)`$ for the unrestricted minimum quasi-kernel size. The
missing assertion for a tight graph is exactly $`\rho_p(H)=\gamma(H)`$,
not the existence of a quasi-kernel covering $`p`$.

### Exact one-sink extension identity

Let $`H_p`$ be obtained from $`H`$ by adjoining one new sink $`x`$ and
exactly one new arc $`p\to x`$. Then

```math
\gamma(H_p)=\min\{\rho_p(H),\gamma(H)+1\}.
```

**Proof.** Every quasi-kernel of $`H_p`$ restricts to a quasi-kernel of
$`H`$, since a sink cannot help reach any core vertex and a path between
core vertices cannot pass through it. If it contains $`x`$, its size is at
least $`\gamma(H)+1`$. If it omits $`x`$, reaching $`x`$ in at most two
steps means precisely that its core part covers $`p`$ in at most one
step, so its size is at least $`\rho_p(H)`$.

For the reverse inequality, a quasi-kernel attaining $`\rho_p(H)`$ already
covers $`x`$. Take also a minimum quasi-kernel $`K`$ of $`H`$. If it covers
$`p`$ in at most one step, it needs no extension. Otherwise $`p\notin K`$,
so $`K\cup\{x\}`$ is independent and is a quasi-kernel of $`H_p`$ of size
$`\gamma(H)+1`$. These two constructions prove the identity.

Thus for a source-free graph $`H`$ of order $`2m`$ with
$`\gamma(H)=m`$, **failure of tight frontier at even one vertex produces
a counterexample to the full Small Quasi-kernel conjecture**: $`H_p`$ is
source-free, has order $`2m+1`$, and has minimum quasi-kernel size $`m+1`$.
Conversely, any half-size quasi-kernel in this one-sink extension proves
tight frontier at $`p`$: it cannot contain $`x`$, and its core part must be
a minimum quasi-kernel covering $`p`$.

This shows why an exact family obstruction to tight frontier is not merely
another refutation of an overly strong auxiliary proposal. It would settle
the original conjecture negatively. Invoking the Small Quasi-kernel
conjecture on $`H_p`$ to prove tight frontier would be circular here.

### Exact minimal-counterexample relation

If the full conjecture has a vertex-minimal counterexample $`D`$ with a
sink $`x`$, then $`D`$ has odd order $`2m+1`$, by the even-order sink
reduction. Its source-free core $`H=D-x`$ has order $`2m`$ and
$`\gamma(H)\le m`$ by minimality. If $`\gamma(H)\le m-1`$, the ordinary
sink lift gives at most $`m`$ vertices in $`D`$, a contradiction. Therefore
$`\gamma(H)=m`$.

Let $`P=N_D^-(x)`$, which is nonempty. Every minimum quasi-kernel $`K`$ of
$`H`$ must satisfy $`N_H^+[K]\cap P=\varnothing`$: otherwise the same set
would be a quasi-kernel of $`D`$ of size $`m`$. In particular, **each**
$`p\in P`$ violates tight frontier in $`H`$. This supplies a precise
contrapositive of the proposed sink-elimination application.

A proof of tight frontier would eliminate sink-containing vertex-minimal
counterexamples. It would not by itself eliminate sinkless counterexamples,
nor prove that every graph with sinks satisfies the conjecture without
assuming its smaller source-free core satisfies the bound.

### Equality information that does close one case

The prescribed-vertex construction immediately proves tight frontier for
any tight $`H`$ whose independence number equals its minimum quasi-kernel
size. Indeed every constructed quasi-kernel is independent, so

```math
\gamma(H)\le\rho_p(H)\le\alpha(H)=\gamma(H).
```

In the target setting it is enough that $`\alpha(H)\le |V(H)|/2`$, since
tightness already gives the reverse inequality. This is a consequence of
ordinary quasi-kernel existence and the independence bound, not a new
resolution of a named subclass. Any tight-frontier counterexample must
have $`\alpha(H)>|V(H)|/2`$. The equality $`\gamma(H)=|V(H)|/2`$ alone
does not supply that independence bound, and no argument establishing it
for all tight graphs is claimed.

### What a local exchange would still have to prove

Suppose $`p`$ is absent from the closed out-neighborhood of every minimum
quasi-kernel, and fix such a quasi-kernel $`Q`$. Since $`Q`$ reaches $`p`$
in two steps, there are vertices $`q\in Q`$ and $`u`$ with
$`q\to u\to p`$. In particular $`u\notin Q`$. Let $`A_u`$ be all vertices
of $`Q`$ adjacent to $`u`$ in either direction, and put

```math
R_u=(Q\setminus A_u)\cup\{u\}.
```

This set is independent, $`A_u`$ is nonempty, and
$`|R_u|=|Q|-|A_u|+1\le|Q|`$. It directly covers $`p`$. Therefore it must
fail two-step coverage somewhere; otherwise it would contradict the choice
of $`p`$ (or the minimal size of $`Q`$). In exact terms,

```math
W_u=V(H)\setminus N_H^{\le2}[R_u]\ne\varnothing,
\qquad
W_u\subseteq N_H^{\le2}[A_u]
             \setminus N_H^{\le2}[Q\setminus A_u].
```

The inclusion follows because $`Q`$ covers every vertex, while no vertex
of $`W_u`$ is reached from a retained vertex. Thus every direct exchange
loses a vertex that depended on the removed portion of $`Q`$. Equality of
$`2|Q|`$ and the total vertex count does not make these witnesses distinct
for different $`u`$, does not bound $`|W_u|`$ by $`|A_u|-1`$, and does not
show that the witnesses can be repaired while preserving independence.
No Hall matching or disjoint-witness property is assumed.

The remaining concrete exchange obligation is to find a predecessor $`u`$
of $`p`$, or a coordinated set of replacements, whose lost two-step
coverage can be restored with no net increase in $`|Q|`$. The exact
single-sink identity explains why that obligation is substantial: solving
it on all tight source-free graphs removes a genuine possible source of
counterexamples to the original conjecture.

### Reproduction for this iteration

The earlier diagnostic output and coverage scope remain unchanged. A new
explicit `--tight-frontier` mode checks the single-sink identity, the
prescribed-vertex existence construction, and the stated exchange
obstruction on all loopless digraphs through four vertices. This is a
finite cross-check of the proofs above, not evidence extrapolated into the
unproved tight-frontier conclusion:

```sh
python3 research/small-quasi-kernel/induction_probe.py --tight-frontier
```
