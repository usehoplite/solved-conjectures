# Tight equality is at least as hard as the full size conjecture

**Bounded structural iteration, 30 November 2026. No full solution, equality
classification, or Lean verification is claimed.** This note investigates
only the proposed implication

```math
D\text{ source-free},\quad |V(D)|=2m,\quad\gamma(D)=m
\quad\Longrightarrow\quad\alpha(D)=m,
```

where quasi-kernels reach vertices in at most two **outgoing** arcs,
$`\gamma`$ is their minimum size, and $`\alpha`$ is the independence
number. Graphs are finite and loopless; opposite arcs are allowed. The
empty graph satisfies the implication. The
[previous structural note](STRUCTURAL-INDUCTION.md) proves that this
implication would yield tight frontier via prescribed-vertex quasi-kernel
existence. The present reduction shows a substantially stronger consequence:
**the equality implication would imply the entire Small Quasi-kernel
conjecture**, not merely eliminate sinks in a minimal counterexample.

## 1. Exact leaf padding

Let $`D`$ be any nonempty source-free digraph, let $`Q`$ be a minimum
quasi-kernel of size $`g`$, and choose $`p\in Q`$. For an integer $`t\ge0`$,
form $`D(p,t)`$ by adding $`t`$ new private sinks with sole predecessor
$`p`$. Then

```math
|V(D(p,t))|=|V(D)|+t,\qquad
\gamma(D(p,t))=g,\qquad
\alpha(D(p,t))\ge g-1+t.
```

**Proof.** All original indegrees remain positive, and each added sink has
indegree one. The set $`Q`$ is still independent and covers every new sink
directly, proving the upper bound on $`\gamma`$. Any quasi-kernel of the
extended graph restricts to a quasi-kernel of $`D`$: new sinks have no
outgoing arcs and cannot lie internally on a path to an original vertex.
The restriction has size at least $`g`$, proving the lower bound. Finally,
$`Q\setminus\{p\}`$ together with all new sinks is independent and has
size $`g-1+t`$.

The assertion requires selecting $`p`$ in a minimum quasi-kernel; it is not
an assertion that arbitrary pendant-sink additions preserve the minimum.
It involves neither source-free induction on a residual with sources nor
an assumption about weighted half-coverage.

## 2. From any SQK counterexample to an equality counterexample

Suppose a source-free digraph $`D`$ has $`n`$ vertices and minimum
quasi-kernel size $`g>n/2`$. Take the disjoint union $`J`$ of two copies of
$`D`$. Quasi-kernel minima add over anticomplete components: restriction to
each component is necessary, and the union of two minimum quasi-kernels
is sufficient. Thus $`J`$ has order $`2n`$ and minimum $`2g`$.

Choose $`p`$ in a minimum quasi-kernel of $`J`$ and attach

```math
t=4g-2n\ge2
```

private sink leaves there. By the padding lemma the resulting source-free
loopless graph $`H`$ satisfies

```math
|V(H)|=2n+t=4g,\qquad
\gamma(H)=2g=|V(H)|/2,
\qquad
\alpha(H)\ge2g-1+t>2g.
```

This is a counterexample to the proposed equality implication. Consequently
that implication, if proved for all source-free digraphs, proves SQK by
contraposition.

Doubling is important: a single original counterexample may have
$`2g-n=1`$, when adding just that one leaf only guarantees an independent
set of size $`g`$, not one larger than $`g`$. Two copies make the padding
at least two. The construction allows disconnected graphs, as does the
original conjecture; it proves no connected or strongly connected version
of the equality implication.

This reduction is one-way. An equality counterexample with
$`\alpha(H)>|V(H)|/2`$ need not be an SQK counterexample and need not
violate tight frontier. No converse is claimed. The construction also
assumes a genuine counterexample as input: the arithmetic does not supply
one. It is a barrier to treating the equality implication as a simple
preliminary lemma, not a proof or disproof of either statement.

## 3. A theorem-motivated family has unavoidable strict slack

The natural high-independence candidates are regular tournaments with
private sink bundles, including the Paley obstruction used in the earlier
note. Allow arbitrary, unequal bundle sizes here.

Let $`T`$ be a regular tournament on $`2r+1`$ vertices, with $`r\ge1`$,
and attach $`k_v\ge0`$ private sink leaves to each core vertex $`v`$.
Write $`W=\sum_v k_v`$. Every core vertex reaches the whole tournament in
two steps. To see this, if $`u\to v`$ and there were no path
$`v\to w\to u`$, then $`u`$ would beat $`v`$ and all $`r`$ out-neighbors
of $`v`$, contradicting its out-degree $`r`$.

Every global quasi-kernel contains exactly one core vertex $`v`$: at least
one is needed to reach the core, and at most one is independent in a
tournament. It must contain every leaf attached to a core in-neighbor of
$`v`$, because those leaves cannot be reached from $`v`$ in two steps.
Selecting exactly those forced leaves and $`v`$ suffices. Therefore

```math
\gamma=\min_{v\in V(T)}
       \left(1+\sum_{u\to v}k_u\right).
```

Each weight occurs in exactly $`r`$ of these $`2r+1`$ costs. Averaging gives

```math
\gamma\le 1+\frac{rW}{2r+1},
\qquad
|V(D)|-2\gamma
\ge 2r-1+\frac{W}{2r+1}>0.
```

Thus **no unequal sink multiplicities on any regular tournament produce
exact half-size equality**, although their independence numbers can be
large and their quasi-kernel ratios can approach one half. This disposes
of a broad specific candidate mechanism without a generic random screen.
It cannot be generalized by simply averaging over vertices of an arbitrary
core: those vertices need not themselves be quasi-kernels, and their
closed-neighborhood frequencies need not be regular.

## 4. Source context and the genuinely remaining gap

The primary [Erdős–Győri–Mezei–Salia–Tyomkyn survey,
arXiv:2307.04112v3](https://arxiv.org/html/2307.04112v3) states that disjoint
unions of directed two-cycles and cyclically oriented four-cycles are the
only **known** source-free examples having no quasi-kernel smaller than
half their vertices. This is not a classification theorem. These examples
have $`\alpha=\gamma=|V|/2`$. Its Example 17 supplies the regular-tournament
pendant construction approaching half; the strict-slack calculation above
extends the bookkeeping to unequal leaf multiplicities. These are
supporting deductions, not claims of a newly resolved published problem.
The current [Spiro paper, arXiv:2611.22881v1](https://arxiv.org/html/2611.22881v1)
still states the full SQK target as a conjecture.

For completeness, the first diagnostic pass examined cycles of lengths
2 through 5 with zero through three private sinks at each vertex, retaining
even orders at most 12. It found no equality counterexample. A second
structured pass found 9 tight graphs among the labeled indegree-one graphs
on 4 vertices and 105 on 6 vertices, none with independence number exceeding
half. These are observations only; no general equality conclusion uses
them, and they are not expanded into another search campaign.

The positive case $`\alpha=\gamma`$ from the previous note is valid, but
extending it to all tight source-free graphs requires an argument powerful
enough to defeat the padding reduction in Section 2. The actual remaining
obligation is to show that a source-free graph with an independent set
larger than half **cannot have minimum quasi-kernel size exactly half**.
Neither a large independent set alone, the no-slack cardinality equation,
nor the pendant-family average supplies a globally independent, two-step
covering replacement. No such exchange or classification has been proved
in this iteration. Tight frontier itself remains the narrower live target;
its failure would already imply a full SQK counterexample by the previous
one-sink identity, but proving it does not automatically settle sinkless
minimal counterexamples.

## Reproduction and verification scope

Run the [exact certificate script](tight_equality_probe.py):

```sh
python3 research/small-quasi-kernel/tight_equality_probe.py
```

It checks minimum-preserving leaf padding against independently enumerated
quasi-kernels, the disjoint-double minimum, and the explicit independent-set
witness. It also checks the reduction arithmetic on hypothetical integer
parameters, without asserting a graph realizes them, and compares exact
minima against the regular-tournament bundle formula. These checks support
the written universal arguments; they do not prove either open implication.
