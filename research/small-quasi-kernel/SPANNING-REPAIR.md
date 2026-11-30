# Spanning-subgraph route: obstruction to size-preserving arc repair

Research checkpoint, 30 November 2026. **The Small Quasi-kernel conjecture is not
proved here.** Reachability is outward from the independent set; source-free
means positive indegree. Opposite arcs are allowed, but loops are not.

## A faithful sparse witness

Let $D$ be source-free and let $Q$ be a quasi-kernel. There is a spanning
subdigraph $H$ with indegree exactly one at every vertex in which $Q$ is still a
quasi-kernel. Put $A=N_D^+(Q)$ and $B=V(D)\setminus(Q\cup A)$, and select one
incoming arc at each vertex:

- At a vertex of $Q$, select any incoming arc, using source-freeness.
- At a vertex of $A$, select an incoming arc from $Q$.
- At a vertex of $B$, select an incoming arc from $A$ on a two-step path from $Q$.

These choices exist: a vertex of $B$ cannot be reached in zero or one step, and
the intermediate vertex on a two-step path belongs to $A$. The chosen incoming
arc at each intermediate vertex still comes from some member of $Q$. Thus the
selected arcs retain two-step reachability of $B$, even if they change the
original starting vertex. Independence is inherited from $D$.

Conversely, if a quasi-kernel of a spanning subdigraph is independent in $D$, it
is a quasi-kernel of $D$. Independence in the **full** graph cannot be dropped.
This characterization does not supply a small $Q$ and is not a proof of the
conjecture.

## One added arc can cause an arbitrarily large increase

For an integer $m\ge1$, take vertices $a,b,c$ and pairs $x_i,y_i$ for
$1\le i\le m$. Define $H_m$ by exactly these arcs:

```math
b\to c,\qquad c\to b,\qquad b\to a,\qquad
a\to x_i,\qquad x_i\to y_i.
```

Every vertex has indegree one. Add just the arc $c\to a$ to obtain $D_m$.
Both graphs are source-free, have $2m+3$ vertices, and satisfy

```math
\gamma_2(H_m)=2,\qquad
\gamma_2(D_m)=m+1=\left\lfloor\frac{2m+3}{2}\right\rfloor,
```

where $\gamma_2$ is the minimum quasi-kernel cardinality.

**Proof for $H_m$.** The set $`\{a,c\}`$ is independent and reaches every vertex
in at most two steps. Any quasi-kernel must meet $`\{b,c\}`$, because vertices
outside this pair cannot reach either member. Neither singleton works: from
$b$ to any $y_i$ takes three steps, and from $c$ takes four. Hence the minimum
is exactly two.

**Proof for $D_m$.** Every quasi-kernel contains $b$ or $c$, and cannot contain
both because they are adjacent. Both now point to $a$, so independence excludes
$a$. Reaching $y_i$ in at most two steps then requires $x_i$ or $y_i$ in the
quasi-kernel: the only other possible starting vertex is $a$, which is excluded.
This forces at least one vertex from each of the $m$ branches and one from the
pair. Conversely, choosing $b$ and all $x_i$ gives a quasi-kernel of size $m+1$.

Thus even a single arc can invalidate the minimum-size choice and force an
unbounded additive increase, right up to the conjectured bound. A proof cannot
restore missing arcs while assuming that the quasi-kernel's current size never
increases. The family is **not** a counterexample to the conjecture, and no
novelty claim is made for this elementary obstruction.

The companion [exact diagnostic](functional_arc_obstruction.py) enumerates
subsets for $1\le m\le5$ and checks both minima. These finite computations
support the displayed family but do not replace its all-parameter proof or
verify the conjecture in general.

## Remaining obstacle

A spanning-subgraph proof would need a global choice of incoming arcs, together
with independence in the full graph and the half-order bound, or a repair
argument that explicitly budgets potentially large increases. No such argument
has been established. Preserving two disjoint quasi-kernels is also not a valid
universal substitute: that stronger assertion is known false; see the
[introduction of Langlois–Meunier–Rizzi–Vialette](https://arxiv.org/abs/2107.03793)
and its reference to Gutin–Koh–Tay–Yeo's counterexample. That paper uses inward
reachability and sink-free graphs; reversing every arc gives our convention.
