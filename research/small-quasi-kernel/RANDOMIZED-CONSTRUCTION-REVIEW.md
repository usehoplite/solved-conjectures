# Independent review: the adaptive CL output family

Reviewed 30 November 2026. **Accepted as support only; no mathematical or
certificate defect found. Full SQK and weighted half-coverage remain unproved.**

## Source match and scope

This review concerns exactly commit
`266a2568cda668b77dc88f4a62892eed499fe998` on `hoplite/delphoi-f17c066a`,
which adds `RANDOMIZED-CONSTRUCTION.md` and
`randomized_construction_certificate.py` in this research directory.
The exact committed sources were read after fetching that branch. The root
instructions match the review branch, and no nested instructions apply.
Only this new review file is changed. No Lean gate, generic screen, priority
search, or full-repository build is claimed here.

## Characterization and completeness

The statement concerns finite loopless digraphs, allowing digons, and the
unrestricted single-pivot CL recursion with its specified rejection rule.
For a completed run, the pivots form an outward-dominating set: every vertex
was either a pivot or deleted by one. No earlier pivot points to a later
pivot, so the induced pivot graph is acyclic. On unwinding, rejection means
an already retained later pivot points into the rejected pivot. Acceptance
introduces no arc in either direction between retained vertices. Thus the
output is independent and outward-dominates the pivot set.

Conversely, in a finite DAG every source is forced into any outward kernel;
its out-neighbors are forced out. Repeating this on the remaining induced
DAG proves both existence and uniqueness, including the empty DAG. Given an
acyclic outward-dominating set P, reverse topological pivot order leaves every
later member of P available. Domination ensures the residual is empty after
these pivots. The forward argument and kernel uniqueness then force precisely
the specified outward kernel Q. This proves both directions, not merely that
some acyclic certificates can generate outputs.

The equivalent containment formulation also requires independence of Q.
Together, Q contained in P and P contained in the closed out-neighborhood of Q
say exactly that Q is an outward kernel of the induced graph on P. Separately,
one-step domination from Q to P and from P to the entire graph concatenates
to outward reachability within two arcs. Independence alone is not used as a
substitute for completeness. The empty graph satisfies the characterization
with both sets empty.

Fixing the randomness in an adaptive policy gives one of these finite pivot
sequences. Conversely every such sequence is an admissible deterministic
policy. Therefore optimizing expected fixed weighted coverage equals the
maximum over outputs, without an efficiency claim or a coverage lower bound.

## Forced sources are a genuine restriction

Current sources are independent and cannot be rejected by a residual vertex.
Their forced batch removal is simulated by taking them as successive single
pivots; none deletes another, and their combined removed set is unchanged.
This proves containment of source-aware outputs in unrestricted outputs.
For the directed path s to t to l, the pivot order t then s returns just s,
whereas forced source processing returns s and l. Both are independent and
complete, so containment can be strict. The source-aware converse is rightly
not asserted by the acyclic-certificate theorem.

## All-parameter obstruction family

For every integer r at least one and every regular tournament T of order
2r+1, the stated q/t/z gadget is loopless and strongly connected: vertices
of T reach t, t reaches q and z, z reaches q, and q reaches every vertex of T.
The singleton q is independent and complete, reaching z via t, and covers
all 2r+1 units of positive weight.

A certificate for singleton q would lie in its closed out-neighborhood,
which excludes z. To dominate z it must therefore contain t, its sole
predecessor. Together q and t induce a digon, contradicting acyclicity.
Moreover q is adjacent to every other vertex, so no independent output can
contain q together with another vertex. Thus every algorithmic output omits q.

Only q outside T points into T. An independent set omitting q contains at
most one tournament vertex and consequently covers at most r+1 units of
weight. This is strictly less than 2r+1 because r is positive. Hence singleton
q is the unique maximum-weight complete quasi-kernel, and also cannot be
coverage-dominated by a different complete quasi-kernel.

The bound r+1 is attained in both algorithmic variants by initially pivoting
t. The graph initially has no sources, so that pivot is legal even with source
preprocessing. Its removal leaves exactly T. Recursion returns a complete
quasi-kernel of the nonempty tournament, necessarily a singleton; its vertex
points into t and rejects t on unwinding. Regularity makes its coverage
exactly r+1. Thus the optimum over every adaptive policy is precisely r+1
for either variant, and the ratio to total positive weight tends to one half
from above. This rules out a universal factor strictly greater than one half
for these families, not the half-coverage target itself.

## Exact certificate inspection and reproduction

The exact committed script was extracted without modifications and executed
with Python 3. Its SHA-256 is
`2938c042de1a4a6361bc039d45122d277f4eda9c99e77c6c76164dd07fa2a4c5`.
It exited zero, reporting:

```text
r=1: 6 vertices, CL=7, source-aware=7; best coverage 2/3
r=2: 8 vertices, CL=11, source-aware=11; best coverage 3/5
r=3: 10 vertices, CL=15, source-aware=15; best coverage 4/7
PASS: full CL/certificate equality on fixtures; source preprocessing is a strict subfamily
```

These are exhaustive output-family computations on the stated fixtures, not
merely evaluations of the formula. The residual dynamic program explores every
current pivot and every recursive output, implements the rejection rule, and
memoizes only the induced residual vertex set. Its source branch computes
incoming arcs from remaining vertices and masks back to that set, then forces
exactly its sources. The independent certificate enumeration visits every
subset P, tests closed outward domination, and tests acyclicity by repeatedly
removing only sources before separately constructing the DAG kernel. This
separate test correctly prevents kernel deletion from hiding a cycle.

The complete-quasi-kernel enumeration visits every vertex subset and checks
independence and two-step coverage separately. Each computed output family is
checked against that enumeration; all certificates are checked for equality
with the unrestricted family. The script also checks strong connectivity,
uniqueness of the full-weight optimum, exclusion of q from every output, and
both exact maxima. The path fixture checks the strict-subfamily distinction.
These finite tests supplement the all-parameter proof; they do not establish
its generality by enumeration, nor claim that the two families coincide on
all graphs just because their fixture counts coincide.

## Verdict and remaining obligation

The characterization, strict-subfamily example, unique inaccessible optimum,
and exact r+1 bound for both variants are accepted at the stated scope.
The certificate is source-matched and its fixed checks pass. Whether every
source-free weighted digraph has an attainable output covering half its total
weight remains unanswered. No general dual contradiction, weighted theorem,
Lean verification, literature novelty, or SQK resolution follows from this
checkpoint.
