# Independent review: bonus priority and witness recombination

30 November 2026. **Accepted as support-only mechanism obstructions.** Neither
package proves or refutes SQK, universal weighted half-coverage, or the actual
mixed-rooted dual. This is a written mathematical audit with executable finite
certificates, not Lean verification or a literature-novelty assessment.

## Exact material reviewed

- `d1835e7c02051f32d329e9a903a071cdab331ee7`:
  `research/small-quasi-kernel/BONUS-RESTRICTION.md` and
  `research/small-quasi-kernel/bonus_restriction_certificate.py`.
- `a3fe5cb517314c7bcfb92669d26d7327f82edc62`:
  `research/small-quasi-kernel/WITNESS-RECOMBINATION.md` and
  `research/small-quasi-kernel/witness_recombination_probe.py`, including its
  imported `exchange_probe.py` at the same revision.

The reviewer did not author either package. Both exact revisions were fetched;
the notes and scripts were read from their Git objects rather than substituted
with moving branch tips. Root instructions were reread, with no nested research
instructions found; fetched main and research instructions agreed. Only this
review file is changed. Integration of the reviewed packages is the
coordinator's separate responsibility.

## Bonus restriction: accepted, including every optimal tie

In a tournament, outward kernel-perfection is equivalent to transitivity.
The three cyclically joined modules cannot all meet a transitive set. Conversely,
transitive subsets of any two modules combine transitively. Translation ensures
that a maximum internal transitive set exists through every prescribed root.
Thus the internal maxima 7, 6 and 5 determine the rooted optima exactly, not
merely upper bounds lacking rooted attainability.

Roots in A or B force maximum sets in A plus B, with unique source in A;
roots in C force A plus C, with unique source in C. This covers every optimal
set and every kernel, independently of ties within the modules. Unit positive
weights also ensure every such optimum is inclusion-maximal. Regularity makes
all sources in a given module have the same closed coverage. Subtracting the
already covered root gives restricted values 17, 17 and 22, hence total 826
against pair-weight total 903. The designated/bonus splits 12+5 and 11+11
are consistent with these totals.

Allowing other singleton completions covering the same designated set cannot
improve matters: an outside dominator could be adjoined as a new source,
contradicting maximality, while an inside dominator must be the unique source.
All independent nonempty sets in a tournament are singletons. Every vertex is
a king within its regular module and reaches the preceding module through the
next one, so all these singleton candidates are complete globally. Maximizing
without the designated-size restriction gives values 22, 24 and 24, total
1006. The own-root selector satisfies every reciprocal pair. The graph is
strongly connected and has a singleton SQK.

The Banks-winner assertion also holds: translation of an internally maximal
transitive set supplies every internal source, and joining it to an internally
maximal set in the next module yields a globally maximal transitive set.
This observation does not salvage the size-first restriction.

The only non-symbolic size input is Paley19's transitive maximum five. The
source-deletion checker correctly tests transitivity and exhausts all 27,132
six-subsets; the displayed five-set passes. Carousel upper bounds follow from
the source's outdegree, with consecutive sets attaining them. No exhaustive
43-vertex subset enumeration is claimed or needed.

## Witness recombination: accepted for all stated parameters

The realization theorem assumes nonempty clauses with both signs and disjoint
sign supports, and at least one clause after tautologies are removed. Under
these hypotheses every vertex reaches the hub, and the hub reaches every
vertex, including each clause through a specified intermediate. There are no
additional arcs among endpoints beyond their paired digons. Hence the claimed
cross-adjacency components and independence of all hybrids are exact.

The only two-step endpoint witnesses for a clause are its specified endpoints:
the final arc comes from an intermediate, whose only incoming endpoint is its
own. A partner endpoint requires three steps, and the hub introduces no
shortcut. All non-clause vertices are covered within two steps by every hybrid.
This proves completeness precisely for satisfying assignments, uniformly over
all permitted formulas, rather than extrapolating from the finite fixtures.

For endpoint weights, feasible hybrids cover the entire positive weight and
are genuine global maximizers. The hub is adjacent to every other vertex, but
its singleton cannot two-reach a clause; the nonempty-clause hypothesis is
essential here. Without the hub, one-step coverage of an endpoint pair forces
selection of one endpoint in that pair. Independence forbids both. Therefore
all global maximizers have at least one selected vertex per variable, and
exactly the feasible hybrids attain the minimum cardinality. Extra selected
intermediates or clauses cannot produce a smaller optimum.

The two-clause fixture excludes exactly 100 and 011. Its stated intersection,
union and majority failures are correct. Implication families are closed under
intersection and union; 2-CNF families are majority-closed, and existential
projection preserves majority closure. The latter follows by taking three
satisfying auxiliary witnesses and their coordinatewise majority. Thus the
claimed exact-representation obstructions hold, including with auxiliary
variables. Cyclic locks give only the two constant assignments for every cycle
length at least two. The displayed length-one cycle is tautological and outside
the nonempty-clause hypothesis; no conclusion here needs that case.

One-step hybrid coverage is exactly all endpoints plus the chosen intermediates,
so the affine objective formula is correct. With clause-only weights it is zero,
whereas the independent set of all intermediates is complete and covers every
clause directly. These are different weight assignments: the clause-only
example does not have the endpoint-weight global-optimality property. Neither
example supplies a below-half global optimum. The theorem excludes an exact
generic implication/SCC encoding, not carefully chosen pairs, higher-order
methods, or arguments using an additional global coverage deficit.

## Reproducible checks and verification boundary

The exact scripts were exported using `git show` into a temporary directory;
`exchange_probe.py` was exported from the witness revision into that same
directory. Running the following names there reproduces the checks without
checking out either author's branch:

```sh
python3 bonus_restriction_certificate.py
python3 witness_recombination_probe.py
```

Both passed. The first reported 27,132 rejected Paley19 six-sets, restricted
826 versus 903, actual 1006, and the reciprocal selector. The second reported
6/8 feasible hybrids for the 15-vertex fixture, 2/4, 2/8 and 2/32 for cyclic
locks, 11/16 for the higher-arity fixture, and exactly six minimum-size global
endpoint-weight maximizers. Its set-based reference reachability and
independence implementation was inspected as well as executed. The size-at-most-
three enumeration certifies the fixture's minimum-size optima; the general
minimum-size claim rests on the endpoint-predecessor argument above.

Repository documentation checks are run for this review with Python 3.12,
`markdown-it-py==4.2.0`, and the existing temporary Pandoc environment:

```sh
python3 scripts/check_lean_docs.py
python3 scripts/check_github_math.py --changed-since origin/main
```

Both documentation checks passed: the Markdown check covered 1,323 files and
the GitHub rendering check covered three changed Markdown files.

No mathematical defect requiring a source change was found. Acceptance is
limited to these exact mechanism barriers and the stated finite certificates;
the general conjectures and actual dual remain unresolved.
