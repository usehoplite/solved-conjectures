# Refutation of the Weighted Banks Set Half-Coverage Conjecture (and Conjecture $Q_{\mathrm{maxAcyc}} / Q_{\mathrm{maxKP}}$)

## Outcome

**Refuted.** The **Weighted Banks Set Half-Coverage Conjecture** is false.

Specifically, the 36-vertex tournament $T_{36}$ constructed by Brandt and Grundbacher (*Disjointness of the Bipartisan Set and the Banks Set*, [arXiv:2308.01881v3](https://arxiv.org/html/2308.01881v3), Section 3) satisfies:

- $\mathrm{val}_{\mathrm{LQK}}(\mathrm{Banks}(T_{36})) = \mathrm{val}(Q_{\mathrm{maxAcyc}}(T_{36})) = \mathrm{val}(Q_{\mathrm{maxKP}}(T_{36})) = \frac{4}{9} < \frac{1}{2}$.
- Under the probability weight $f = \frac{1}{9}\mathbf{1}_{\mathrm{Central}_9}$ supported on the 9 central vertices $\Delta^0 = V(T_{36}) \setminus \mathrm{Banks}(T_{36})$, **every** Banks winner $v \in \mathrm{Banks}(T_{36})$ covers strictly less than half the total weight:
  $$f(N^+_{T_{36}}[v]) = \frac{4}{9} < \frac{1}{2}.$$
- Blowing up each of the 9 central vertices of $T_{36}$ into a 2-vertex transitive tournament yields a 45-vertex tournament $T_{45}$ that refutes even **unweighted** (uniform-weight) Banks half-coverage: $|\mathrm{Banks}(T_{45})| = 27$, and every $v \in \mathrm{Banks}(T_{45})$ satisfies $|N^+_{T_{45}}[v]| = 22 < \frac{45}{2} = 22.5$.

Because $Q_{\mathrm{maxAcyc}}(T) = Q_{\mathrm{maxKP}}(T) = \{\{v\} : v \in \mathrm{Banks}(T)\}$ on every finite tournament $T$, $T_{36}$ immediately refutes the tournament specialization—and therefore the general digraph version—of Conjecture $Q_{\mathrm{maxAcyc}}$ / $Q_{\mathrm{maxKP}}$ (finding `sc_2b831b1ccf48aba8a59870753e4d4874d33e0730aa1da02f16027685ec7b083d`).

## Construction of $T_{36}$

Vertices are triples $(i, j, k)$ with $i \in \{0, 1, 2, 3\}$ and $j, k \in \{1, 2, 3\}$ (indices $j, k$ taken cyclically modulo $3$ in $\{1, 2, 3\}$):

- **Central layer** $\Delta^0 = \{(0, j, k) : j, k \in \{1, 2, 3\}\}$ (9 vertices).
- **Outer layers** $\Delta^1 \cup \Delta^2 \cup \Delta^3 = \{(i, j, k) : i \in \{1, 2, 3\},\; j, k \in \{1, 2, 3\}\}$ (27 vertices).

Arc orientation rules (from Brandt–Grundbacher, Section 3):

1. Within each 3-vertex triangle: $(i, j, k) \to (i, j, k+1)$.
2. Between rows within each layer: $(i, j, *) \to (i, j+1, *)$.
3. From central row to corresponding outer layer: $(0, j, *) \to (j, *, *)$.
4. Between central layer and preceding outer layer: $(0, j, k) \to (j-1, \ell, *)$ iff $k = \ell$ (otherwise reversed).
5. Between central layer and following outer layer: $(0, j, k) \to (j+1, *, \ell)$ iff $k = \ell$ (otherwise reversed).
6. Between adjacent outer layers: $(j, k, *) \to (j-1, *, \ell)$ iff $k = \ell - 1$ (otherwise reversed).

## Exact Verification and Game-Value Certificate

All claims are verified from scratch with zero external dependencies (Python standard library + exact `fractions.Fraction` arithmetic) in `scratch/sqk-lane-banks-tournament/verify_banks36.py`:

1. **Valid tournament:** $T_{36}$ has 36 vertices, no self-loops, and exactly one directed arc between every distinct pair of vertices.
2. **Exact Banks set:** Exhaustive exact DFS checking whether there exists a transitive subtournament $S' \subseteq N^+(v)$ dominating $N^-(v)$ (which holds iff $v$ is the unique source of some inclusion-maximal transitive subtournament) establishes:
   $$\mathrm{Banks}(T_{36}) = \Delta^1 \cup \Delta^2 \cup \Delta^3 \quad (|\mathrm{Banks}(T_{36})| = 27), \qquad V(T_{36}) \setminus \mathrm{Banks}(T_{36}) = \Delta^0 \quad (|\Delta^0| = 9).$$
   Moreover, $\mathrm{BP}(T_{36}) = \Delta^0$ (uniform $1/9$ on $\Delta^0$ beats every outer vertex with probability $5/9 > 1/2$ and ties internally at $4/9$), so $\mathrm{BP}(T_{36}) \cap \mathrm{Banks}(T_{36}) = \emptyset$.
3. **Upper bound $\mathrm{val}_{\mathrm{LQK}}(\mathrm{Banks}(T_{36})) \le 4/9$:** Every $v \in \mathrm{Banks}(T_{36})$ has exactly $4$ out-neighbors in $\Delta^0$ (and $13$ out-neighbors in $\mathrm{Banks}(T_{36})$). Setting $f = \frac{1}{9}\mathbf{1}_{\Delta^0}$ gives $f(V) = 1$ and
   $$\max_{v \in \mathrm{Banks}(T_{36})} f(N^+_{T_{36}}[v]) = \frac{4}{9} < \frac{1}{2}.$$
4. **Matching dual lower bound $\mathrm{val}_{\mathrm{LQK}}(\mathrm{Banks}(T_{36})) \ge 4/9$:** Setting $p = \frac{1}{27}\mathbf{1}_{\mathrm{Banks}(T_{36})}$ (which is also the unique bipartisan distribution $p_B$ of the regular 27-vertex subtournament $T_{36}[\mathrm{Banks}(T_{36})]$) gives:
   - for every $w \in \mathrm{Banks}(T_{36})$, $p(N^-[w]) = \frac{1 + 13}{27} = \frac{14}{27} > \frac{1}{2}$;
   - for every $w \in \Delta^0 = V \setminus \mathrm{Banks}(T_{36})$, $w$ beats $15$ of the $27$ Banks winners and is beaten by $12$, so $p(N^-[w]) = \frac{12}{27} = \frac{4}{9}$.
   Hence $\min_{w \in V} p(N^-[w]) = \frac{4}{9}$, certifying the exact minimax value $\mathrm{val}_{\mathrm{LQK}}(\mathrm{Banks}(T_{36})) = \frac{4}{9}$.
   This also directly answers the brief's bipartisan-distribution check: every $w \notin \mathrm{Banks}(T_{36})$ beats $\frac{15}{27} = \frac{5}{9} > \frac{1}{2}$ of $p_B$.
5. **Unweighted counterexample $T_{45}$:** Replacing each vertex of $\Delta^0$ by a 2-vertex transitive tournament (leaving $\mathrm{Banks}(T_{36})$ as singletons) produces a 45-vertex tournament $T_{45}$ with $\mathrm{Banks}(T_{45}) = \mathrm{Outer}_{27}$ (exhaustively verified) in which every $v \in \mathrm{Banks}(T_{45})$ has closed out-neighborhood size $|N^+_{T_{45}}[v]| = 1 + 13 + 2 \cdot 4 = 22 < \frac{45}{2} = 22.5$.

## Reproducing the Verification

```bash
python3 scratch/sqk-lane-banks-tournament/verify_banks36.py
```

Observed output:

```text
T_36: |V| = 36, |Banks(T_36)| = 27, |V \ Banks(T_36)| = 9
[PASS] Exact exhaustive check: Banks(T_36) = Outer_27, and Central_9 is completely disjoint from Banks(T_36).
  Outer -> Central out-degrees: min=4, max=4
  Outer -> Outer   out-degrees: min=13, max=13
  Central -> Central out-degrees: min=4, max=4
  With f = (1/9) * 1_{Central_9}: max_{v in Banks(T_36)} f(N^+[v]) = 4/9 (< 1/2!)
  Dual lower bound via uniform p on Banks(T_36): min_w p(N^-[w]) = 4/9
[PASS] EXACT game value: val_LQK(Banks(T_36)) = val(Q_maxAcyc(T_36)) = 4/9 = 4/9 < 1/2!

Unweighted T_45 (central 9 blown up x2): |V| = 45, |Banks(T_45)| = 27
  For EVERY v in Banks(T_45): |N^+[v]| in [22, 22], whereas n/2 = 45/2 = 22.5!
[PASS] UNWEIGHTED counterexample T_45 verified: every Banks winner has |N^+[v]| = 22 < 45/2!

ALL EXACT VERIFICATIONS PASSED.
```

## Scope and Workspace Status

- No Lean files or tracked repository files were modified.
- All artifacts live in `scratch/sqk-lane-banks-tournament/`:
  - `verify_banks36.py`
  - `REPORT.md`
- Since a finite verified counterexample settles the conjecture negatively, no further adversarial search or C++ LP solver is required for this lane.
