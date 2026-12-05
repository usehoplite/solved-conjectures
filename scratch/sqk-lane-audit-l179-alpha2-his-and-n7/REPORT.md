# SQK Lane 183 Report — Independent Audit of Lane 179, Strict Heavy-IS-Free $\alpha \le 2$ Refutations, and Exhaustive $n = 7$ Oriented SC Certification

**Directory:** `scratch/sqk-lane-audit-l179-alpha2-his-and-n7/`  
**Tracked repo / Lean modifications:** None (`git status --short` shows only `?? scratch/`).  
**Verification script:** `verify_all.py` (3/3 exact integer / `fractions.Fraction` suites, exits 0).

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 179 (`sc_aebc43836fff6d432d9a2744b9fc98140d1f06406a00098d8e3172efe0eab93b`):**
   - **Theorem 2.1 (Exact Gadget Equivalence $H^*, H^{\mathrm{ori}}$):** **100% AIRTIGHT.** Independently re-proved from first principles and verified on 60 diverse digraphs ($n = 0 \dots 5$, digons, sinks, $B_0 = \emptyset$, disconnected) in exact `Fraction` arithmetic.
   - **Theorem 2.2 (General Non-Module Sink-SCC Reduction & Sharp Boundary):** **AIRTIGHT for $\mathrm{StrongSim}$ (and sink-free $\mathrm{WSQK}$), with one genuine precision catch for bare vertex-minimal $\mathrm{WSQK}$ at $|C| = 1$ (sinks):** per-digraph $\mathrm{WSQK}(D - z) \not\Rightarrow \mathrm{WSQK}(D)$ and $|V((D - z)^+)| = 2n - 2 > n$, so eliminating $|C| = 1$ in a vertex-minimal counterexample requires working with $\mathrm{StrongSim}$ (which is universally equivalent to $\mathrm{WSQK}$ via $D^+$) or restricting Theorem 2.2 to sink-free digraphs. All $|C| \ge 2$ steps and the sharp $\{x, y\} \to m$ (general) / $C_3 \to m$ (oriented) boundaries are 100% airtight.
   - **Theorem 2.3 & Corollary 2.4 (Unconditional $\mathrm{StrongWCSC}$ / 2-Disjoint $\mathrm{WCSC}$ & Non-Module Composition):** **100% AIRTIGHT.** Includes a crisp 3-line proof of 2-OKP $\mathrm{StrongWCSC}$ via $H^*$ preserving 2-OKP ($V_1' = V_1 \cup \{x\}$, $V_2' = V_2 \cup \{y, m\}$) plus Lane 171 Lem 3.B and Thm 2.1.
   - **Target 3 of Lane 179 (Thms 3.A–3.C & Unconstrained $B(I^*)_{\mathrm{hit}}$ Refutation):** **100% AIRTIGHT.** Re-proved Universal Singleton Lift Obstruction, Corollary 3.B ($w(Q) < W/4$, $w(N^-_{\mathrm{only}}(b)) < W/2$, $R_b \cap N^+[I^*] \ne \emptyset$ for all $b \in B(I^*)$), and Heavy-IS-free Farkas dual ($\theta^*(T_5) = 3/5$, $\theta^*(P_7) = 4/7$).

2. **Target 2 — Decisive Refutation of Heavy-IS-Free $B(I^*)_{\mathrm{hit}} \ge W/2$ & $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}}) \ge W/2$ for $\alpha(D) \le 2$:**
   - Despite the sharp $0 \to 1/2$ jump on $n = 7, 8$ in Lane 179, **BOTH** $B(I^*)_{\mathrm{hit}} \ge W/2$ **AND** $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}}) \ge W/2$ **FAIL** at $n = 10$ even under **strongly connected + $\alpha(D) = 2$ + strictly positive $w > 0$ + STRICT Heavy-IS-free ($w(S) < w(N^+(S))$ for ALL independent sets $S$ of size $1, 2$) + unique lex-max $I^*$**:
     - **`W10_HIS_Bhit`:** exact `B(I*)_hit = 2509/10000 < 1/2` (exact Heavy-IS-free LP infimum $= \mathbf{1/4}$; unconstrained LP $= 0$).
     - **`W10_HIS_PhiBhit`:** exact `Phi_1QK = 4447/10000 < 1/2` and `B(I*)_hit = 4449/10000 < 1/2`, so **`max(Phi_1QK, B(I*)_hit) = 4449/10000 < 1/2`** (exact Heavy-IS-free LP infimum $= \mathbf{4/9}$).
   - **Impact:** Permanently closes the entire $B(I^*)$-based + 1-QK subfamily approach to $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$. Any universal proof MUST use non-$B(I^*)$ 2-QKs (e.g., hitting $I^*$ or extending a 1-QK) or the full Heavy-IS-free Farkas dual $\theta^*(D) \ge 1/2$.
   - Across **393,942** combined SC + Heavy-IS-free $\alpha \le 2$ LP-evaluated graphs ($n = 6 \dots 11$), Plain $\mathrm{WLQK}$ (all QKs) had **0 violations** below $1/2$ (observed minimum `7/12` weak HIS, `3/5` strict HIS on $n = 7 \dots 11$; $4/7$ on $P_7$). Full $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$ remains **OPEN**.

3. **Target 3 — Exhaustive Certification of ALL $n = 7$ Oriented Strongly Connected Digraphs (`JointStrongSim` & Strong $P(D)$):**
   - **Theorem 3.1 (Exhaustive $n = 7$ Oriented SC Classification):** Across ALL **4,412,129** generated $n = 7$ oriented strongly connected digraphs (unrestricted degrees; extending all **20,898** isolate-free 6-vertex oriented isomorphism classes, matching OEIS A001174: $2, 7, 42, 582, 21480 - 582 = 20898$):
     - **Paley $P_7$ is the UNIQUE non-Strong-$P$ oriented strongly connected digraph on $n = 7$** (both unrestricted and for $\Delta^- \le 3$, and among all 456 tournaments / 353 SC tournaments and all $2^{21}$ spanning subdigraphs of $P_7$).
     - **100% of ALL $n = 7$ oriented strongly connected digraphs satisfy $\mathrm{JointStrongSim}(D)$** (4,412,128/4,412,129 via Strong $P(D)$; $P_7$ via exact `Fraction` uniform $\frac{1}{7}$ over its 7 singleton QKs: $\Pr[v \in Q] = 1/7 \le 1/2$, $\Pr[v \in N^+[Q]] = 4/7 \ge 1/2$).
   - **Corollary 3.2 (Arbitrary Non-Module SCC-DAG Closure for Oriented $|C| \le 7$):** Combined with Lane 177 Cor 2.3 and Lane 180, **EVERY finite loopless source-free digraph whose every non-trivial SCC ($|C| \ge 2$) is an oriented digraph of order $\le 7$** (or any digraph of order $\le 5$, semicomplete, bipartite, $\Delta^- \le 2$, $\Delta^+ \le 2$, or 2-acyclic) — with arbitrary non-module cross-SCC arcs and arbitrary multi-layer sink DAGs — unconditionally satisfies **$\mathrm{JointStrongSim}(D)$** (hence $\mathrm{StrongSim}$, $\mathrm{WSQK}$, Plain $\mathrm{WLQK} \ge 1/2$, and Full Integral SQK).

---

## Target 1: Independent Audit of Lane 179 (`sc_aebc43836fff6d432d9a2744b9fc98140d1f06406a00098d8e3172efe0eab93b`)

All proofs below were independently re-derived from first principles (other lanes' `scratch/` directories live in isolated workspaces).

### 1.1 Theorem 2.1 (Exact Gadget Equivalence $H^*, H^{\mathrm{ori}}$) — **AIRTIGHT**

Let $H$ be any finite loopless digraph with source set $B_0(H) = \{v \in V(H) : d^-_H(v) = 0\}$, and let $\mathcal{T}(H)$ be the family of independent sets $T \subseteq V(H)$ that 2-reach $V(H) \setminus B_0(H)$ in $H$.
- $\mathrm{WCSC}(H)$: $\exists \nu \in \Delta(\mathcal{T}(H))$ with $\Pr_{T \sim \nu}[v \in T] \le 1/2$ for all $v \in V(H)$.
- $\mathrm{StrongWCSC}(H)$: $\exists \nu \in \Delta(\mathcal{T}(H))$ with $\Pr_{T \sim \nu}[v \in T] \le 1/2$ and $\Pr_{T \sim \nu}[v \in N^+_H[T]] \ge 1/2$ for all $v \in V(H)$ (forcing $\Pr[b \in T] = 1/2$ for every $b \in B_0(H)$).

**Construction & Proof:**
- **3-vertex digon gadget $H^*$:** Add $\{x, y, m\}$ with arcs $x \leftrightarrow y$, $x \to m$, $y \to m$, and $m \to b$ for all $b \in B_0(H)$ (no arcs from $H$ to $\{x, y, m\}$). $H^*$ is source-free of order $|V(H)| + 3$ (even if $B_0(H) = \emptyset$ or $V(H) = \emptyset$). Any $Q \in \mathcal{QK}(H^*)$ must intersect $\{x, y\}$ (no incoming arcs from outside) in exactly one vertex (since $x \leftrightarrow y$), which forbids $m \in Q$, 1-reaches $m$, 2-reaches $B_0(H)$, and reaches no vertex of $V(H) \setminus B_0(H)$ in $\le 2$ steps. Hence $\mathcal{QK}(H^*) = \{T \cup \{x\}, T \cup \{y\} : T \in \mathcal{T}(H)\}$ (exact 2-to-1 bijection).
  - $(\Rightarrow)$ Given $\nu \in \Delta(\mathcal{T}(H))$, pair $T \sim \nu$ with a uniform independent choice of $x$ or $y$. Then $\Pr[x \in Q] = \Pr[y \in Q] = 1/2$, $\Pr[m \in Q] = 0$, $\Pr[x, y, m \in N^+_{H^*}[Q]] = 1 \ge 1/2$, and for every $v \in V(H)$, $v \in Q \iff v \in T$ and $v \in N^+_{H^*}[Q] \iff v \in N^+_H[T]$ (since $m \notin Q$ and $x, y$ have no arcs to $V(H)$).
  - $(\Leftarrow)$ Push forward any $\mu \in \Delta(\mathcal{QK}(H^*))$ via $Q \mapsto Q \cap V(H) \in \mathcal{T}(H)$; all marginals on $V(H)$ are preserved identically.
- **4-vertex oriented gadget $H^{\mathrm{ori}}$:** Replace $\{x, y\}$ with a directed 3-cycle $C_3 = (x_0 \to x_1 \to x_2 \to x_0)$ with $x_i \to m$ and $m \to B_0(H)$. Oriented whenever $H$ is oriented, source-free of order $|V(H)| + 4$, exact 3-to-1 bijection $\mathcal{QK}(H^{\mathrm{ori}}) = \{T \cup \{x_i\} : T \in \mathcal{T}(H), i \in \{0, 1, 2\}\}$. Uniform $i \in \{0, 1, 2\}$ gives $\Pr[x_j \in Q] = 1/3 \le 1/2$, $\Pr[x_j \in N^+[Q]] = 2/3 \ge 1/2$, $\Pr[m \in Q] = 0$, $\Pr[m \in N^+[Q]] = 1$.

Thus $\mathrm{WCSC}(H) \iff \mathrm{WSQK}(H^*) \iff \mathrm{WSQK}(H^{\mathrm{ori}})$ and $\mathrm{StrongWCSC}(H) \iff \mathrm{StrongSim}(H^*) \iff \mathrm{StrongSim}(H^{\mathrm{ori}})$. Verified in `verify_all.py` Suite 1.1 on 60 digraphs (exact QK bijections + exact `Fraction` LP).

### 1.2 Theorem 2.2 (General Non-Module Sink-SCC Reduction & Sharp Boundary) — **AIRTIGHT for $\mathrm{StrongSim}$ (Precision Catch for Bare $\mathrm{WSQK}$ at $|C| = 1$)**

Let $D$ be a vertex-minimal counterexample to $\mathrm{StrongSim}$ (or to sink-free $\mathrm{WSQK}$), and suppose $D$ is not strongly connected. Disjoint union preserves $\mathrm{StrongSim}$ and $\mathrm{WSQK}$, so $D$ is weakly connected and has a proper sink SCC $C$.
- **Case $|C| = 1$ ($C = \{z\}$ is a sink):** For $\mathrm{StrongSim}$, Universal Sink-Deletion Preservation (Lane 174 Thm 3.1 / Lane 176 Thm 2.1) yields $\mathrm{StrongSim}(D - z) \implies \mathrm{StrongSim}(D)$, contradiction.
  - **Audit Precision Catch:** For bare $\mathrm{WSQK}$, per-digraph $\mathrm{WSQK}(D - z) \not\Rightarrow \mathrm{WSQK}(D)$ (as Lane 179 itself noted in its audit of Lane 174 Thm 3.1), and $|V((D - z)^+)| = 2(n - 1) > n$, so $|V(D - z)| < |V(D)|$ alone does **not** eliminate a sink in a vertex-minimal counterexample to $\mathrm{WSQK}$. (Universally, Universal $\mathrm{WSQK} \iff$ Universal $\mathrm{StrongSim}$ via $D^+$, so the universal reduction still holds via $\mathrm{StrongSim}$; the vertex-minimal statement should specify $\mathrm{StrongSim}$ or sink-free $\mathrm{WSQK}$.)
- **Case $|C| \ge 2$:** $D - C$ is source-free and smaller than $D$, so it has a $\mathrm{StrongSim}$ (resp. $\mathrm{WSQK}$) distribution $\mu_1$. For each $Q_1 \in \mathrm{supp}(\mu_1)$, let $A = N^+_D(Q_1) \cap C$ and $H = D[C \setminus A]$. Because $C$ is strongly connected with $|C| \ge 2$, every $b \in B_0(H)$ has an in-neighbor in $C$, which must lie in $A$, so $Q_1$ 2-reaches $B_0(H)$.
  - If $A = \emptyset$, $H = D[C]$ is source-free with $|C| < |V(D)|$, so minimality applies directly.
  - If $|A| \ge 1$, $|V(H^*)| = |V(D)| - |V(D - C)| - |A| + 3 < |V(D)| \iff |V(D - C)| + |A| \ge 4$ (oriented: $|V(H^{\mathrm{ori}})| < |V(D)| \iff |V(D - C)| + |A| \ge 5$). By minimality and Theorem 2.1, $H$ satisfies $\mathrm{StrongWCSC}$ (resp. $\mathrm{WCSC}$), and pairing $Q_1$ with $T \sim \nu_{Q_1}$ yields a valid $\mathrm{StrongSim}$ (resp. $\mathrm{WSQK}$) distribution on $D$.
  - Since $D - C$ is source-free, $|V(D - C)| \ge 2$ (oriented: $\ge 3$), so the unique sharp boundary is $D - C = \{x, y\}$ (digon) with $\min(|N^+(x) \cap C|, |N^+(y) \cap C|) = 1$ (oriented: $D - C = C_3$ with $\min_i |N^+(c_i) \cap C| = 1$). Sharp because $H^*$ (resp. $H^{\mathrm{ori}}$) realizes it.

### 1.3 Theorem 2.3 & Corollary 2.4 — **AIRTIGHT**

- **DAGs:** Out-kernel $K_1$ of $H$ and out-kernel $K_2$ of $H - K_1$ are disjoint, belong to $\mathcal{T}(H)$ (every $v \in K_1 \setminus B_0(H)$ has an in-neighbor in $H - K_1$, hence is 2-reached by $K_2$), and $N^+_H[K_1] = V(H)$, giving $\mathrm{StrongWCSC}(H)$ via $\frac{1}{2}\delta_{K_1} + \frac{1}{2}\delta_{K_2}$.
- **2-OKP (incl. 2-acyclic, $\Delta^- \le 2$, $\Delta^+ \le 2$):** If $V(H) = V_1 \sqcup V_2$ with $H[V_1], H[V_2]$ OKP, then $H^*$ is 2-OKP via $V_1' = V_1 \cup \{x\}$ (isolated $x$ + OKP) and $V_2' = V_2 \cup \{y, m\}$ (source-side 2-vertex DAG $\{y, m\}$ feeding into OKP $H[V_2]$). By Lane 171 Lem 3.B, $H^*$ satisfies Strong $P(H^*) \implies \mathrm{StrongSim}(H^*)$, so Theorem 2.1 gives $\mathrm{StrongWCSC}(H)$!
- **Semicomplete (arbitrary digons):** If $B_0(H) = \emptyset$, Lane 174 Thm 3.2 gives $\mathrm{StrongSim}(H)$. If $B_0(H) \ne \emptyset$, semicompleteness forces $B_0(H) = \{s\}$ with $s \to V(H) \setminus \{s\}$; taking $T_1 = \{s\}$ and $T_2 = \{k\}$ for a king $k$ of $H - s$ (or $\emptyset$ if $|V(H)| = 1$) gives $\frac{1}{2}\delta_{T_1} + \frac{1}{2}\delta_{T_2}$, certifying $\mathrm{StrongWCSC}(H)$.
- **$\alpha(H) \le 2$ with $|B_0(H)| \ge 1$:** $B_0(H)$ is independent, so $|B_0(H)| \in \{1, 2\}$. If $B_0(H) = \{s_1, s_2\}$, $T_1 = \{s_1, s_2\}$ 1-reaches all of $V(H)$ and any $T_2 \in \mathcal{QK}(H - B_0(H))$ is disjoint (even giving $\mathrm{StrongWCSC}$). If $B_0(H) = \{s\}$, $H[R]$ ($R = V(H) \setminus N^+_H[s]$) is semicomplete with king $u^*$; $T_1 = \{s, u^*\} \in \mathcal{T}(H)$ and by Out-Neighborhood Avoidance on $H - s$ (since $d^-_{H-s}(u^*) \ge 1$), there exists $T_2 \in \mathcal{QK}(H - s) \subseteq \mathcal{T}(H)$ avoiding $u^*$, yielding 2-disjoint $\mathrm{WCSC}(H)$.

Verified in `verify_all.py` Suite 1.2 (40 DAGs, 40 Semicomplete, 40 $\alpha \le 2$ $|B_0| \ge 1$).

### 1.4 Target 3 of Lane 179 (Thms 3.A–3.C & Unconstrained $B(I^*)_{\mathrm{hit}}$) — **AIRTIGHT**

- **Theorem 3.A:** In a vertex-minimal counterexample $(D, w)$ to $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$, for every $v \in V(D)$ with $w(D - N^+[v]) > 0$, any $\ge \frac{1}{2} w(D - N^+[v])$-QK $Q_v$ of $D - N^+[v]$ (which exists by minimality + Lane 174 Thm 2.A) must send an arc into $v$; otherwise $Q_v \cup \{v\} \in \mathcal{QK}(D)$ has coverage $\ge w(N^+[v]) + \frac{1}{2}(W - w(N^+[v])) = \frac{1}{2}(W + w(N^+[v])) \ge W/2$.
- **Corollary 3.B:** By Heavy-IS-free, every $Q \in \mathcal{QK}(D)$ has $2 w(Q) < w(N^+[Q]) < W/2 \implies w(Q) < W/4$. For every $b \in B(I^*)$, $N^-_{\mathrm{only}}(b) \cap N^+[I^*] = \emptyset \implies w(N^-_{\mathrm{only}}(b)) \le W - w(N^+[I^*]) < W/2$; and $R_b \cap N^+[I^*] = \emptyset$ would force $N^+[b] \supseteq N^+[I^*] \cup \{b\} \supsetneq N^+[I^*]$, contradicting lex-maximality of $I^*$.
- **Theorem 3.C (Heavy-IS-free Farkas Dual):** $\theta^*(D) = \max \{ \theta : \exists \mu \in \Delta(\mathcal{QK}(D)), \lambda \in \mathbb{R}_{\ge 0}^{\mathcal{I}(D)},\ \forall v \in V,\ \sum_Q \mu_Q \mathbf{1}_{v \in N^+[Q]} + \sum_S \lambda_S (\mathbf{1}_{v \in S} - \mathbf{1}_{v \in N^+(S)}) \ge \theta \}$. Verified $\theta^*(T_5) = 3/5$, $\theta^*(P_7) = 4/7$, unconstrained $B(I^*)_{\mathrm{hit}}$ LP $= 0$, and $n = 7$ tight HIS $B(I^*)_{\mathrm{hit}}$ LP $= 1/2$ in Suite 1.3.

---

## Target 2: Refuting Heavy-IS-Free $B(I^*)_{\mathrm{hit}} \ge W/2$ & $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}}) \ge W/2$

### Theorem 2.A (Exact Strict Heavy-IS-Free Refutations at $n = 10$)

There exist strongly connected digraphs $D$ on $n = 10$ vertices with $\alpha(D) = 2$ and strictly positive integer weight vectors $w > 0$ satisfying **strict Heavy-IS-free** ($w(S) < w(N^+(S))$ for **all** independent sets $S$ of size $1$ and $2$) with a unique lex-max independent set $I^*$ ($B(I^*) \ne \emptyset$) such that:
1. **`W10_HIS_Bhit`:** $B(I^*)_{\mathrm{hit}} = \frac{2509}{10000} < \frac{1}{2}$ (exact Heavy-IS-free LP infimum $= \mathbf{\frac{1}{4}}$; unconstrained LP $= 0$).
2. **`W10_HIS_PhiBhit`:** $\Phi_{1\mathrm{QK}} = \frac{4447}{10000} < \frac{1}{2}$ and $B(I^*)_{\mathrm{hit}} = \frac{4449}{10000} < \frac{1}{2}$, so $\max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}}) = \frac{4449}{10000} < \frac{1}{2}$ (exact Heavy-IS-free LP infimum $= \mathbf{\frac{4}{9}}$; exact HIS LP infimum of $B(I^*)_{\mathrm{hit}}$ $= \frac{1}{4}$).

| Witness | $n$ | SC, $\alpha$ | Strict HIS min margin | Lex-max $I^*$ | $B(I^*)$ | $\Phi_{1\mathrm{QK}}$ | $B(I^*)_{\mathrm{hit}}$ | HIS LP $\inf B(I^*)_{\mathrm{hit}}$ | HIS LP $\inf \max(\Phi_{1\mathrm{QK}}, B(I^*)_{\mathrm{hit}})$ | Plain $\mathrm{WLQK}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `W10_HIS_Bhit` | 10 | SC, 2 | $1/10000$ | $\{0, 9\}$ | $\{2\}$ | $9991/10000$ | **$2509/10000$** | **$1/4$** | $3/5$ | $1999/2000$ |
| `W10_HIS_PhiBhit` | 10 | SC, 2 | $1/10000$ | $\{0, 9\}$ | $\{2\}$ | **$4447/10000$** | **$4449/10000$** | **$1/4$** | **$4/9$** | $1111/1250$ |

**Exact Coordinates (certified in `verify_all.py` Suite 2):**
- **`W10_HIS_Bhit`:** $w = (4, 1, 1, 1, 4, 1, 2493, 5, 2497, 4993)/10000$; 37 arcs: `(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,8),(3,9),(4,1),(4,5),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)`.
- **`W10_HIS_PhiBhit`:** $w = (1112, 1, 1, 1, 4, 1108, 1111, 1112, 3329, 2221)/10000$; 35 arcs (same as `W10_HIS_Bhit` minus `(3,8)` and `(4,5)`).
- On `W10_HIS_PhiBhit`, the 7 winning $\ge 1/2$ QKs are $\{0, 1\}, \{0, 3\}, \{0, 7\}, \{1, 6\}, \{1, 8\}, \{3, 8\}, \{6, 7\}$ (coverage up to $8888/10000$), none of which is a 1-QK or hits $B(I^*) = \{2\}$.

**Empirical Frontier (`sa_alpha2_his_v2.cpp` + initial SA):** Across **393,942** combined SC + Heavy-IS-free $\alpha \le 2$ LP-evaluated graphs ($n = 6 \dots 11$), Plain $\mathrm{WLQK}$ (all QKs) had **0 violations** below $1/2$ (observed minimum `7/12 = 0.583333` weak HIS, `3/5 = 0.600000` strict HIS on $n = 7 \dots 11$; exact $4/7$ on $P_7$). Full $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$ remains **OPEN**.

---

## Target 3: Exhaustive $n = 7$ Oriented Strongly Connected Certification

### Theorem 3.1 (Exhaustive $n = 7$ Oriented SC Classification & $\mathrm{JointStrongSim}$)

Every oriented strongly connected digraph $D$ on $n = 7$ vertices (unrestricted degrees) has an induced 6-vertex subdigraph $D - v_6$ with no isolated vertex (since $D$ is oriented, $v_6$ can have at most one arc with any vertex, so an isolated vertex in $D - v_6$ would have $d^-_D = 0$ or $d^+_D = 0$). Canonical vertex-by-vertex generation (`exh_n7_all_ori_sc.cpp`, verified in `verify_all.py` Suite 3 in 0.46s) produces the exact OEIS A001174 counts:
- $k = 2$: **2** iso classes
- $k = 3$: **7** iso classes
- $k = 4$: **42** iso classes
- $k = 5$: **582** iso classes
- $k = 6$ (isolate-free): **20,898** $= 21,480 - 582$ iso classes

Streaming all strongly connected 7-vertex oriented extensions of all 20,898 isolate-free 6-vertex classes with exact recursive DFS over all independent sets (sizes $1 \dots 6$) certifies:
- **4,412,129** generated strongly connected $n = 7$ oriented digraphs (covering 100% of all non-isomorphic $n = 7$ oriented SC digraphs).
- **4,412,128** satisfy **Strong $P(D)$** (hence $\mathrm{JointStrongSim}(D)$ via uniform $\frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$).
- **EXACTLY ONE** isomorphism class fails Strong $P(D)$: **Paley $P_7$** ($m = 21$, 3-regular tournament, 7 singleton QKs).
- **Cross-checks:** Exhaustive enumeration of all 456 $n = 7$ tournaments (353 SC), all $2^{21} = 2,097,152$ spanning subdigraphs of $P_7$ (445,116 SC), all 166,138 $\Delta^-, \Delta^+ \le 3$ oriented SC digraphs, and all 1,990,378 $\Delta^- \le 3$ oriented SC extensions independently confirm $P_7$ is the unique non-Strong-$P$ oriented SC digraph on $n = 7$.
- **$P_7$ exact `Fraction` $\mathrm{JointStrongSim}$ certificate:** $\mu = \frac{1}{7}\sum_{v \in V(P_7)} \delta_{\{v\}}$ gives $\Pr[v \in Q] = \frac{1}{7} \le \frac{1}{2}$ and $\Pr[v \in N^+[Q]] = \frac{4}{7} \ge \frac{1}{2}$ for all $v \in V(P_7)$.

### Corollary 3.2 (Unconditional Arbitrary Non-Module SCC-DAG Closure for Oriented $|C| \le 7$)

Combining Theorem 3.1 with Lane 177 Cor 2.3 (Universal Reduction of $\mathrm{JointStrongSim}$ to strongly connected digraphs) and Lane 180 ($n = 6$ oriented SC): **every finite loopless source-free digraph whose every non-trivial SCC ($|C| \ge 2$) is an oriented digraph of order $\le 7$** (or any digraph of order $\le 5$, semicomplete, bipartite, $\Delta^- \le 2$, $\Delta^+ \le 2$, or 2-acyclic) — with arbitrary non-module cross-SCC arcs and arbitrary multi-layer sink DAGs — unconditionally satisfies $\mathrm{JointStrongSim}(D)$ (hence $\mathrm{StrongSim}$, $\mathrm{WSQK}$, Plain $\mathrm{WLQK} \ge 1/2$, and Full Integral SQK).
