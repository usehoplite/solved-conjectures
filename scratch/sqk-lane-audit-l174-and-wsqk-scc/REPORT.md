# SQK Lane 179 Report: Independent Audit of Lane 174, WCSC & General Non-Module Sink-SCC Reduction, and $\alpha(D) \le 2$ Heavy-IS-Free Plain $\mathrm{WLQK}$

**Workspace:** `scratch/sqk-lane-audit-l174-and-wsqk-scc/` (zero tracked repository or Lean files modified)
**Verifier:** `verify_all.py` (exact integer / `fractions.Fraction` arithmetic; 3/3 suites exit 0)

---

## Target 1: Independent Audit of Lane 174 (`sc_6d86ccd93189bd9e78bfe1baa577f17de35ab313379b3640e0bdcaedfed3a051`)

**Source-access disclosure:** Lane 174's scratch directory lives in an isolated thread workspace. Every theorem, lemma, and witness reported in `sc_6d86ccd93189bd9e78bfe1baa577f17de35ab313379b3640e0bdcaedfed3a051` was independently re-proved from first principles and verified in exact `Fraction` arithmetic in `verify_all.py` (Suite 1).

| Lane 174 Item | Verdict | Notes / Edge Cases Checked |
| :--- | :--- | :--- |
| **New Thm 2.A** (Unrestricted $\alpha \le 2$ Source Closure) | **AIRTIGHT** | Actually gives **strict** $w(N^+[Q]) > W/2$ whenever $W > 0$; digons, sinks, $w=0$, disconnected, $n=1$ all hold (117 exact checks). |
| **New Cor 2.B** (Unrestricted Source-SCC & Unguarded Heavy-IS) | **AIRTIGHT** | No source-free guard needed on $D - (C \cup N^+(Q_1))$ or $D - N^+[S]$ thanks to Thm 2.A; $w(V(D')) = 0$ handled via Chvátal–Lovász (150 + 150 checks). |
| **New Thm 3.1** (Universal Sink-Deletion Preservation of $\mathrm{StrongSim}$) & $P_7^+$ | **AIRTIGHT** (with 1 precision clarification) | `StrongSim(D_0) => StrongSim(D) => WSQK(D)` is airtight via 6-line common-threshold coupling. **Clarification:** for a *single* fixed $D_0$, `WSQK(D_0) => WSQK(D)` does not follow from the coupling alone (which requires $\Pr[u_z \in N^+_{D_0}[Q_0]] \ge 1/2$); universally $\forall D_0\,\mathrm{WSQK}(D_0) \iff \forall D_0\,\mathrm{StrongSim}(D_0)$ via $D_0^+$. $P_7^+$ ($n=14$, $\Delta^-=3$, 3-acyclic, 56 QKs, 0 disjoint pairs, exact `Fraction` $\mathrm{StrongSim}$ supp=7) re-verified. |
| **New Thm 3.2 & Cor 3.3** (Semicomplete + Multi-level Sink DAGs) | **AIRTIGHT** | Skew-symmetric minimax $M_{u,v} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$ keeps $\mathrm{supp}(p) \subseteq \mathrm{Kings}(D)$ even with arbitrary digons; 3-line digon-dominator fix $\frac{1}{2}\delta_{\{u^*\}} + \frac{1}{2}\delta_{\{v\}}$ handles $p_{u^*} > 1/2$ (60 exact 2-layer checks, 54 digon-dominator fixes). |
| **New Lemma 3.5** (Arb core + 3 sinks $T$, $\alpha \le 3$) | **AIRTIGHT** (requires $d^-(z_i) \ge 1$ on $T$) | Proved in 6 lines via our **Universal Subset-Hit Lemma** (every finite loopless $G$ and $\emptyset \ne R \subseteq V(G)$ admits $Q \in \mathcal{QK}(G)$ with $N^+_G[Q] \cap R \ne \emptyset$; 111 exact checks). |

### Self-Contained Re-Proofs of Target 1

1. **Theorem 2.A (Unrestricted $\alpha(D) \le 2$ Source Closure):**
   Let $s$ be a source ($N^-(s) = \emptyset$), $A = N^+(s)$, and $R = V(D) \setminus N^+[s]$. Every $u \in R$ is non-adjacent to $s$, so $\alpha(D) \le 2$ forces $D[R]$ to be semicomplete.
   - If $R = \emptyset$, $Q = \{s\}$ is a QK with $w(N^+[Q]) = W > W/2$.
   - If $R \ne \emptyset$, let $u^* \in R$ maximize $(w(N^+_R[u]), |N^+_R[u]|)$ lexicographically. If some $v \in R$ were not 2-reached by $u^*$ in $D[R]$, then $v \to u^*$ (single arc) and $v \to x$ for all $x \in N^+_R(u^*)$, giving $N^+_R[v] \supseteq \{v\} \sqcup N^+_R[u^*]$, contradicting lex-maximality (even when $w(v) = 0$). Hence $u^*$ is a king of $D[R]$, so $Q = \{s, u^*\} \in \mathcal{QK}(D)$.
   - Since $D[R]$ is semicomplete (digons only increase the sum),
     $$\sum_{u \in R} w(u) w(N^+_R[u]) \ge \sum_{u \in R} w(u)^2 + \sum_{\{x,y\} \subseteq R} w(x)w(y) = \frac{1}{2} w(R)^2 + \frac{1}{2} \sum_{u \in R} w(u)^2,$$
     so $w(N^+_R[u^*]) \ge \frac{1}{2} w(R)$ (strictly $> \frac{1}{2} w(R)$ if $w(R) > 0$). Because $N^+[s]$ and $N^+_R[u^*]$ are disjoint, $w(N^+[Q]) \ge w(N^+[s]) + w(N^+_R[u^*]) > W/2$ whenever $W > 0$. $\square$

2. **Corollary 2.B (Unrestricted Source-SCC & Unguarded Heavy-IS Reduction):**
   Let $(D, w)$ be a vertex-minimal counterexample to $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$.
   - *Strongly connected:* If $D$ has a proper source SCC $C \subsetneq V(D)$, take $Q_1 \in \mathcal{QK}(D[C])$ with $w(N^+_{D[C]}[Q_1]) \ge \frac{1}{2} w(C)$ (by minimality if $w(C) > 0$, or Chvátal–Lovász if $w(C) = 0$). Set $A = N^+_D(Q_1) \setminus C$ and $D' = D - (C \cup A)$. By minimality (using Thm 2.A if $D'$ has sources), $D'$ has $Q_2 \in \mathcal{QK}(D')$ with $w(N^+_{D'}[Q_2]) \ge \frac{1}{2} w(V(D'))$. Then $Q = Q_1 \cup Q_2 \in \mathcal{QK}(D)$ has $w(N^+_D[Q]) \ge \frac{1}{2} w(C) + w(A) + \frac{1}{2} w(V(D')) \ge W/2$, contradiction.
   - *Unguarded Heavy-IS-free:* If a non-empty IS $S$ satisfies $w(S) \ge w(N^+(S))$, let $D' = D - N^+[S]$. If $D' = \emptyset$, $S \in \mathcal{QK}(D)$ has $w(N^+[S]) = W \ge W/2$. Otherwise, take $Q' \in \mathcal{QK}(D')$ with $w(N^+_{D'}[Q']) \ge \frac{1}{2} w(V(D'))$ (no source-free guard needed by Thm 2.A). The Chvátal–Lovász lift $Q = Q' \cup (S \setminus N^+_D(Q')) \in \mathcal{QK}(D)$ covers $N^+_{D'}[Q'] \sqcup S$, giving $w(N^+_D[Q]) \ge \frac{1}{2} w(V(D')) + w(S) \ge \frac{1}{2} w(V(D')) + \frac{1}{2} w(N^+[S]) = W/2$, contradiction. $\square$

3. **Theorem 3.1 (Universal Sink-Deletion Preservation of $\mathrm{StrongSim}$):**
   Let $D$ be source-free, $Z$ its sink set, $D_0 = D - Z$ (source-free), and $\mu_0 \in \Delta(\mathcal{QK}(D_0))$ witness $\mathrm{StrongSim}(D_0)$. For each $z \in Z$, partition $\mathcal{QK}(D_0)$ into:
   - $A_z = \{Q_0 : N^-_D(z) \cap Q_0 \ne \emptyset\}$ (prob $a_z$, $z$ 1-reached),
   - $B_z = \{Q_0 \notin A_z : N^-_D(z) \cap N^+_{D_0}(Q_0) \ne \emptyset\}$ (prob $b_z$, $z$ strictly 2-reached, optional),
   - $C_z = \{Q_0 : N^-_D(z) \cap N^+_{D_0}[Q_0] = \emptyset\}$ (prob $c_z$, $z$ required).
   Since $D$ is source-free, $z$ has $u_z \in N^-_D(z) \subseteq V(D_0)$, so $c_z \le 1 - \Pr[u_z \in N^+_{D_0}[Q_0]] \le 1/2$. Set $\lambda_z = \max\left(0, \frac{1/2 - a_z - c_z}{b_z}\right) \in [0, 1]$ (or $0$ if $b_z = 0$). Draw $Q_0 \sim \mu_0$ and an independent common threshold $U \sim \mathrm{Unif}[0,1]$, and set $Q = Q_0 \cup \{z \in Z : Q_0 \in C_z \text{ or } (Q_0 \in B_z \text{ and } U < \lambda_z)\}$. Then $Q \in \mathcal{QK}(D)$, all $v \in V(D_0)$ retain their exact marginals, and for every $z \in Z$: if $a_z + c_z \ge 1/2$ then $\lambda_z = 0$, $\Pr[z \in Q] = c_z \le 1/2$, $\Pr[z \in N^+[Q]] = a_z + c_z \ge 1/2$; if $a_z + c_z < 1/2$ then $\Pr[z \in N^+[Q]] = 1/2$ and $\Pr[z \in Q] = 1/2 - a_z \le 1/2$. On $P_7^+$, $a_z = 1/7, b_z = 3/7, c_z = 3/7 \implies \lambda_z = 0$, giving support size $7$. $\square$

4. **Theorem 3.2 & Corollary 3.3 (Semicomplete Digraphs with Arbitrary Digons + Iterated Sink DAGs):**
   For source-free semicomplete $D$, let $M_{u,v} = \mathbf{1}_{u \to v} - \mathbf{1}_{v \to u}$ ($M^T = -M$). By von Neumann minimax, there exists $p \in \Delta(V(D))$ with $(M^T p)_x = \sum_y p_y M_{y,x} \ge 0$ for all $x$, and $(M^T p)_u = 0$ for $u \in \mathrm{supp}(p)$.
   - *1-reach:* $2 \sum_{y \to x} p_y \ge \sum_{y \ne x} p_y (\mathbf{1}_{y \to x} + \mathbf{1}_{x \to y}) \ge 1 - p_x \implies \Pr[x \in N^+[u]] \ge (1 + p_x)/2 \ge 1/2$.
   - *King support (with digons):* If $u \in \mathrm{supp}(p)$ failed to 2-reach $v$, then $v \to u$ (single arc, $M_{u,v} = -1$) and $v \to y$ (single arc, $M_{y,v} = -1 \le M_{y,u}$) for all $y \in N^+(u)$, while $M_{y,u} = +1 \ge M_{y,v}$ for all $y \notin N^+[u]$. Thus $(M^T p)_v < (M^T p)_u = 0$, contradiction.
   - *Digon-dominator fix:* If $p_{u^*} > 1/2$, then $u^* \to x$ for all $x \ne u^*$ (else $M_{u^*, x} = -1 \implies (M^T p)_x \le 1 - 2 p_{u^*} < 0$). Since $D$ is source-free, $u^*$ has an in-neighbor $v \to u^*$, so $\{v\}$ is also a king, and $\mu = \frac{1}{2}\delta_{\{u^*\}} + \frac{1}{2}\delta_{\{v\}}$ certifies $\mathrm{StrongSim}(D)$. Iterating Thm 3.1 gives Cor 3.3. $\square$

5. **Lemma 3.5 (3-Sink Attachment with $\alpha(D) \le 3$):**
   *Universal Subset-Hit Lemma:* For any finite loopless digraph $G$ and $\emptyset \ne R \subseteq V(G)$, let $Q_R \in \mathcal{QK}(G[R])$ and $Q' \in \mathcal{QK}(G - N^+_G[Q_R])$. Then $Q = Q' \cup (Q_R \setminus N^+_G(Q')) \in \mathcal{QK}(G)$ satisfies $Q_R \subseteq N^+_G[Q]$, so $N^+_G[Q] \cap R \ne \emptyset$.
   *Proof of Lemma 3.5:* Let $A_i = N^-_D(z_i)$ and $B_i = A_i \setminus (A_j \cup A_k)$ ($i = 1,2,3$). Since $\alpha(D) \le 3$, $A_1 \cup A_2 \cup A_3 = V(D_0)$, and since $D$ is source-free, each $A_i \ne \emptyset$. Suppose for contradiction every $Q_0 \in \mathcal{QK}(D_0)$ satisfies $N^+_{D_0}[Q_0] \subseteq B_i$ for some $i$. If $Q_1, Q_2 \in \mathcal{QK}(D_0)$ lie in distinct $B_i, B_j$, there are no arcs between $Q_1$ and $Q_2$, so $Q_1 \cup Q_2 \in \mathcal{QK}(D_0)$ hits both $A_i$ and $A_j$, contradiction. Hence every $Q_0 \in \mathcal{QK}(D_0)$ has $N^+_{D_0}[Q_0] \subseteq B_1$ (WLOG). Taking $R = V(D_0) \setminus B_1 = A_2 \cup A_3 \ne \emptyset$ in the Universal Subset-Hit Lemma yields $Q_0 \in \mathcal{QK}(D_0)$ with $N^+_{D_0}[Q_0] \cap R \ne \emptyset$, contradiction. $\square$

---

## Target 2: Weighted Covered-Source Completion ($\mathrm{WCSC}$) & General (Non-Module) Sink-SCC Reduction

For a finite loopless digraph $H$ with source set $B_0(H) = \{v : d^-_H(v) = 0\}$, let $\mathcal{T}(H)$ be the family of independent sets $T \subseteq V(H)$ that 2-reach $V(H) \setminus B_0(H)$.
- $\mathrm{WCSC}(H)$: $\exists \nu \in \Delta(\mathcal{T}(H))$ with $\Pr[v \in T] \le 1/2$ for all $v \in V(H)$.
- $\mathrm{StrongWCSC}(H)$: $\exists \nu \in \Delta(\mathcal{T}(H))$ with $\Pr[v \in T] \le 1/2$ AND $\Pr[v \in N^+_H[T]] \ge 1/2$ for all $v \in V(H)$.

### Theorem 2.1 (Exact 3-Vertex Digon & 4-Vertex Oriented Gadget Equivalence)
Given any finite loopless digraph $H$:
- Define $H^*$ (order $|V(H)| + 3$) by adding $\{x, y, m\}$ with arcs $x \leftrightarrow y$, $x \to m$, $y \to m$, and $m \to b$ for all $b \in B_0(H)$.
- Define $H^{\mathrm{ori}}$ (order $|V(H)| + 4$, oriented whenever $H$ is oriented) by adding $\{c_0, c_1, c_2, m\}$ with $c_0 \to c_1 \to c_2 \to c_0$, $c_i \to m$, and $m \to b$ for all $b \in B_0(H)$.

Then both $H^*$ and $H^{\mathrm{ori}}$ are source-free, and:
1. $\mathcal{QK}(H^*) = \{T \cup \{x\} : T \in \mathcal{T}(H)\} \sqcup \{T \cup \{y\} : T \in \mathcal{T}(H)\}$ (exact 2-to-1 bijection), and $\mathcal{QK}(H^{\mathrm{ori}}) = \bigsqcup_{i=0}^2 \{T \cup \{c_i\} : T \in \mathcal{T}(H)\}$ (exact 3-to-1 bijection).
2. $\mathrm{WCSC}(H) \iff \mathrm{WSQK}(H^*) \iff \mathrm{WSQK}(H^{\mathrm{ori}})$, and $\mathrm{StrongWCSC}(H) \iff \mathrm{StrongSim}(H^*) \iff \mathrm{StrongSim}(H^{\mathrm{ori}})$.
3. **Universal Equivalence:** Universal $\mathrm{WCSC}$ (resp. $\mathrm{StrongWCSC}$) over all finite loopless digraphs is **equivalent** to Universal $\mathrm{WSQK}$ (resp. $\mathrm{StrongSim}$) over all finite loopless source-free digraphs (and similarly within oriented digraphs via $H^{\mathrm{ori}}$).

*Proof:* In $H^*$, $\{x, y\}$ is a digon source SCC so every $Q^* \in \mathcal{QK}(H^*)$ contains exactly one of $x, y$ and therefore avoids $m$ (since $x \to m, y \to m$). The vertices within distance 2 of $\{x, y\}$ are $\{x, y, m\} \cup B_0(H)$, and no arcs enter $\{x, y, m\}$ from $V(H)$. Thus $T = Q^* \cap V(H)$ must be independent and 2-reach $V(H) \setminus B_0(H)$ inside $H$, and for every $v \in V(H)$, $v \in N^+_{H^*}[Q^*] \iff v \in N^+_H[T]$. Symmetrically, projecting $\mu^*$ onto $T$ or lifting $\nu$ equally across $\{x, y\}$ preserves all marginal bounds ($\Pr[x], \Pr[y] = 1/2$, $\Pr[m] = 0$, $\Pr[x, y, m \in N^+[Q^*]] = 1$). The identical argument applies to $H^{\mathrm{ori}}$. $\square$

### Theorem 2.2 (General Non-Module Sink-SCC Reduction & Sharp Order Boundary)
Let $D$ be a vertex-minimal counterexample (of order $n$) to $\mathrm{WSQK}$ (resp. $\mathrm{StrongSim}$) among all source-free digraphs. Then EITHER:
1. $D$ is **strongly connected**, OR
2. $D$ has **exactly two SCCs**: a single digon source SCC $D - C = \{x, y\}$ and a sink SCC $C$ ($|C| = n - 2 \ge 2$) with at least one of $|N^+_D(x) \cap C|$ or $|N^+_D(y) \cap C|$ equal to $1$.
(Within oriented source-free digraphs, using $H^{\mathrm{ori}}$, the sole non-SC survivor has a $C_3$ source SCC $D - C$ with some vertex having $|N^+_D(c_i) \cap C| = 1$.)

*Proof:* Disconnected $D$ reduces via product distributions. Otherwise let $C$ be a proper sink SCC ($|C| \ge 2$). By minimality, $D - C$ admits $\mu_1$ witnessing $\mathrm{WSQK}$ (resp. $\mathrm{StrongSim}$). For each $Q_1 \in \mathrm{supp}(\mu_1)$, let $A = N^+_D(Q_1) \cap C$ and $H = D[C \setminus A]$. Since $C$ is a sink SCC of size $\ge 2$, every $b \in B_0(H)$ has an in-neighbor in $A$ and is externally 2-reached by $Q_1$.
- If $|A| = 0$, $H = D[C]$ is source-free of order $|C| \le n - 2 < n$, so $\mathrm{WSQK}(H)$ / $\mathrm{StrongSim}(H)$ holds by minimality.
- If $|A| \ge 1$ and $|V(D - C)| + |A| \ge 4$, then $|V(H^*)| = |C| - |A| + 3 = n - (|V(D - C)| + |A|) + 3 \le n - 1 < n$, so $\mathrm{WSQK}(H^*)$ / $\mathrm{StrongSim}(H^*)$ holds by minimality, yielding $\mathrm{WCSC}(H)$ / $\mathrm{StrongWCSC}(H)$ by Thm 2.1. Composing $Q = Q_1 \cup T$ gives $\Pr[v \in Q] \le 1/2$ (and $\Pr[v \in N^+_D[Q]] \ge 1/2$, since $v \in A$ has conditional 1-reach probability $1$).
- Since $|V(D - C)| \ge 2$ (source-free), $|V(D - C)| + |A| \le 3$ with $|A| \ge 1$ forces $|V(D - C)| = 2$ (a digon $\{x, y\}$) and $|A| = 1$.
This $|V(D-C)| = 2, |A| = 1$ boundary is **mathematically sharp** for vertex-order induction because $H^*$ (plus arcs $V(H) \to m$, which leave $\mathcal{QK}$ unchanged) has this exact order and structure. $\square$

### Theorem 2.3 & Corollary 2.4 (Unconditional $\mathrm{StrongWCSC}$ / $\mathrm{WCSC}$ Classes & General Non-Module Sink-SCC Composition)
1. **Unconditional $\mathrm{StrongWCSC}(H)$ holds for:**
   - **All DAGs:** Let $K_1$ be the unique out-kernel of $H$ and $K_2$ the unique out-kernel of $H - K_1$. Then $K_1 \cap K_2 = \emptyset$, $N^+_H[K_1] = V(H)$, and every $u \in K_1 \setminus B_0(H)$ has an in-neighbor in $V(H) \setminus K_1 = N^+_{H - K_1}[K_2]$, so $K_2 \in \mathcal{T}(H)$. Thus $\frac{1}{2}\delta_{K_1} + \frac{1}{2}\delta_{K_2}$ certifies $\mathrm{StrongWCSC}(H)$.
   - **All 2-OKP digraphs** (hence all 2-acyclic, $\Delta^- \le 2$, $\Delta^+ \le 2$ digraphs, arbitrary digons/sinks/sources): If $V(H) = V_1 \sqcup V_2$ is a 2-OKP partition, then $(V_1 \cup \{x, m\}) \sqcup (V_2 \cup \{y\})$ is a 2-OKP partition of $H^*$, so Lane 171 Lemma 3.B gives Strong $P(H^*)$, projecting to two disjoint $T_1, T_2 \in \mathcal{T}(H)$ with $N^+_H[T_1] \cup N^+_H[T_2] = V(H)$.
   - **All semicomplete digraphs** (arbitrary digons, with or without a source): If $B_0(H) = \emptyset$, by Thm 3.2; if $B_0(H) = \{b\}$, $T_1 = \{b\}$ (1-reaching $V(H)$) and $T_2 = \{u\}$ (king of $H - \{b\}$) certify $\mathrm{StrongWCSC}(H)$.
   - **Iterated sink-deletion closure:** By Thm 3.1 applied to $H^*$, $\mathrm{StrongWCSC}(H - Z(H)) \implies \mathrm{StrongWCSC}(H)$.
2. **Unconditional 2-Disjoint $\mathrm{WCSC}(H)$ for $\alpha(H) \le 2$ with $|B_0(H)| \ge 1$:**
   - If $|B_0(H)| = 2$, $T_1 = B_0(H)$ 1-reaches $V(H)$ and any $T_2 \in \mathcal{QK}(H - B_0(H))$ is disjoint from $T_1$.
   - If $B_0(H) = \{b\}$ and $R = V(H) \setminus N^+_H[b] \ne \emptyset$, let $u^*$ be a king of semicomplete $H[R]$ and $T_1 = \{b, u^*\}$. Since $u^* \notin B_0(H)$ and $b \not\to u^*$, $N^-_H(u^*) \subseteq V(H) \setminus \{b, u^*\}$ is non-empty. By the Universal Subset-Hit Lemma on $H - \{b, u^*\}$, there is $T_2 \in \mathcal{QK}(H - \{b, u^*\})$ with $N^+[T_2] \cap N^-_H(u^*) \ne \emptyset$, so $T_2 \in \mathcal{T}(H)$ is disjoint from $T_1$.
3. **Corollary 2.4 (General Non-Module Sink-SCC Composition):** Whenever $D - C$ satisfies $\mathrm{StrongSim}$ (resp. $\mathrm{WSQK}$) and a proper sink SCC $C$ lies in any hereditary $\mathrm{StrongWCSC}$ (resp. $\mathrm{WCSC}$) class (e.g., 2-OKP, 2-acyclic, $\Delta^- \le 2$, $\Delta^+ \le 2$, semicomplete, or iterated-sink-core in those classes), $D$ satisfies $\mathrm{StrongSim}(D)$ (resp. $\mathrm{WSQK}(D)$) with **completely arbitrary (non-module) arcs** from $D - C$ to $C$.

**Computational Verification (Target 2):** Exhaustive exact `Fraction` LP checks on all $n=2$ (4), $n=3$ (64), and oriented $n=4$ (729) digraphs (797 total) confirmed $\max t^* = 1/2$ for both $\mathrm{WCSC}$ and $\mathrm{StrongWCSC}$; 201,739 C++17 SA evaluations on $n=6..9$ found 0 violations ($\max \min_T w(T)/W = 0.499991$).

---

## Target 3: Pushing $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$ Beyond Corollary 2.B

Combining Corollary 2.B (strongly connected + unguarded Heavy-IS-free: $w(N^+(S)) > w(S)$ for all $\emptyset \ne S \in \mathcal{I}(D)$) with Lane 171 Thm 2.1 (lex-max $I^*$ has $w(N^+[I^*]) > W/2$ and $D[B(I^*)]$ semicomplete):

### Theorem 3.A (Universal Singleton Lift Obstruction & Cor 3.B)
In any vertex-minimal counterexample $(D, w)$ to $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$:
1. For **every** vertex $v \in V(D)$, every QK $Q'$ of $D' = D - N^+[v]$ with $w(N^+_{D'}[Q']) \ge \frac{1}{2} w(V(D'))$ (guaranteed to exist by Thm 2.A + minimality, no source-free guard needed) **must have an arc into $v$** (otherwise $Q' \cup \{v\} \in \mathcal{QK}(D)$ has $w(N^+_D[Q' \cup \{v\}]) \ge \frac{W + w(N^+[v])}{2} > W/2$). Consequently, $Q'$ is already a QK of $D$ covering $v$.
2. Every 1-QK $v$ satisfies $w(v) < W/4$, every 2-QK $\{u, v\}$ satisfies $w(u) + w(v) < W/4$, and every $b \in B(I^*)$ satisfies $w(N^-_{\mathrm{only}}(b)) \le W - w(N^+[I^*]) < W/2$ and $R_b \cap N^+[I^*] \ne \emptyset$.

### Theorem 3.C (Exact Heavy-IS-Free Farkas Dual)
Plain $\mathrm{WLQK} \ge 1/2$ holds for all Heavy-IS-free weightings of a fixed $\alpha(D) \le 2$ digraph $D$ iff there exist $\mu \in \Delta(\mathcal{QK}(D))$ and $\lambda \in \mathbb{R}_{\ge 0}^{\mathcal{I}(D)}$ such that for every $v \in V(D)$:
$$\Pr_{Q \sim \mu}[v \in N^+[Q]] + \sum_{S \in \mathcal{I}(D)} \lambda_S (\mathbf{1}_{v \in S} - \mathbf{1}_{v \in N^+(S)}) \ge \frac{1}{2}.$$
Tightness on regular $(2k+1)$-tournaments $T_{2k+1}$ gives $\theta^*(T_5) = 3/5$, $\theta^*(P_7) = 4/7$, $\theta^*(T_{2k+1}) = \frac{k+1}{2k+1} \to 1/2^+$.

### Exact Refutation of Unconstrained $B(I^*)_{\mathrm{hit}} \ge W/2$ & Sharp Heavy-IS-Free Separation
Let $B(I^*)_{\mathrm{hit}} = \max\{w(N^+[Q])/W : Q \in \mathcal{QK}(D),\, Q \cap B(I^*) \ne \emptyset\}$.
- **Unconstrained Refutation ($W7_{\mathrm{Bhit}}$, $n=7$, SC, $\alpha=2$, 17 arcs):**
  Arcs: `0->4, 0->6, 1->2, 2->0, 2->3, 2->4, 3->1, 3->4, 3->5, 4->1, 4->2, 4->3, 5->1, 5->2, 5->4, 5->6, 6->4`.
  With strictly positive integer weights $w = (1, 1000, 20, 10, 2, 1, 4)$ ($W = 1038$), $I^* = \{4\}$ is the unique lex-max IS, $B(I^*) = \{6\}$, and every QK intersecting $\{6\}$ misses vertex $1$, giving $B(I^*)_{\mathrm{hit}} = \mathbf{37/1038 < 1/2}$ (and exact LP infimum **$0$** over $w \ge 0$). This strengthens Lane 171/174's refutation of $B(I^*)_{\mathrm{sub}}$ to $B(I^*)_{\mathrm{hit}}$.
- **Sharp Heavy-IS-Free Jump:** Imposing unguarded Heavy-IS-free ($w(N^+(S)) \ge w(S)$) on the **exact same** digraphs jumps the exact `Fraction` LP minimum of $B(I^*)_{\mathrm{hit}}$:
  - $W7_{\mathrm{Bhit}}$ ($n=7$): **$0 \longrightarrow 1/2$** (tight at $w = (0, 1/4, 1/4, 1/4, 0, 1/4, 0)$).
  - $W8_{\mathrm{Bhit}}$ ($n=8$, 18 arcs): **$0 \longrightarrow 3/5$**.
- Across 1.52M+ overall SA evaluations, 48,939 SC Heavy-IS-free non-QK-$I^*$ SA states ($n = 6..10$), and 1,110 exact `Fraction` LP solves, **0 violations** below $1/2$ occurred for either Plain $\mathrm{WLQK}$ or $B(I^*)_{\mathrm{hit}}$ under Heavy-IS-free. Full unconditional $\alpha(D) \le 2$ Plain $\mathrm{WLQK} \ge 1/2$ (and whether Heavy-IS-free + Semicomplete-$B(I^*)$ forces $B(I^*)_{\mathrm{hit}} \ge W/2$) remains **OPEN**.
