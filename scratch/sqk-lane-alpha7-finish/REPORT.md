# $\alpha(D) \le 7$ Full FSQK — $\mathrm{Paley}_7 + Q + R_{\mathrm{in}}$ Audit, New Unconditional Theorems, and Sharp $(0, 0, 7)$ Witness

## Summary

We audited the remaining $\alpha(D) \le 7$ Full FSQK reduction ($\mathrm{Paley}_7 + Q + R_{\mathrm{clone}} \sqcup R_{\mathrm{in}}$) from Lanes 37, 39, and 44 (`sc_f26cad8ed73fade4045a8667a4f85b1f5d3ba56a8564185174a76705570076b2`, `sc_39dfe0363974b207626bd4da936a7460ac597b32e4de5e27f82a3247bfd12e7d`, `sc_73bbc11bb6aa0db8d24fbe06be4261abd7de13cca658c648e4f6ffb5bb868e6a`), uncovered **two subtle false claims in Lane 39** via explicit $\alpha(D) = 7$ source-free counterexamples, proved **four new unconditional structural/closure theorems** (including digons and arbitrary clones), constructed a **sharp 21-vertex $(0, 0, 7)$ witness with `max_avoid_Q = 5`** (strictly below Lane 44's SA floor of `6`), and verified every claim and exact `Fraction` cover in `scratch/sqk-lane-alpha7-finish/verify_all.py` (all 4 suites pass).

**Honest Scope:** General arbitrary-$|R_{\mathrm{in}}|$ closure of $\alpha(D) \le 7$ Full FSQK for $|N^-_D(r) \cap Q| \in \{1, 2\}$ (and arbitrary partitions with $|K_{\mathrm{succ}}| \le 1$) remains **open**, though adversarial SA across all unrestricted $|K_{\mathrm{succ}}| \le 1$ partitions ($|R_{\mathrm{in}}| \in \{1..7\}$) never dropped below `max_avoid_Q = 5` or `avoidable_kings = 2` (even when relaxing $\alpha(D) \le 7$ to $N^-_D(r) \cap Q \ne \emptyset$).

---

## 1. Critical Corrections to Lane 39 (`sc_39dfe0363974b207626bd4da936a7460ac597b32e4de5e27f82a3247bfd12e7d`)

In the reduced configuration $V = U \sqcup Q \sqcup R_{\mathrm{clone}} \sqcup R_{\mathrm{in}}$ ($U \cong \mathrm{Paley}_7$, $u_i \to q_i$, $N^+_D(R_{\mathrm{in}}) \cap Q = \emptyset$, $N^-_D(r) \cap Q \ne \emptyset$):

1. **Refutation of Pairwise Disjointness of $B_i^{**}$ and $|K_R| \le |R_{\mathrm{in}}|$:**
   Lane 39 claimed each $r \in R_{\mathrm{in}}$ belongs to at most one blocker set $B_i^*$, inferring $|K_R| \le |R_{\mathrm{in}}|$ and closing $|R_{\mathrm{in}}| \le 2$. In fact, when $|N^-_D(r) \cap Q| = 1$ (say $\{q_c\}$), $r$ can belong to up to **3** sets $B_i^{**}$ ($i \in \{c+3, c+5, c+6\} \bmod 7$).
   - **Witness 1 (15 vertices, $|R_{\mathrm{in}}| = 1$, $(1, 3, 3)$):** $q_6 \to u_1, q_5 \to u_2, q_3 \to u_4$; $q_0 \to r_0$ and $r_0 \to u_0, u_3, u_5, u_6$. Verified $\alpha(D) = 7$, source-free, $K_{\mathrm{succ}} = \{u_0\}$, $K_Q = \{u_1, u_2, u_4\}$, $K_R = \{u_3, u_5, u_6\}$ with $r_0 \in B_3^{**} \cap B_5^{**} \cap B_6^{**}$ ($|K_R| = 3 > 1 = |R_{\mathrm{in}}|$). Exact $\frac{1}{2}$ cover holds via $F_0 = \{u_0, q_3, q_5, q_6\}$ and $F_1 = \{r_0, q_1, q_2, q_4\}$ (disjoint on $Q$).
   - **Witness 2 (17 vertices, $|R_{\mathrm{in}}| = 3$, $(0, 0, 7)$):** $r_0, r_1, r_2$ with $c \in \{0, 1, 3\}$, $q_c \to r_t$, $r_t \to u_c, u_{c+3}, u_{c+5}, u_{c+6}$. Verified $\alpha(D) = 7$, source-free, $B_i^{**} \ne \emptyset$ for all $i \in \mathbb{Z}_7$ ($|K_R| = 7 > 3 = |R_{\mathrm{in}}|$). Pure-$R_{\mathrm{in}}$ QK $\{r_0, r_1, r_2\}$ avoids all 7 vertices of $Q$.
   - *Consequence:* Lane 39's unconditional closure of $|R_{\mathrm{in}}| \le 2$ needs repair for the overlapping-$B_i^{**}$ ($|N^-_D(r) \cap Q| = 1$) subcase.

2. **Refutation of $|K_Q| \le 3 |K_{\mathrm{succ}}|$ when $K_R \ne \emptyset$:**
   Lane 39's Q-Block Pigeonhole only forces $|K_Q| \le 3(|K_{\mathrm{succ}}| + |K_R|)$ once $K_R \ne \emptyset$, not $|K_Q| \le 3|K_{\mathrm{succ}}|$.
   - **Witness 3 (20 vertices, $|R_{\mathrm{in}}| = 6$, $(0, 1, 6)$):** $q_6 \to u_1$ and $r_t \in B_i^{**}$ ($N^-(r_t) \cap Q = E_i \setminus \{q_i\}$, $r_t \to u_i$) for $i \in \mathbb{Z}_7 \setminus \{1\}$. Verified $\alpha(D) = 7$, source-free, $K_{\mathrm{succ}} = \emptyset$, $K_Q = \{u_1\}$, $K_R = \mathbb{Z}_7 \setminus \{1\}$. QK $\{u_1, r_0, \dots, r_5\}$ avoids all 7 vertices of $Q$.
   - *Consequence:* Partitions beyond $(1, 3, 3)$ and $(0, 0, 7)$ (such as $(0, 1, 6)$) are genuinely realizable under $|K_{\mathrm{succ}}| \le 1$.

---

## 2. New Unconditional Theorems (Including Digons & Arbitrary Clones)

### Theorem 1 (Mandatory $R_{\mathrm{in}} \to U \cup R_{\mathrm{clone}}$ Reduction Lemma)
In any vertex-minimal counterexample $D = U \sqcup Q \sqcup R_{\mathrm{clone}} \sqcup R_{\mathrm{in}}$ to $\alpha(D) \le 7$ Full FSQK, every vertex $v \in R_{\mathrm{in}}$ must out-dominate $\{u_i\} \cup \mathrm{clones}(u_i)$ for at least one $i \in \mathbb{Z}_7$.

**Proof (4 lines):** Suppose $v \in R_{\mathrm{in}}$ fails to out-dominate $\{u_i\} \cup \mathrm{clones}(u_i)$ for every $i \in \mathbb{Z}_7$, and let $D' := D - N^+_D[v]$. Since $N^+_D(v) \cap Q = \emptyset$, all 7 vertices of $Q$ survive in $D'$. For each $i \in \mathbb{Z}_7$, at least one representative $u'_i \in \{u_i\} \cup \mathrm{clones}(u_i)$ survives in $D'$, inducing a $\mathrm{Paley}_7$ subdigraph $U' \subseteq D'$; thus every $q_i \in Q$ retains $u'_i \to q_i$, every surviving $u \in U \cup R_{\mathrm{clone}}$ retains 3 in-neighbors in $U'$, and every surviving $r \in R_{\mathrm{in}}$ retains $N^-_D(r) \cap Q \ne \emptyset$. Hence $D'$ is source-free with $|V(D')| < |V(D)|$ and $\alpha(D') \le 7$. By Chvátal–Lovász, every $T' \in \mathcal{Q}(D')$ lifts to $F(T') = T' \cup (\{v\} \setminus N^+_D(T')) \in \mathcal{Q}(D)$ with $F(T') \cap Q = T' \cap Q$, so $\mathrm{val}_Q(D) \le \mathrm{val}_Q(D') \le 1/2$, contradiction. $\blacksquare$

### Theorem 2 (Exact $B_i^{**}$ Overlap Classification & Forced $r \to u_c$ Lemma)
For any $r \in R_{\mathrm{in}}$, let $I(r) := \{i \in \mathbb{Z}_7 : r \in B_i^{**}\}$.
- If $|N^-_D(r) \cap Q| = 1$, say $N^-_D(r) \cap Q = \{q_c\}$, then $I(r) \subseteq \{c+3, c+5, c+6\}$ ($|I(r)| \le 3$). Moreover, if $I(r) \ne \emptyset$ and $u_c$ has no back-arc from $Q \setminus \{q_c\}$, then $r \to u_c$ is forced by $\alpha(D) \le 7$ (since $a \in I(r) \implies u_a \to u_c \implies u_c \not\to r$, and $\{r, u_c\} \cup (Q \setminus \{q_c\})$ has size 8).
- If $|N^-_D(r) \cap Q| \ge 2$, then $|I(r)| \le 1$ (since $\mathrm{Paley}_7$ is doubly regular with $\lambda = 1$). Thus the sets $B_i^{**} \cap \{r : |N^-_D(r) \cap Q| \ge 2\}$ are pairwise disjoint.

### Theorem 3 (Universal Out-Reach Bound & $\mathrm{Paley}_7$-Orientation Preservation)
For **any** $z \in R_{\mathrm{in}}$ (not necessarily in $B^*$) and any $s \in B_b^{**}$, an arc $z \to s$ forces $\emptyset \ne N^-_D(z) \cap Q \subseteq E_b$ (otherwise $q \in (N^-_D(z) \cap Q) \setminus E_b$ gives $q \to z \to s$, contradicting $s \notin N^{++}_D[Q \setminus E_b]$). Exhaustive check over all 127 nonempty $A \subseteq Q$ yields:
- Out-reach $|\{b \in \mathbb{Z}_7 : A \subseteq E_b\}| \le 4, 2, 1, 1, 0, 0, 0$ for $|A| = 1, 2, 3, 4, 5, 6, 7$.
- If $z \in B_a^{**}$ and $|N^-_D(z) \cap Q| = 2$, any inter-class arc $z \to s \in B_b^{**}$ ($b \ne a$) **must** satisfy $u_a \to u_b$ ($b - a \in \{1, 2, 4\} \bmod 7$) and $N^-_D(z) \cap Q = (E_a \setminus \{q_a\}) \cap E_b$.

### Theorem 4 (Unconditional Closure of All-3-inQ Canonical $(1, 3, 3)$)
Let $D = U \sqcup Q \sqcup R_{\mathrm{clone}} \sqcup R_{\mathrm{in}}$ be a canonical $(1, 3, 3)$ instance ($K_{\mathrm{succ}} = \{u_0\}$, $K_Q = \{u_1, u_2, u_4\}$ with $q_6 \to u_1, q_5 \to u_2, q_3 \to u_4$, $K_R = \{u_3, u_5, u_6\}$) with $R_{\mathrm{in}} = B_3^{**} \sqcup B_5^{**} \sqcup B_6^{**}$ and $|N^-_D(r) \cap Q| = 3$ for all $r \in R_{\mathrm{in}}$ (arbitrary $|R_{\mathrm{in}}|$, digons, clones, and $E_i \to u_i$ back-arcs allowed). Then $\mathrm{val}_Q(D) \le 1/2$:
- **If $q_5 \not\to u_3$:** $F = \{u_3, q_5, q_6\} \in \mathcal{Q}(D)$ avoids 5 vertices of $Q$ ($\{q_0, q_1, q_2, q_3, q_4\}$). Indeed, $u_3$ 2-dominates $U \cup R_{\mathrm{clone}} \cup \{q_3, q_4, q_5, q_0\}$ and $B_6^{**}$ (via $u_3 \to q_3 \to B_6^{**}$), $q_5$ 2-dominates $q_2$ ($q_5 \to u_2 \to q_2$) and 1-dominates $B_3^{**}$, and $q_6$ 2-dominates $q_1$ ($q_6 \to u_1 \to q_1$) and 1-dominates $B_5^{**}$.
- **If $q_5 \to u_3$:** $F = \{u_0, q_5, q_6\} \in \mathcal{Q}(D)$ avoids 5 vertices of $Q$ ($\{q_0, q_1, q_2, q_3, q_4\}$). Indeed, $u_0$ 2-dominates $U \cup R_{\mathrm{clone}} \cup \{q_0, q_1, q_2, q_4\}$ and all of $B_3^{**} \cup B_5^{**} \cup B_6^{**}$ (via $u_0 \to q_0 \to r$, since $q_0 \in (E_3 \setminus \{q_3\}) \cap (E_5 \setminus \{q_5\}) \cap (E_6 \setminus \{q_6\})$), and $q_5 \to u_3 \to q_3$ 2-dominates $q_3$.

Combining $F$ (weight $1/2$) with the three Lemma B transitive-triple QKs avoiding $\{q_5, q_6, q_0\}$, $\{q_5, q_6, q_2\}$, $\{q_5, q_6, q_4\}$ (weight $1/6$ each) yields an exact $1/2$ cover of $Q$. $\blacksquare$

---

## 3. Sharp 21-Vertex Directed-7-Cycle $(0, 0, 7)$ Witness (`max_avoid_Q = 5`)

In `scratch/sqk-lane-alpha7-finish/test_c7_007.py` (and Suite 3 of `verify_all.py`), we construct the 21-vertex $\alpha(D) = 7$ source-free $(0, 0, 7)$ digraph with $r_i \to u_i$, $r_i \to r_{i+1}$, and $N^-_D(r_i) \cap Q = \{q_{i+1}, q_{i+2}\}$ ($i \in \mathbb{Z}_7$):
- $B_i^{**} = \{r_i\}$ for all $i \in \mathbb{Z}_7$, $|Q(D)| = 29$, and **`max_avoid_Q = 5`** (strictly beating Lane 44's SA floor of `6`).
- Every pure-$R_{\mathrm{in}}$ QK fails to avoid $\ge 5$ of $Q$, yet the 7 symmetric QKs $\{u_i, q_{i+3}, q_{i+5}, r_{i+6}\}$ each avoid 5 vertices of $Q$ (using $r_{i+6} \to r_i$ from outside $X_i$ to neutralize $B_i^{**}$ while $r_{i+6} \to u_{i+6} \to q_{i+6}$), giving exact $\mathrm{val}_Q(D) \le 2/7 \le 1/2$.

---

## 4. Empirical SA Floors & Exact Remaining Gap

- Across adversarial SA (`probe_structure.cpp`, `sa_hardest.cpp`, `sa_inQ12.cpp`, `test_mechanisms.cpp`, `find_tightest.cpp`, `test_007_av7.cpp`, `sa_general_ksucc1.cpp`):
  - Unrestricted $|K_{\mathrm{succ}}| \le 1$ ($|R_{\mathrm{in}}| \in \{1..7\}$) never dropped below `max_avoid_Q = 5` and `avoidable_kings = 2`, even when dropping full $\alpha(D) \le 7$ and keeping only $N^-_D(r) \cap Q \ne \emptyset$.
- **Remaining Gap:** Proving $\mathrm{val}_Q(D) \le 1/2$ for arbitrary $|R_{\mathrm{in}}|$ with $|N^-_D(r) \cap Q| \in \{1, 2\}$ (including $|R_{\mathrm{in}}| \in \{1, 2\}$ with overlapping $B_i^{**}$, and general $|K_{\mathrm{succ}}| \le 1$ partitions). The key structural insight from our sharp 21-vertex witness is that neutralizing $B_i^{**}$ requires picking vertices from $W_i = V \setminus (N^+_D[u_i] \cup E_i \cup N^-_D(u_i))$ (which includes $N^{++}_D[u_i] \setminus N^+_D[u_i]$, NOT just $X_i = V \setminus N^{++}_D[u_i]$).
