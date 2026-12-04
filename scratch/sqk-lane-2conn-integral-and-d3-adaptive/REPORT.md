# SQK Lane: 2-Vertex-Connectedness for Direct Integral SQK & Sharp Refutation of $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ on $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$

All artifacts live under `scratch/sqk-lane-2conn-integral-and-d3-adaptive/` with zero tracked repository modifications. Every exact integer / `fractions.Fraction` certificate is independently verified by `verify_all.py` (exit code 0).

---

## Executive Summary

1. **Target 1 — Direct Integral SQK 2-Vertex-Connectedness ($|Q| \le \lfloor n/2 \rfloor$, Arbitrary Digons & Sinks):**
   - **Audited Airtight:** Lane 142's symmetric $D_1^+, D_2^+$ repair of even-even $(2, 2)$ is 100% airtight.
   - **Proved (Theorem 1.1 — Complete Reduction of Case B 1-Cut-Vertex & Arc-Deletion Elimination):** In any minimum $(|V|, |A|)$ counterexample $D = D_1 \cup_c D_2$ with $d^-_{D_1}(c), d^-_{D_2}(c) \ge 1$, the unique remaining case is $(0, 2)$ where every small QK of $D_1$ contains $c$ and every small QK of $D_2$ puts $c$ at distance 2 and intersects $N^+_{D_2}(c)$ (proved across **all 4 parities**, including even-even via $D_2^+ = D_2 \cup \{c \to x_2\}$). Moreover, deleting $\{u \to c : u \in N^-_{D_1}(c)\}$ proves unconditionally that:
     - $D_2$ **must** admit a QK containing $c$ (immediately ruling out Lane 142's 7-vertex `D2_gap` and `ex7_hit` as $D_2$-components of any minimum $(|V|, |A|)$ counterexample), and
     - $D_1$ **must** admit an independent $Q''_1 \subseteq V_1 \setminus N^+_{D_1}[c]$ hitting $N^-_{D_1}(c)$ and 2-reaching $V_1 \setminus \mathrm{reach}_2(c)$ with $1 \le |Q''_1| \le \lfloor n_1/2 \rfloor - 2$, proving **$n_1 \ge 6$**.
     - Exhaustive enumeration of all 122 ($n=4$) and 16,168 ($n=5$) strictly oriented source-free digraphs finds 0 `all_dist2` instances, proving **$n_2 \ge 6$** (hence $n \ge 11$ for any Case B 1-cut-vertex minimum counterexample).
   - **Proved (Theorem 1.2 — Exact One-Sided $O(1)$-Gadget Barrier):** The strictly oriented source-free family $D_2(k, m)$ ($n_2 = 6 + m + 3k$, $k+2 < m < 3k-4$, verified at $n_2 = 25, 54, 104$) admits a QK containing $c$ and a size-1 QK at distance 2 hitting $N^+(c)$, yet forces every one-sided lift of type (L0), (L1), or (L2) on $D_2$ alone to have size $\ge \lfloor n_2/2 \rfloor + \Omega(k) \to \infty$. Thus closing Case B-$(0, 2)$ requires coupling $D_1$ and $D_2$ simultaneously (no one-sided $O(1)$-vertex gadget on $D_2$ alone suffices).
   - **Exact Remaining Gaps:** Case B-$(0, 2)$ with $n_1, n_2 \ge 6$ and Case A-$(2, d^-_{D_2}(c) = 0)$ (including odd-$n$ pendant sink $n_2 = 2$).

2. **Target 2 — HISTORIC Refutation of the Entire $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ Conjecture on $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$:**
   - **Proved (Theorem 2.1 — Smaller Non-Copositive Core $W_{26}^{\mathrm{noncop}}$ & 2-Vector Cone Refutation $W_{55}^{\mathrm{non2vec}}$):**
     - $W_{26}^{\mathrm{noncop}}$ ($n = 26$, strictly oriented, zero digons, $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$, $B$-covered-irreducible, one-step $k_u = 2$) improves Lane 135's $n = 30$ witness to $n = 26$ with exact $w^\top H w = -6 < 0$ (exact $V \times S_{\mathrm{ok}}$ LP $= 20/37 > 1/2$).
     - $W_{55}^{\mathrm{non2vec}}$ ($n = 55$, strictly oriented, zero digons, same one-step $k_u = 2$ regime) sharply refutes the entire 2-vector adaptive cone $\{a w_S + b \mu : a, b \ge 0\}$: at exact integer weights $w_T = (11600^3), w_Y = (8700^6), w_Z = (1301^{29})$, both $w^\top F w_S = -365371/2 < 0$ and $w^\top F \mu = -504600 < 0$.
   - **Proved (Theorem 2.2 — Complete Refutation of $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$):** On the explicit 96-vertex strictly oriented (zero-digon) $B$-covered-irreducible digraph $W_{96}^{\mathrm{LP<1/2}}$ ($\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$, $T = \{0, 1, 2\}$, $|S_{\mathrm{ok}}| = 93$, one-step $B(u) \subseteq S_{\mathrm{ok}}$ with $k_u = 2$ and $M(b) \cap T = \emptyset$):
     - At exact integer weights $w \ge 0$ ($W = 90405$): $\max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w) = \frac{5021}{10045} \approx 0.49985067 < \frac{1}{2}$, proving $\mathrm{LP}(V \times S_{\mathrm{ok}}) \le \frac{5021}{10045} < \frac{1}{2}$.
     - At strictly positive integer weights $w' = 100w + 1 > 0$ ($W' = 9040596$): $\max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w') = \frac{3012645}{6027064} \approx 0.49985283 < \frac{1}{2}$.
     - **Plain WLQK $\ge 1/2$ STILL HOLDS** on $W_{96}^{\mathrm{LP<1/2}}$ via the 2-vertex quasi-kernel $Q = \{0, 5\}$ ($0 \in T, 5 \in M_{\mathrm{QK}}(0)$) with exact coverage $\frac{520}{861} \approx 0.603949 > \frac{1}{2}$. Thus closing $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$ Plain WLQK $\ge 1/2$ at $k_u = 2$ **must** include 2-vertex QKs $\{u, m\}$ ($u \in T, m \in M_{\mathrm{QK}}(u)$) rather than restricting to $S_{\mathrm{ok}}$.

---

## Part 1: Target 1 — Direct Integral SQK 2-Vertex-Connectedness

### 1.1 Audit of Lane 142's Symmetric $D_1^+, D_2^+$ Repair for Even-Even $(2, 2)$ (PROVED AIRTIGHT)
Let $D = D_1 \cup_c D_2$ be a minimum $(|V(D)|, |A(D)|)$ counterexample to Full Integral SQK (all source-free digraphs of order $\ge 2$, arbitrary digons and sinks). By Theorem 2.2 (Zero-Digons), $D$ is strictly oriented (0 digons). In Case B ($d^-_{D_1}(c) \ge 1, d^-_{D_2}(c) \ge 1$), both $D_1$ and $D_2$ are source-free and strictly oriented, so $n_1, n_2 \ge 3$. When $n_1, n_2$ are both even, $n_1, n_2 \ge 4$, so $D_i^+ = D_i \cup \{c \to x_i\}$ ($i=1,2$) are source-free of order $n_i + 1 < n_1 + n_2 - 1 = n$. Each has a QK $Q_i^+$ of size $\le \lfloor (n_i+1)/2 \rfloor = n_i/2$:
- If $x_1 \in Q_1^+$, then $Q_1' = Q_1^+ \setminus \{x_1\}$ is a QK of $D_1$ of size $\le n_1/2 - 1$ avoiding $c$; pairing with the original $Q_2$ ($c \notin Q_2$, $|Q_2| \le n_2/2$) gives an independent QK $Q_1' \cup Q_2$ of $D$ of size $\le n_1/2 + n_2/2 - 1 = \lfloor n/2 \rfloor$. Symmetrically if $x_2 \in Q_2^+$.
- If $x_1 \notin Q_1^+$ and $x_2 \notin Q_2^+$, then $N^-(x_i) = \{c\}$ forces $\mathrm{dist}_{D_i}(Q_i^+, c) \in \{0, 1\}$ for both $i=1,2$, landing in $(0,0), (0,1), (1,0),$ or $(1,1)$ — all unconditionally closed for all 4 parities via Lemma 2.0 on $D_i - \{c\}$.

### 1.2 Theorem 1.1 — Complete Reduction of Case B & Arc-Deletion Elimination (PROVED)
**Theorem 1.1.** Let $D = D_1 \cup_c D_2$ be a minimum $(|V(D)|, |A(D)|)$ counterexample to Full Integral SQK with $d^-_{D_1}(c) \ge 1$ and $d^-_{D_2}(c) \ge 1$. Then (up to swapping $D_1, D_2$):
1. Every QK $Q_1$ of $D_1$ of size $\le \lfloor n_1/2 \rfloor$ contains $c$, and every QK $Q_2$ of $D_2$ of size $\le \lfloor n_2/2 \rfloor$ satisfies $\mathrm{dist}_{D_2}(Q_2, c) = 2$ and $Q_2 \cap N^+_{D_2}(c) \neq \emptyset$ (across **all 4 parities** of $(n_1, n_2)$).
2. $D_2$ admits a QK $Q''_2$ containing $c$ (of size $> \lfloor n_2/2 \rfloor$), and $D_1$ admits an independent set $Q''_1 \subseteq V_1 \setminus N^+_{D_1}[c]$ hitting $N^-_{D_1}(c)$ and 2-reaching $V_1 \setminus \mathrm{reach}_2(c)$ with $1 \le |Q''_1| \le \lfloor n_1/2 \rfloor - 2$.
3. Unconditionally, **$n_1 \ge 6$ and $n_2 \ge 6$** (so $n \ge 11$).

**Proof.**
- *Parity-universal $Q_2 \cap N^+_{D_2}(c) \neq \emptyset$:* If $n_1, n_2$ are not both even and $Q_2 \cap N^+_{D_2}(c) = \emptyset$, then $Q_1 \cup Q_2$ is independent (since $c \notin Q_2$ and $Q_2 \cap N^-_{D_2}(c) = \emptyset$), 2-reaches $D$, and has size $\le \lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor \le \lfloor n/2 \rfloor$. If $n_2$ is even, $D_2^+ = D_2 \cup \{c \to x_2\}$ has order $n_2 + 1 < n$ (since $n_1 \ge 3$; in fact $n_1 = 3 \implies D_1 \cong C_3$ has a size-1 QK at distance 1 to $c$, closed). Any QK $Q_2^+$ of $D_2^+$ of size $\le n_2/2$ cannot omit $x_2$ (else $\mathrm{dist}_{D_2}(Q_2^+, c) \le 1$, contradiction), so $x_2 \in Q_2^+$ and $Q_2' = Q_2^+ \setminus \{x_2\}$ is a QK of $D_2$ of size $\le n_2/2 - 1$. If $Q_2' \cap N^+_{D_2}(c) = \emptyset$, then $Q_1 \cup Q_2'$ has size $\le \lfloor n_1/2 \rfloor + n_2/2 - 1 \le \lfloor n/2 \rfloor$ even when $n_1$ is even.
- *Arc-Deletion Reduction:* Form $D'' = D - \{u \to c : u \in N^-_{D_1}(c)\}$. Since $d^-_{D_2}(c) \ge 1$, $D''$ is source-free of order $n$ with strictly fewer arcs than $D$. By minimality of $(|V|, |A|)$, $D''$ has a QK $Q''$ of size $\le \lfloor n/2 \rfloor$. If $c \notin Q''$ or $Q'' \cap N^-_{D_1}(c) = \emptyset$, then $Q''$ is already an independent QK of $D$, contradiction. Hence $c \in Q''$ and $Q''_1 := Q'' \cap (V_1 \setminus \{c\})$ intersects $N^-_{D_1}(c)$ (so $|Q''_1| \ge 1$). Since $D''$ has no arcs from $V_1 \setminus \{c\}$ to $V_2$, $Q''_2 := Q'' \cap V_2$ is a QK of $D_2$ containing $c$. Then $Q_1 \cup Q''_2$ is a valid QK of $D$ of size $|Q_1| + |Q''_2| - 1 > \lfloor n/2 \rfloor$, forcing $|Q''_2| \ge \lfloor n/2 \rfloor + 2 - \lfloor n_1/2 \rfloor$. Combining with $|Q''_1| + |Q''_2| \le \lfloor n/2 \rfloor$ yields $1 \le |Q''_1| \le \lfloor n_1/2 \rfloor - 2$, whence $\lfloor n_1/2 \rfloor \ge 3$ and $n_1 \ge 6$.
- *$n_2 \ge 6$:* $n_2 = 3 \implies D_2 \cong C_3$ (distance-1 QK). Exhaustive enumeration of all 122 ($n=4$) and 16,168 ($n=5$) strictly oriented source-free digraphs (`verify_all.py`, `T1.B`) verifies `all_dist2 = 0`, so $n_2 \ge 6$. $\square$

### 1.3 Theorem 1.2 — Exact One-Sided $O(1)$-Gadget Barrier (PROVED)
**Theorem 1.2.** For all integers $k, m \ge 1$ with $k + 2 < m < 3k - 4$, the strictly oriented source-free digraph $D_2(k, m)$ of order $n_2 = 6 + m + 3k$ on core $\{0, 1, 2, 3, 4, 5\}$ ($c = 1$, arcs $0 \to 1 \to 2 \to 0$, $2 \to \{3, 4, 5\}$, $3 \to 4 \to 5 \to 3$, $\{3, 4, 5\} \to 1$, $m$ pendant sinks on $2$, and $k$ pendant sinks on each of $3, 4, 5$) satisfies:
1. $Q_2 = \{2\}$ is a size-1 QK at distance 2 to $c$ hitting $N^+(c) = \{2\}$, and no QK avoids $N^+(c)$ at distance 2.
2. Minimum QK containing $c$ (type L0): $1 + 3k > \lfloor n_2/2 \rfloor$.
3. Minimum QK at distance 1 to $c$ (type L1): $2 + m + k > \lfloor n_2/2 \rfloor$.
4. Minimum independent set $Q'_2 \subseteq V_2 \setminus N_{D_2}[c]$ covering $V_2 \setminus \mathrm{reach}_2(c)$ (type L2): $3k$.

For $m = 2k - 2$, all three excesses grow as $\Theta(k) \to \infty$ (verified in `verify_all.py` `T1.C` at $(4, 7)$ $n_2=25$, $(10, 18)$ $n_2=54$, $(20, 38)$ $n_2=104$). Hence no one-sided $O(1)$-vertex gadget on $D_2$ alone can close Case B-$(0, 2)$.

---

## Part 2: Target 2 — Sharp Refutation of 2-Vector Cone & Full $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$

### 2.1 Setup & Payoff Matrix
For a $B$-covered-irreducible digraph $D^*$ with $\Delta(\overline{D^*}) \le 3$ and $\alpha(D^*) \le 2$, the $V \times S_{\mathrm{ok}}$ game has payoff $A_{v, s} = \frac{1}{2} + F(v, s)$ where $F(v, s) = +\frac{1}{2}$ if $v \in N^+[s]$, $0$ if $v \in M(s)$, and $-\frac{1}{2}$ if $v \in N^-(s)$. By von Neumann's minimax theorem, $\mathrm{LP}(V \times S_{\mathrm{ok}}) \ge \frac{1}{2}$ iff $\forall w \in \mathbb{R}_{\ge 0}^n$, $\max_{s \in S_{\mathrm{ok}}} w^\top F e_s \ge 0$.

### 2.2 Theorem 2.1 — $W_{26}^{\mathrm{noncop}}$ and Refutation of the 2-Vector Cone $\{a w_S + b \mu : a, b \ge 0\}$ (PROVED)
1. **$W_{26}^{\mathrm{noncop}}$ ($n = 26$, strictly oriented, zero digons):** Constructed on $T = \{0, 1, 2\}$ (3-cycle), $M(u) = \{3+3u, 4+3u, 5+3u\}$ (3-cycles), disjoint blockers $X = X_1 \sqcup X_2$ ($B(u) = \{12+2u, 13+2u\} \subseteq S_{\mathrm{ok}}$, $k_u = 2$, $M(b) \cap T = \emptyset$), two $K_{3,3}$ non-edge blocks $X_1 \times Y_1$ and $X_2 \times Y_2$ ($Y = \{18..23\}$), plus 2 helper vertices $h_0, h_1$ ($M(h_0) = \{3, 6, 9\}$, $M(h_1) = \{4, 7, 10\}$). Verified in `verify_all.py` (`T2.1a`): exact $w^\top H w = -6 < 0$ at $w_T = (4^3), w_Y = (3^6)$, while exact $V \times S_{\mathrm{ok}}$ LP $= 20/37 \approx 0.54054 > 1/2$.
2. **$W_{55}^{\mathrm{non2vec}}$ ($n = 55 = 26 + 29$, strictly oriented, zero digons):** Attaching a regular 29-vertex tournament $Z$ with $Z \to T \cup X \cup M \cup \{h_0, h_1\}$ and $Y \to Z$ preserves $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$, `bcov=0`, and $T = \{0, 1, 2\}$. At exact integer weights $w_T = (11600^3), w_Y = (8700^6), w_Z = (1301^{29})$, `verify_all.py` (`T2.1b`) confirms:
   - $w^\top F w_S = -\frac{365371}{2} < 0$, and
   - $w^\top F \mu = -504600 < 0$.
   Thus no nonnegative combination $a w_S + b \mu$ certifies $\ge 1/2$.

### 2.3 Theorem 2.2 — Complete Refutation of $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ ($W_{96}^{\mathrm{LP<1/2}}$, PROVED)
**Theorem 2.2.** There exists a 96-vertex strictly oriented (zero-digon) $B$-covered-irreducible digraph $W_{96}^{\mathrm{LP<1/2}}$ with $\Delta(\overline{D^*}) \le 3$, $\alpha(D^*) \le 2$, $T = \{0, 1, 2\}$, $|S_{\mathrm{ok}}| = 93$, and one-step disjoint blockers $B(u) \subseteq S_{\mathrm{ok}}$ ($k_u = 2$, $M(b) \cap T = \emptyset$) whose $V \times S_{\mathrm{ok}}$ LP value is strictly less than $1/2$.

**Construction & Exact Certificate (`verify_all.py`, `T2.2`):**
Extend $W_{26}^{\mathrm{noncop}}$ by a 70-vertex 2-tier tournament $Z = Z_0 \sqcup Z_1$ ($|Z_0| = 7$, $|Z_1| = 63$, each internally a regular circulant tournament), with:
- Bi-regular orientation between $Z_0$ and $Z_1$: each $z_0 \in Z_0$ beats 45 of 63 vertices of $Z_1$ and each $z_1 \in Z_1$ loses to 5 of 7 vertices of $Z_0$ (net advantage $3/7$ for $Z_0 \to Z_1$).
- $Z \to T \cup X \cup M \cup \{h_0, h_1\}$.
- $Y \to Z_0$ completely; between $Y$ and $Z_1$, the first 9 vertices of $Z_1$ beat 1 vertex of $Y_1$ each (3 per $y \in Y_1$) and the remaining 54 beat 1 vertex of $Y_2$ each (18 per $y \in Y_2$), with all other arcs oriented $Y \to Z_1$.
- Exact integer weights $w_T = (8400^3)$, $w_Y = (6300^6)$, $w_{Z_0} = (207^7)$, $w_{Z_1} = (412^{63})$ ($W = 90405$):
  $$\max_{s \in S_{\mathrm{ok}}} w^\top F e_s = -\frac{27}{2} < 0 \implies \mathrm{LP}(V \times S_{\mathrm{ok}}) \le \max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w) = \frac{5021}{10045} \approx 0.49985067 < \frac{1}{2}.$$
- Strictly positive integer perturbation $w' = 100w + 1 > 0$ ($W' = 9040596$):
  $$\max_{s \in S_{\mathrm{ok}}} (w')^\top F e_s = -\frac{2661}{2} < 0 \implies \max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w') = \frac{3012645}{6027064} \approx 0.49985283 < \frac{1}{2}.$$
- **Full Plain WLQK $\ge 1/2$ Survives:** The 2-vertex quasi-kernel $Q = \{0, 5\}$ ($0 \in T$, $5 \in M_{\mathrm{QK}}(0)$) is independent, 2-reaches all 96 vertices, and achieves exact coverage $\frac{520}{861} \approx 0.603949 > \frac{1}{2}$ under $w$.

---

## Classification of Results
- **Proved Theorems & Audits:** Audit of Lane 142 symmetric $D_1^+, D_2^+$ even-even $(2, 2)$ repair; Theorem 1.1 (Case B $(0, 2)$ reduction, Arc-Deletion elimination, $n_1, n_2 \ge 6$); Theorem 1.2 (exact $D_2(k, m)$ one-sided $O(1)$-gadget barrier); Theorem 2.1 ($W_{26}^{\mathrm{noncop}}$ and $W_{55}^{\mathrm{non2vec}}$); Theorem 2.2 ($W_{96}^{\mathrm{LP<1/2}}$ refuting the full $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ conjecture).
- **Exact Finite Certificates (`verify_all.py`, exit code 0):** All 122 ($n=4$) and 16,168 ($n=5$) strictly oriented source-free digraphs; $D_2(4,7)$, $D_2(10,18)$, $D_2(20,38)$; $W_{26}^{\mathrm{noncop}}$, $W_{55}^{\mathrm{non2vec}}$, $W_{96}^{\mathrm{LP<1/2}}$ ($w \ge 0$, $w' > 0$, and $Q = \{0, 5\}$).
- **Empirical Search Evidence (not proof):** 256 one-vertex gadgets tested on 21 hard $D_2$ instances (0 survivors); 124,000 random oriented source-free digraphs ($n=4..11$) probed in C++17 (0 `all_dist2_tight_even` and 0 `all_dist2_hit_N+` with a QK containing $c$ at $n \le 11$).
