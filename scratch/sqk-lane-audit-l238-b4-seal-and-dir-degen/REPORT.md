# SQK Lane 242 — Audit of Lane 238, $|B|=4, \alpha(D) \le 2$ $C_4$-Proxy-Cycle JSS, and Directed-1-Degeneracy / Strong-$P$ Lifts

**Directory:** `scratch/sqk-lane-audit-l238-b4-seal-and-dir-degen/`  
**Verifier:** `scratch/sqk-lane-audit-l238-b4-seal-and-dir-degen/verify_all.py` (exact integer / `fractions.Fraction`, exit 0)  
**Scope & Policy:** Strictly scratch-only; zero tracked repository or Lean files modified.

---

## Executive Summary

| Target | Result / Verdict | Status | Exact Verification |
|---|---|---|---|
| **Target 1.1** | Lane 238 refutations `W21_Cor2E1` ($\lvert H\rvert=12$, 0/18) and `W24_Cor2E1` ($\lvert H\rvert=15$, 0/81) of Corollary 2.E.1 ($\lvert H\rvert \le 17$) | **CONFIRMED AIRTIGHT** | Exact enumeration in Suite 1.1 |
| **Target 1.2** | **NEW Sharp Catch** on Lane 238's *repaired* Corollary 2.E.1 thresholds ($\lvert H\rvert \le 11$ general, $\lvert H\rvert \le 14$ all-odd): refuted by `W6_Cor2E1` ($\lvert H\rvert=3$, all-odd, 0/3), `W14_Cor2E1_Even` ($\lvert H\rvert=8$, 0/4), and `W18_Cor2E1_Odd` ($\lvert H\rvert=12$, all-odd, 0/27) | **REFUTED & REPAIRED** | Exact enumeration + Theorem B closure in Suites 1.2–1.3 |
| **Target 1.3** | Lane 238 Structural Coupling, Pointwise $U_B$-Dominance, and `W13_PaleyS0` (pure $A_K=\emptyset$ gives `best_av` $= 4/11$, `best_hit` $= 8/11$, 50/50 mix $= 6/11 = 12/22$, even tighter than L238's $13/22$) | **CONFIRMED & SHARPENED** | `W13_PaleyS0` exact `Fraction` + 144/144 lifts in Suites 1.4–1.5 |
| **Target 2** | **Thm 2.A** (Exact $M=\{z_0\}$ Minimax Equivalence), **Thm 2.B** (Universal 5-line Semicomplete $M=\{z_0\}$ JSS Seal), **Thm 2.C** (Regime (j) $S$-King Dual sealing all $S \to R_0$ / Paley-$S_0$ lifts & Regime (k) $D[R_0 \sqcup S]$ QK Lift) | **PROVED** (final non-semicomplete $(R_0,S_0)$ sliver reduced to $\mathrm{best}_{\mathrm{av}} \ge \frac{1}{2} p(R_0 \sqcup S)$, still open unconditionally) | 157/157 semicomplete lifts + 160/160 strict outside-(a)–(d) adversarial `Fraction` lifts (0 fails, min ratio $6/11$) in Suite 2 |
| **Target 3.1** | **Thm 4.1** (Directed-1-Degenerate Universal Strong-$P$ & SQK) + Corollaries 4.1.1 ($\min(d^+,d^-) \le 1$), 4.1.2 (induced $\lvert E(H)\rvert < 2\lvert V(H)\rvert$), 4.1.3 (oriented no-4-core / $\Delta_{\text{undir}} \le 3$, with $K_3^{\leftrightarrow}$ sharpness) | **PROVED UNCONDITIONALLY** | 160/160 constructive Theorem B runs (up to $d^+=13$, digons/sinks/non-SC) in Suite 3.1 |
| **Target 3.2** | **Thm 4.2** (Complete Strong-$P$ Lift Dichotomy): **(a)** Digon-out-degree-1 lift **PROVED**, **(b)** Universal 2-dicolorable sink-part lift via frozen $G_6^*$ + Thm B **PROVED**, **(c)** Unconditional $d^+(v)=1$ (oriented), $d^-(v)=1$ (oriented), and $d^-(v)=1$ (with digon) lifts **REFUTED** by 9v `W9_Deg1_NoSP` & `W9_Dm1Dig_NoSP` | **COMPLETE SHARP DICHOTOMY** | 80/80 + 80/80 constructive lifts on non-2-dicolorable bases ($H_8, H_4$) + exact 9v brute-force refutations in Suites 3.2–3.4 |

---

## Target 1: Independent Audit of Lane 238 (`sc_141f73648cd1cf302ad63e7477329c47101d7dd41cb3e283bbca4c9c5845a52e`)

### 1.1 Verification of Lane 238's Corollary 2.E.1 Catches
In a kernel-admitting oriented 2-in-regular sink-free digraph $D$ with kernel $K$ and $H = D - K = \bigsqcup_{j=1}^m C_j$ a disjoint union of directed cycles, Theorem 2.E selects a maximum independent set $I_j \subseteq C_j$ on each cycle (2 choices on even cycles, $L_j$ choices on odd cycles) and succeeds on $I = \bigcup_j I_j$ iff no $k \in K$ is *bad* (i.e., $N^-(k) \cap I = \emptyset$ and $N^+(k) \cap I \neq \emptyset$).

Independently reconstructing both of Lane 238's witnesses confirms:
- **`W21_Cor2E1`** ($n=21$, $\lvert H\rvert = 12$ on $C_3 \sqcup C_3 \sqcup C_6$, 3 blockers with $N^- = \{0,3\}, \{1,4\}, \{2,5\}$ and $N^+ = \{6,9\}, \{7,10\}, \{8,11\}$): oriented, 2-in-regular, sink-free, kernel $K$ of size 9, **0/18** Theorem 2.E passes.
- **`W24_Cor2E1`** ($n=24$, $\lvert H\rvert = 15$ on $C_3 \sqcup C_3 \sqcup C_9$, 3 blockers with $N^- = \{0,3\}, \{1,4\}, \{2,5\}$ and $N^+ = \{6,9,12\}, \{7,10,13\}, \{8,11,14\}$): oriented, 2-in-regular, sink-free, kernel $K$ of size 9, **0/81** Theorem 2.E passes.

### 1.2 NEW Sharp Catch: Refutation of Lane 238's Repaired Thresholds ($\lvert H\rvert \le 11$ and All-Odd $\lvert H\rvert \le 14$)
Lane 238 claimed that Corollary 2.E.1 is repaired by tightening the threshold to $\lvert H\rvert \le 11$ (general) and $\lvert H\rvert \le 14$ (all-odd). That bound implicitly assumed that each blocker $k \in K$ draws its two in-neighbors from *two distinct* cycles separate from $N^+(k)$. Dropping that unstated restriction breaks **both** repaired thresholds immediately:

1. **`W6_Cor2E1`** ($n = 6$, $\lvert H\rvert = 3$, $H = C_3 = \{0,1,2\}$, all-odd!):
   - $K = \{q_0, q_1, q_2\}$ with $N^-(q_0)=\{1,2\}, N^+(q_0)=\{0\}$; $N^-(q_1)=\{2,0\}, N^+(q_1)=\{1\}$; $N^-(q_2)=\{0,1\}, N^+(q_2)=\{2\}$.
   - Oriented, 2-in-regular, sink-free, $K$ is a kernel. For every choice $I = \{i\}$ ($i \in \{0,1,2\}$), $q_i$ is bad: **0/3** passes. Refutes *both* $\lvert H\rvert \le 11$ and all-odd $\lvert H\rvert \le 14$ down to the minimum possible oriented cycle size $\lvert H\rvert = 3$.
2. **`W14_Cor2E1_Even`** ($n = 14$, $\lvert H\rvert = 8 \le 11$, $H = C_4 \sqcup C_4$):
   - Blockers $q_0$ ($N^-=\{0,2\}, N^+=\{4,5\}$) and $q_1$ ($N^-=\{1,3\}, N^+=\{6,7\}$), plus 4 single-out-neighbor kernel vertices covering $\{0,1,2,3\}$.
   - Even with $N^-(q_j)$ and $N^+(q_j)$ on *distinct* cycles, $\Pr[q_0 \text{ bad}] = \Pr[q_1 \text{ bad}] = 1/2$ as disjoint events covering all 4 choices: **0/4** passes.
3. **`W18_Cor2E1_Odd`** ($n = 18$, $\lvert H\rvert = 12 \le 14$, $H = C_3 \sqcup C_9$, all-odd!):
   - Blockers $q_0$ ($N^-=\{0,1\}, N^+=\{3,6,9\}$), $q_1$ ($N^-=\{1,2\}, N^+=\{4,7,10\}$), $q_2$ ($N^-=\{2,0\}, N^+=\{5,8,11\}$), plus 3 single-out-neighbor kernel vertices covering $\{0,1,2\}$.
   - Every size-4 independent set on $C_9$ must intersect each residue class mod 3 (avoiding one leaves three disjoint edges, max IS size $3 < 4$), and every choice on $C_3$ leaves one $q_j$ uncovered: **0/27** passes.

**Exact Repair:** The true probabilistic sufficient condition for Theorem 2.E is $\sum_{k \in K} \Pr[N^-(k) \cap I = \emptyset \text{ and } N^+(k) \cap I \neq \emptyset] < 1$. Moreover, Corollary 2.E.1 is no longer needed for Strong-$P$ on oriented $\Delta^- \le 2$ SF digraphs: every oriented $\Delta^- \le 2$ SF digraph is 2-dicolorable (Lane 238 Theorem 3.A) and therefore satisfies Strong-$P$ unconditionally via Theorem B (verified constructively on `W6_Cor2E1` with 2-dicoloring $V_1 = \{0,1,5\}, V_2 = \{2,3,4\}$).

### 1.3 Audit of Structural Coupling, Pointwise $U_B$-Dominance, and `W13_PaleyS0`
Let $D$ be a finite loopless SF digraph with $\alpha(D) \le 2$, induced $C_4$-proxy-cycle $B = \{b_0, b_1, b_2, b_3\}$ ($b_0 \to b_1 \to b_2 \to b_3 \to b_0$), and single missed vertex $z_0 \notin N^{++}[I_0]$ ($I_0 = \{b_0, b_2\}$). Partition $P = V(D) \setminus \{z_0\} = B \sqcup A_K \sqcup R_0 \sqcup S_0$, where $A_B = N^+(z_0) \cap B$, $U_B = B \setminus A_B$, $A_K = N^+(z_0) \cap K'$, $R_0 = (N^-(z_0) \setminus N^+(z_0)) \cap K'$, and $S_0 = K' \setminus (A_K \cup R_0)$.

- **Structural Coupling Lemma (AIRTIGHT):** Since $N^+[I_0] \supseteq B$ and $z_0 \notin N^{++}[I_0]$, we have $B \cap N^-(z_0) = \emptyset$ and $N^-(v) \cap I_0 = \emptyset$ for every $v \in N^-(z_0)$. Since $\alpha(D) \le 2$ and $I_0$ is independent, every $v \in N^-(z_0)$ has an arc to $b_0$ or $b_2$ (and if $z_0 \notin N^{++}[I_1]$, also to $b_1$ or $b_3$). Holds with arbitrary digons and zero weights.
- **Pointwise $U_B$-Dominance Lemma (AIRTIGHT):** No vertex of $S = U_B \sqcup S_0$ is adjacent to $z_0$. By $\alpha(D) \le 2$, $D[S]$ is **semicomplete** (so $\lvert U_B\rvert \le 2$, and the max-weighted-out-neighborhood vertex $s^* \in S$ is a king of $D[S]$ with $p(N^+[s^*] \cap S) \ge \frac{1}{2} p(S)$). Verified on 144/144 exact `Fraction` lifts (including zero weights, digons, $z_0 = z_1$, and $z_0 \neq z_1$).
- **`W13_PaleyS0` Reconciliation:** On $n=13$ ($B = C_4$, $z_0=4$, $r=5$, $S_0 = T_7$ Paley tournament; $z_0 \to B$, $r \to B \cup \{z_0\}$, $B \to S_0 \to r$, pure $A_K = \emptyset$) with weights $p(B) = 4, p(r) = 0, p(S_0) = 7$ ($p(P) = 11$):
  - `best_av` $= 4/11$ (achieved by $\{s\}$ for $s \in S_0$ or $\{r\}$),
  - `best_hit` $= 8/11$ (achieved by $\{z_0, s\}$),
  - 50/50 mix $= \frac{1}{2}(4/11 + 8/11) = 6/11 = 12/22$ with $\Phi(m=0) = \Phi(m=10^6) = 1$.
  - This is even tighter than Lane 238's reported $13/22$ ($\Phi = 2$, which adds 1 unit of hit coverage, e.g., via an arc $z_0 \to s_0$) and confirms the asymptotic $1/2$ sharpness as $T_{2k+1} \to \infty$ ($\frac{3k+3}{2(3k+2)} \to \frac{1}{2}$).

---

## Target 2: $|B|=4, \alpha(D) \le 2$ $C_4$-Proxy-Cycle JSS

### Theorem 2.A (Exact $M = \{z_0\}$ Minimax Equivalence)
Let $D$ be any finite loopless SF digraph, $z_0 \in V(D)$, $P = V(D) \setminus \{z_0\}$, and $p: P \to \mathbb{R}_{\ge 0}$. Define
```math
\mathrm{best}_{\mathrm{av}} = \max_{\substack{Q \in \mathrm{QK}(D) \\ z_0 \notin Q}} p(N^+[Q] \cap P), \qquad
\mathrm{best}_{\mathrm{hit}} = \max_{\substack{Q \in \mathrm{QK}(D) \\ z_0 \in Q}} p(N^+[Q] \cap P) \quad (\text{or } -\infty \text{ if empty}).
```
Then $D$ satisfies $M = \{z_0\}$ JSS for all $m(z_0) \ge 0$ **if and only if**
```math
\max\big(2\,\mathrm{best}_{\mathrm{av}},\; \mathrm{best}_{\mathrm{av}} + \mathrm{best}_{\mathrm{hit}}\big) \ge p(P).
```

**Proof.** For a distribution $\mu$ on $\mathrm{QK}(D)$ putting total mass $\lambda \in [0, 1]$ on $z_0$-hitting QKs and $1 - \lambda$ on $z_0$-avoiding QKs, the JSS margin at $m(z_0) = m \ge 0$ satisfies
```math
\mathbb{E}_\mu[\Phi(Q, m)] \le (1-\lambda)(2\,\mathrm{best}_{\mathrm{av}} - p(P)) + \lambda(2\,\mathrm{best}_{\mathrm{hit}} - p(P)) + (1 - 2\lambda)\,m,
```
with equality when $\mu$ is supported on the maximizing avoiding and hitting QKs. Requiring $\mathbb{E}_\mu[\Phi(Q, m)] \ge 0$ for all $m \ge 0$ forces $1 - 2\lambda \ge 0$, i.e., $\lambda \in [0, 1/2]$. The $m=0$ linear objective on $[0, 1/2]$ attains its maximum at $\lambda = 0$ (value $2\,\mathrm{best}_{\mathrm{av}} - p(P)$) or $\lambda = 1/2$ (value $\mathrm{best}_{\mathrm{av}} + \mathrm{best}_{\mathrm{hit}} - p(P)$). $\square$

### Theorem 2.B (Universal 5-Line Semicomplete $M = \{z_0\}$ JSS Seal)
Every finite loopless SF **semicomplete** digraph $T$ (arbitrary digons, arbitrary nonnegative weights $p: P \to \mathbb{R}_{\ge 0}$, including zero weights) satisfies $M = \{z_0\}$ JSS for all $z_0 \in V(T)$ and all $m(z_0) \ge 0$.

**Proof.** Let $A = N^+(z_0)$ and $R = N^-(z_0) \setminus A$ (so $P = A \sqcup R$ since $T$ is semicomplete). If $p(P) = 0$, trivial.
1. If $\{z_0\}$ is **not** a king of $T$, let $v^* \in V(T)$ maximize $(p(N^+[v] \cap P), \lvert N^+[v]\rvert)$ over $V(T)$. By standard semicomplete averaging, $v^*$ is a king of $T$ (hence $v^* \neq z_0$) with $2\,p(N^+[v^*] \cap P) \ge p(P)$, sealing $\lambda = 0$.
2. Suppose $\{z_0\}$ **is** a king of $T$. Split $A = A_1 \sqcup A_0$ where $A_1 = \{a \in A : z_0 \in N^{++}[a]\}$ and $A_0 = A \setminus A_1$, and set $W = A_1 \sqcup R$. Every $a_0 \in A_0$ has no arc to $z_0$ or $R$, so by semicompleteness **$R \to a_0$** for all $a_0 \in A_0$. Consequently, every $w \in W$ reaches every $a_0 \in A_0$ in $\le 2$ steps (either via $w \to z_0 \to a_0$ or $w \to r \to a_0$).
3. If $p(W) = 0$, then $p(A_0) = p(P)$, so $c_{\mathrm{hit}} = p(A) = p(P)$. Since $T$ is SF, $N^-(z_0) \neq \emptyset$; any king $r^*$ of $T[N^-(z_0)]$ is a $z_0$-avoiding king of $T$ (since $r^* \to z_0 \to A$), giving $c_{\mathrm{av}} + c_{\mathrm{hit}} \ge p(P)$.
4. If $p(W) > 0$, choose $w^* \in W$ maximizing $(p(N^+[w] \cap P), \lvert N^+[w]\rvert)$ over $W$. Then $w^*$ is a **$z_0$-avoiding king of $T$**: it reaches $z_0$ and $A_0$ in $\le 2$ steps by Step 2, and if some $u \in W \setminus N^{++}[w^*]$ existed, semicompleteness would force $N^+[u] \supseteq N^+[w^*] \cup \{u\} \supsetneq N^+[w^*]$ (including $z_0$ if $z_0 \in N^+(w^*)$, since $z_0 \not\to u \implies u \in R \implies u \to z_0$), contradicting maximality.
5. Let $x = p(A_1)$, $y = p(R)$, $z = p(A_0)$ (so $p(W) = x+y > 0$, $p(P) = x+y+z$, $c_{\mathrm{hit}} = x+z$). Since every $r \in R$ beats $A_0$, weighting $w \in W$ by $p(w)$ gives
```math
c_{\mathrm{av}} = p(N^+[w^*] \cap P) \ge \frac{1}{p(W)} \sum_{w \in W} p(w)\big(p(N^+[w] \cap W) + \mathbf{1}_{w \in R}\,z\big) \ge \frac{x+y}{2} + \frac{y}{x+y}\,z.
```
Hence $2\,c_{\mathrm{av}} - p(P) \ge \frac{y-x}{x+y}\,z$ (nonnegative when $y \ge x$) and $c_{\mathrm{av}} + c_{\mathrm{hit}} - p(P) \ge \frac{x-y}{2} + \frac{y}{x+y}\,z$ (nonnegative when $x \ge y$). By Theorem 2.A, $M = \{z_0\}$ JSS holds for all $m(z_0) \ge 0$. $\square$

Verified constructively on **157/157** exact `Fraction` semicomplete lifts (Suite 2.1).

### Theorem 2.C (New Closed-Form Regimes (j)–(k) for $|B|=4, \alpha(D) \le 2$ $C_4$-Proxy-Cycle JSS)
Let $D$ be a $|B|=4, \alpha(D) \le 2$ $C_4$-proxy-cycle SF digraph with $M = \{z_0\}$, $A = A_B \sqcup A_K = N^+(z_0)$, $R_0 = N^-(z_0) \setminus A$, $S = U_B \sqcup S_0 = P \setminus (A \cup R_0)$ ($D[S]$ semicomplete).

- **Regime (j) ($S$-King Dual — seals all $S \to R_0$ / Paley-$S_0$ families):** Let $s^*$ be the max-weighted-coverage king of $D[S]$. Whenever $s^*$ is a king of $D$ and $s^* \to R_0$, both $\{s^*\}$ ($z_0$-avoiding) and $\{z_0, s^*\}$ ($z_0$-hitting) are QKs of $D$ with
  ```math
  c_{\mathrm{av}} \ge p(R_0) + \frac{1}{2} p(S), \qquad c_{\mathrm{hit}} \ge p(A) + p(R_0) + \frac{1}{2} p(S),
  ```
  so $c_{\mathrm{av}} + c_{\mathrm{hit}} \ge p(A) + 2\,p(R_0) + p(S) = p(P) + p(R_0) \ge p(P)$, sealing $M=\{z_0\}$ for all weights $p$ and all $m(z_0) \ge 0$.
- **Regime (k) (Universal $D[R_0 \sqcup S]$ QK Lift):** For *any* QK $Q_{\mathrm{rem}}$ of $D[R_0 \sqcup S]$:
  - If $Q_{\mathrm{rem}} \cap R_0 \neq \emptyset$, then $Q_{\mathrm{rem}} \to z_0 \to A$, so **$Q_{\mathrm{rem}}$ is a $z_0$-avoiding QK of $D$**.
  - If $Q_{\mathrm{rem}} \cap R_0 = \emptyset$, then $Q_{\mathrm{rem}} = \{s\} \subseteq S$ (since $D[S]$ is semicomplete), and **$\{z_0, s\}$ is a $z_0$-hitting QK of $D$** covering $p(A) + p(N^+_{R_0 \sqcup S}[s])$.
  - In particular, whenever $D[R_0 \sqcup S]$ admits a QK $Q_{\mathrm{rem}} = \{s\} \subseteq S$ covering $\ge \frac{1}{2} p(R_0 \sqcup S)$, $M = \{z_0\}$ JSS reduces to the single $A$-free inequality $\mathrm{best}_{\mathrm{av}} \ge \frac{1}{2} p(R_0 \sqcup S)$.

**Honest Scope Status:** Together with Theorem 2.A, Theorem 2.B, and Lane 234/238 Regimes (a)–(i), Regimes (j)–(k) seal all semicomplete and $S \to R_0$ instances unconditionally. Exact `Fraction` verification on **160/160** adversarial strict outside-(a)–(d) lifts (Suite 2.2) gives **0 failures** (min $M$-safe ratio $6/11 = 0.545455$); auxiliary probes on general $\alpha \le 2$ SF digraphs also found **0 failures** across 338 adversarial MWU runs (min ratio $0.6678$) and 1,993 $p(A)=0$ instances. An unconditional closed-form proof for the remaining coupled non-semicomplete $(R_0, S_0)$ sliver (where $S \not\to R_0$ and $D[R_0 \sqcup S]$ is non-semicomplete) reduces to $\mathrm{best}_{\mathrm{av}} \ge \frac{1}{2} p(R_0 \sqcup S)$ — a direct relative of the open $\alpha \le 2$ WLQK problem — and remains open.

---

## Target 3: Directed-1-Degeneracy & Strong-$P$ Lift Dichotomy

### Theorem 4.1 (Directed-1-Degenerate Universal Strong-$P$ & SQK)
Call a finite loopless digraph $D$ **directed-1-degenerate** if every nonempty induced subdigraph $H \subseteq D$ has a vertex $v \in V(H)$ with $\min(d^+_H(v), d^-_H(v)) \le 1$. (Arbitrary maximum out-degree/in-degree, arbitrary digons, sinks, and non-SC/disconnected components are allowed.) Then $\vec{\chi}(D) \le 2$, and if $D$ is source-free then $D$ satisfies **Strong-$P$** and **SQK**.

**Proof.** By induction on $\lvert V(D)\rvert$ (base $\lvert V(D)\rvert \le 2$: place at most one vertex in each class, both acyclic). For $\lvert V(D)\rvert \ge 3$, pick $v \in V(D)$ with $\min(d^+_D(v), d^-_D(v)) \le 1$, and by induction let $(V_1, V_2)$ be a 2-dicoloring of the directed-1-degenerate subdigraph $D - v$.
- If $d^+_D(v) \le 1$, some $V_i$ ($i \in \{1,2\}$) satisfies $N^+_D(v) \cap V_i = \emptyset$; adding $v$ to $V_i$ makes $v$ a sink of $D[V_i \cup \{v\}]$, so no directed cycle (including digons) can pass through $v$.
- If $d^-_D(v) \le 1$, some $V_i$ satisfies $N^-_D(v) \cap V_i = \emptyset$; adding $v$ to $V_i$ makes $v$ a source of $D[V_i \cup \{v\}]$, so again $D[V_i \cup \{v\}]$ is acyclic.

Hence $\vec{\chi}(D) \le 2$. When $D$ is source-free, Theorem B (Lane 237, audited in Lane 240) produces a Strong-$P$ pair $(Q_1, Q_2)$ of $D$, and $\min(\lvert Q_1\rvert, \lvert Q_2\rvert) \le \lvert V(D)\rvert / 2$. $\square$

**Immediate Corollaries:**
1. **Corollary 4.1.1:** Every finite loopless SF digraph with $\min(d^+_D(v), d^-_D(v)) \le 1$ for all $v \in V(D)$ satisfies Strong-$P$ & SQK.
2. **Corollary 4.1.2:** Every finite loopless SF digraph $D$ whose every nonempty induced subdigraph $H$ has $\lvert E(H)\rvert < 2\lvert V(H)\rvert$ (counting directed arcs, so each digon counts as 2) satisfies Strong-$P$ & SQK, since $\sum_{v \in V(H)} (d^+_H(v) + d^-_H(v)) = 2\lvert E(H)\rvert < 4\lvert V(H)\rvert$ yields a vertex with $d^+_H(v) + d^-_H(v) \le 3$, hence $\min(d^+_H(v), d^-_H(v)) \le 1$.
3. **Corollary 4.1.3:** Every **digon-free (oriented)** SF digraph $D$ whose underlying simple graph $G(D)$ has no 4-core (in particular $\Delta_{\text{undir}}(D) \le 3$, or $G(D)$ is 3-degenerate) satisfies Strong-$P$ & SQK, since $d^+_H(v) + d^-_H(v) = d_{G(H)}(v) \le 3 \implies \min(d^+_H(v), d^-_H(v)) \le 1$. *Sharpness:* digon-free is load-bearing for 2-dicolorability, as $K_3^{\leftrightarrow}$ has $\Delta_{\text{undir}} = 2 \le 3$ yet $\vec{\chi}(K_3^{\leftrightarrow}) = 3$.

Verified constructively via reverse-peeling + Theorem B on **160/160** adversarial arbitrary-degree digraphs (up to $d^+ = 13$, digons, sinks, non-SC) in Suite 3.1.

---

### Theorem 4.2 (Complete Strong-$P$ Lift Dichotomy for Degree-1 Vertices & 2-Dicolorable Sink Parts)

Let $H$ be any finite loopless SF digraph admitting a Strong-$P$ pair $(Q_1^H, Q_2^H)$ (with no assumption that $H$ is 2-dicolorable).

#### Theorem 4.2(a): Universal Digon-Out-Degree-1 Strong-$P$ Lift (PROVED)
If $D$ is obtained from $H$ by adding a vertex $v$ with $N^+_D(v) = \{w\}$ and $w \in N^-_D(v)$ (a digon $v \leftrightarrow w$, with arbitrary additional in-neighbors $N^-_D(v) \setminus \{w\} \subseteq V(H)$), then $D$ satisfies Strong-$P$.

**Proof.** Let $C_i = N^+_H[Q_i^H]$ ($i \in \{1,2\}$), so $C_1 \cup C_2 = V(H)$. Since $N^+_D(v) = \{w\} \subseteq N^-_D(v)$, $Q_i^H \cup \{v\}$ is independent in $D$ iff $N^-_D(v) \cap Q_i^H = \emptyset$.
- **Case 1 ($N^-_D(v) \cap C_1 \neq \emptyset$ and $N^-_D(v) \cap C_2 \neq \emptyset$):** Both $Q_1^H$ and $Q_2^H$ 2-step cover $v$. If $N^-_D(v) \cap (Q_1^H \cup Q_2^H) \neq \emptyset$, then $(Q_1^H, Q_2^H)$ is Strong-$P$ in $D$; otherwise $(Q_1^H \cup \{v\}, Q_2^H)$ is Strong-$P$ in $D$.
- **Case 2 ($N^-_D(v) \cap C_1 = \emptyset$):** Then $N^-_D(v) \cap Q_1^H = \emptyset$, while $w \in C_1 \cup C_2$ forces $w \in C_2$, so $Q_2^H$ 2-step covers $v$. Hence $(Q_1^H \cup \{v\}, Q_2^H)$ is Strong-$P$ in $D$.
- **Case 3 ($N^-_D(v) \cap C_2 = \emptyset$):** Symmetrically, $(Q_1^H, Q_2^H \cup \{v\})$ is Strong-$P$ in $D$. $\square$

Verified constructively on **80/80** lifts over non-2-dicolorable bases $H_8$ and $H_4$ (Suite 3.2).

#### Theorem 4.2(b): Universal 2-Dicolorable Sink-Part Strong-$P$ Lift (PROVED)
If $D$ is obtained from $H$ by attaching a vertex-disjoint 2-dicolorable digraph $R$ ($\vec{\chi}(R) \le 2$, arbitrary digons/sinks/non-SC) with arbitrary cross-arcs **from $H$ to $R$** (no arcs from $R$ to $H$) such that $D$ is SF, then $D$ satisfies Strong-$P$.

**Proof.** Let $N_i^H = N^+_H[Q_i^H] \setminus Q_i^H$, and define $R_i = N^+_D(Q_i^H) \cap R$ and $S_i = N^+_D(N_i^H) \cap R$ for $i \in \{1,2\}$. Construct the auxiliary digraph $\tilde{D}$ on $V(G_6^*) \sqcup V(R)$ where $G_6^* = \{h_1, a_2, x_1, h_2, a_1, x_2\}$ has internal arcs
```math
h_1 \to \{a_2, x_1\}, \quad h_2 \to \{a_1, x_2\}, \quad a_1 \to \{h_1, a_2, x_1\}, \quad a_2 \to \{h_2, a_1, x_2\},
```
cross-arcs $h_i \to R_i$ and $x_i \to S_i$ ($i \in \{1,2\}$), and all internal arcs of $R$.
1. **Source-free:** Every vertex of $G_6^*$ has in-degree $\ge 1$, and every source of $R$ has an in-neighbor in $V(H) = Q_1^H \cup N_1^H \cup Q_2^H \cup N_2^H$, hence in $\{h_1, x_1, h_2, x_2\}$.
2. **2-dicolorable:** For any 2-dicoloring $(U_1, U_2)$ of $R$, set $V_1 = \{h_2, a_1, x_2\} \cup U_1$ and $V_2 = \{h_1, a_2, x_1\} \cup U_2$. Inside $G_6^*$, $V_1$ has only $h_2 \to \{a_1, x_2\}$ and $V_2$ has only $h_1 \to \{a_2, x_1\}$; all cross-arcs go from $G_6^*$ to $R$. Thus $\tilde{D}[V_1]$ and $\tilde{D}[V_2]$ are acyclic.
3. **Frozen $G_6^*$ invariant under Theorem B:**
   - Every vertex of $V_1 \cap G_6^* = \{h_2, a_1, x_2\}$ has in-neighbor $a_2 \in V_2$, so CIC initialization moves no vertex of $G_6^*$.
   - At every step, $K_2 \cap G_6^* = \{h_1\}$ (unique source of $V_2 \cap G_6^*$ beating $a_2, x_1$), and every vertex of $V_2 \cap G_6^*$ has in-neighbor $a_1 \in V_1$, so $X \cap G_6^* = \emptyset$. Hence $P \cap G_6^* = \emptyset$, and since $a_2 \in V_2 \setminus P$ beats all of $V_1 \cap G_6^*$, $S_P \cap G_6^* = \emptyset$. Thus $G_6^*$ is **completely frozen** throughout Theorem B.
4. **Exact lift:** At termination, Theorem B outputs a Strong-$P$ pair $(\tilde{Q}_1, \tilde{Q}_2)$ of $\tilde{D}$ with $\tilde{Q}_1 \cap G_6^* = \{h_1\}$ and $\tilde{Q}_2 \cap G_6^* = \{h_2\}$ (unique source of $V_1 \cap G_6^*$ beating $a_1, x_2$). Write $\tilde{Q}_i = \{h_i\} \cup A_i$ ($A_i \subseteq R$). Since $N^+_{\tilde{D}}[h_i] \cap R = R_i$ and $N^{++}_{\tilde{D}}[h_i] \cap R = R_i \cup N^+_R(R_i) \cup S_i = N^{++}_D[Q_i^H] \cap R$, setting $Q_i^D = Q_i^H \cup A_i$ yields a valid Strong-$P$ pair $(Q_1^D, Q_2^D)$ of $D$. $\square$

Verified constructively on **80/80** lifts over non-2-dicolorable bases $H_8$ and $H_4$ (Suite 3.3).

#### Theorem 4.2(c): Sharp 9-Vertex Refutations of Unconditional $d^+(v)=1$ & $d^-(v)=1$ Strong-$P$ Lifts
Start from the 8-vertex oriented SF digraph $H_8$ (Paley $T_7$ on $\{0,\dots,6\}$ plus vertex $7$ with $0 \to 7 \to \{3,5,6\}$), which admits the Strong-$P$ pair $(\{0\}, \{7\})$.
1. **`W9_Deg1_NoSP`** ($n = 9$, **oriented**, $d^+(8) = d^-(8) = 1$, zero digons): $H_8$ plus vertex $8$ with $0 \to 8 \to 7$. Exhaustive search over all $2^9 - 1$ subsets confirms **0 Strong-$P$ pairs**. Refutes both oriented $d^+(v) = 1$ and oriented $d^-(v) = 1$ Strong-$P$ lifts simultaneously.
2. **`W9_Dm1Dig_NoSP`** ($n = 9$, $d^-(8) = 1$ **with digon** $0 \leftrightarrow 8$): $H_8$ plus vertex $8$ with $0 \leftrightarrow 8$ and $8 \to 7$. Exhaustive search confirms **0 Strong-$P$ pairs**. Refutes $d^-(v) = 1$ Strong-$P$ lifts even with a digon!

| Lift Operation on Strong-$P$ Base $H$ | Universal Strong-$P$ Lift? | Proof / Sharp Witness |
|---|---|---|
| Sink vertex ($d^+(v) = 0$) | **YES** | Theorem 4.2(b) (or Lane 230 Thm 2.A) |
| Vertex with $d^+(v) = 1$ **with digon** ($v \leftrightarrow w$) | **YES** | **Theorem 4.2(a)** (80/80 lifts) |
| Arbitrary 2-dicolorable sink-part $R$ (arcs $H \to R$ only) | **YES** | **Theorem 4.2(b)** via frozen $G_6^*$ + Thm B (80/80 lifts) |
| Vertex with $d^+(v) = 1$ (no digon / oriented) | **NO** | **`W9_Deg1_NoSP`** ($n=9$, oriented, 0 SP) |
| Vertex with $d^-(v) = 1$ (no digon / oriented) | **NO** | **`W9_Deg1_NoSP`** ($n=9$, oriented, 0 SP) |
| Vertex with $d^-(v) = 1$ **with digon** ($u \leftrightarrow v$) | **NO** | **`W9_Dm1Dig_NoSP`** ($n=9$, 0 SP) |
