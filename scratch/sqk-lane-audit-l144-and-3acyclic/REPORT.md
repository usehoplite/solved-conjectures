# Independent Audit of Lane 144 & Universal 3-Acyclic ($\vec{\chi}(D) \le 3$) `StrongSim(D)` / Full Integral SQK

All artifacts live strictly under `scratch/sqk-lane-audit-l144-and-3acyclic/` with zero tracked repository file modifications. All exact integer and `fractions.Fraction` certificates are verified in `verify_all.py` (exit code 0).

---

## Part I — Independent Audit & Sharpening of Lane 144 (`sc_646b9e479c4464f0cd46b6e37e23aa6f42a3da3212b39a6a8389496f935d24e8`)

### (a) Proved Theorems & Audit Verdicts

1. **Audit of Lane 144 Theorem 1.1 (2-Vertex-Connectedness for Direct Integral SQK) — 100% AIRTIGHT.**
   - Let $D = D_1 \cup_c D_2$ be a minimum-$(|V|, |A|)$ counterexample to Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$, arbitrary digons and sinks) with $n_1, n_2 \ge 2$, $n = n_1 + n_2 - 1$, and $d^-_{D_1}(c), d^-_{D_2}(c) \ge 1$.
   - **Distance-1 & $(0, 0)$ / $(2, 2)$ elimination:**
     - $(0, 0)$ gives $|Q_1 \cup Q_2| = |Q_1| + |Q_2| - 1 \le \lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor - 1 \le \lfloor n/2 \rfloor$ in all 4 parities.
     - Any distance-1 case (WLOG $c \in N^+_{D_1}(Q_1)$) closes across all 4 parities by applying Covered-Source Half-Completion (Lemma 2.0) to $H_2 = D_2 - \{c\}$ (since $\mathrm{Src}(H_2) \subseteq N^+_{D_2}(c)$ is 2-reached by $Q_1$), giving $|Q_1| + |Q'_2| \le \lfloor n_1/2 \rfloor + \lfloor (n_2 - 1)/2 \rfloor \le \lfloor n/2 \rfloor$ in all 4 parities.
     - Even-even $(2, 2)$ closes via Lane 142's symmetric $D_1^+, D_2^+$ repair (adding sinks $c \to x_i$), and even-even $(0, 2)$ with $Q_2 \cap N^+_{D_2}(c) = \emptyset$ closes via $D_2^+$.
   - **Arc-Deletion $D'' = D - \{u \to c : u \in N^-_{D_1}(c)\}$ in Case B-$(0, 2)$:**
     - $D''$ is source-free (since $d^-_{D_2}(c) \ge 1$) of order $n$ with strictly fewer arcs (since $d^-_{D_1}(c) \ge 1$), so by $(|V|, |A|)$-minimality $D''$ has a QK $Q''$ of size $\le \lfloor n/2 \rfloor$.
     - Because adding arcs back preserves 2-reachability, $Q''$ can fail to be a QK of $D$ **only** by losing independence on a deleted arc $u \to c$ ($u \in N^-_{D_1}(c)$), forcing $c \in Q''$ and $Q''_1 := Q'' \cap (V_1 \setminus \{c\})$ to hit $N^-_{D_1}(c)$ (so $|Q''_1| \ge 1$).
     - Because $D''$ has no arcs from $V_1 \setminus \{c\}$ into $c$, no path in $D''$ goes from $V_1 \setminus \{c\}$ to $V_2$; hence $Q''_2 := Q'' \cap V_2$ is a QK of $D_2$ containing $c$ (ruling out Lane 142's `D2_gap` / `ex7_hit`).
     - **Parity-Uniform 4-Line Cancellation:** Since $c \in Q_1 \cap Q''_2$, $Q_1 \cup Q''_2$ is a QK of $D$ of size $|Q_1| + |Q''_2| - 1 \ge \lfloor n/2 \rfloor + 1$, forcing $|Q''_2| \ge \lfloor n/2 \rfloor + 2 - |Q_1| \ge \lfloor n/2 \rfloor + 2 - \lfloor n_1/2 \rfloor$. Substituting into $|Q''_1| = |Q''| - |Q''_2| \le \lfloor n/2 \rfloor - |Q''_2|$ cancels $\lfloor n/2 \rfloor$ identically across **all 4 parities**, yielding:
       $$1 \le |Q''_1| \le \lfloor n_1/2 \rfloor - 2 \implies n_1 \ge 6.$$
   - **Exhaustive $n \le 5$ check ($n_2 \ge 6$):** Independent C++17 (`audit_t1_n45_and_d2km.cpp`) and Python (`verify_all.py`) enumeration of all strictly oriented source-free digraphs confirms:
     - $n = 3$: `2` sf digraphs, `0` `all_dist2`, `0` `all_dist0`.
     - $n = 4$: `122` sf digraphs, `0` `all_dist2`, `0` `all_dist0`.
     - $n = 5$: `16,168` sf digraphs, `0` `all_dist2`, `0` `all_dist0`.
     Hence $n_2 \ge 6$ (and $n \ge 11$).

2. **Audit & Sharpening of Lane 144 Theorem 1.2 (One-Sided $O(1)$-Gadget Barrier) — 100% AIRTIGHT & SHARPENED.**
   - We independently construct a cleaner, 5-vertex-core, 3-fold-symmetric strictly oriented source-free family **$D_2^{\mathrm{sym}}(k, m)$** on $n_2 = 5 + m + 3k$ vertices:
     - Core $\{c, h, w, v, z\}$ with $c \to h$, $h \to \{w, v, z\}$, $\{w, v, z\} \to c$, and directed 3-cycle $w \to v \to z \to w$.
     - $m$ sinks $S$ with $h \to S$, and $k$ sinks each $T_w, T_v, T_z$ with $w \to T_w, v \to T_v, z \to T_z$.
   - **Exact invariants:**
     - $\{h\}$ is a size-1 QK putting $c$ at distance 2 and hitting $N^+(c)$ ($\min d_{2,\mathrm{hit}} = 1$).
     - Unique L0 QK ($c \in Q$): $Q_0 = \{c\} \cup T_w \cup T_v \cup T_z$ of size $1 + 3k$.
     - Exact $\min L_1$ ($Q \cap N^-(c) \neq \emptyset$): $1 + m + k$ (e.g. $\{w\} \cup S \cup T_z$, since $w \to v \to z \to w$ allows at most one of $\{w, v, z\}$ in $Q$).
     - **Exact $\min L_2 = +\infty$** (strictly stronger than Lane 144's $3k$: $V \setminus N^\pm[c] = S \cup T_w \cup T_v \cup T_z$ consists purely of sinks and cannot 2-reach $c$).
     - At $m = 2k$, $n_2 = 5 + 5k$ and $\min(L_0, L_1) = 1 + 3k = \lfloor n_2/2 \rfloor + \lceil k/2 \rceil - 1 \to \lfloor n_2/2 \rfloor + \Omega(k)$.

3. **Audit & Sharpening of Lane 144 Target 2 ($V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ Refutation on $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$) — CONFIRMED & SHARPENED TO $n = 30$.**
   - We independently construct the **30-vertex** strictly oriented (0 digons) $B$-covered-irreducible digraph **$W_{30}^{\mathrm{LP<1/2}}$** ($\Delta(\overline{D^*}) = 3$, $\alpha(D^*) = 2$, $T = \{0, 1, 2\}$, $|S_{\mathrm{ok}}| = 27$, `bcov = 0` under both $M_{\mathrm{QK}}(u)$ and full $M(u)$), which is **3.2x smaller** than Lane 144's $W_{96}^{\mathrm{LP<1/2}}$ and pushes the LP strictly further below $1/2$:
     - Structure: $T = \{0, 1, 2\}$ ($0 \to 1 \to 2 \to 0$); $M_0 = \{3, 4, 5\}$, $M_1 = \{6, 7, 8\}$ with bipartite non-edges $(u, M_0[u]), (u, M_1[u]), (u+1, M_0[u])$ (so $\overline{D^*}$ is triangle-free with $\Delta = 3$); $Z = \{9, \dots, 29\}$ (regular tournament of order $21$, interleaved $Z_u = \{Z[i] : i \equiv u \pmod 3\}$ with $Z_u \to u$, $u \to Z \setminus Z_u$, and alternating $M_0[u]/M_1[u]$ arcs on $Z_u$).
     - Exact $w \ge 0$ ($w_T = (21^3), w_Z = (1^{21}), w_M = (0^6), W = 84$):
       $$\max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w) = \frac{13}{28} \approx 0.464286 < \frac{1}{2}.$$
     - Exact strictly positive $w' = 100w + 1 > 0$ ($W' = 8430$):
       $$\max_{s \in S_{\mathrm{ok}}} \mathrm{cov}_A(s, w') = \frac{654}{1405} \approx 0.465480 < \frac{1}{2}.$$
     - **Plain WLQK $\ge 1/2$ still holds** via the 2-vertex QK $Q = \{0, 3\}$ ($0 \in T, 3 \in M_{\mathrm{QK}}(0)$) with exact coverage $\frac{27}{28} \approx 0.964286 > \frac{1}{2}$.
     - *(Scope note)*: Our $W_{30}^{\mathrm{LP<1/2}}$ allows $M(b) \cap T \neq \emptyset$ for $b \in M_0$, whereas Lane 144's $W_{96}^{\mathrm{LP<1/2}}$ additionally enforced $M(b) \cap T = \emptyset$ and one-step $k_u = 2$ blockers; both independently refute $V \times S_{\mathrm{ok}}$ LP $\ge 1/2$ on $\Delta(\overline{D^*}) \le 3, \alpha(D^*) \le 2$ while leaving full QK LP (including $\{u, m\}$) intact.

---

## Part II — Universal 3-Acyclic ($\vec{\chi}(D) \le 3$) `StrongSim(D)` & Full Integral SQK

### (a) Proved Unconditional Theorems (Arbitrary Digons & Arbitrary Sinks)

1. **Theorem 2.1 (Min-$|A_3|$ Boundary Absorption & Source-Free-Pair Closure).**
   Let $D$ be any source-free 3-acyclic digraph (arbitrary digons & sinks) and let $V = A_1 \sqcup A_2 \sqcup A_3$ be a 3-acyclic partition minimizing $|A_3|$. Then every $v \in A_3$ has at least one in-neighbor and at least one out-neighbor in $A_1$, and at least one in-neighbor and at least one out-neighbor in $A_2$.
   - *Proof:* If $N^-_D(v) \cap A_i = \emptyset$ or $N^+_D(v) \cap A_i = \emptyset$ ($i \in \{1, 2\}$), then $v$ lies on no directed cycle of $D[A_i \cup \{v\}]$, so moving $v$ into $A_i$ yields a valid 3-acyclic partition with strictly smaller $|A_3|$, contradiction. $\square$
   - **Corollary:** $A_3 \subseteq N^+_D(A_1) \cap N^+_D(A_2) \subseteq N^+_D(H)$ holds **automatically** for $H = D[A_1 \sqcup A_2]$. Thus Lane 129 Theorem 2's second hypothesis ($A_3 \subseteq N^+_D(H)$) is completely redundant for min-$|A_3|$ partitions: whenever $H = D[A_1 \sqcup A_2]$ is source-free, $D$ unconditionally admits **Two Disjoint QKs** $(Q_1^*, Q_2^{**})$ (hence Full Integral SQK $|Q| \le \lfloor n/2 \rfloor$). In any 3-acyclic digraph failing this, every min-$|A_3|$ partition must have a non-empty independent source set $S = \mathrm{Src}(H)$ with $N^-_D(S) \subseteq A_3$.

2. **Theorem 2.2 (Unconditional 2-OKP Covered-Source Half-Completion + Almost-2-OKP $R_x$ Lifting).**
   - **Lemma 2.2a (2-OKP Covered-Source Half-Completion):** Every 2-OKP digraph $R$ (arbitrary digons, sinks, and sources $\mathrm{Src}(R)$) admits an independent set $Q_R \subseteq V(R)$ of size $|Q_R| \le \lfloor |V(R)|/2 \rfloor$ that 2-reaches $V(R) \setminus \mathrm{Src}(R)$.
     - *Proof (induction on $|V(R)|$):* If $\mathrm{Src}(R) = \emptyset$, Lane 104/106 gives two disjoint QKs of $R$, so $\min(|Q_1|, |Q_2|) \le \lfloor |V(R)|/2 \rfloor$. If $s \in \mathrm{Src}(R)$ is isolated ($N^+_R(s) = \emptyset$), delete $s$ and induct on $R - \{s\}$. Otherwise $N^+_R(s) \neq \emptyset$: put $s \in Q_R$ and induct on $R' = R - N^+_R[s]$ (2-OKP, order $\le |V(R)| - 2$); every new source of $R'$ is 2-reached by $s$, $s$ has no arcs to or from $Q_{R'}$, and $1 + |Q_{R'}| \le 1 + \lfloor (|V(R)| - 2)/2 \rfloor = \lfloor |V(R)|/2 \rfloor$. $\square$
   - **Theorem 2.2b (Almost-2-OKP / $|A_3| = 1$ Lifting):** Let $D$ be any source-free digraph (arbitrary digons & sinks) with a vertex $x$ such that $H = D - x$ is 2-OKP (in particular 2-acyclic), and let $R = D - N^+_D[x]$.
     1. If $H$ is source-free, $D$ admits **Two Disjoint QKs** (Lane 129 Thm 2).
     2. If $R$ is source-free and $d^+_D(x) \ge 1$: take any QK $Q_R$ of $R$ of size $\le \lfloor |R|/2 \rfloor \le \lfloor n/2 \rfloor - 1$. If $Q_R \cap N^-_D(x) \neq \emptyset$, then $Q_R$ 1-reaches $x$ and 2-reaches $N^+_D(x)$ so $Q_R$ is already a QK of $D$; otherwise $\{x\} \cup Q_R$ is a QK of $D$ of size $\le \lfloor n/2 \rfloor$. Moreover, if $R$'s 2-Disjoint-QK $N^+$-Cover $(Q_{R,1}, Q_{R,2})$ splits across $N^-_D(x)$ (say $Q_{R,1} \cap N^-_D(x) \neq \emptyset$ and $Q_{R,2} \cap N^-_D(x) = \emptyset$), then **$(Q_{R,1}, \{x\} \cup Q_{R,2})$ is a 2-Disjoint-QK $N^+$-Cover of $D$, proving `StrongSim(D)`**.
     3. If $N^-_D(x) \cap R = \emptyset$ and $d^+_D(x) \ge 1$: Lemma 2.2a on $R$ yields $Q_R$ of size $\le \lfloor |R|/2 \rfloor \le \lfloor n/2 \rfloor - 1$, and $\{x\} \cup Q_R$ is an independent QK of $D$ of size $\le \lfloor n/2 \rfloor$ (since every $r \in \mathrm{Src}(R)$ has an in-neighbor in $N^+_D(x)$, hence is 2-reached by $x$). $\square$

3. **Proposition 2.3 (3-QK `StrongSim` Impossibility on Zero-Disjoint-Pair Digraphs).**
   No digraph $D$ with zero disjoint QK pairs (in particular 3-acyclic $P_7^+$ at $n=14$ and oriented SC 3-acyclic $P_7^{\mathrm{ori}}$ at $n=15$) admits a `StrongSim` distribution supported on $\le 3$ quasi-kernels for **any** weights $p_1, p_2, p_3 \ge 0$.
   - *Proof:* If $\sum_{i=1}^3 p_i = 1$ and every pair $Q_i \cap Q_j \neq \emptyset$, then $p_i + p_j \le \frac{1}{2}$ for all $1 \le i < j \le 3$. Summing gives $2(p_1 + p_2 + p_3) \le \frac{3}{2}$, contradicting $\sum p_i = 1$. $\square$
   - **Sharpness (Exact 4-QK `StrongSim` Certificates):** Both $P_7^+$ ($n=14$, 43 QKs, 0 disjoint pairs) and oriented SC 3-acyclic $P_7^{\mathrm{ori}}$ ($n=15$, 42 QKs, 0 disjoint pairs) admit an explicit **4-QK uniform `StrongSim` distribution** ($p_i = 1/4$ on `[[0, 8, 10, 12, 13], [1, 7, 11, 13], [4, 7, 8, 9, 10], [6, 9, 11, 12]]`), establishing exact minimum `StrongSim` support size $= 4$.

---

### (b) Exact Finite Certificates (`verify_all.py`, exit code 0)

- `T1.1`: Parity-uniform cancellation check across all 4 parities + exhaustive $n=3$ (`2` sf) and $n=4$ (`122` sf) in Python, plus $n=5$ (`16,168` sf) in `audit_t1_n45_and_d2km.cpp` (`0` `all_dist2`, `0` `all_dist0`).
- `T1.2`: $D_2^{\mathrm{sym}}(k, m)$ at $n_2 = 25, 55, 105$ (`min_d2_hit=1`, `min_L0=1+3k`, `min_L1=1+m+k`, `min_L2=inf`).
- `T1.3`: $W_{30}^{\mathrm{LP<1/2}}$ ($n=30$, 0 digons, $\Delta \le 3$, $\alpha \le 2$, `bcov=0`, $T=\{0,1,2\}$): exact $w \ge 0$ max cov $= 13/28 < 1/2$, strictly positive $w' > 0$ max cov $= 654/1405 < 1/2$, Plain WLQK via $\{0, 3\}$ cov $= 27/28 > 1/2$.
- `T2.1` & `T2.2`: Min-$|A_3|$ Boundary Absorption (80/80) & 2-OKP Covered-Source Half-Completion Lemma 2.2a (200/200).
- `T2.3`: $P_7^+$ ($n=14$, 43 QKs, 0 disjoint pairs) and oriented SC 3-acyclic $P_7^{\mathrm{ori}}$ ($n=15$, 42 QKs, 0 disjoint pairs) exact 4-QK uniform `StrongSim` certificates.

---

### (c) Empirical Search Evidence (Not Proofs)

- `probe_3acyclic_deep.cpp`: 1,600/1,600 random oriented SC 3-acyclic digraphs ($n = 7 \dots 10$, 400 each) + $P_7$ satisfy Case-1 ($H$ sf and $A_3 \subseteq N^+(H)$).
- `sa_3acyclic_frontier.cpp`: 57,187 SA evaluations across $n = 8 \dots 14$ minimizing disjoint QK pairs found `min_disj_pairs >= 1` everywhere, `0` Case-1 failures for $n = 8 \dots 11$, and `0` Full Integral SQK failures.
- `probe_p7ori_and_4qk.cpp`: 21,000 random oriented SC 3-acyclic digraphs ($n = 7 \dots 12$, 3,500 each): `0` Full Integral SQK failures, `20,448` pass 2-Disjoint-QK $N^+$-Cover, `20,523` pass 4-QK uniform `StrongSim` (`477` fail 4-QK uniform cover, e.g. $P_7$-type cores needing support $\ge 5$ or non-uniform weights).
- **Open Fronts:** Full unconditional 3-acyclic `StrongSim(D)` and Full Integral SQK when every min-$|A_3|$ partition has $\mathrm{Src}(D[A_1 \sqcup A_2]) \neq \emptyset$ (and in Almost-2-OKP Case 2 when both $\mathrm{Src}(R) \neq \emptyset$ and $N^-_D(x) \cap R \neq \emptyset$) remain open.
