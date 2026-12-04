# Covered-Source Seed Deletion & Discharging for Full Integral SQK

**Lane:** `scratch/sqk-lane-seed-discharging`
**Target:** Direct induction for Full Integral SQK ($2|Q| \le |V|$) via Covered-Source Seed Completion, local in-king discharging/averaging, bounded-size unblocked seeds, and weak/strong in-domination reductions.

---

## 1. Exact Covered-Source Seed Completion & Iterated Peeling Deficit

Assume Full Integral SQK ($2|Q| \le |V|$) holds for all finite loopless source-free digraphs of order $< n$. Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$.

### Lemma 1 (Covered-Source Completion & Iterated Peeling Deficit $\Delta^*(S)$)
For any nonempty independent set $S \subseteq V$ that is **unblocked** ($N^-_D(S) \subseteq N^{++}_D[S]$):
1. Set $X = S \cup N^+_D(S) \cup N^-_D(S)$, $J = D - X$, $U = \{v \in V(J) : N^-_D(v) \subseteq X \text{ and } v \notin N^{++}_D[S]\}$, $A = N^+_J(U)$, $F = J - (U \cup A)$, and $I = \{v \in V(F) : d^-_F(v) = d^+_F(v) = 0\}$.
2. Every source of $F$ is already $2$-reached by $S \cup U$, and $F$ has no arcs to or from $S \cup U$. Removing $I$ preserves sourcehood on $F - I$.
3. **1-step deficit:** Applying Covered-Source Completion on $F - I$ produces $Q = S \cup U \cup T \in \mathcal{Q}(D)$ with
   $$|Q| \le \left\lfloor \frac{n + \Delta(S)}{2} \right\rfloor, \qquad \Delta(S) := 2|S| - |X| + |U| - |A| - |I|.$$
4. **Iterated source-peeling deficit $\Delta^*(S)$:** Starting from $(P, H) = (S \cup U, F - I)$, repeatedly:
   - delete all isolates of $H$ (cost $0$ in $|P|$, $-1$ in $|V \setminus V(H)|$, net deficit change $-1$), and
   - if $H$ has a non-isolated source $b$ ($d^-_H(b) = 0, d^+_H(b) = k \ge 1$), add $b$ to $P$ and delete $\{b\} \cup N^+_H(b)$ from $H$ (net deficit change $2 - (1 + k) = 1 - k \le 0$; every newly created source of $H'$ lies in $N^+_H(N^+_H(b)) \subseteq N^{++}_H[b]$ so the covered-source invariant and independence of $P$ from $H'$ are preserved).
   When $H$ becomes source-free (possibly empty), apply SQK to $H$ to obtain $Q = P \cup T_H \in \mathcal{Q}(D)$ with
   $$|Q| \le \left\lfloor \frac{n + \Delta^*(S)}{2} \right\rfloor, \qquad \Delta^*(S) := 2|P| - (n - |V(H)|) \le \Delta(S).$$
5. **Exact parity threshold (corrects flipped parity in the brief):**
   $$\left\lfloor \frac{n + d}{2} \right\rfloor \le \left\lfloor \frac{n}{2} \right\rfloor \iff d \le 1 - (n \bmod 2),$$
   i.e., **$\Delta^*(S) \le 1$ suffices for EVEN $n$**, while **$\Delta^*(S) \le 0$ is required for ODD $n$**.

---

## 2. Unconditional & Minimum-Counterexample Theorems Proved

### Theorem 2 (Local-In-King Weak-In-Domination & Degree Obstruction)
Assume SQK holds below order $n$, and let $D$ be a source-free digraph of order $n$. For any local in-king $b \in V(D)$:
1. Every $u \in U(b)$ satisfies $\emptyset \neq N^-_D(u) \subseteq N^-_D(b) \setminus N^+_D[b] \subseteq N^-_D(b)$ (so $b$ weakly in-dominates $u$ through non-digon in-neighbors).
2. If $U(b) = \emptyset$, then $|X(b)| \ge 2$ (as $d^-(b) \ge 1$), hence $\Delta(\{b\}) \le 2 - 2 = 0 \le 1 - (n \bmod 2)$ and $D$ satisfies Full Integral SQK.
3. If $U(b) \neq \emptyset$, picking $a \in N^-_D(u) \subseteq N^-_D(b) \setminus N^+_D[b]$ and $c \in N^+_D(b)$ with $c \to a$ (forced by $a \in N^{++}_D[b] \setminus N^+_D[b]$) gives three distinct vertices $a, b, c \in X(b)$, so $|X(b)| \ge 3$ (even when $D$ has digons).
4. Therefore, in any **minimum-order counterexample** $D$ to Full Integral SQK, every local in-king $b$ must satisfy
   $$|U(b)| \ge |X(b)| - (n \bmod 2) + |A(b)| + |I(b)| \ge 3 - (n \bmod 2) + |A(b)| + |I(b)|,$$
   and
   $$\sum_{a \in N^-_D(b) \setminus N^+_D[b]} \bigl(d^+_D(a) - 1\bigr) \ge |U(b)| \ge |N^+_D(b) \cup N^-_D(b)| + 1 - (n \bmod 2) + |A(b)| + |I(b)|.$$

- **Corollary 2a (3-Line Weak-In-Domination-Free Local-In-King Theorem):** No minimum-order counterexample to Full Integral SQK can be weak-in-domination-free and possess a local in-king.
- **Corollary 2b (In-Regular Unblocked Digraph Exclusion):** No minimum-order counterexample to Full Integral SQK can be **in-regular and unblocked** ($d^-(v) = r \ge 1$ and $N^-(v) \subseteq N^{++}[v]$ for all $v$).
  *Proof (5 lines):* Since $d^-(u) = d^-(v) = r$ for all $u, v$, $u \in U(v)$ forces $N^-(u) = N^-(v)$ (exact in-twins). Partition $V$ into in-twin classes $C_1, \dots, C_q$ and choose $C_{i^*}$ of maximum size $t$. For any $a \in N^-(C_{i^*})$, we have $C_{i^*} \subseteq N^+(a)$, so $d^+(a) \ge t$, while $|U(a)| \le |C(a)| - 1 \le t - 1$. Hence $\Delta(\{a\}) \le 1 - d^+(a) + |U(a)| \le 1 - t + (t - 1) = 0$. $\square$

### Theorem 3 (Even-Order Sink Elimination & Strong/Weak In-Domination)
1. **Even-Order Sink Elimination:** No minimum-order counterexample $D$ of **even** order $n$ can contain a sink $v$ ($d^+_D(v) = 0$). *Proof:* $D - v$ is source-free of odd order $n - 1$, so by induction it has $Q \in \mathcal{Q}(D - v)$ with $|Q| \le (n - 2)/2 = n/2 - 1$. If $v \notin N^{++}_D[Q]$, then $N^-_D(v) \cap Q = \emptyset$ and $N^+_D(v) = \emptyset$, so $Q \cup \{v\} \in \mathcal{Q}(D)$ has size $\le n/2$. $\square$
2. **Strong In-Domination ($u \to v$, $N^-_D(u) \subseteq N^-_D(v)$):** Eliminates $v$ in a minimum counterexample whenever $D - v$ is source-free (i.e., no $w$ has $N^-_D(w) = \{v\}$). When $N^-_D(w) = \{v\}$ exists, $D - v$ is not source-free and a $2$-path $q \to x \to u$ puts $v$ at distance $2$ and $w$ at distance $3$ from $q$.
3. **Weak In-Domination ($N^-_D(u) \subseteq N^-_D(v)$, $u \not\to v$):** Adding arc $u \to v$ preserves independence and $2$-domination whenever $u \notin Q$, but fails when $u \in Q$ (leaving $v$ and $N^+_D(v)$ potentially uncovered).

---

## 3. Exhaustive Boundaries & Infinite Counterexample Families

### Exhaustive Small-Order Verification
| Regime | Total Digraphs | Source-Free | Strong-ID-Free | All-Blocked | Mode (b) King Fail ($\min_b \Delta > \text{thr}$) | Pair Fail ($\min_{|S|\le 2} \Delta > \text{thr}$) |
|---|---:|---:|---:|---:|---:|---:|
| $n=4$ general | 4,096 | 2,401 | 661 | 6 | **0** | **0** |
| $n=5$ oriented | 59,049 | 16,168 | 3,138 | 774 (264 noStr) | **0** | **0** |
| $n=6$ oriented | 14,348,907 | 5,545,708 | 707,530 | 197,664 (30,150 noStr) | **0** | **0** |

Targeted SA at $n = 7, 8$ (oriented and general) also found `0` Mode (b) king failures, while our explicit strongly connected oriented family $G_k$ hits at $n = 9$.

### Explicit Infinite Refutation Families (All Strongly Connected, Oriented, Strong-In-Domination-Free)
1. **All-Blocked & Non-QK Refutation — Directed Cycles $C_{3r+1}$:**
   - Every $C_n$ ($n \ge 4$) is all-blocked (`kings = 0`) and has **zero non-QK unblocked independent sets of any size** (every nonempty unblocked independent set $S$ must have circular gaps $\le 3$, hence is already a full QK of size $\ge \lceil n/3 \rceil$).
   - $C_7$ refutes (C2) ($|S| \le 2$); $C_{3r+1}$ refutes any fixed seed bound $|S| \le r$.
2. **Mode (b) Local-In-King Discharging Refutation — Family $G_k$ ($n = 5 + k$):**
   - Vertices $\{a, b, c, d, x, u_1, \dots, u_k\}$; arcs $a \to b \to c \to a$, $a \to u_i \to d \to x \to a$ ($i = 1, \dots, k$), and $x \to c$.
   - Strongly connected, oriented, strong-in-domination-free, with **unique local in-king $b$** (every $u_i \in U(b)$ is blocked).
   - Exact deficits: $\Delta(\{b\}) = \Delta^*(\{b\}) = k - 3 \to +\infty$.
   - **$G_4$ ($n = 9$, odd, threshold $0$):** $\Delta(\{b\}) = \Delta^*(\{b\}) = +1 > 0$.
   - **$G_5$ ($n = 10$, even, threshold $1$):** $\Delta(\{b\}) = \Delta^*(\{b\}) = +2 > 1$.
   - Refutes universal local-in-king discharging/averaging (even with iterated peeling $\Delta^*$ and minimum-$d^-$/minimal-$N^-$ king selection).
3. **Bounded-Size Seed Refutation WITH a Local In-King — Family $H_k(3r - 2)$ ($n = 4 + (3r-2) + k$):**
   - Replaces $d \to x$ in $G_k$ with a directed path $d_1 \to d_2 \to \dots \to d_L \to x$ of length $L = 3r - 2$.
   - Any unblocked seed touching the outer $(L+3)$-cycle requires size $\ge \lceil (L+3)/3 \rceil = r + 1$; all unblocked seeds of size $\le r$ are of the form $\{b\} \cup U'$ ($U' \subseteq \{u_1, \dots, u_k\}$) and suffer unbounded deficit $\Delta(S) \ge \Delta^*(S) \to +\infty$ as $k \to \infty$.
   - Verified explicitly: **$H_4(4)$ ($n = 12$, even, thr $1$)** has $\min_{|S| \le 2} \Delta^*(S) = +2 > 1$; **$H_4(7)$ ($n = 15$, odd, thr $0$)** has $\min_{|S| \le 3} \Delta^*(S) = +1 > 0$.
4. **100% Unblocked 1-Step Deficit Refutation — Family $U_{C_9(1,4,7), r}$ ($n = 9(1 + r)$):**
   - Base $A = C_9(1, 4, 7) \cong C_3[E_3]$; attach $r$ vertices $b_{i, 1}, \dots, b_{i, r}$ to each $i \in \mathbb{Z}_9$ with arcs $i \to b_{i, t} \to (i - 1) \bmod 9$.
   - Strongly connected, oriented, strong-in-domination-free, and **100% unblocked** (every vertex is a local in-king).
   - For 1-step $\Delta$: every $a \in A$ has $\Delta(\{a\}) = r - 5$ ($X = 7 + 2r, U = 3r, A = 0, I = 0$) and every $b \in B$ has $\Delta(\{b\}) = r - 2$. Thus at **$r = 6$ ($n = 63$, odd, thr $0$)**, $\min_v \Delta(\{v\}) = +1 > 0$; at **$r = 7$ ($n = 72$, even, thr $1$)**, $\min_v \Delta(\{v\}) = +2 > 1$.
   - **Sharp separation from $\Delta^*$:** On the exact same family, iterated source peeling cascades around the $B_i$ groups to give deeply negative $\Delta^*(\{v\}) \to -\infty$ (verified: $r=6 \implies A:-21, B:-37$; $r=7 \implies A:-24, B:-44$). Whether every unblocked source-free digraph satisfies $\min_v \Delta^*(\{v\}) \le 1 - (n \bmod 2)$ remains open (0 failures across all tested families and SA for $n = 6..14$).

---

## 4. Verification Artifacts
- `scratch/sqk-lane-seed-discharging/verify_all.py` — exact integer-arithmetic verifier (all 7 test suites pass).
- `scratch/sqk-lane-seed-discharging/sa_seed_deficit.cpp` — exhaustive $n = 4$ general, $n = 5$ oriented, named digraphs, and multi-mode SA engine.
- `scratch/sqk-lane-seed-discharging/probe_deep_seeds.cpp` — exhaustive $n = 6$ oriented ($14.35\text{M}$ digraphs) and $G_k, H_k(L)$ sweeps.
- `scratch/sqk-lane-seed-discharging/probe_unblocked_and_min_n.cpp`, `test_unblocked_claim.cpp`, `test_unblocked_circulant.py`, `find_unblocked_delta_ce.py` — unblocked digraph probes and construction discovery.
