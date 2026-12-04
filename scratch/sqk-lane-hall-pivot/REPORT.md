# Minimum-QK Hall Expansion & Hall-Deficiency Pivot Engine — Report

## Executive Summary

We investigated direct integral routes to the Small Quasi-Kernel Conjecture ($2|Q| \le |V|$) via Hall matching conditions (H1), (H2), (H3), undirected distance-$\le 2/3$ Hall (`Hd2`/`Hd3`), and Hall-deficiency replacement pivots.

1. **Complete Universal Refutation of (H1), (H2), (H3), and `Hd2` — Even for Strongly Connected Oriented Digraphs (Target 1):**
   - **(H1) Strict In-Hall** ($\forall A \subseteq Q,\; |N^-_D(A)| \ge |A|$) fails for **every** quasi-kernel $Q \in \mathcal{Q}(D)$ on:
     - $T_1$ ($n=6$, oriented with sinks, $\gamma_{QK}=2$, exact smallest counterexample; exhaustive check proves H1 holds for all min QKs on $n \le 5$),
     - `SinkFree_Ori_T1+C3` ($n=9$, oriented source-free & sink-free, $\gamma_{QK}=3$),
     - **`SC_Bridge_T2` ($n=13$, strongly connected oriented, $\gamma_{QK}=4$)** — and `SC_Bridge_Tk` ($n=3k+7$) achieves H1 deficiency $\ge k-1$ on every QK.
   - **(H2) Full-Neighborhood Hall** ($\forall A \subseteq Q,\; |N^-_D(A) \cup N^+_D(A)| \ge |A|$) fails for **every** quasi-kernel on:
     - $T_2$ ($n=9$, oriented with sinks, $\gamma_{QK}=3$; extends prior min-QK finding `sc_970a783999333514766c47f161ae6b366e625ff34e29b76b30f6a87b111021c6` to all QKs),
     - `SinkFree_Ori_T3+C3` ($n=15$, sink-free oriented, $\gamma_{QK}=5$),
     - **`SC_Bridge_T3` ($n=16$, strongly connected oriented, $\gamma_{QK}=5$)** — deficiency $\ge k-2$ on `SC_Bridge_Tk`.
   - **(H3) 2-Step Out-or-In Hall** ($\forall A \subseteq Q,\; |(N^-_D(A) \cup N^+_D(A) \cup N^{++}_D(A)) \setminus Q| \ge |A|$) fails for **every** quasi-kernel on:
     - $T_2$ ($n=9$, sinks),
     - `SinkFree_Ori_T3+C3` ($n=15$, sink-free oriented),
     - **`SC_Bridge_T4` ($n=19$, strongly connected oriented, $\gamma_{QK}=6$)** — deficiency $\ge k-3$ on `SC_Bridge_Tk`.
   - **`Hd2` (Underlying Undirected Distance-$\le 2$ Hall)** fails for **every** quasi-kernel on $T_3$ ($n=12$, $\gamma_{QK}=4$).
   - **Fractional Hall for a fixed $Q$** is equivalent to integral Hall by bipartite matching duality (König–Egerváry / Birkhoff–von Neumann) and is refuted by the exact same digraphs.

2. **Unconditional Theorems & Hall-Deficiency Pivot Anatomy (Target 2):**
   - **Theorem 1 (Unconditional H2 for $\gamma_{QK}(D) \le 2$):** Every minimum-size QK $Q^*$ with $|Q^*| \le 2$ in any finite loopless source-free digraph satisfies (H2). Sharp: (H1) fails at $|Q^*|=2$ on $T_1$ ($n=6$), and (H2) fails at $|Q^*|=3$ on $T_2$ ($n=9$).
   - **Theorem 2 (Strict Out-Hall & H2 for Out-Kernel Digraphs):** If a finite loopless source-free digraph $D$ admits an out-kernel $K$ ($V = K \cup N^+_D(K)$), greedy pruning yields a quasi-kernel $Q^* \subseteq K$ in which every $q \in Q^*$ has a private out-neighbor $w_q \in N^+_D(q) \setminus N^+_D(Q^* \setminus \{q\})$, proving Strict Out-Hall, (H2), and $2|Q^*| \le |V|$. Sharp for (H1): out-kernel minimum QKs can fail (H1) on $n=7$ general (`[16,32,72,3,0,0,12]`) and $n=8$ oriented (`[128,80,40,3,12,0,0,0]`).
   - **Theorem 3 (Hall-Deficiency Replacement Dichotomy):** If $Q^*$ is a minimum-size QK and $A \subseteq Q^*$ satisfies $|U| < |A|$ ($U = N^-_D(A)$) where $D[U]$ has an out-kernel $K \subseteq U$, then either (i) $K$ is adjacent to $Q^* \setminus A$, or (ii) $N^+_D(A) \cup N^{++}_D(A) \not\subseteq N^{\le 2}_D((Q^* \setminus A) \cup K)$ (and when $K$ 1-dominates $A$, only $N^{++}_D(A)$ can be orphaned). For sinks $A$, (ii) is empty so (i) is forced.
   - **Generalized CL Pivot (P1):** On random oriented source-free digraphs ($n=6..9$), seeding Generalized CL with an out-kernel $K \subseteq U$ strictly reduces $|Q|$ in 811/1222 (66.4%) non-minimum H1-deficient QKs, while 100% (121/121) of H1-deficient minimum QKs had $|A|=2, |U|=1$, out-kernel $K=U$, and private $N^{++}(A)$ targets.

3. **Strongest Surviving Integral Hall Conjectures (Target 3):**
   - **`Hd3` (Underlying Undirected Distance-$\le 3$ Hall):** **0 failures** across all benchmarks, exhaustive $n \le 5$, 55,600 random digraphs ($n=6..12$), targeted SA ($n=8,10,12$), and all `T_k`, `SinkFree_Ori_Tk+C3`, `SC_Bridge_Tk` ($k=1..4$). (Matches open diagnostic in `SQK-DISTANCE3.md`; we proved `Hd2` is strictly false.)
   - **Tight-Digraph ($\gamma_{QK}(D) = \lfloor n/2 \rfloor$) Hall:** Across 782 tight oriented digraphs ($n \le 5$), $C_4, C_5, C_7$, and 2,897 tight digraphs found by SA on $n=7, 9$, **`H1_any`, `H2_any`, and `H2_allmin` had 0 failures** (while `H1_allmin` failed 858 times at $n=7$, e.g. `[16,32,72,3,0,0,12]`).

---

## 1. Exact Counterexample Families (Verified by `verify_all.py`)

### Family A: Core $C_3$ + $k$ Private Sinks ($T_k$, $n = 3 + 3k$)
Vertices: core $0 \to 1 \to 2 \to 0$, and disjoint independent sink classes $L_0, L_1, L_2$ of size $k$ with arcs $i \to L_i$.
- Every QK contains exactly one core vertex $i$ and all of $L_{i-1 \bmod 3}$ (distance 3 from $i$), so $\gamma_{QK}(T_k) = k + 1 < n/2$.
- For $A = \{i\} \cup L_{i-1}$ ($k=1$, $T_1$, $n=6$): $N^-(A) = \{i-1\}$ (size $1 < 2$), so **H1 fails for every QK**.
- For $A = L_{i-1}$ ($k \ge 2$): $N^-(A) = \{i-1\}$, $N^+(A) = N^{++}(A) = \emptyset$, so **H1, H2, H3 fail for every QK** with deficiencies $k, k-1, k-1$.
- For $k \ge 3$ ($T_3$, $n=12$): undirected distance $\le 2$ from $L_{i-1}$ inside $V \setminus Q$ is $\{i-1, i+1\}$ (size $2 < 3$), so **`Hd2` fails for every QK**.

### Family B: Sink-Free Oriented (`SinkFree_Ori_Tk+C3`, $n = 6 + 3k$)
Take $T_k$, add a directed triangle $x \to y \to z \to x$, and add arcs $v \to x$ for all $v \in L_0 \cup L_1 \cup L_2$.
- Oriented, source-free, and **sink-free** ($\delta^-, \delta^+ \ge 1$).
- Every QK contains one core vertex $i$, all of $L_{i-1}$, and one vertex of $\{y, z\}$ ($\gamma_{QK} = k + 2$).
- For $A = L_{i-1}$: $N^-(A) = \{i-1\}$, $N^+(A) = \{x\}$, $N^{++}(A) = \{y\}$.
  - $k=1$ ($n=9$): **H1 fails for every QK** (`best_def = 1`).
  - $k=3$ ($n=15$): **H1, H2, H3 fail for every QK** (`best_def = 3, 1, 1`).

### Family C: Strongly Connected Oriented (`SC_Bridge_Tk`, $n = 7 + 3k$)
Take `SinkFree_Ori_Tk+C3` and add one bridge vertex $b$ with arcs $z \to b$, $b \to 0$, $1 \to b$, $2 \to b$.
- **Strongly connected, oriented, source-free, sink-free.**
- Why $b \notin Q$ for every QK $Q$: $b$ is adjacent to $\{0, 1, 2, z\}$, so $b \in Q$ forbids $0, 1, 2$, yet $N^{\le 2}_+(b) = \{b, 0, 1\} \cup L_0$ misses vertex $2$, whose only in-neighbor is $1$ (forbidden).
- Why every QK contains some entire $L_i$: since $b \notin Q$, covering $\{0, 1, 2\}$ requires a core vertex $i \in \{0, 1, 2\}$ (even if $z \in Q$, $z \to b \to 0$ reaches only $0$ at dist 2, missing $1, 2$ and $L_0$). Any core vertex $i$ misses $L_{i-1 \bmod 3}$ (and $z$ is at dist 3 from $L_0$), forcing $L_{i-1} \subseteq Q$.
- For $A = L_{i-1}$ ($|A| = k$): $|N^-(A)| = 1$, $|N(A)| = 2$, $|(N^-(A) \cup N^+(A) \cup N^{++}(A)) \setminus Q| \le 3$.
  - $k=2$ ($n=13$): **H1 fails for every QK** (`best_def = 1`).
  - $k=3$ ($n=16$): **H1, H2 fail for every QK** (`H2 best_def = 1`).
  - $k=4$ ($n=19$): **H1, H2, H3 fail for every QK** (`H3 best_def = 1`).

---

## 2. Unconditional Proofs

### Theorem 1 (H2 for $\gamma_{QK}(D) \le 2$)
Let $D = (V, A)$ be a finite loopless source-free digraph and $Q^* \in \mathcal{Q}(D)$ a minimum-size QK with $|Q^*| \le 2$. Then $Q^*$ satisfies (H2).
- *Proof:* If $|Q^*| = 1$, $|N(q)| \ge |N^-(q)| \ge 1$. If $|Q^*| = 2$ and $|N(Q^*)| \le 1$, then since $D$ is source-free, $N(Q^*) = \{u\}$ with $u \to q$ for both $q \in Q^*$. Since $u \notin Q^*$ and $Q^*$ is a QK, some $q \in Q^*$ reaches $u$, forcing $q \to u$. Then $V = N^{\le 2}_+(Q^*) = Q^* \cup \{u\} \cup N^+(u) = N^+[u]$, so $\{u\}$ is a 1-vertex QK, contradicting $|Q^*| = 2$. $\blacksquare$

### Theorem 2 (Strict Out-Hall & H2 for Out-Kernel Digraphs)
Let $D = (V, A)$ be a finite loopless source-free digraph admitting an out-kernel $K$ ($K$ independent and $V = K \cup N^+_D(K)$). Start with $Q = K$; while there exists $q \in Q$ with $N^+_D(q) \subseteq N^+_D(Q \setminus \{q\})$, delete $q$ from $Q$. Let $Q^* \subseteq K$ be the resulting set.
- *Proof:* By invariance, $N^+_D(Q^*) = N^+_D(K) = V \setminus K$.
  1. Every $q \in Q^*$ has a private out-neighbor $w_q \in N^+_D(q) \setminus N^+_D(Q^* \setminus \{q\}) \subseteq V \setminus K \subseteq V \setminus Q^*$. Thus $q \mapsto w_q$ is an injection $Q^* \hookrightarrow V \setminus Q^*$ via out-arcs, giving Strict Out-Hall, (H2), and $2|Q^*| \le |V|$.
  2. $Q^* \subseteq K$ is independent. Every $v \in V \setminus K$ is 1-dominated by $Q^*$. Every $k \in K \setminus Q^*$ has an in-neighbor $u \in N^-_D(k)$ (source-free), and $u \in V \setminus K = N^+_D(Q^*)$ (since $K$ is independent), so $q \to u \to k$ 2-dominates $k$. Hence $Q^* \in \mathcal{Q}(D)$. $\blacksquare$
- *Sharpness for (H1):* In the 7-vertex general digraph `out=[16,32,72,3,0,0,12]` and 8-vertex oriented digraph `out=[128,80,40,3,12,0,0,0]`, $Q^* = \{0,1,2\}$ is both a minimum-size QK ($\gamma_{QK} = 3$) and an out-kernel, yet fails (H1) ($N^-(0) = N^-(1) = \{3\}$) while satisfying Strict Out-Hall and (H2).

### Theorem 3 (Hall-Deficiency Replacement Dichotomy)
Let $Q^*$ be a minimum-size QK and $A \subseteq Q^*$ satisfy $|U| < |A|$ ($U = N^-_D(A)$). If $D[U]$ admits an out-kernel $K \subseteq U$, then either $N_D(K) \cap (Q^* \setminus A) \neq \emptyset$ or $N^+_D(A) \cup N^{++}_D(A) \not\subseteq N^{\le 2}_D((Q^* \setminus A) \cup K)$ (and when $K$ 1-dominates $A$, only $N^{++}_D(A)$ can be orphaned).
- *Proof:* Since $K$ is an out-kernel of $D[U]$, $K$ is independent and $U \subseteq N^+_{D[U]}[K]$, so $A \subseteq N^{\le 2}_D(K)$. If neither obstruction holds, $(Q^* \setminus A) \cup K$ is an independent set 2-dominating $V$ of size $|Q^*| - |A| + |K| \le |Q^*| - |A| + |U| < |Q^*|$, contradicting minimality of $Q^*$. $\blacksquare$

---

## 3. Benchmarks & Scope Notes

- **Benchmarks verified:** $C_4, C_5, C_6, C_7, C_7(1,2), C_9(1,4), \mathrm{Paley}_7^+$ ($n=14$, H1 fails for all 70 QKs, H2 holds), $(K_{2,2,2,2,1}^*)^+$ ($n=18$, H1/H2/H3 hold), $T_1..T_4$, `SinkFree_Ori_T1..T4+C3`, `SC_Bridge_T1..T4`.
- **Not present in checkout:** `GKTY-14`, `D_9`, and `YK1` ($n=43$) did not exist in the repository checkout and were not fabricated.
- **Verification scripts:**
  - `scratch/sqk-lane-hall-pivot/probe_hall_qk.cpp`
  - `scratch/sqk-lane-hall-pivot/probe_constructions.py`
  - `scratch/sqk-lane-hall-pivot/probe_pivots_and_tight.py`
  - `scratch/sqk-lane-hall-pivot/probe_tight_and_outkernel.cpp` & `probe_outkernel_sa.cpp`
  - `scratch/sqk-lane-hall-pivot/verify_all.py` (exact independent verifier — all 11 assertions passed)
