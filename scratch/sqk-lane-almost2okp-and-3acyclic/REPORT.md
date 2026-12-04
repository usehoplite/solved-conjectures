# Independent Audit of Lane 148 & Almost-2-OKP / General 3-Acyclic SQK

All artifacts live strictly under `scratch/sqk-lane-almost2okp-and-3acyclic/` with zero tracked repository modifications. Exact integer and `fractions.Fraction` verification is in `verify_all.py` (exit code 0).

---

## 1. PROVED Theorems & Independent Audits

### 1.1 Independent Audit of Lane 148 (`sc_4871a5157dcb0fad23464e0d79ac4e85bf254bc4a80c49434c2af35e5874266c`) Target 2
1. **Theorem 2.1 (Min-$|A_3|$ Boundary Absorption) — Audited 100% Airtight + Sharp Separation Catch:**
   - *Proof:* For any finite loopless digraph $D$ (arbitrary digons & sinks, even without source-freeness) and any 3-acyclic partition $V = A_1 \sqcup A_2 \sqcup A_3$ minimizing $|A_3|$, if some $v \in A_3$ lacked an in-neighbor in $A_1$ (no arc $u \to v$ with $u \in A_1$, which also rules out digons $u \leftrightarrow v$), then $v$ would be a source in $D[A_1 \cup \{v\}]$, keeping $D[A_1 \cup \{v\}]$ acyclic and contradicting minimality of $|A_3|$. Symmetrically $v \in N^-_D(A_1)$ (else $v$ is a sink in $D[A_1 \cup \{v\}]$) and $v \in N^+_D(A_2) \cap N^-_D(A_2)$. Hence $A_3 \subseteq N^+_D(H)$ for $H = D[A_1 \sqcup A_2]$.
   - **Sharp Audit Catch:** Minimality of $|A_3|$ (or explicit $A_3 \subseteq N^+_D(H)$) is strictly necessary for Lane 129 Theorem 2. On $P_7^{\mathrm{ori}}$ ($n = 15$, 0 disjoint QK pairs), the non-minimal partition $A_3 = \{0, z_0\}$ has $H = D - A_3$ **source-free and 2-acyclic**, yet $z_0 \notin N^+_D(H)$ (since $N^-_D(z_0) = \{0\} \subseteq A_3$). Under true Case-1 ($H$ source-free AND $A_3 \subseteq N^+_D(H)$), $P_7^{\mathrm{ori}}$ has `true_case1 = False` and `sf_at_min = 0` ($\min|A_3| = 1$).
2. **Lemma 2.2a (2-OKP Covered-Source Half-Completion) — Audited 100% Airtight & Strengthened to Two-Set Lemma 2.2a+:**
   - For EVERY finite loopless 2-OKP digraph $R = A_1 \sqcup A_2$ (possibly empty, with isolated vertices, sources $\mathrm{Src}(R)$, arbitrary digons & sinks), the Lane 100 Shift + OKP-Pair construction produces **two disjoint** independent sets $Q_1, Q_2 \subseteq V(R)$ ($|Q_1| + |Q_2| \le |V(R)|$) such that:
     - $Q_1$ 2-reaches ALL of $V(R)$ (with $\mathrm{Src}(R) \subseteq Q_1$),
     - $Q_2$ 2-reaches ALL of $V(R) \setminus \mathrm{Src}(R)$ (with $Q_2 \cap \mathrm{Src}(R) = \emptyset$),
     - $N^+_R[Q_1] \cup N^+_R[Q_2] = V(R)$.
   - Taking the smaller of $Q_1, Q_2$ yields Lemma 2.2a immediately ($|Q_R| \le \lfloor |V(R)|/2 \rfloor$). Verified on empty, isolated, and 200 random digon/sink/source-bearing 2-OKP digraphs.
3. **Theorem 2.2 (Almost-2-OKP $R_x$ Lifting) & Proposition 2.3 (No $\le 3$-QK `StrongSim` on 0-disjoint-pair digraphs) — Audited 100% Airtight:**
   - Prop 2.3 follows in 3 lines from $\Pr[v \in Q] \le 1/2$ alone: if $\lambda = \sum_{i=1}^3 p_i \delta_{Q_i}$ has $\sum p_i = 1$ and $Q_i \cap Q_j \neq \emptyset$ for all $i < j$, picking $v_{ij} \in Q_i \cap Q_j$ gives $p_1+p_2 \le 1/2$, $p_2+p_3 \le 1/2$, $p_3+p_1 \le 1/2$, summing to $2 \le 3/2$, contradiction.
   - Verified exact uniform 4-QK `StrongSim` certificates (`[[0,8,10,12,13], [1,7,11,13], [4,7,8,9,10], [6,9,11,12]]`, $\max \Pr[v \in Q] = 1/2$, $\min \Pr[v \in N^+[Q]] = 1/2$) on both $P_7^{\leftrightarrow}$ ($n=14$, 57 QKs, 0 disjoint pairs) and $P_7^{\mathrm{ori}}$ ($n=15$, 56 QKs, 0 disjoint pairs).

---

### 1.2 New Unconditional Theorems for Almost-2-OKP ($D = H \cup \{x\}$, $H$ 2-OKP, Arbitrary Digons & Sinks)

Let $D = H \cup \{x\}$ be any finite loopless source-free digraph where $H = D - \{x\}$ is 2-OKP (arbitrary digons & sinks). Note first that Almost-2-OKP does **not** always admit Two Disjoint QKs ($P_7^{\leftrightarrow}$ and $P_7^{\mathrm{ori}}$ both have $\min|A_3| = 1$, hence are Almost-2-Acyclic / Almost-2-OKP with 0 disjoint QK pairs).

- **Theorem 1.1 (Standalone Active-Source Peeling + Two-Set 2-OKP Reduction on $R_x$):**
  If $d = d^+_D(x) = 0$ or $H$ is source-free, $D$ admits Two Disjoint QKs (hence $|Q| \le \lfloor n/2 \rfloor$). Otherwise ($d \ge 1$ and $S_H = \mathrm{Src}(H) \neq \emptyset$), run Greedy Active-Source Peeling on the 2-OKP subdigraph $R_x = D - N^+_D[x]$: repeatedly add a source $s$ with $d^+_R(s) \ge 1$ to $I_x$ and delete $N^+_R[s]$, obtaining $|N^+_{R_x}[I_x]| \ge 2|I_x|$, isolated remainder $S_{\mathrm{iso}}(x)$, and source-free 2-OKP core $R_{\mathrm{sf}}(x)$ with Two Disjoint QKs $Q_1, Q_2$. Set $B_i = I_x \cup Q_i$ ($i \in \{1, 2\}$):
  - If $B_i \cap N^-_D(x) = \emptyset$, then $Q^{(i)} = \{x\} \cup B_i$ is a valid QK of $D$.
  - If $B_i \cap N^-_D(x) \neq \emptyset$, then $Q^{(i)} = B_i \cup U_i$ (where $U_i = S_{\mathrm{iso}}(x) \setminus N^{+,2}_D[B_i]$) is a valid QK of $D$.
  - **Both-Miss or One-Hit/One-Miss Closure:** If at least one of $B_1, B_2$ misses $N^-_D(x)$, then $|Q^{(1)}| + |Q^{(2)}| \le n$ (in fact $\le n - d \le n - 1$ in the one-hit/one-miss case!), so $\min(|Q^{(1)}|, |Q^{(2)}|) \le \lfloor n/2 \rfloor$ **unconditionally and standalone** (zero smaller-order SQK induction!).
  - **Forced Both-Hit Deficit:** Hence `peel_Rx` can fail ONLY when BOTH $B_1, B_2$ hit $N^-_D(x)$ AND $U := U_1 \cap U_2 \subseteq S_{\mathrm{iso}}(x) \cap \mathrm{Src}(R_x)$ satisfies
    $$|U| \ge d^+_D(x) + 2 + \mathbf{1}[n \text{ even}] + (|N^+_{R_x}[I_x]| - 2|I_x|) + (|R_{\mathrm{sf}}(x)| - |Q_1| - |Q_2|).$$

- **Theorem 1.2 ($Y \subseteq S_H$ Cancellation Closure via `peel_H`):**
  In the residual Both-Hit case of Theorem 1.1, let $Y := N^+_D(x) \cap N^-_D(U) \subseteq N^+_D(x)$ (so $U \subseteq N^+_D(Y)$). Whenever $Y \subseteq S_H$ (all in-neighbors of $U$ are sources of $H$), running `peel_H` (peeling $S_H$ first, then active sources of $H$) deletes $U$ with surplus $|N^+_H[I_H]| - 2|I_H| \ge |U| - |Y|$ while $|S_H^{\mathrm{iso}}| \le d^+_D(x) - |Y|$. The $d^+_D(x)$ terms cancel identically ($n - 1 - |U| + |Y| + |S_H^{\mathrm{iso}}| \le n - 3 < n$), yielding a QK of size $\le \lfloor n/2 \rfloor$ unconditionally!
  *(Open residual case for 100% standalone Almost-2-OKP proof: when `peel_Rx` fails AND $Y \not\subseteq S_H$ AND `peel_H` has $|S_H^{\mathrm{iso}}| \ge 2$ with $R_{\mathrm{sf}}(H) \cup \{x\}$'s disjoint pair avoiding both $x$ and $N^-_D(x)$.)*

---

### 1.3 New Unconditional Theorems for General 3-Acyclic / 3-OKP ($\vec{\chi}(D) \le 3$, Arbitrary Digons & Sinks)

- **Theorem 2.1 (Minimum-Order Lower Bound for Single-Core Oriented Almost-2-Acyclic True-Case-1 Failure):**
  Every oriented (digon-free) Almost-2-Acyclic ($\min|A_3| = 1$) digraph $D$ with a single minimal non-2-acyclic core $C$ and `true_case1 = False` satisfies $|V(D)| \ge 2|C| \ge 14$.
  *Proof:* Every oriented digraph on $\le 6$ vertices is 2-acyclic, so $|C| \ge 7$, and every $v \in C$ has $d^-_C(v) \ge 2$. Since $D - \{v\}$ is 2-acyclic for each $v \in C$, `true_case1 = False` forces a private source $s_v \in \mathrm{Src}(D - \{v\})$ with $N^-_D(s_v) = \{v\}$. The vertices $\{s_v : v \in C\}$ are pairwise distinct and disjoint from $C$, giving $|V(D)| \ge 2|C| \ge 14$. **Sharp at $n = 14$ via `P7_14_ori`!**

- **Theorem 2.2 (Iterative $K_3$-Peeling + Two-Set 2-OKP Lifting for General 3-OKP / 3-Acyclic):**
  For ANY finite loopless source-free 3-OKP digraph $D = A_1 \sqcup A_2 \sqcup A_3$ (arbitrary digons & sinks), let $K_3 = \mathrm{OK}(D[A_3])$ and run Greedy Active-Source Peeling on the 2-OKP subdigraph $R = D - N^+_D[K_3]$, yielding $I, S_{\mathrm{iso}}, R_{\mathrm{sf}}$ and Two Disjoint QKs $Q_1, Q_2$ of $R_{\mathrm{sf}}$. For each $i \in \{1, 2\}$, initialize $B_i = I \cup Q_i$, $K^{(0)} = K_3 \setminus N^+_D(B_i)$, $U^{(0)} = \emptyset$, and iterate $U^{(t+1)} = U^{(t)} \cup (S_{\mathrm{iso}} \setminus N^{+,2}_D[B_i \cup K^{(t)} \cup U^{(t)}])$, $K^{(t+1)} = K^{(t)} \setminus N^+_D(U^{(t+1)})$ until fixed point.
  1. The iteration terminates in $\le |K_3| + 1$ steps and **ALWAYS outputs a valid QK $Q^{(i)}$ of $D$** for both $i \in \{1, 2\}$.
  2. **Half-Closure Corollary:** If both $B_1, B_2$ miss $N^-_D(K_3)$ and $|N^+_D(K_3)| + |S_{\mathrm{iso}}| \ge |K_3|$, or if one misses and one hits with $|N^+_D(K_3)| \ge |K_3| - 1$, then $\min(|Q^{(1)}|, |Q^{(2)}|) \le \lfloor n/2 \rfloor$ unconditionally.

---

## 2. Exact Finite Certificates (Verified in `verify_all.py`)

| Witness | Order $n$ | Properties | Key Result |
|---|---:|---|---|
| $P_7^{\leftrightarrow}$ | 14 | Digon SC, 3-acyclic ($\min|A_3|=1$), 57 QKs | 0 disj pairs; exact 4-QK `StrongSim` ($1/2, 1/2$); Thm 2.2 QK size $4 \le 7$ |
| $P_7^{\mathrm{ori}}$ | 15 | Oriented SC, 3-acyclic ($\min|A_3|=1$), 56 QKs | 0 disj pairs; `any_sf_H=True` vs `true_case1=False`; 4-QK `StrongSim` ($1/2, 1/2$); Thm 2.2 QK size $4 \le 7$ |
| `P7_14_ori` | 14 | Oriented SC, 3-acyclic ($\min|A_3|=1$) | **New smallest** oriented SC 3-acyclic with `true_case1=False` (`sf_at_min=0`); 378 disj pairs; QK size $4 \le 7$ |
| `W17_RxHDu` | 17 | Oriented sf Almost-2-Acyclic | Breaks naive non-peeled `Rx + H + Du` ($11 > 8$); closed to size $2 \le 8$ by `peel_Rx` & `peel_H` |
| `W10_peelRx` (sink & SC) | 10 | Oriented Almost-2-Acyclic (both sink-bearing & sink-free SC) | Breaks `peel_Rx` alone ($6 > 5$); closed to size $2 \le 5$ by `peel_H` via Theorem 1.2 |

---

## 3. Empirical Search Evidence (Not Proof)

- **Almost-2-OKP (`probe_almost2okp.cpp`, `sa_almost2okp.cpp`, `probe_peel_almost2okp.cpp`, `sa_peel_sinkrich.cpp`):**
  - Random Almost-2-OKP ($n = 5 \dots 24$, digons & sinks): 80,000 instances (43,344 hard cases) — naive `Rx+H+Du` had 0 fails (later broken by hand-crafted `W17_RxHDu`).
  - Adversarial SA on `peel_Rx` alone: 0 / 270,458 fails (broken by hand-crafted `W10_peelRx`).
  - Sink-rich adversarial SA on `peel_Rx + peel_H`: **0 / 324,841 fails** (general $Y \not\subseteq S_H$ proof remains open).
- **General 3-Acyclic (`probe_3acyclic.cpp`, `probe_min_case1_and_k3peel.cpp`, `search_3acyc_n11_13_and_k3iter.cpp`):**
  - Iterative $K_3$-Peeling (Theorem 2.2): **0 / 159,276 invalid QKs** and **0 / 26,546 3-permutation SQK failures** across random 3-acyclic digraphs ($n = 6 \dots 24$, digons & sinks).
  - SA search for oriented SC 3-acyclic `true_case1 = False` at $n = 10, 11, 12, 13$: 7,857 evaluations found 0 failures (min true-Case-1 counts: 8, 18, 48, 56), consistent with $n = 14$ (`P7_14_ori`) being minimum.
