# SQK Lane 162 Report — Independent Audit of Lane 160 & Satisfiability of (Theorem 2.1+ $\wedge$ Clean-Source Domination Exclusion) on Oriented Sink-Free Digraphs

## Executive Summary

1. **Target 1 — Independent Audit of Lane 160 (`sc_5175d90cea086295f7af6c70cc4fe9c5af8169317836072e8bc74d3e0721d4f2`): 100% AIRTIGHT.**
   - **Theorem 2.A (Even-$n$ Hereditary $N^+(s) \subseteq N^-(N^-(s))$ Min-CE Closure):** Confirmed airtight across arbitrary digons, sinks, and non-empty residuals, with an exact digon sharpening to $N^+(s) \subseteq N^-(s) \cup N^-(N^-(s))$ (`60/60` constructive lifts verified in Suite 1).
   - **Theorem 3.2 (3-OKP Case-H3 Arbitrary-$I_H$ Closure):** Confirmed airtight (`|K_1| + |K_2| \le n - \mathrm{surplus}_H - |R_1| - |R_2| \le n` whenever $|N^-_D(a) \cap (T_1 \cup T_2) \cap A_3| \le 1$, arbitrary digons & sinks; `100/100` constructive instances verified in Suite 2).
   - **Refutation Families `G3_ori_sf(m)` and `SF_ORI_H1b(k)`:** Independently reconstructed and verified in Suite 3 (`G3_ori_sf(m)`: $n = 3m+12$, 0 sinks/digons, all 6 permutations of 2-Redundant $K_3$-Pruning — even under full inclusion-minimal pruning — return $3m+1$, sharp at $m=4, n=24$ with $13 > 12$, ratio $\to 1$, true QK $= 3$; `SF_ORI_H1b(k)`: $n = 14+3k$, 0 sinks/digons, sharp at $k=7, n=35$ with $18 > 17$, ratio $\to 2/3$, true QK $= 4$, `peel_Rx+` valid, even $k$ killed by Theorem 2.A).

2. **Target 2 — Definitive Refutation of "No Oriented Sink-Free Digraph Satisfies Both Theorem 2.1+ and Clean-Source Domination Exclusion":**
   - We construct the explicit infinite 3-layer guarded oriented sink-free family **`G_guard_cycle(k, m, L)`** ($k \ge 3, m \ge 3, L \ge 2$, order $n = km(L+2)$), which has **0 digons, 0 sinks, 0 sources, and 0 transitive-out arcs**, and satisfies **BOTH Full Theorem 2.1+ AND Universal Clean-Source Domination Exclusion** across **every vertex and every greedy peeling order** if and only if
     $$(m - 2)(L - 1) \ge m + 3 + \mathbf{1}[km(L+2) \text{ is even}].$$
   - Minimal odd witness: **`G_guard_cycle(3, 3, 7)`** ($n = 81$ odd, $\Delta^+ = 10, \Delta^- = 20$, Thm 2.1+ min $= 0$, Clean-Dom $= 0/81$ fails, 2-Seed CL Repair min $= 0$, Thm U+ min $= +11$, explicit QK $H_0 \cup G_1$ of size $6 \le 40$).
   - Minimal $\Delta^+$ / even witness: **`G_guard_cycle(3, 4, 5)`** ($n = 84$ even, $\Delta^+ = 9, \Delta^- = 23$, Thm 2.1+ min $= 0$, Clean-Dom $= 0/84$ fails, 2-Seed CL Repair min $= 0$, Thm U+ min $= +11$, Thm 2.A $= 0$ hits, explicit QK $H_0 \cup G_1$ of size $8 \le 42$).
   - Strictly positive margin witnesses: **`G_guard_cycle(3, 4, 6)`** ($n = 96$ even, Thm 2.1+ min $= +2$, 2-Seed min $= +2$) and **`G_guard_cycle(3, 5, 5)`** ($n = 105$ odd, Thm 2.1+ min $= +4$, 2-Seed min $= +4$).
   - **Exact Diagnosis of What Kills `G_guard_cycle(k, m, L)`:** **$m$-Seed CL Repair on $H_0$** (Lane 146 Theorem 2.3) kills every member (both odd and even $n$) with exact margin $-(m + 3 + e)$, and **Even-$n$ Dominated-In-Twin** (Lane 146 Theorem 2.1) additionally kills every even-$n$ member via sibling leaves.
   - **Exact Guarded-Hub-Leaf $\Delta^+$ Barrier:** Adding Clean-Dom raises the exact `Fraction` barrier from unguarded $\min_{m \ge 3}(m + 1 + \frac{3}{m-2}) = \frac{13}{2} > 6$ ($\Delta^+ \ge 7$) to guarded $\min_{m \ge 3}(m + 2 + \frac{5}{m-2}) = \frac{17}{2} > 8$ ($\Delta^+ \ge 9$).

---

## 1. Independent Audit of Lane 160 (`sc_5175d90cea086295f7af6c70cc4fe9c5af8169317836072e8bc74d3e0721d4f2`)

### 1.1 Theorem 2.A — Even-$n$ Hereditary $N^+(s) \subseteq N^-(N^-(s))$ Min-CE Closure (AIRTIGHT)

**Theorem (Lane 160 Thm 2.A, sharpened for digons).** Let $D=(V,A)$ be a minimum-order finite loopless source-free counterexample to Full Integral SQK (arbitrary digons & sinks) with $n = |V|$ even. Then no vertex $s \in V$ satisfies both:
1. $D' = D - s$ is source-free, and
2. $N^+_D(s) \subseteq N^-_D(s) \cup N^-_D(N^-_D(s))$ (in particular, $N^+_D(s) \subseteq N^-_D(N^-_D(s))$).

**Proof.** Since $n = 2k \ge 4$ is even and $D'$ is source-free of order $2k-1$, minimality yields a quasi-kernel $Q'$ of $D'$ with $|Q'| \le \lfloor (2k-1)/2 \rfloor = k-1$. If $Q'$ already 2-reaches $s$ in $D$, then $Q'$ is a QK of $D$ of size $\le k-1 < k$, contradiction. Otherwise, $Q'$ does not 1-reach or 2-reach $s$ in $D$, so $Q' \cap (N^-_D(s) \cup N^-_D(N^-_D(s))) = \emptyset$. By (2), $Q' \cap N^+_D(s) = \emptyset$ as well. Hence $Q = Q' \cup \{s\}$ is independent in $D$, 2-reaches all of $V(D)$, and has $|Q| = |Q'| + 1 \le k = n/2$, contradiction. $\square$

*Edge cases checked:* Digons ($u \in N^+(s) \cap N^-(s)$) are automatically excluded from $Q'$; sinks ($N^+(s)=\emptyset$) recover Even-$n$ Zero-Sink; odd $n=2k+1$ fails because $\lfloor 2k/2 \rfloor + 1 = k + 1 > k$. Verified on `60/60` constructive lifts in Suite 1.

### 1.2 Theorem 3.2 — 3-OKP Case-H3 Arbitrary-$I_H$ Closure (AIRTIGHT)

**Theorem (Lane 160 Thm 3.2).** Let $D = H \cup A_3$ be a source-free 3-OKP digraph (arbitrary digons & sinks) where source-peeling $H$ yields $V(H) = I_H \sqcup B_H \sqcup S_{\mathrm{iso}}(H) \sqcup R_{\mathrm{sf}}(H)$ with $\mathrm{surplus}_H = |B_H| - |I_H| \ge 0$, $N^-_D(A_3) \subseteq R_{\mathrm{sf}}(H) \cup A_3$ (Case H3), and $D_{\mathrm{core}} = D[R_{\mathrm{sf}}(H) \cup A_3]$ has two disjoint QKs $C_1, C_2$ whose $N^+_{D_{\mathrm{core}}}[\cdot]$ union covers $A_3$. Let $T_i = C_i \cap A_3$ and $R_i = I_H \cap N^+_D(T_i)$. If $|N^-_D(a) \cap (T_1 \cup T_2)| \le 1$ for every $a \in I_H$, then $K_i = (I_H \setminus R_i) \cup C_i \cup U_i$ (where $U_i = S_{\mathrm{iso}}(H) \setminus N^{+,2}_D[(I_H \setminus R_i) \cup C_i]$) are valid QKs of $D$ satisfying
$$|K_1| + |K_2| \le n - \mathrm{surplus}_H - |R_1| - |R_2| \le n, \qquad \min(|K_1|, |K_2|) \le \lfloor n/2 \rfloor.$$

**Proof.** Independence of $K_i$ follows immediately from source-peeling of $H$, Case H3 ($N^-(A_3) \subseteq R_{\mathrm{sf}}(H) \cup A_3$), and the definitions of $R_i$ and $U_i$. Every $r \in R_i$ is 1-reached by $T_i$, so every $b \in B_H$ is 1-reached by $I_H \setminus R_i$ or 2-reached by $T_i$; hence $K_i$ is a valid QK of $D$. Because $T_1 \cap T_2 = \emptyset$ and $|N^-_D(a) \cap (T_1 \cup T_2)| \le 1$, we have $R_1 \cap R_2 = \emptyset$. For any $s \in S_{\mathrm{iso}}(H)$, an in-neighbor $x \in N^-_D(s)$ lies in $A_3$ (covered by $N^+_{D_{\mathrm{core}}}[C_1] \cup N^+_{D_{\mathrm{core}}}[C_2]$, so $s \notin U_1 \cap U_2$) or in $B_H$ (with $a \to x \to s$, $a \in I_H$, and since $R_1 \cap R_2 = \emptyset$, $a \notin R_i$ for some $i$, so $s \notin U_1 \cap U_2$). Thus $|U_1| + |U_2| \le |S_{\mathrm{iso}}(H)|$, and summing $|K_1| + |K_2|$ yields the stated bound. $\square$

Verified on `100/100` random digon/sink instances in Suite 2.

### 1.3 Refutation Families `G3_ori_sf(m)` and `SF_ORI_H1b(k)` (VERIFIED)

Independently reconstructed and verified in Suite 3 (`verify_all.py`):
- **`G3_ori_sf(m)`** ($n = 3m+12$, 0 sinks, 0 digons, $C_3$-symmetric 3-acyclic): all 6 permutations of iterative $K_3$-peeling return $\{b_{\pi(0)}\} \cup U_0 \cup U_1 \cup U_2$ of size $3m+1$, which is **inclusion-minimal** (cannot drop any vertex under full inclusion-minimal pruning!). Sharp at $m=3$ ($n=21$: $10 \le 10$); fails for all $m \ge 4$ ($m=4, n=24$: $13 > 12$; $m=10, n=42$: $31 > 21$; ratio $\to 1$), while $\{r_0, r_1, r_2\}$ is a QK of size $3$.
- **`SF_ORI_H1b(k)`** ($n = 14+3k$, 0 sinks, 0 digons, Almost-2-OKP Case H1b): sharp at $k=6$ ($n=32$: $16 \le 16$); fails both 2-order `peel_Rx` and 2-order `peel_H++` at size $4+2k > \lfloor n/2 \rfloor$ for all $k \ge 7$ ($n=35$: $18 > 17$; $n=44$: $24 > 22$; ratio $\to 2/3$), while $\{x, 4, 7, 10\}$ is a QK of size $4$, $N^-(x) \subseteq N^{++}(x)$ (`peel_Rx+` applicable), and even-$k$ members are killed by Theorem 2.A.

---

## 2. Exact Statements & Proofs of Theorem 2.1+ and Clean-Source Domination Exclusion

Let $D=(V,A)$ be a minimum-order source-free counterexample to Full Integral SQK of order $n$, with $e = \mathbf{1}[n \text{ even}]$. For any non-sink $v \in V$, set $H_0(v) = D - N^+_D[v]$ and $S_v = \mathrm{Src}(H_0(v))$. Repeatedly peel any non-isolated source $q \in Q_0$ of the remaining graph, deleting $\{q\} \cup N^+_{H_{\mathrm{rem}}}(q)$ (adding $N^+_{H_{\mathrm{rem}}}(q)$ to $P_0$), until every remaining source is isolated, partitioning $V(D)$ into
$$V(D) = \{v\} \sqcup N^+_D(v) \sqcup Q_0 \sqcup P_0 \sqcup S_{\mathrm{iso}}(v) \sqcup I_{\mathrm{cov}}(v) \sqcup V(H'),$$
where $S_{\mathrm{iso}}(v) = S_{\mathrm{final}} \cap S_v$, $I_{\mathrm{cov}}(v) = S_{\mathrm{final}} \setminus S_v$ (each vertex in $I_{\mathrm{cov}}(v)$ lost an in-neighbor in $P_0$ and is already 2-reached by $Q_0$), and $H'$ is source-free.

- **Exclusion A — Full Theorem 2.1+:** Taking a small QK $Q'$ of $H'$ ($|Q'| \le \lfloor |V(H')|/2 \rfloor$) and $Q_1 = Q_0 \cup Q'$, if $Q_1$ has no arc to $v$ then $\{v\} \cup Q_1$ is a valid QK of size $\le \lfloor n/2 \rfloor$ (since $v$ 2-reaches $S_{\mathrm{iso}}(v)$). Otherwise $Q_1 \cup S_{\mathrm{iso}}(v)$ is a valid QK of size $|Q_0| + |S_{\mathrm{iso}}(v)| + \lfloor |V(H')|/2 \rfloor$. Ruling out $\le \lfloor n/2 \rfloor$ forces:
  $$|S_{\mathrm{iso}}(v)| \ge d^+(v) + 2 + e + (|P_0| - |Q_0|) + |I_{\mathrm{cov}}(v)|.$$
- **Exclusion B — Universal Clean-Source Domination Exclusion (Lane 149 New Thm 1 + Lane 150 Lemma 1.1):** Since every $q_t \in Q_0$ was a source when peeled while $S_{\mathrm{iso}}(v)$ was still present, $N^+_D(S_{\mathrm{iso}}(v)) \cap Q_0 = \emptyset$ identically ($S_{\mathrm{clean}}(v) = S_{\mathrm{iso}}(v)$). If $N^+_D(v) \subseteq N^+_D(S_{\mathrm{iso}}(v))$, pick minimal $A \subseteq S_{\mathrm{iso}}(v)$ with $N^+_D(v) \subseteq N^+_D(A)$ ($|A| \le d^+(v)$). Then $A$ 1-reaches $N^+_D(v)$ and 2-reaches $S_{\mathrm{iso}}(v) \setminus A$:
  - *Case A:* $v \in N^{+,2}_D[A \cup Q_0] \implies Q = A \cup Q_0 \cup Q'$ has $2|Q| \le n - 1 \le 2\lfloor n/2 \rfloor$.
  - *Case B:* $v \notin N^{+,2}_D[A \cup Q_0]$ and $N^-_D(v) \cap V(H') \neq \emptyset \implies H'' = D[V(H') \cup \{v\}]$ is source-free and $Q = A \cup Q_0 \cup Q''$ has $2|Q| \le n \implies |Q| \le \lfloor n/2 \rfloor$.
  - *Case C:* Otherwise $v$ has an in-neighbor $u \in (S_{\mathrm{iso}}(v) \setminus A) \cup I_{\mathrm{cov}}(v)$, and $Q = A \cup \{u\} \cup Q_0 \cup Q'$ has $2|Q| \le n \implies |Q| \le \lfloor n/2 \rfloor$.
  Hence every non-sink $v$ must satisfy $N^+_D(v) \not\subseteq N^+_D(S_{\mathrm{iso}}(v))$.

Verified by `60` Thm 2.1+ and `60` Clean-Dom constructive lifts (arbitrary digons/sinks, odd & even $n$) in Suite 5.

---

## 3. Breakthrough Construction: `G_guard_cycle(k, m, L)` Satisfies BOTH Theorem 2.1+ and Clean-Dom

### 3.1 Definition
For integers $k \ge 3, m \ge 3, L \ge 2$, define the oriented sink-free source-free digraph **`G_guard_cycle(k, m, L)`** on $n = km(L+2)$ vertices partitioned into $k$ cyclic layers $c \in \mathbb{Z}_k$ of:
- $m$ **hubs** $H_c = \{h_{c,0}, \dots, h_{c,m-1}\}$,
- $m$ **guards** $G_c = \{g_{c,0}, \dots, g_{c,m-1}\}$, and
- $mL$ **leaves** $L_{c,j}$ ($|L_{c,j}| = L$ for each $j \in \mathbb{Z}_m$),

with arcs:
1. $h_{c,j} \to H_{c+1}$ and $h_{c,j} \to L_{c,j}$ ($d^+(h_{c,j}) = m+L$, $d^-(h_{c,j}) = 2m + (m-1)L$),
2. $L_{c,j} \to (H_c \setminus \{h_{c,j}\}) \cup \{g_{c,j}\}$ ($d^+(l) = m$, $d^-(l) = 1$),
3. $g_{c,j} \to H_{c+1} \cup \{g_{c-1, j}\}$ ($d^+(g_{c,j}) = m+1$, $d^-(g_{c,j}) = L+1$).

Since $k \ge 3$, $c+1 \not\equiv c-1 \pmod k$, so `G_guard_cycle(k, m, L)` has **0 digons, 0 sinks, 0 sources, and 0 transitive-out arcs**.

### 3.2 Exact All-Peeling-Order Analysis
For **every** greedy $S_v$-peeling order, the peeling invariants depend only on the vertex orbit:

| Vertex orbit $v$ | $d^+(v)$ | $|S_v|$ | $|Q_0|$ | $|P_0|$ | $|P_0|-|Q_0|$ | $|I_{\mathrm{cov}}|$ | $|S_{\mathrm{iso}}(v)|$ | Thm 2.1+ margin | Clean-Dom witness in $N^+(v) \setminus N^+(S_{\mathrm{iso}})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| Hub $h_{c,j}$ | $m+L$ | $mL$ | $m+1$ | $m+1$ | $0$ | $0$ | $m(L-1)$ | $(m-1)L - 2m - 2 - e$ | $L_{c,j}$ |
| Guard $g_{c,j}$ | $m+1$ | $mL$ | $m$ | $m$ | $0$ | $0$ | $m(L-1)$ | $m(L-2) - 3 - e$ | $g_{c-1,j}$ |
| Leaf $l \in L_{c,j}$ | $m$ | $(m-1)L$ | $m-1$ | $m$ | $1$ | $L-1$ | $(m-1)(L-1)$ | $(m-2)(L-1) - m - 3 - e$ | $g_{c,j}$ |

*(At a hub $h_{c,j}$, deleting $g_{c+1,j}$ via a leaf in $L_{c+1,j}$ makes $g_{c,j}$ a new source whose unique remaining out-neighbor is $g_{c-1,j}$; peeling $g_{c,j}$ deletes $g_{c-1,j}$ with zero further sources, contributing $+1$ to both $|Q_0|$ and $|P_0|$ so $|P_0|-|Q_0|=0$ and $|I_{\mathrm{cov}}|=0$.)*

Since the leaf margin is strictly smallest among the three orbits for all $L \ge 2$, `G_guard_cycle(k, m, L)` satisfies **BOTH Theorem 2.1+ AND Clean-Source Domination Exclusion** across all vertices and all greedy peeling orders if and only if
$$(m - 2)(L - 1) \ge m + 3 + e.$$

### 3.3 Verified Certificates & Universal Exclusion Profile

| Instance | $n$ (parity) | $\Delta^+$ | $\Delta^-$ | Thm 2.1+ min | Clean-Dom fails | 2-Seed min | Thm U+ min | Thm 2.A hits | Explicit QK ($H_0 \cup G_1$) | Killed by $m$-Seed($H_0$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `G_guard_cycle(3,3,7)` | $81$ (odd) | $10$ | $20$ | $0$ | $0/81$ | $0$ | $+11$ | $0$ | $6 \le 40$ | **$-6$** |
| `G_guard_cycle(3,4,5)` | $84$ (even) | $9$ | $23$ | $0$ | $0/84$ | $0$ | $+11$ | $0$ | $8 \le 42$ | **$-8$** (+ twin) |
| `G_guard_cycle(3,4,6)` | $96$ (even) | $10$ | $26$ | $+2$ | $0/96$ | $+2$ | $+14$ | $0$ | $8 \le 48$ | **$-8$** (+ twin) |
| `G_guard_cycle(3,5,4)` | $90$ (even) | $9$ | $26$ | $0$ | $0/90$ | $0$ | $+11$ | $0$ | $10 \le 45$ | **$-9$** (+ twin) |
| `G_guard_cycle(3,5,5)` | $105$ (odd) | $10$ | $30$ | $+4$ | $0/105$ | $+4$ | $+15$ | $0$ | $10 \le 52$ | **$-8$** |
| `G_guard_cycle(4,4,5)` | $112$ (even) | $9$ | $23$ | $0$ | $0/112$ | — | $+11$ | $0$ | — | **$-8$** (+ twin) |

**Diagnosis:** Even the combined pair **(Theorem 2.1+ $\wedge$ Clean-Dom)** — together with **Theorem U+**, **Exact 2-Seed CL Repair**, **Even-$n$ Theorem 2.A**, **All-$n$ Arc-Dominated Exclusion**, and **0 digons / 0 transitive-out arcs** — is **NOT** sufficient to eliminate all oriented sink-free digraphs. The exact universal min-CE exclusion that kills every `G_guard_cycle(k, m, L)` across both parities is **$m$-Seed CL Repair on $H_0$** (margin $-(m+3+e)$).

---

## 4. Exact Guarded-Hub-Leaf Trade-Off Barrier & Open Frontier

Inside the guarded-hub-leaf family, $(m-2)(L-1) \ge m + 3 + e$ yields $L \ge 2 + \frac{5+e}{m-2}$ and hence
$$\Delta^+ = m + L \ge m + 2 + \frac{5 + e}{m - 2} \ge \min_{m \ge 3}\left(m + 2 + \frac{5}{m - 2}\right) = \frac{17}{2} > 8 \implies \Delta^+ \ge 9,$$
raising the unguarded $G(k,m,L)$ barrier $\frac{13}{2} > 6$ ($\Delta^+ \ge 7$) by $+2$ (exact `Fraction` check in Suite 5).

**Empirical Frontier (Not Proof):** Bounded C++17 SA (`sa_min_thm21_cleandom.cpp`, $n \in \{45..75\}, \Delta^+ \le 8$) found `0` witnesses (best energy $264$ at $n=45$). Whether an oriented sink-free digraph with $n < 81$ or $\Delta^+ \le 8$ can satisfy both Theorem 2.1+ and Clean-Dom, and whether adding **$k$-Seed CL Repair** ($k \ge 3$) yields an unconditional impossibility, remain **OPEN**.
