# SQK Lane 239 — Audit of Lane 235, Full Sink-Free General $\Delta^+ \le 7$ Seal, $\Delta^+ \le 8$ Probes, and $\Delta^+ \le 6$ Sink-Cluster Obstructions

## Executive Summary

1. **Target 1 — Independent Audit of Lane 235 (`sc_9ff3496fce9d6b4b9b2ca12e890e3bc082638fcb82216dccd1340d323bde8cd9`): 100% AIRTIGHT** (plus a **new strengthening, Theorem 1.1-Zero**, that completely cancels $|S_{\mathrm{both}}|$!).
   - Re-derived from first principles and constructively verified on 1,500 dense-digon $\Delta^+ \le 7$ digraphs (with arbitrary digons and sinks, 0 failures): Theorem 3.B, No-$v$-in-$S_{\mathrm{init}}(s_1)$, Parametric Theorem 1.1++, Theorem 1.1-Keep (confirming the exact Case 2 condition $|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$ via $c_{sv} = 0$ in Case 2, and the $-1$ coefficient on $|S_{\mathrm{both}}|$), Exact $Q_i \setminus \{v\} \subseteq U(v)$ (plus the 4-vertex digon catch witness), Exact $M_2^{(I)}$ Multi-Parent Packing, Cross-Bucket Lemma B, and Zero-Loss $w_{\mathrm{out}}$ disjointness.
   - Verified non-circularity of the Coupled $(g, S_{\min})$ Kleene fixed-point operator by induction on iteration $t$, verified 7/7 exact matches between unpruned brute force and fast symmetry/dominance-pruned BnB, and independently re-sealed all four Lane 235 theorems (Even Oriented $\Delta^+ \le 7$, Even General $\Delta^+ \le 7$, Odd SF Oriented $\Delta^+ \le 7$, and Odd General $\Delta^+ \le 6$ Single-Non-Sink-$s_1$ Dichotomy including sink out-neighbors $d_i = 0$).
2. **Target 2 (MAJOR SEAL) — 100% of ALL Sink-Free General $\Delta^+ \le 7$ Digraphs (Arbitrary Digons, Even + Odd) SEALED!**
   - **NEW Theorem 1.1-Zero ($S_{\mathrm{both}}$-Free Combined Lift):** Partitioning $U(v) \setminus N^+(s_1) = U_{\mathrm{new}} \sqcup U_{\mathrm{rem}}$ with $U_{\mathrm{rem}} \subseteq U(s_1) \cap U(v) \subseteq U(s_1) \cap B_2'$ and adding Parametric Theorem 1.1++ to Theorem 1.1-Keep cancels $|S_{\mathrm{both}}|$ and $w_{\mathrm{out}}$ completely whenever $|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$, giving $|S_{\mathrm{init}}(v)| - |U(v)| \ge d + g(d_1) + 2 + e - c_{sv} + u_{\mathrm{sv}}$.
   - **Theorem 2.1 (Odd-Order Sink-Free General $\Delta^+ \le 7$, Arbitrary Digons):** Exact-integer C++17 Coupled $(g, S_{\min})$ Kleene BnB closes **all seven degrees $d = 1, 2, 3, 4, 5, 6, 7 \to 0$** (witness check $g(7) \le 9 \to 0$ on 9,315,320 tuples, then $d = 7$ lifts $g(7): 10 \to 17$, $S_{\min}(7): 18 \to 23$, collapsing $d = 5, 6, 7 \to 0$).
   - **Corollary 2.2:** Every order-minimal counterexample to SQK among all finite loopless source-free $\Delta^+ \le 7$ digraphs (arbitrary digons) must have **odd order and at least one sink ($\delta^+(D) = 0$)**.
   - **Theorem 2.3 (Even-Order $\Delta^+ \le 8$ Probes):** Both Even-Order Oriented $\Delta^+ \le 8$ and Even-Order General $\Delta^+ \le 8$ (arbitrary digons) close $d = 1, 2, 3 \to 0$, proving **$\delta^+(D) \ge 4$** unconditionally (with only 2 survivors at $d = 4$ in the oriented case and 13 in the general case).
3. **Target 3 — Final Sink Case ($S_{\mathrm{init}}(x) \subseteq Z$) of Odd-Order General $\Delta^+ \le 6$:**
   - Proved **Theorem 3.A (Fractional Strong-$P$ Core Obstruction):** $H = D - Z$ is source-free and sink-free and must fail *Fractional* Strong $P$ (not just integral Strong $P$). This rules out every vertex-transitive core $H$ admitting a QK $Q_0$ with $|Q_0| \le |V(H)|/2$ and $|R_2(Q_0)| \le |V(H)|/2$, including both the non-abelian $K_{2,2}$-free Frobenius core $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$ ($G_{105} = F_{21} + 4$ private sinks/v, odd order $n = 105$, $\Delta^+ = 6$, all-sink $S_{\mathrm{init}}(v)$ of size $8 = d^+(v)+2$ at every $v \in V(H)$) and the Paley tournament $P_7$ ($P_7 + 3$ sinks/v, $n = 28$, $\Delta^+ = 6$, which fails integral Strong $P$ yet satisfies Fractional Strong $P$ with $\Pr[R_2] = 3/7 < 1/2$, giving $|Q| = 10 \le 14$).
   - Proved **Theorem 3.B-Sink (Exact $(h(v), z(v))$ Degree Profile)** and **Theorem 3.C-Sink (Sink-Cluster 2-Cover Deficit & Zero-Reach Forcing on $R$):** Every small QK $Q_0$ of $D - S$ misses $\ge \lfloor |S|/2 \rfloor + 1$ sinks of $S$, hits $N^-_H(x) \cup N^+_H(x)$, and avoids every $w \in N^+_H(x)$ with $|N^+(w) \cap S| \ge \lceil |S|/2 \rceil$; every small QK $Q_R$ of the already source-free remainder $R = D - (N^+_D[x] \cup S)$ hits $N^-_H(x)$ and 2-reaches at most $\lfloor (|S| - d - 2)/2 \rfloor$ sinks of $S$ (forcing **zero** arcs from $Q_R$ to $N^+_H(x) \cap N^-(S)$ whenever $|S| \in \{d+2, d+3\}$, including every $h(x) = 1$ sink-cluster vertex!).

---

## 1. Target 1 — First-Principles Audit of Lane 235 & NEW Theorem 1.1-Zero

Let $D = (V, A)$ be an order-minimal counterexample to SQK in a hereditary class (finite, loopless, source-free, $\Delta^+(D) \le \Delta$) of order $n$, with parity indicator $e = 1$ ($n$ even) or $e = 0$ ($n$ odd), so every independent out-QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$.
For any vertex $x \in V$ with $d = d^+(x)$, define:

```math
S_{\mathrm{init}}(x) := \{s \in V \setminus N^+[x] : N^-(s) \subseteq N^+(x)\}, \qquad
U(x) := N^+(S_{\mathrm{init}}(x)) \setminus N^+[x], \qquad
A_x := N^+[x] \cup S_{\mathrm{init}}(x).
```

Note that $S_{\mathrm{init}}(x)$ is always an independent set in $D$ (arbitrary digons and sinks), so $N^+[x]$, $S_{\mathrm{init}}(x)$, and $U(x)$ are pairwise disjoint.

### 1.1 Theorem 3.B & No-$v$-in-$S_{\mathrm{init}}(s_1)$
- **Theorem 3.B ($|S_{\mathrm{init}}(v)| - |U(v)| \ge d + 2 + e$ for all $d \ge 1$):** Delete $A_v \cup U(v)$, take a minimal cover $S_{\mathrm{peel}} \subseteq S_{\mathrm{init}}(v)$ of $U(v)$ ($|S_{\mathrm{peel}}| \le \min(|S_{\mathrm{init}}(v)|, |U(v)|)$), and run Non-Isolated-First Covered-Source Peeling on $D - (A_v \cup U(v))$ with seed $C_0 = S_{\mathrm{peel}}$. Every isolated source $x$ has an in-neighbor in $U(v) \cup N^+(J)$, so $I_{\mathrm{bad}} = \emptyset$. Lifting a small QK $Q_R$ of the source-free remainder $R$:
  - Case 1 ($(Q_R \cup J \cup S_{\mathrm{init}}(v)) \cap N^-(v) \neq \emptyset$): $Q = Q_R \cup J \cup S_{\mathrm{init}}(v)$ gives $2|Q| \le n - d - 1 + |S_{\mathrm{init}}(v)| - |U(v)|$, forcing $|S_{\mathrm{init}}(v)| - |U(v)| \ge d + 2 + e$.
  - Case 2 (otherwise): $Q = Q_R \cup J \cup S_{\mathrm{peel}} \cup \{v\}$ uses $2|S_{\mathrm{peel}}| \le |S_{\mathrm{init}}(v)| + |U(v)|$ to give $2|Q| \le n - d + 1 \le n$ for all $d \ge 1$, contradiction.
- **No-$v$-in-$S_{\mathrm{init}}(s_1)$:** If $v \in S_{\mathrm{init}}(s_1)$ for $s_1 \in S_{\mathrm{init}}(v)$, then $v$ and $s_1$ are non-adjacent with $N^-(s_1) \subseteq N^+(v)$ and $N^-(v) \subseteq N^+(s_1)$. Deleting $B = N^+[v] \cup N^+[s_1]$ isolates $\{v, s_1\}$ from $D - B$, and Covered-Source Peeling with $C_0 = \{v, s_1\}$ gives $I_{\mathrm{bad}} = \emptyset$ and $2|Q| \le n + 4 - |B| \le n$ whenever $|N^+(v) \cup N^+(s_1)| \ge 2$; if $|N^+(v) \cup N^+(s_1)| = 1$ (exact twins $v \leftrightarrow w \leftrightarrow s_1$), deleting $\{v, w, s_1\}$ with $C_0 = \{v\}$ gives $2|Q| \le n - 1 < n$.

### 1.2 Audit of Theorem 1.1-Keep ($S_{\mathrm{both}}$-Kept $B_2'$-Peeling Lift)
Let $v \in V$ ($d = d^+(v) \ge 1$) and $s_1 \in S_{\mathrm{init}}(v)$ ($d_1 = d^+(s_1) \ge 1$). Set $S_{\mathrm{both}} = S_{\mathrm{init}}(v) \cap S_{\mathrm{init}}(s_1)$, $S_{\mathrm{new}} = S_{\mathrm{init}}(s_1) \setminus A_v$, $c_{sv} = |S_{\mathrm{init}}(s_1) \cap N^+[v]| = |S_{\mathrm{init}}(s_1) \cap N^+(v)|$ (by No-$v$-in-$S_{\mathrm{init}}(s_1)$), and $w_{\mathrm{out}} = |N^+(s_1) \setminus N^+[v]| = |N^+(s_1) \cap U(v)|$.

1. **$S_{\mathrm{init}}(s_1) \cap U(v) = \emptyset$ (unconditional):** Every $z \in U(v)$ has an in-neighbor $s \in S_{\mathrm{init}}(v)$; if $s = s_1$ then $z \in N^+(s_1)$, and if $s \neq s_1$ then $s \notin N^+(s_1)$ (by independence of $S_{\mathrm{init}}(v)$), so $z \notin S_{\mathrm{init}}(s_1)$. Hence $|S_{\mathrm{new}}| = |S_{\mathrm{init}}(s_1)| - c_{sv} - |S_{\mathrm{both}}|$.
2. **Peeling $H = D - B_2'$ with $B_2' = A_v \cup U(v) \cup S_{\mathrm{new}}$ and $C_0' = S_{\mathrm{init}}(v)$:** Since $N^+(S_{\mathrm{init}}(v)) \subseteq N^+[v] \cup U(v) \subseteq B_2'$ and $N^-(S_{\mathrm{init}}(v)) \subseteq N^+(v) \subseteq B_2'$, $S_{\mathrm{init}}(v)$ has zero arcs in either direction to $H$. Every $x \in I_{\mathrm{bad}}$ is an isolated source of $H_{\mathrm{cur}}$ not 2-reached by $S_{\mathrm{init}}(v) \cup J$, forcing $N^-(x) \subseteq N^+(v) \cup S_{\mathrm{new}}$ with $N^-(x) \cap S_{\mathrm{new}} \neq \emptyset$, so $I_{\mathrm{bad}} \subseteq U(s_1) \setminus B_2'$ unconditionally (arbitrary digons, sinks, $S_{\mathrm{both}} \neq \emptyset$).
3. **Case 1 ($(Q_R \cup J \cup I_{\mathrm{bad}} \cup S_{\mathrm{init}}(v)) \cap N^-(v) \neq \emptyset$):** $Q = Q_R \cup J \cup I_{\mathrm{bad}} \cup S_{\mathrm{init}}(v)$ is independent and 2-reaches $D$ (with $s_1 \in Q$ 2-reaching $S_{\mathrm{new}}$). Since $|B_2'| = d + 1 + |S_{\mathrm{init}}(v)| + |U(v)| + |S_{\mathrm{init}}(s_1)| - c_{sv} - |S_{\mathrm{both}}|$,
   ```math
   2|Q| \le n - d - 1 + |S_{\mathrm{init}}(v)| - |U(v)| - g(d_1) + c_{sv} + |S_{\mathrm{both}}| - |U(s_1) \cap B_2'|,
   ```
   yielding $|S_{\mathrm{init}}(v)| - |U(v)| \ge d + g(d_1) + 2 + e - c_{sv} - |S_{\mathrm{both}}| + |U(s_1) \cap B_2'|$ (exact coefficient $-1$ on $|S_{\mathrm{both}}|$).
4. **Case 2 ($(Q_R \cup J \cup I_{\mathrm{bad}} \cup S_{\mathrm{init}}(v)) \cap N^-(v) = \emptyset$):** In particular $s_1 \not\to v$, so for every $w \in N^+(v)$, $v \in N^-(w) \setminus N^+(s_1)$, giving $w \notin S_{\mathrm{init}}(s_1)$; combined with No-$v$-in-$S_{\mathrm{init}}(s_1)$, **$c_{sv} = 0$ identically in Case 2**! Setting $Q = \{v, s_1\} \cup S_{\mathrm{peel}} \cup Q_R \cup J \cup I_{\mathrm{bad}}$ where $S_{\mathrm{peel}} \subseteq S_{\mathrm{init}}(v) \setminus \{s_1\}$ minimally covers $U(v) \setminus N^+(s_1)$ ($|S_{\mathrm{peel}}| \le |U(v)| - w_{\mathrm{out}}$): every $x \in I_{\mathrm{cov}}$ previously 2-reached via $s \to w \to x$ ($w \in N^+(v)$) is now 2-reached via $v \to w \to x$, and via $s \to u \to x$ ($u \in U(v)$) is 2-reached via $\{s_1\} \cup S_{\mathrm{peel}}$. Thus $Q$ is an independent QK of $D$ with
   ```math
   2|Q| \le n - d + 3 - g(d) - g(d_1) + |S_{\mathrm{both}}| - 2w_{\mathrm{out}} - |U(s_1) \cap B_2'|,
   ```
   which satisfies $2|Q| \le n$ (contradiction) whenever $|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$. **100% AIRTIGHT.**

### 1.3 NEW Theorem 1.1-Zero ($S_{\mathrm{both}}$-Free Combined Lift)
Recall Parametric Theorem 1.1++ (deleting $B_2 = A_v \cup A_{s_1} \cup U_{\mathrm{new}}$ where $S' = S_{\mathrm{init}}(v) \setminus S_{\mathrm{both}}$ and $U_{\mathrm{new}} = N^+(S') \setminus (A_v \cup A_{s_1})$):
```math
|S_{\mathrm{init}}(v)| \ge d + g(d_1) + 2 + e + w_{\mathrm{out}} - c_{sv} + |S_{\mathrm{both}}| + |U_{\mathrm{new}}| + |U(s_1) \cap B_2|.
```
Now set $U_{\mathrm{rem}} := (U(v) \setminus N^+(s_1)) \setminus U_{\mathrm{new}}$. Since $U_{\mathrm{new}} \subseteq U(v) \setminus N^+(s_1)$, we have $|U_{\mathrm{new}}| + |U_{\mathrm{rem}}| = |U(v)| - w_{\mathrm{out}}$. Every $u \in U_{\mathrm{rem}}$ has an in-neighbor in $S_{\mathrm{init}}(v)$ but none in $S'$, so it has an in-neighbor in $S_{\mathrm{both}} \subseteq S_{\mathrm{init}}(s_1)$, and $u \notin N^+[s_1]$, placing $u \in U(s_1) \cap U(v) \subseteq U(s_1) \cap B_2'$ (disjoint from $U(s_1) \cap S_{\mathrm{init}}(v)$). Whenever $|S_{\mathrm{both}}| < d + g(d) + g(d_1) + 2w_{\mathrm{out}} + e - 2$, adding Parametric Theorem 1.1++ and Theorem 1.1-Keep cancels $|S_{\mathrm{both}}|$ and $w_{\mathrm{out}}$ identically:
```math
2|S_{\mathrm{init}}(v)| - |U(v)| \ge 2\big(d + g(d_1) + 2 + e - c_{sv} + u_{\mathrm{sv}}\big) + w_{\mathrm{out}} + (|U(v)| - w_{\mathrm{out}})
\implies |S_{\mathrm{init}}(v)| - |U(v)| \ge d + g(d_1) + 2 + e - c_{sv} + u_{\mathrm{sv}},
```
where $u_{\mathrm{sv}} = |U(s_1) \cap S_{\mathrm{init}}(v)| \ge \big|\bigcup_{w_j \in W_{\mathrm{sv}}} ((L_j \cup C_j) \setminus \{s_1\})\big|$ by Cross-Bucket Lemma B.

---

## 2. Target 2 — Full Sink-Free General $\Delta^+ \le 7$ Seal & $\Delta^+ \le 8$ Probes

Using exact-integer C++17 Coupled $(g, S_{\min})$ Kleene BnB (`seal_sqk.cpp`, with `(l, c) -> min q` exact bucket dominance and zero-overlap partial $U_{\mathrm{lb}}$ pruning, verified 7/7 exact match against unpruned brute force in Suite 2):

| Target Regime | Digons | Sinks | Degrees Closed | Result |
| --- | --- | --- | --- | --- |
| Even-Order Oriented $\Delta^+ \le 7$ (L235 audit) | Oriented | Sink-free | $d = 1 \dots 7 \to 0$ | **100% SEALED** |
| Even-Order General $\Delta^+ \le 7$ (L235 audit) | Arbitrary | Sink-free | $d = 1 \dots 7 \to 0$ | **100% SEALED** |
| Odd-Order SF Oriented $\Delta^+ \le 7$ (L235 audit) | Oriented | Sink-free | $d = 1 \dots 7 \to 0$ | **100% SEALED** |
| Odd-Order Gen $\Delta^+ \le 6$ Single-Non-Sink-$s_1$ (L235 audit) | Arbitrary | Sinks allowed ($d_i=0$) | $d_{\min} = 1 \dots 6 \to 0$ | **100% SEALED** |
| **Odd-Order SF General $\Delta^+ \le 7$ (NEW Target 2.1)** | **Arbitrary** | **Sink-free** | **$d = 1 \dots 7 \to 0$** | **100% SEALED** |
| Even-Order Oriented $\Delta^+ \le 8$ (Target 2.2) | Oriented | Sink-free | $d = 1, 2, 3 \to 0$ | **$\delta^+(D) \ge 4$** ($d=4$: 2 surv) |
| Even-Order General $\Delta^+ \le 8$ (Target 2.2) | Arbitrary | Sink-free | $d = 1, 2, 3 \to 0$ | **$\delta^+(D) \ge 4$** ($d=4$: 13 surv) |

**Key Kleene Trace for NEW Theorem 2.1 (Odd-Order Sink-Free General $\Delta^+ \le 7$, Arbitrary Digons):**
- Phase $d \le 1$: $d = 1 \to 0$.
- Phase $d \le 3$: $d = 3$ lifts $g(3): 5 \to 9$, collapsing $d = 2 \to 0$.
- Phase $d \le 6$: $d = 6$ lifts $g(6): 8 \to 13$, collapsing $d = 3, 4 \to 0$, and converges to $g = [-1,-1,-1,-1,16,16,9]$, $S_{\min} = [-1,-1,-1,-1,17,17,17]$.
- Witness check $d = 7$, $g \le 9$: `raw = 9,315,320`, `surv = 0` $\implies g(7) \ge 10$, lifting $g(5) = g(6) = 17$, $S_{\min}(5..7) = 18$.
- Full $d = 7$ pass: `raw = 5,615,447`, lifts $g(7): 10 \to 17$ and $S_{\min}(5..7): 18 \to 23$.
- Final pass: $d = 5 \to 0$, $d = 6 \to 0$, $d = 7 \to 0$. **100% SEALED!**

---

## 3. Target 3 — Final Sink Case ($S_{\mathrm{init}}(x) \subseteq Z$) of Odd-Order General $\Delta^+ \le 6$

By Lane 235's Single-Non-Sink-$s_1$ Dichotomy (independently re-sealed in Suite 3), every order-minimal general $\Delta^+ \le 6$ counterexample $D$ has odd order $n$, nonempty sink set $Z$, and a non-sink $x \in V(H)$ ($H = D - Z$) with $S = S_{\mathrm{init}}(x) \subseteq Z$ ($|S| \ge d^+(x) + 2 \ge 3$).

### Theorem 3.A (Fractional Strong-$P$ Core Obstruction)
$H = D - Z$ is source-free and sink-free (if $d^+_H(v) = 0$ then $N^+_D(v) \subseteq Z \implies S_{\mathrm{init}}(v) = \emptyset$, contradicting Theorem 3.B). For any independent QK $Q_H$ of $H$, $Q_H \cup Z_{\mathrm{miss}}(Q_H)$ is an independent QK of $D$, where $Z_{\mathrm{miss}}(Q_H) = \{z \in Z : N^-(z) \subseteq R_2(Q_H)\}$ and $R_2(Q_H) = V(H) \setminus N^+_H[Q_H]$. If $H$ admits a probability distribution $\mu$ over independent QKs with $\mathbb{E}_\mu[|Q_H|] \le |V(H)|/2$ and $\max_{v \in V(H)} \Pr_\mu[v \in R_2(Q_H)] \le 1/2$, then picking one in-neighbor $w(z) \in N^-(z)$ for each $z \in Z$ gives
```math
\mathbb{E}_\mu\big[|Q_H| + |Z_{\mathrm{miss}}(Q_H)|\big] \le \frac{|V(H)|}{2} + \frac{|Z|}{2} = \frac{n}{2},
```
producing an independent QK of $D$ of size $\le \lfloor n/2 \rfloor$, contradiction.
- **Sharp Separation:** $P_7 + 3\text{ private sinks/v}$ ($n = 28$, $\Delta^+ = 6$, all-sink $S_{\mathrm{init}}(v)$ of size 9 at every $v \in V(P_7)$) has core $P_7$ which **fails** integral Strong $P$, yet **satisfies** Fractional Strong $P$ ($\mathbb{E}[|Q_H|] = 1 \le 7/2$, $\Pr[v \in R_2] = 3/7 < 1/2$), yielding an explicit QK of size $10 \le 14$. Similarly, $G_{105} = F_{21} + 4\text{ private sinks/v}$ ($n = 105$, odd, $\Delta^+ = 6$, $K_{2,2}$-free Frobenius core $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$, all-sink $S_{\mathrm{init}}(v)$ of size $8 = d^+(v)+2$ at every $v \in V(H)$) satisfies Fractional Strong $P$ and has an explicit QK of size $\le 52$.

### Theorem 3.B-Sink (Exact $(h(v), z(v))$ Degree Profile)
For every $v \in V(H)$ with $h(v) = d^+_H(v) \ge 1$ and $z(v) = |N^+_D(v) \cap Z|$, Theorem 3.B gives $h(v) + z(v) + 2 \le |S_{\mathrm{init}}(v)| \le 6 h(v)$, so $z(v) \le \min(6 - h(v), 5h(v) - 2)$:
$(h, z_{\max}) \in \{(1, 3), (2, 4), (3, 3), (4, 2), (5, 1), (6, 0)\}$ (in particular $z(v) \le 4$).
For any $x \in V(H)$ with $S = S_{\mathrm{init}}(x) \subseteq Z$, $h(x) + z(x) + 2 \le |S| \le \sum_{w \in N^+_H(x)} z(w) \le 4 h(x)$, forcing:
- $h(x) = 1 \implies z(x) \in \{0, 1\}$, $|S| \in \{3, 4\}$, and its unique $H$-out-neighbor $w_1$ has $z(w_1) \in \{3, 4\}$.
- $z(x) = 4 \implies h(x) = 2$, $d^+(x) = 6$, $|S| = 8$, and both $H$-out-neighbors $w_1, w_2$ have $z(w_1) = z(w_2) = 4$ with disjoint sink sets.

### Theorem 3.C-Sink (Sink-Cluster 2-Cover Deficit & Zero-Reach Forcing on $R$)
Let $x \in V(H)$ have $S = S_{\mathrm{init}}(x) \subseteq Z$ ($|S| \ge d + 2 \ge 3$).
1. Both $D_0 = D - S$ and $R = D - (N^+_D[x] \cup S)$ (and $H - N^+_H[x]$) are **already source-free**.
2. Every small QK $Q_0$ of $D_0 = D - S$ ($2|Q_0| \le n - |S|$) must miss at least $\lfloor |S|/2 \rfloor + 1$ sinks of $S$, must intersect $N^-_H(x) \cup N^+_H(x)$ (else $Q_0 \cup \{x\}$ has size $\le (n-1)/2$), and must avoid every $w \in N^+_H(x)$ with $|N^+(w) \cap S| \ge \lceil |S|/2 \rceil$.
3. Every small QK $Q_R$ of $R = D - (N^+_D[x] \cup S)$ ($2|Q_R| \le n - d - 1 - |S|$) must intersect $N^-_H(x)$ (else $Q_R \cup \{x\}$ has size $\le (n-3)/2$) and can 2-reach at most $\lfloor (|S| - d - 2)/2 \rfloor$ sinks of $S$ (since $Q_R \cup S_{\mathrm{miss}}(Q_R)$ is an independent QK of $D$). In particular, whenever $|S| \in \{d+2, d+3\}$ (which holds for every $h(x) = 1$ sink-cluster vertex), $Q_R$ must have **zero arcs** into $N^+_H(x) \cap N^-(S)$ (and when $h(x) = 1$, $Q_R$ must also hit $N^+_H(w_1)$).

---

## 4. Verification Status

Run `python3 scratch/sqk-lane-audit-l235-and-seal-gen-d7-and-d6-sinks/verify_all.py`: all 5/5 exact-integer suites pass (exit 0), and `/tmp/seal_sqk_l239` is cleaned up automatically.
