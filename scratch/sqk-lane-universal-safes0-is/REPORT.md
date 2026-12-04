# Lane 96: Universal `Safe-S_0`-Drop IS-Out-Expansion — Sharp Refutations, Boundaries, and Remaining Open Core

## Executive Summary

We stress-tested and analyzed Lane 91's Fixed-Point `Safe-S_0`-Drop IS-Out-Expansion Lift as a universal strong-induction engine for the Small Quasi-Kernel (SQK) Conjecture and for 5-colorable digraphs. Our main findings settle three of the four candidate universal formulations negatively with explicit, self-contained counterexamples, while sharply isolating the one surviving universal core:

1. **Universal `Safe-S_0`-Drop (ALL nonempty IS $I$) is SHARPLY REFUTED on sink-bearing digraphs** (both oriented and digons-allowed):
   - **Oriented ($n = 21$, $\Delta^- = 3$):** $G_{21}^{\mathrm{ori}} = P_7 + 2\text{ sinks/v}$ satisfies $\Delta(I) \ge \Delta^+(I) \ge +1 > 0$ for **every** nonempty independent set $I$ (all $45,055$ nonempty ISs verified).
   - **Digons-allowed ($n = 17$):** $G_{17}^{\mathrm{dig}} = C_3[K_2^{\leftrightarrow}] + (2,2,2,2,2,1)\text{ sinks}$ satisfies $\Delta(I) \ge \Delta^+(I) \ge +1 > 0$ for **every** nonempty independent set $I$ (all $5,631$ nonempty ISs verified).
   - Neither iterated $S_+$-peeling nor `delta_plus` ($S_+ \to N^+(I) \to S_0$) rescues these witnesses ($S_+(I) = \emptyset$ on all singletons). However, **exact $Q$-eviction** (recognizing that every QK of $Y'_h$ must intersect its source-free hub core $\subseteq N^-(h)$) immediately closes both.
2. **Bounded-$|I| \le 2$ `Safe-S_0`-Drop, Pair-Averaging, and Greedy 1-Step Augmentation are SHARPLY REFUTED on sink-free, oriented, strongly connected digraphs:**
   - The explicit infinite family $G(P_{11}, m)$ ($n = 11(m+1)$, Paley tournament $P_{11}$ plus $m$ private leaves per hub with $i \to v \to i+2 \pmod{11}$) is oriented, sink-free, and strongly connected.
   - At $m = 5$ ($n = 66$, even, threshold $1$): $\min_{|I|=1} \Delta = 4$, $\min_{1 \le |I| \le 2} \Delta = \min_{1 \le |I| \le 2} \Delta^+ = +2 > 1$, pair-average $\mathrm{avg}_2 = 311/36 \approx +8.6389 > 1$, and greedy 1-step augmentation ($x \in S(r) \setminus N^-(r)$) achieves $\min = +2 > 1$. At $m = 6$ ($n = 77$, odd, threshold $0$): $\min_{1 \le |I| \le 2} \Delta = +4 > 0$, $\mathrm{avg}_2 = 900/83 \approx +10.8434 > 0$.
   - In contrast, unrestricted ISs still crush $G(P_{11}, m)$ (e.g., 11 leaves give $\Delta = -11(m-1) = -44$ at $m=5$; even a contiguous shift-2 run of $5$ leaves gives $\Delta < 0$).
3. **5-Colorable Color-Class `Safe-S_0`-Drop:**
   - **Closes Lane 88's obstruction:** On $K_4^{\leftrightarrow} + 12$ leaves ($n = 16$, both sink-free and sink-bearing), all four hub color classes achieve $\Delta(C_i) = -14 \le 1$.
   - **Full-color-class-only is SHARPLY REFUTED on sink-bearing 5-colorable digraphs:** $C_5[K_2^{\leftrightarrow}] + 6\text{ sinks/v}$ ($n = 70$, proper 5-coloring) has $\Delta(C_c) = \Delta^+(C_c) = +2 > 1$ for all five color classes $c \in \{0,1,2,3,4\}$. Taking the 2-hub subset $\{0, 5\} \subset C_0$ recovers $\Delta = -16$.
   - **Sink-free 5-colorable color-class `Safe-S_0`-Drop:** 0 counterexamples across 100 SA restarts (300,000 mutations) on unbalanced shapes ($n = 12 \dots 16$, oriented and digons).
4. **Surviving Universal Core (Finite Search Evidence, Open):**
   - **Unrestricted nonempty-IS `Safe-S_0`-Drop on sink-free digraphs** has **0 counterexamples** across all tested structured families ($D_{15}$ blowups, $O(T_{2k+1}, m)$, $G(P_{11}, m)$, $P_7$-drains, $C_3[K_3^{\leftrightarrow}]$ leaves) and sparse/dense-seeded adversarial SA on $n = 8 \dots 16$ (oriented and digons-allowed).

---

## 1. Exact Definitions and Proof of the `Safe-S_0`-Drop Lift

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$. For any nonempty independent set $I \subseteq V$:
- $N^+_D(I) = \bigcup_{x \in I} N^+_D(x)$ (disjoint from $I$), and $R_I = D - (I \cup N^+_D(I))$.
- $S(I) = \mathrm{Src}(R_I) = S_0(I) \sqcup S_+(I)$, where $S_0(I) = \{s \in S(I) : N^+_D(s) \cap V(R_I) = \emptyset\}$ and $S_+(I) = S(I) \setminus S_0(I)$.
- $T(I) = N^+_{R_I}(S_+(I))$ and $Y'_I = R_I - (S(I) \cup T(I))$.
- Let $S_0^{\mathrm{safe}}(I) \subseteq S_0(I)$ be the **greatest fixed point** of the monotone operator $A \mapsto \{s \in A : N^-_D(s) \cap N^+_D(I_{\mathrm{safe}}(A)) \neq \emptyset\}$ initialized at $A = S_0(I)$, where $I_{\mathrm{safe}}(A) = \{x \in I : N^-_D(x) \cap (S_+(I) \cup Y'_I \cup (S_0(I) \setminus A)) = \emptyset\}$.
- Set $S_0^{\mathrm{rem}}(I) = S_0(I) \setminus S_0^{\mathrm{safe}}(I)$ and $I_{\mathrm{ev}} = \{x \in I : N^-_D(x) \cap (S_+(I) \cup S_0^{\mathrm{rem}}(I)) \neq \emptyset\}$.

Define the surplus:
```math
\Delta(I) := |I| - 2|I_{\mathrm{ev}}| - |N^+_D(I)| + |S_+(I)| + |S_0^{\mathrm{rem}}(I)| - |S_0^{\mathrm{safe}}(I)| - |T(I)|.
```
We also consider the strengthened variant $\Delta^+(I)$ in which $N^+_D(S_+(I)) \cap N^+_D(I)$ is included alongside $N^+_D(I_{\mathrm{safe}}(A))$ as valid 2-dominators of $S_0(I)$ (since $S_+(I) \subseteq Q_R \subseteq Q$).

**Proposition 1.1 (Covered-Source Completion & `Safe-S_0`-Drop Lift, Lane 87/91).** *Assume Integral SQK holds for all source-free digraphs of order $\lt n$. Then every digraph $Y$ of order $m \lt n$ admits an independent set $Q_Y \subseteq V(Y)$ with $|Q_Y| \le \lfloor m/2 \rfloor$ that 2-dominates $V(Y) \setminus \mathrm{Src}(Y)$. Applying this to $Y'_I$ yields a QK $Q = (I \setminus N^+_D(Q_R)) \cup Q_R$ of $D$ (where $Q_R = S_+(I) \cup S_0^{\mathrm{rem}}(I) \cup Q_{Y'_I}$) of size*
```math
|Q| \le \left\lfloor \frac{n + \Delta(I)}{2} \right\rfloor.
```
*Hence $D$ satisfies Integral SQK ($|Q| \le \lfloor n/2 \rfloor$) whenever there exists a nonempty IS $I$ with $\Delta(I) \le \mathbf{1}_{2 \mid n}$ (i.e., $\Delta(I) \le 0$ for odd $n$, $\Delta(I) \le 1$ for even $n$).*

*Proof.* For Covered-Source Completion: if $\mathrm{Src}(Y) = \emptyset$, apply Integral SQK. If $Y$ has an isolated source $s$, recurse on $Y - s$. Otherwise pick a non-isolated source $s \in \mathrm{Src}(Y)$ ($d^+_Y(s) \ge 1$), recurse on $Y_1 = Y - N^+_Y[s]$ (order $\le m - 2$), and set $Q_Y = \{s\} \cup Q_1$: independence holds since $s$ is a source and $Q_1 \cap N^+_Y[s] = \emptyset$; $|Q_Y| \le 1 + \lfloor (m-2)/2 \rfloor = \lfloor m/2 \rfloor$; and $s$ 2-dominates $\mathrm{Src}(Y_1) \setminus \mathrm{Src}(Y)$.

For the lift: $Q_R = S_+(I) \cup S_0^{\mathrm{rem}}(I) \cup Q_{Y'_I}$ is independent because $S(I)$ has no in-neighbors in $R_I$, $S_0^{\mathrm{rem}}$ is isolated in $R_I$, and $Q_{Y'_I}$ is disjoint from $T(I) = N^+_{R_I}(S_+(I))$. Every vertex of $\mathrm{Src}(Y'_I)$ has an in-neighbor in $T(I)$, so $Q_R$ 2-dominates $R_I \setminus S_0^{\mathrm{safe}}(I)$. Setting $I_{\mathrm{kept}} = I \setminus N^+_D(Q_R)$ makes $Q = I_{\mathrm{kept}} \cup Q_R$ independent, 2-dominating $I \cup N^+_D(I)$. Because $Q_R \subseteq S_+(I) \cup Y'_I \cup S_0^{\mathrm{rem}}(I)$, we have $I_{\mathrm{safe}}(S_0^{\mathrm{safe}}) \subseteq I_{\mathrm{kept}} \subseteq Q$, so every $s \in S_0^{\mathrm{safe}}(I)$ is 2-dominated by $I_{\mathrm{safe}} \subseteq Q$. Finally $I_{\mathrm{ev}} \cap I_{\mathrm{kept}} = \emptyset$, so $|Q| \le |I| - |I_{\mathrm{ev}}| + |S_+(I)| + |S_0^{\mathrm{rem}}(I)| + \lfloor |V(Y'_I)|/2 \rfloor = \lfloor (n + \Delta(I))/2 \rfloor$. $\square$

---

## 2. Theorem 1 — Sharp Refutation of Universal `Safe-S_0`-Drop on Sink-Bearing Digraphs

### Theorem 1a (Oriented, $n = 21$, $\Delta^- = 3$)
Let $G_{21}^{\mathrm{ori}}$ be the Paley tournament $P_7$ on $\{0, 1, \dots, 6\}$ ($i \to (i+d) \bmod 7$ for $d \in \{1, 2, 4\}$) together with two private sinks $z_{i,0}, z_{i,1}$ per hub ($i \to z_{i,0}, z_{i,1}$). Then $G_{21}^{\mathrm{ori}}$ is oriented, source-free, of odd order $n = 21$ (threshold $0$), and **every** nonempty independent set $I \subseteq V(G_{21}^{\mathrm{ori}})$ satisfies
```math
\Delta(I) \ge \Delta^+(I) \ge +1 \gt 0.
```

*Proof.* Since $P_7$ is a tournament, any independent set $I$ contains at most one hub.
- **Case 1 ($I$ consists of $k \ge 1$ sinks).** Since sinks have out-degree $0$, $N^+(I) = \emptyset$ and $R_I = D - I$ is source-free ($S(I) = \emptyset$). Thus $\Delta(I) = \Delta^+(I) = k \ge +1$.
- **Case 2 ($I = \{h\} \cup Z'$, where $h \in V(P_7)$ and $Z'$ is a set of $k \ge 0$ sinks not belonging to $h$).** By vertex-transitivity of $P_7$, assume $h = 0$. Then $N^+(I) = N^+(0) = \{1, 2, 4, z_{0,0}, z_{0,1}\}$ (size $5$). In $R_I$, the remaining hubs $\{3, 5, 6\}$ induce a directed 3-cycle $C_3$, which is source-free. The sinks of $\{3, 5, 6\}$ have their in-neighbors in $\{3, 5, 6\} \subseteq R_I$, so they are not sources of $R_I$. Thus $S_+(I) = \emptyset$, $T(I) = \emptyset$, and $S_0(I) = \{z_{i,t} : i \in \{1, 2, 4\}, t \in \{0,1\}\} \setminus Z'$ has size $6 - k_1$, where $k_1 = |Z' \cap \{z_{i,t} : i \in \{1,2,4\}\}| \le k$. Every vertex of $\{3, 5, 6\} \subseteq Y'_I$ has an arc into $0$, so $0 \notin I_{\mathrm{safe}}$; and sinks in $Z'$ have $N^+(z) = \emptyset$, so $S_0^{\mathrm{safe}}(I) = \emptyset$. Also $I_{\mathrm{ev}} = \emptyset$ (sinks have no out-arcs). Therefore
```math
\Delta(I) = \Delta^+(I) = (1 + k) - 0 - 5 + 0 + (6 - k_1) - 0 - 0 = 2 + (k - k_1) \ge +2. \quad \square
```

### Theorem 1b (Digons-Allowed, $n = 17$)
Let $G_{17}^{\mathrm{dig}}$ be the lexicographic blowup $C_3[K_2^{\leftrightarrow}]$ on $\{0, 1, \dots, 5\}$ (blocks $\{0,1\} \to \{2,3\} \to \{4,5\} \to \{0,1\}$, each block a digon $K_2^{\leftrightarrow}$) together with private sinks of counts $(2, 2, 2, 2, 2, 1)$ attached to hubs $(0, 1, 2, 3, 4, 5)$. Then $G_{17}^{\mathrm{dig}}$ is source-free of odd order $n = 17$ (threshold $0$), and **every** nonempty independent set $I$ satisfies $\Delta(I) \ge \Delta^+(I) \ge +1 \gt 0$.

*Proof.* Since $U(C_3[K_2^{\leftrightarrow}]) = K_6$, any IS $I$ contains at most one hub. Pure-sink ISs of size $k \ge 1$ give $\Delta(I) = k \ge +1$. For $I = \{h\} \cup Z'$ ($k = |Z'|$): $h$ out-dominates its block-mate plus the next block (3 hubs) and its own $c_h$ sinks, so $|N^+(I)| = 3 + c_h$. The remaining block induces $K_2^{\leftrightarrow} \subseteq Y'_I$, which is source-free and points into $h$, so $h \notin I_{\mathrm{safe}}$, $S_0^{\mathrm{safe}}(I) = \emptyset$, $S_+(I) = T(I) = I_{\mathrm{ev}} = \emptyset$, and $|S_0^{\mathrm{rem}}(I)| = s(N^+_{\mathrm{hub}}(h)) - k_1$, where $s(N^+_{\mathrm{hub}}(h))$ is the total number of sinks of the 3 out-neighbor hubs of $h$. Checking the three hub types:
- $h \in \{0, 1, 2, 3\}$: $c_h = 2$, $s(N^+_{\mathrm{hub}}(h)) = 6 \implies \Delta(I) = (1+k) - 5 + (6 - k_1) \ge +2$.
- $h = 4$: $c_4 = 2$, $s(N^+_{\mathrm{hub}}(4)) = 1 + 2 + 2 = 5 \implies \Delta(I) = (1+k) - 5 + (5 - k_1) \ge +1$.
- $h = 5$: $c_5 = 1$, $s(N^+_{\mathrm{hub}}(5)) = 2 + 2 + 2 = 6 \implies \Delta(I) = (1+k) - 4 + (6 - k_1) \ge +3$. $\square$

*Remark (Why exact $Q$-eviction recovers both, while iterated peeling does not).* On both witnesses, $S_+(I) = \emptyset$ for all singletons, so iterated peeling of $S_+(I)$ makes zero progress. However, for $I = \{h\}$, every QK $Q_{Y'}$ of $Y'_h$ must contain a vertex of the source-free hub core ($C_3$ in $G_{21}^{\mathrm{ori}}$; $K_2^{\leftrightarrow}$ in $G_{17}^{\mathrm{dig}}$) to 2-dominate it, and every vertex of that core points to $h$. Thus $h$ is guaranteed to be evicted by $Q_{Y'}$, reducing $\Delta(\{h\})$ by $-2$ (to $0$ on $G_{21}^{\mathrm{ori}}$ and $-1$ on $G_{17}^{\mathrm{dig}}$). True QK sizes are well below $\lfloor n/2 \rfloor$: $\gamma_{\mathrm{QK}}(G_{21}^{\mathrm{ori}}) \le 7 \le 10$ and $\gamma_{\mathrm{QK}}(G_{17}^{\mathrm{dig}}) \le 4 \le 8$.

---

## 3. Theorem 2 — Sharp Refutation of Bounded-$|I| \le 2$, Pair-Averaging, and Greedy Augmentation on Sink-Free Oriented SC Digraphs

For $m \ge 1$, let $G(P_{11}, m)$ be the digraph of order $n = 11(m + 1)$ consisting of the Paley tournament $P_{11}$ on $\mathbb{Z}_{11}$ ($i \to i + d \pmod{11}$ for $d \in \mathrm{QR}_{11} = \{1, 3, 4, 5, 9\}$) together with $m$ private leaves $L_i = \{v_{i,0}, \dots, v_{i,m-1}\}$ per hub $i \in \mathbb{Z}_{11}$, with arcs $i \to v_{i,j} \to (i + 2) \bmod 11$. Since $2 \notin \mathrm{QR}_{11}$, we have $(i + 2) \to i$ in $P_{11}$, so $G(P_{11}, m)$ is **oriented, sink-free, and strongly connected**.

**Theorem 2.** *For $m = 5$ ($n = 66$, even, threshold $1$) and $m = 6$ ($n = 77$, odd, threshold $0$), $G(P_{11}, m)$ satisfies:*
1. *Every nonempty IS $I$ with $|I| \le 2$ has $\Delta(I) \ge \Delta^+(I) \ge 2m - 8$ (specifically $+2 \gt 1$ at $m = 5$ and $+4 \gt 0$ at $m = 6$).*
2. *The pair-average over all independent pairs $\mathcal{I}_2$ is strictly above threshold: $311/36 \approx +8.6389 \gt 1$ at $m = 5$ and $900/83 \approx +10.8434 \gt 0$ at $m = 6$.*
3. *Greedy 1-step augmentation $\{r\} \to \{r, x\}$ ($x \in S(r) \setminus N^-(r)$) achieves minimum $+2 \gt 1$ at $m = 5$ and $+4 \gt 0$ at $m = 6$.*
4. *In contrast, the 11-leaf IS $I_{11} = \{v_{i,0} : i \in \mathbb{Z}_{11}\}$ achieves $\Delta(I_{11}) = -11(m - 1)$ ($-44$ at $m = 5$, $-55$ at $m = 6$).*

*Proof sketch (exact case verification in `verify_all.py`).* Because $P_{11}$ is a tournament, any IS $I$ with $|I| \le 2$ has one of four types:
- **1 hub $\{h\}$:** $N^+(h) = N^+_{P_{11}}(h) \cup L_h$ (size $5 + m$). $N^-_{P_{11}}(h) \cong T_5$ is 2-regular (source-free). Of the $5m$ leaves in $S(h)$, $2m$ point into $N^-_{P_{11}}(h)$ (forming $S_+(h)$ with $|T(h)| = 2$), while $3m$ form $S_0(h)$ (including $L_{h-2}$, which points to $h$, giving $|I_{\mathrm{ev}}| = 1$). Since $|Y'_h| = 3$ hubs remain in $N^-_{P_{11}}(h)$, $h$ is evicted by $Y'_h$, so $S_0^{\mathrm{safe}} = \emptyset$ and $\Delta(\{h\}) = 1 - 2 - (5+m) + 5m - 2 = 4m - 8$ ($= 12$ at $m=5$).
- **1 leaf $\{v\}$ ($v \in L_i$):** $N^+(v) = \{i+2\}$, $S_+(v) = L_{i+2}$ (size $m$), $T(v) = \{i+4\}$, $S_0(v) = \emptyset$, $I_{\mathrm{ev}} = \emptyset \implies \Delta(\{v\}) = 1 - 1 + m - 1 = m - 1$ ($= 4$ at $m=5$).
- **2 leaves $\{v_1, v_2\}$:** Same hub gives $\Delta = m$; distinct hubs $i_1 \neq i_2$ kill $\{i_1+2, i_2+2\}$, leaving at least $2m - 1$ leaves in $S(I)$ with $|T(I)| \le 2$ and $S_0^{\mathrm{safe}}(I) = \emptyset$ (any shift-2 run of length $2$ has its first leaf evicted by $Y'_I$ and its second leaf's out-neighbor in $S_+(I)$, not $S_0(I)$), giving $\Delta \ge m$ ($= 5$ at $m=5$).
- **1 hub + 1 leaf $\{h, v\}$:** Because $N^-_{P_{11}}(h) \cong T_5$ has $\delta^- = 2$, deleting the single hub $u = i+2$ out-dominated by $v$ leaves $N^-_{P_{11}}(h) \setminus \{u\}$ source-free; $h$ remains evicted by $Y'_I$. Even when $i \in T(I)$ and $u + 2 \in N^+[I]$ makes $L_u \subseteq S_0^{\mathrm{safe}}(I)$ (flipping at most $m$ leaves from $+m$ to $-m$), the remaining $\ge 4m$ leaves in $S_+ \cup S_0^{\mathrm{rem}}$ dominate $N^+(I)$ and $S_0^{\mathrm{safe}}$, yielding exact minimum $\Delta(\{h, v\}) = 2m - 8$ ($= 2$ at $m=5$, $= 4$ at $m=6$). $\square$

---

## 4. Theorem 3 — 5-Colorable Color-Class `Safe-S_0`-Drop

1. **Closure of Lane 88's $K_4^{\leftrightarrow} + 12$ leaves ($n = 16$, coloring $(1,1,1,1,12)$):** For each hub color class $C_i = \{i\}$ ($i \in \{0,1,2,3\}$), $R_{C_i}$ consists solely of the $9$ leaves of the other three hubs, so $Y'_{C_i} = S_+(C_i) = \emptyset$ and the greatest fixed point gives $S_0^{\mathrm{safe}}(C_i) = S_0(C_i)$ (size $9$). Thus $\Delta(C_i) = 1 - 6 - 9 = -14 \le 1$ for both the sink-free and sink-bearing variants (recovering the 1-vertex QK $\{i\}$).
2. **Sharp Refutation of Full-Color-Class-Only `Safe-S_0`-Drop (Sink-Bearing 5-Colorable):** Let $D_{5,m} = C_5[K_2^{\leftrightarrow}] + m\text{ sinks/v}$ ($n = 10(m+1)$), with proper 5-coloring assigning hub colors $(0,1),(2,3),(4,0),(1,2),(3,4)$ to the five $K_2^{\leftrightarrow}$ blocks and assigning all $m$ sinks of hub $i$ to color $(c(i) + 1) \bmod 5$. By cyclic symmetry, every color class $C_c$ contains $2$ hubs (in blocks $b$ and $b+2$) plus $2m$ sinks. The $2$ hubs out-dominate blocks $b, b+1, b+2, b+3$ (leaving block $b+4 \cong K_2^{\leftrightarrow}$ in $Y'_{C_c}$, which evicts the hub in block $b$ while leaving the hub in block $b+2$ in $I_{\mathrm{safe}}$). Counting sinks in $N^+(C_c)$, $S_0^{\mathrm{safe}}(C_c)$, and $S_0^{\mathrm{rem}}(C_c)$ yields $\Delta(C_c) = \Delta^+(C_c) = m - 4$ for all $c \in \{0,1,2,3,4\}$. At $m = 6$ ($n = 70$, even, threshold $1$), $\min_c \Delta(C_c) = +2 \gt 1$. Dropping the sinks from $C_0$ to take the 2-hub subset $\{0, 5\} \subset C_0$ gives $\Delta(\{0, 5\}) = -4 - 2m = -16$.

---

## 5. Benchmarks and Finite Search Evidence (Distinguished from Proofs)

| Witness / Search Regime | Order $n$ | Class | Result | Status |
| :--- | :---: | :--- | :--- | :--- |
| $D_{15}$ (Lane 92) | 15 | ori, sf, SC, $\Delta^-=4$ | $\Delta_1=-3, \Delta_2=-6, \Delta_{\text{all}}=-7$ | Exact (PASS) |
| $O(T_5, 4/5/7)$ (Lane 88) | 25/30/40 | ori, sf, SC | $\Delta_1=-1/0/+2$, $\Delta_2=-21/-26/-36$ (greedy matches $\Delta_2$) | Exact (PASS) |
| $O(T_7, 3/5)$ | 28/42 | ori, sf, SC | $\Delta_1=-1/+3$, $\Delta_2=-24/-38$ | Exact (PASS) |
| $K_4^{\leftrightarrow} + 12$ leaves (sf & sink) | 16 | digon, 5-col | $\Delta(C_0)=\dots=\Delta(C_3)=-14$ | Exact (PASS) |
| $P_7^+$ | 14 | ori, sf, $\Delta^-=3$ | $\Delta_1 = 0 \le 1$ | Exact (PASS) |
| $G_{21}^{\mathrm{ori}} = P_7 + 2\text{ sinks/v}$ | 21 | ori, sink-bearing | $\min_{\text{all } I} \Delta = \min \Delta^+ = +1 \gt 0$ | **PROVED CE (ALL-IS)** |
| $G_{17}^{\mathrm{dig}} = C_3[K_2^{\leftrightarrow}]+(2^5,1)$ | 17 | digon, sink-bearing | $\min_{\text{all } I} \Delta = \min \Delta^+ = +1 \gt 0$ | **PROVED CE (ALL-IS)** |
| $G(P_{11}, 5)$ / $G(P_{11}, 6)$ | 66 / 77 | ori, sf, SC | $\Delta_2 = +2 \gt 1$ / $+4 \gt 0$; $\Delta(I_{11}) = -44$ / $-55$ | **PROVED CE ($|I|\le 2$)** |
| $C_5[K_2^{\leftrightarrow}] + 6\text{ sinks/v}$ | 70 | digon, 5-col, sinks | $\min_c \Delta(C_c) = +2 \gt 1$; $\Delta(\{0,5\}) = -16$ | **PROVED CE (5-col $C_c$)** |
| Sink-free ALL-IS SA (sparse + dense) | $8\dots 16$ | ori & digon, sf | 0 CEs (`best` $\le -2$ to $-11$) | Finite search (Open) |
| Sink-free 5-col $C_c$ SA (100 restarts) | $12\dots 16$ | ori & digon, sf, 5-col | 0 CEs (`best` $= -2$ ori, $-1$ digon) | Finite search (Open) |

*(Note: Lane 88's local files for $O_{13}, W_{12}, F_9$ were not present in this thread's workspace, so those three specific adjacency lists were not independently re-tested here.)*

---

## 6. Reproducible Artifacts

All artifacts reside under `scratch/sqk-lane-universal-safes0-is/` with zero tracked repository file modifications:
- `verify_all.py`: Exact Python integer/`Fraction` verification of Theorems 1–3, all benchmarks, and constructive QK lifting on 200 random source-free digraphs (exit code 0).
- `bench_and_sa_safes0.cpp`, `probe_p7_and_sinkfree.cpp`, `probe_sinkfree_ce.cpp`, `probe_universal_deep.cpp`, `probe_target2_and_5col.cpp`, `probe_final_checks.cpp`: C++17 search and diagnostic sources.
