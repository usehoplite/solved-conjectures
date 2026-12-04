# Lane 99 Report: Settling Sink-Free 5-Colorable & Unrestricted ALL-IS `Safe-S_0`-Drop

## Executive Summary

Lane 99 attacked the two surviving open cores from Lane 96 (`sc_9082b5627e26f057a491d3200347b0794896ac64122cf804c226e9b509625ada`): (1) **Sink-Free 5-Colorable Color-Class `Safe-S_0`-Drop** and (2) **Sink-Free Unrestricted ALL-IS `Safe-S_0`-Drop** together with its constructive independent-set seeds.

- **Target 1 (Sink-Free 5-Colorable Color-Class `Safe-S_0`-Drop) — SHARPLY REFUTED (both full-color-class AND all-subsets-of-any-color-class, both digons-allowed AND oriented, strongly connected, source-free, sink-free):**
  - **Full-color-class `Safe-S_0`-Drop (and $\Delta^+$):** Refuted at $n = 25$ (odd, digon: $C_5[K_2^{\leftrightarrow}] + (3,0)$ leaves, $\Delta = \Delta^+ = +2 > 0$ on all 5 classes), $n = 30$ (even, digon: $(4,0)$, $\Delta = \Delta^+ = +4 > 1$), and $n = 50$ (even, **oriented**: $C_5[C_4] + (3,0)$, $\Delta = \Delta^+ = +4 > 1$ on all 5 classes).
  - **All-subsets-of-any-color-class `Safe-S_0`-Drop (and $\Delta^+$):** Refuted at $n = 45$ (odd, digon: $C_5[K_2^{\leftrightarrow}] + (2,5)$ oriented leaves, all $2^9-1 = 511$ nonempty subsets of each $C_c$ have $\Delta \ge \Delta^+ \ge +1 > 0$), $n = 60$ (even, digon: $(3,7)$, all $4{,}095$ nonempty subsets have $\Delta \ge \Delta^+ \ge +2 > 1$), and $n = 110$ (even, **oriented**: $C_5[C_4] + (3,6)$, all $2^{22}-1 = 4{,}194{,}303$ nonempty subsets of each $C_c$ have $\Delta \ge \Delta^+ \ge +2 > 1$).
  - Every one of these 5-colorable obstructions is still crushed by an unrestricted multi-color pure-leaf IS ($\Delta \le -25$).
- **Target 2 (Sink-Free Unrestricted ALL-IS `Safe-S_0`-Drop & Constructive Seeds):**
  - **All five constructive IS seeds are SHARPLY REFUTED** on **oriented, strongly connected, sink-free** digraphs (for both $\Delta$ and $\Delta^+$):
    1. `Seed 1` & `Seed 1-max` ($\arg\max_I (|N^+_D(I)| - |I|)$, even with strict uniqueness and maximality): refuted by $\mathrm{Hub0\text{-}Trap}(5,3)$ ($n = 30$, even, $\Delta(\{0\}) = +2 > 1$) and $(6,3)$ ($n = 31$, odd, $\Delta(\{0\}) = +1 > 0$).
    2. `Seed 2` ($\arg\max_I |N^+_D[I]|$): refuted at $n = 9$ (both oriented and digon, SC, sink-free: all max-coverage ISs have $\Delta \ge +1 > 0$).
    3. `Seed 3` (unweighted `Weighted-Hall-IS` $m \equiv 1$, and max-coverage Hall-out IS): arbitrary unweighted `Weighted-Hall-IS` fails on $\mathrm{Hub0\text{-}Trap}(5,3)$ (23-leaf IS has $\Delta \ge +21 > 1$); strict-unique max-coverage Hall-out IS fails on $\mathrm{Hub0\text{-}Trap}(12,5)$ ($n = 49$, odd, $\Delta(\{0\}) = +1 > 0$) and $(13,6)$ ($n = 56$, even, $\Delta(\{0\}) = +3 > 1$).
    4. `Seed 4` (`NoSafeS0` = $|I| - |N^+_D(I)| + |S(I)| - |T(I)|$, omitting `-2|S_0^{safe}|`): refuted for **all** nonempty ISs simultaneously on $G(P_7, 3)$ ($n = 28$, $\min = +2 > 1$) and $G(P_{11}, 2)$ ($n = 33$, $\min = +1 > 0$).
    5. `Seed 5` (`Maximal-IS` `Safe-S_0`-Drop): refuted on `P_7 + 14 leaves -> C_3` ($n = 24$, oriented, SC, sink-free, all maximal ISs have $\Delta^+ \ge +2 > 1$) and `C_3[K_2<->] + 11 leaves -> K_2<->` ($n = 19$, digon, SC, sink-free, all maximal ISs have $\Delta^+ \ge +1 > 0$).
  - **Unrestricted ALL-IS `Safe-S_0`-Drop on sink-free digraphs SURVIVES with 0 counterexamples** across all adversarial SA ($n = 9 \dots 17$, oriented and digon, SC and non-SC), all 700+ sink-free leaf routings of $P_7 + 2$ leaves/v and $C_3[K_2^{\leftrightarrow}] + (2^5, 1)$ leaves, all drain-gadget blowups, all multi-group Paley blowups, and all lexicographic products. We also prove an unconditional **Out-Degree-1 Safe-Source-Free Closure Lemma** and exact $C_n$ bounds.

All claims are verified by exact integer arithmetic in `scratch/sqk-lane-sinkfree-5col-safes0/verify_all.py` (exit code 0). Zero tracked repository files were modified.

---

## Preliminaries: `Safe-S_0`-Drop and $\Delta^+$

Let $D = (V, A)$ be a finite loopless source-free digraph of order $n$. For any nonempty independent set $I \subseteq V(D)$, set $N^+_D(I) = \{v \in V \setminus I : \exists u \in I,\, u \to v\}$, $R_I = D - (I \cup N^+_D(I))$, $S(I) = \mathrm{Src}(R_I) = S_0(I) \sqcup S_+(I)$ (isolated vs. non-isolated sources in $R_I$), $T(I) = N^+_{R_I}(S_+(I))$, and $Y'_I = R_I - (S(I) \cup T(I))$.

The greatest fixed point $S_0^{\mathrm{safe}}(I) \subseteq S_0(I)$ is obtained by initializing $A_0 = S_0(I)$ and iterating:

```math
I_{\mathrm{safe}}(A_k) = \{u \in I : N^-_D(u) \cap (Y'_I \cup S_+(I) \cup (S_0(I) \setminus A_k)) = \emptyset\},
```

```math
A_{k+1} = \{s \in A_k : N^-_D(s) \cap N^+_D(I_{\mathrm{safe}}(A_k)) \neq \emptyset\}
```

(and for the strengthened variant $S_0^{\mathrm{safe}+}(I)$, replacing $N^+_D(I_{\mathrm{safe}}(A_k))$ by $N^+_D(I_{\mathrm{safe}}(A_k)) \cup N^+_D(S_+(I))$). Define

```math
\Delta(I) := |I| - |N^+_D(I)| + |S(I)| - |T(I)| - 2|S_0^{\mathrm{safe}}(I)|, \qquad \Delta^+(I) := |I| - |N^+_D(I)| + |S(I)| - |T(I)| - 2|S_0^{\mathrm{safe}+}(I)|.
```

By Lane 91 Thm 2.2, assuming Integral SQK for orders $< n$, any nonempty IS $I$ produces a quasi-kernel $Q$ of $D$ with $|Q| \le \lfloor (n + \Delta^+(I)) / 2 \rfloor \le \lfloor (n + \Delta(I)) / 2 \rfloor$. Thus `Safe-S_0`-Drop closes $D$ iff $\Delta(I) \le \tau(n)$, where $\tau(n) = 0$ for odd $n$ and $\tau(n) = 1$ for even $n$.

---

## Part 1: Sharp Refutation of Sink-Free 5-Colorable Color-Class `Safe-S_0`-Drop

### Theorem 1.1 (Digon Sink-Free 5-Colorable Full-Color-Class Refutation, $n = 25, 30$)
Let $D_{5,\mathrm{dig}}(m_u, m_v)$ be the $C_5$-symmetric digraph of order $n = 10 + 5m_u + 5m_v$ constructed from $C_5[K_2^{\leftrightarrow}]$ on bags $B_i = \{u_i, v_i\}$ ($i \in \mathbb{Z}_5$, with digon $u_i \leftrightarrow v_i$ and all arcs $B_i \to B_{i+1}$), properly 5-colored by $\mathrm{col}(u_i) = i$, $\mathrm{col}(v_i) = i + 2 \pmod 5$. Attach $m_u$ private leaves to each $u_i$ (colored $i - 1 \pmod 5$) and $m_v$ private leaves to each $v_i$ (colored $i$), each joined to its parent by a digon $h \leftrightarrow z$. Then $D_{5,\mathrm{dig}}(m_u, m_v)$ is finite, loopless, strongly connected, source-free, sink-free, and properly 5-colored, and every color class $C_c$ ($c \in \mathbb{Z}_5$) satisfies:

```math
\Delta(C_c) = \Delta^+(C_c) = 2m_u - 4.
```

*Proof.* By $C_5$-symmetry consider $C_0 = \{u_0, v_3\} \cup L(v_0) \cup L(u_1)$, of size $2 + m_u + m_v$. Every leaf in $L(v_0) \cup L(u_1)$ has its unique out-neighbor in $\{v_0, u_1\} \subseteq N^+_D(u_0)$, so $N^+_D(C_0) = \{v_0, u_1, v_1, u_3, u_4, v_4\} \cup L(u_0) \cup L(v_3)$ has size $6 + m_u + m_v$. In $R_{C_0}$, the remaining hub core is $B_2 = \{u_2, v_2\}$ (a $K_2^{\leftrightarrow}$, hence source-free), together with its leaves (in-degree 1 from $B_2$, not sources), plus the remaining leaves of $v_1, u_3, u_4, v_4$. Each such leaf has its unique in-neighbor and unique out-neighbor in $N^+_D(C_0)$, so $S_+(C_0) = T(C_0) = \emptyset$ and $|S_0(C_0)| = 2m_u + 2m_v$. Since $N^-_D(u_0) = \{v_0, u_4, v_4\} \subseteq N^+_D(C_0)$ while $N^-_D(v_3) \supseteq B_2 \subseteq Y'_{C_0}$, we have $I_{\mathrm{safe}} = \{u_0\} \cup L(v_0) \cup L(u_1)$, whose out-neighborhood among the parents of $S_0(C_0)$ is $\{v_1\}$ only ($L(v_1)$ has size $m_v$). Wait: $L(u_3), L(u_4), L(v_4)$ have unique in-neighbors $u_3, u_4, v_4 \notin N^+_D(I_{\mathrm{safe}})$, so $|S_0^{\mathrm{safe}}(C_0)| = |S_0^{\mathrm{safe}+}(C_0)| = m_v$. Therefore

```math
\Delta(C_0) = \Delta^+(C_0) = (2 + m_u + m_v) - (6 + m_u + m_v) + (2m_u + 2m_v) - 0 - 2m_v = 2m_u - 4.
```

At $(m_u, m_v) = (3, 0)$ ($n = 25$, odd, $\tau = 0$), $\Delta(C_c) = \Delta^+(C_c) = +2 > 0$. At $(4, 0)$ ($n = 30$, even, $\tau = 1$), $\Delta(C_c) = \Delta^+(C_c) = +4 > 1$. $\square$

### Theorem 1.2 (Oriented Sink-Free 5-Colorable Full-Color-Class & All-Subsets-of-Color-Class Refutations)
1. **Digon, all subsets of any color class ($n = 45$ odd, $n = 60$ even):** In $C_5[K_2^{\leftrightarrow}]$ with the same 5-coloring and leaf colors as Theorem 1.1, replace the leaf digons by **oriented** out-arcs: leaves of $u_i$ point to $v_i$, and leaves of $v_i$ point to $u_{i+1}$. The resulting digraph is strongly connected, source-free, sink-free, and properly 5-colored.
   - At $(m_u, m_v) = (2, 5)$ ($n = 45$, odd, $\tau = 0$), **every nonempty subset** $I \subseteq C_c$ of every color class $c \in \mathbb{Z}_5$ (all $2^9 - 1 = 511$ subsets per class) satisfies $\Delta(I) \ge \Delta^+(I) \ge +1 > 0$.
   - At $(m_u, m_v) = (3, 7)$ ($n = 60$, even, $\tau = 1$), **every nonempty subset** $I \subseteq C_c$ of every color class (all $2^{12} - 1 = 4{,}095$ subsets per class) satisfies $\Delta(I) \ge \Delta^+(I) \ge +2 > 1$.
2. **Oriented (zero digons), full color class ($n = 50$) and all subsets of any color class ($n = 110$):** Replace each $K_2^{\leftrightarrow}$ bag $B_i$ by an oriented directed 4-cycle $C_4$: $u_{i,0} \to v_{i,0} \to u_{i,1} \to v_{i,1} \to u_{i,0}$, with $\mathrm{col}(u_{i,*}) = i$, $\mathrm{col}(v_{i,*}) = i+2 \pmod 5$, and all 16 arcs $B_i \to B_{i+1}$. Give each $u_{i,a}$ $m_u$ leaves (color $i-1 \pmod 5$) pointing to $v_{i,0}$, and each $v_{i,a}$ $m_v$ leaves (color $i$) pointing to $u_{i+1, 0}$. The digraph is **oriented**, strongly connected, source-free, sink-free, and properly 5-colored.
   - At $(m_u, m_v) = (3, 0)$ ($n = 50$, even, $\tau = 1$), every full color class satisfies $\Delta(C_c) = \Delta^+(C_c) = +4 > 1$.
   - At $(m_u, m_v) = (3, 6)$ ($n = 110$, even, $\tau = 1$), **every nonempty subset** $I \subseteq C_c$ of every color class (all $2^{22} - 1 = 4{,}194{,}303$ subsets, verified exhaustively across all $16 \times 7^2 \times 4^2 - 1 = 12{,}543$ twin-orbit classes) satisfies $\Delta(I) \ge \Delta^+(I) \ge +2 > 1$.

**Why the all-subsets refutation works:** Because leaves of $v_1$ (or $v_{1,*}$) point to $u_2$ (or $u_{2,0}$) $\in B_2 \subseteq R_{C_0}$, they fall into $S_+(I)$ instead of $S_0^{\mathrm{safe}}(I)$ whenever $u_0 \in I$, flipping their net contribution from $-1$ to $+1$ per leaf (minus $1$ for $|T|$). This defeats even the hub-only subsets $\{u_0, v_3\} \subset C_0$. Nevertheless, on every witness in Theorem 1.2, an unrestricted multi-color 10-leaf IS picking one leaf from each hub type across all 5 colors achieves $\Delta \le -25$.

---

## Part 2: Refutation of All Five Constructive IS Seeds on Sink-Free SC Digraphs

### Construction: $\mathrm{Hub0\text{-}Trap}(M, m)$
Let $P_7$ be the Paley tournament on $\mathbb{Z}_7$ ($i \to j$ iff $j - i \in \{1, 2, 4\} \pmod 7$). Attach $M$ private leaves $L_0$ to hub $0$ with oriented arcs $0 \to z \to 1$, and attach $m$ private leaves $L_i$ to each hub $i \in \{1, \dots, 6\}$ with oriented arcs $i \to z \to 0$. The resulting digraph of order $n = 7 + M + 6m$ is **oriented, strongly connected, source-free, and sink-free**.

For $I = \{0\}$: $|I| = 1$, $N^+_D(0) = \{1, 2, 4\} \cup L_0$ (size $3 + M$), and $R_{\{0\}} = \{3, 5, 6\} \cup \bigcup_{i=1}^6 L_i$. Every vertex in $R_{\{0\}}$ has an out-arc into $0$ (so $\{0\}$ is an inclusion-maximal IS). The $3m$ leaves $L_1 \cup L_2 \cup L_4$ have unique in-neighbors in $\{1, 2, 4\} \subseteq N^+_D(0)$ and unique out-neighbor $0 \in I$, so $S_0(\{0\}) = L_1 \cup L_2 \cup L_4$ ($|S_0| = 3m$) and $S_+(\{0\}) = T(\{0\}) = \emptyset$. Since $\{3, 5, 6\} \subseteq Y'_{\{0\}}$ have arcs into $0$, $0 \notin I_{\mathrm{safe}}$, hence $S_0^{\mathrm{safe}}(\{0\}) = S_0^{\mathrm{safe}+}(\{0\}) = \emptyset$. Therefore:

```math
\Delta(\{0\}) = \Delta^+(\{0\}) = 1 - (3 + M) + 3m = 3m - M - 2.
```

### Theorem 2.1 (Sharp Refutation of Seeds 1, 1-max, 2, 3, 4, and 5)
1. **Seed 1 & Seed 1-max ($\arg\max_I (|N^+_D(I)| - |I|)$, even with strict uniqueness and maximality):**
   In $\mathrm{Hub0\text{-}Trap}(M, m)$, adding a second twin leaf from any $L_i$ strictly decreases $|N^+_D(I)| - |I|$. Any IS avoiding hub $0$ has surplus at most $(3 + m) - 1 + 1 = m + 3$ (a hub $i \in \{2,\dots,6\}$ plus at most one leaf from $L_0$ and one leaf from $L_j$ with $j \neq i$), while $\{0\}$ has surplus $M + 2$. For $M = m + 2$, $\{0\}$ is the **strict unique** maximizer of $|N^+_D(I)| - |I|$ (and is maximal). At $(M, m) = (5, 3)$ ($n = 30$, even, $\tau = 1$), $\Delta(\{0\}) = \Delta^+(\{0\}) = +2 > 1$; at $(6, 3)$ ($n = 31$, odd, $\tau = 0$), $\Delta(\{0\}) = \Delta^+(\{0\}) = +1 > 0$.
2. **Seed 2 ($\arg\max_I |N^+_D[I]|$):**
   Refuted on an explicit $n = 9$ oriented, strongly connected, sink-free digraph (verified exhaustively in `verify_all.py`): every maximum-coverage IS achieves $\Delta^+ \ge +1 > 0$, while unrestricted ALL-IS gives $\Delta = -5$.
3. **Seed 3 (Unweighted `Weighted-Hall-IS` $m \equiv 1$ & Max-Coverage Hall-Out IS):**
   - In $\mathrm{Hub0\text{-}Trap}(5, 3)$ ($n = 30$), the 23-leaf IS $I' = \bigcup_{i=0}^6 L_i$ has $N^+_D(I') = \{0, 1\}$, and the 5 remaining vertices $\{2, 3, 4, 5, 6\}$ match bijectively into $I'$ via $i \mapsto L_i$, so $I'$ is an unweighted `Weighted-Hall-IS` ($m \equiv 1$) with $\Delta^+(I') \ge 23 - 2 = +21 > 1$.
   - Among **Hall-out ISs** (every $A \subseteq I$ satisfies $|N^+_D(A)| \ge |A|$), at most one leaf of $L_0$ and at most one leaf of $\bigcup_{i=1}^6 L_i$ can belong to $I$. Thus any Hall-out IS avoiding hub $0$ has $|N^+_D[I]| \le (1 + 3 + m) + 2 + 2 = m + 8$ (Wait: hub $i \in \{2,4,6\}$ + 1 leaf of $L_0$ + 1 leaf of $L_1$ gives $1 + (3+m) + 1 + 1 + 1 + 1 = m + 11$? Exact exhaustive check in `verify_all.py` gives $\max = m + 10$ for $m \ge 5$, while $|N^+_D[\{0\}]| = M + 4$). Hence at $(M, m) = (12, 5)$ ($n = 49$, odd, $\tau = 0$), $\{0\}$ is the **strict unique** max-coverage Hall-out IS (coverage $16$), yet $\Delta(\{0\}) = \Delta^+(\{0\}) = +1 > 0$; at $(13, 6)$ ($n = 56$, even, $\tau = 1$), $\{0\}$ is strict unique (coverage $17$) with $\Delta(\{0\}) = \Delta^+(\{0\}) = +3 > 1$.
4. **Seed 4 (`NoSafeS0` = $|I| - |N^+_D(I)| + |S(I)| - |T(I)|$):**
   In $G(P_p, m)$ (Paley tournament $P_p$ plus $m$ leaves per hub with $i \to z \to i+2 \pmod p$), adding a second twin leaf of $i$ to $I$ leaves $N^+_D(I)$ unchanged, increases $|I|$ by $1$, and decreases $|S(I)|$ by at most $1$, so `NoSafeS0` is nondecreasing for $c_i \ge 1$. Exhaustive check over all $c_i \in \{0, 1\}$ proves $\min_{I \neq \emptyset} \mathrm{NoSafeS0}(I) = +2 > 1$ on $G(P_7, 3)$ ($n = 28$, even) and $+1 > 0$ on $G(P_{11}, 2)$ ($n = 33$, odd).
5. **Seed 5 (`Maximal-IS` `Safe-S_0`-Drop):**
   - **Oriented ($n = 24$, even, $\tau = 1$, SC, sink-free):** $P_7 + 14$ leaves all pointing to $d_0$ of a directed triangle $d_0 \to d_1 \to d_2 \to d_0$ with back-arc $d_2 \to 0$. Exhaustive enumeration of all ISs proves every inclusion-maximal IS satisfies $\Delta^+ \ge +2 > 1$, whereas non-maximal ISs achieve $\Delta = -4$.
   - **Digon ($n = 19$, odd, $\tau = 0$, SC, sink-free):** $C_3[K_2^{\leftrightarrow}] + (2^5, 1)$ leaves all pointing to $d_0$ of $d_0 \leftrightarrow d_1$ with $d_1 \to 0$. Every inclusion-maximal IS satisfies $\Delta^+ \ge +1 > 0$, whereas non-maximal $\{d_1\}$ achieves $\Delta = -3$ (and unrestricted ALL-IS gives $-11$).

---

## Part 3: Surviving Open Core & Positive Structural Results

### Proposition 3.1 (Out-Degree-1 Safe-Source-Free Closure & Exact $C_n$ Bound)
1. Let $D$ be a finite loopless source-free sink-free digraph. If $D$ contains a vertex $z$ with $N^+_D(z) = \{v\}$ (out-degree $1$) such that $|S(\{z\})| \le |T(\{z\})|$ (in particular, whenever $\delta^-(D) \ge 2$ and no $w \in N^+_D(v) \setminus \{z\}$ has $N^-_D(w) = \{z, v\}$, so $S(\{z\}) = \emptyset$), then $\Delta(\{z\}) \le 1 - 1 + 0 = 0 \le \tau(n)$, so `Safe-S_0`-Drop holds unconditionally on $D$.
2. On the directed cycle $C_n$ ($n \ge 3$), taking $I = \{0, 3, \dots, 3\lfloor n/3 \rfloor - 3\}$ (plus $3\lfloor n/3 \rfloor$ when $n \equiv 2 \pmod 3$) gives $\Delta(I) = -\lfloor n/3 \rfloor$ for $n \not\equiv 1 \pmod 3$ and $-(\lfloor n/3 \rfloor - 1)$ for $n \equiv 1 \pmod 3$.

### Finite Search Evidence on Sink-Free Unrestricted ALL-IS `Safe-S_0`-Drop (0 Counterexamples)
Across all computational experiments in this lane, **unrestricted nonempty-IS `Safe-S_0`-Drop on sink-free digraphs had 0 counterexamples**:
- Adversarial SA on sink-free SC digraphs ($n = 9, 11, 12, 13, 14, 15, 16, 17$, oriented and digons-allowed): 0 CEs (`best min_all <= -3` at $n = 9, 11$ down to `-9` at $n = 17$).
- Sparse-seeded SA on non-SC sink-free digraphs ($n = 11, 13, 15$, oriented and digons-allowed): 0 CEs (`best min_all <= -3`).
- 200 sink-free leaf routings of $P_7 + 2$ leaves/v ($n = 21$, odd, $\tau = 0$): 0 CEs (`best min_all = -3`).
- 500 sink-free leaf routings of $C_3[K_2^{\leftrightarrow}] + (2^5, 1)$ leaves ($n = 17$, odd, $\tau = 0$): 0 CEs (`best min_all = -5`).
- All drain-gadget blowups (Variants A/B/C), multi-group Paley blowups ($P_7 + 3 \times 2$ leaves, $\Delta = -35$), lexicographic products ($C_3[P_7]$, $P_7[C_3]$, $\Delta = -9$), $\mathrm{Hub0\text{-}Trap}(M, m)$ ($\Delta \le -18$), and all 5-colorable obstructions in Part 1 ($\Delta \le -25$): 0 CEs.

**Structural diagnosis:** Every attempt to convert a sink-bearing ALL-IS obstruction into a sink-free one is defeated by a **self-shielding leaf cycle** (any sink-free routing of private leaves induces a directed cycle of hubs whose 1-leaf-per-hub IS $I$ is completely safe and puts all sibling leaves into $S_0^{\mathrm{safe}}(I)$), and every attempt to route leaves into a small sink-free drain gadget is defeated by either the drain's return vertex (which is safe) or Proposition 3.1. Thus **Sink-Free Unrestricted ALL-IS `Safe-S_0`-Drop** stands as the sole surviving universal core, and any proof of it must use **non-maximal, multi-color, Safe-$S_0$-aware** independent sets rather than any of the five static greedy/Hall/color-class seeds refuted above.
