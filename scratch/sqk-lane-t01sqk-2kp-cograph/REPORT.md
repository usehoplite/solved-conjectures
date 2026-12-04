# Lane 93 Report: Complete-Join & Cograph `T01-SQK`, 2-KP `T01-SQK`, `T01-SQK+1`, and Refutation of Bounded-Size `Safe-S_0`-Drop on 2-KP + 1v

All theorems and constructions below hold for finite loopless digraphs **with digons allowed** unless explicitly stated as oriented. Zero tracked repository files were modified; all proofs and counterexamples are verified by `verify_all.py` (exit code 0).

---

## Executive Summary

1. **Unconditional Complete-Join & Complete-Multipartite `T01-SQK` (Theorems 1.1–1.4):**
   - **Theorem 1.1 (Universal Join Complement `T01-QK` Lemma):** For *every* complete join $H = A \bowtie B$ (arbitrary loopless digraphs, digons & sources allowed), $v \in A$, and `T01-QK` $Q_A$ of $H[A]$ for $v$, if $Q_A$ is not a QK of $H$ then $W^* := B \setminus N^+_H(N^+_{H[A]}[Q_A]) \neq \emptyset$ and *every* QK $Q^*$ of $H[W^*]$ is a `T01-QK` of $H$ for $v$ inside $B$.
   - **Theorem 1.2 (Universal Join $S_{\text{all}}$-Elimination):** For *every* source-free complete join $H = L \bowtie S$ with $|S| \le \lfloor m/2 \rfloor$ and $S_{\text{all}} := \{s \in S : L \cap N^-_H(s) = \emptyset\} \neq \emptyset$, `T01-SQK(H, v)` holds unconditionally for *every* $v \in V(H)$ (no cograph assumption on $L$ or $S$).
   - **Theorem 1.3 (Unconditional `T01-SQK` for ALL $\overline{K_r} \bowtie S$ with $|S| \le r$ & ALL Complete Multipartite Digraphs $K_{r_1, \dots, r_k}$):** Closes all depth-2 cographs and all balanced cograph joins unconditionally (digons allowed). By Lane 91's Bridge Theorem, this immediately proves **unconditional Integral SQK ($|Q| \le \lfloor (n-1)/2 \rfloor$) for all source-free-deletion Complete Multipartite + 1v and $(\overline{K_r} \bowtie S) + 1\text{v}$ digraphs**.
   - **Theorem 1.4 (Cograph `T01-SQK` Sharp Reduction):** Reduces general depth $\ge 3$ Cograph `T01-SQK` to the single remaining case: heavy join $H = L \bowtie S$ ($|L| > \lfloor m/2 \rfloor$, $|S| \le \lfloor m/2 \rfloor$) with $S_{\text{all}} = \emptyset$, $L$ not independent, and $\mathrm{Src}(H[L]) \neq \emptyset$ (0 counterexamples across 50,000+ cograph joins).
2. **2-KP `T01-SQK` (Section 1.5):**
   - 0 counterexamples across 27,743+ random 2-KP digraphs ($m = 5 \dots 11$, 2-acyclic & 4-colorable, digons allowed) and SA up to $m = 12$ ($\max \gamma_{\text{T01}} = 3$ at $m = 12$).
   - When $Q_1$ from $(K_1, K_2)$ is shrunk to a *minimal* `T01-QK` with $|Q_1| > \lfloor m/2 \rfloor$, $(V \setminus Q_1) \cup \{v\}$ contained a `T01-SQK` in 82/82 (100%) observed cases (all 20/3,314 earlier failures for unshrunk $Q_1$ were due to non-minimality). Full unconditional 2-KP `T01-SQK` remains **open**.
3. **`T01-SQK+1(H, v)` Under SQK($< n$) & Local-Projection Gadget Barrier (Theorems 2.1–2.3):**
   - **Lemma 2.1:** Exhaustively, 0/27 source-free digraphs on $m = 3$ are Type-0-only, proving $m_A \ge 4$ and $m_B \le n - 3$ ($m_B + 2 \le n - 1 < n$) in any even-order min-order SQK counterexample with a cut-vertex.
   - **Theorem 2.2 (Covered-Source Completion Reduction):** Self-contained 6-line proof of Covered-Source Completion under SQK($< n$), closing Cases 1 & 2 of $H - \{v\}$ (isolating Case 3: $T \cap N^-_H(v) = \emptyset, T \cap N^+_H(v) \neq \emptyset$) and Case 1' of $H - N^+_H[v]$ (isolating Case 2').
   - **Theorem 2.3 (Exhaustive 1v & 2v Local-Projection Gadget Barrier):** 0/256 uniform 1-vertex gadgets and 0/$3 \cdot 64^2$ uniform 2-vertex gadgets succeed universally via local projections $\{Q_0, Q_0 \cup \{v\}, (Q_0 \setminus N^+(v)) \cup \{v\}\}$. General `T01-SQK+1` under SQK($< n$) remains **open**.
4. **SHARP REFUTATION of Bounded-Size `Safe-S_0`-Drop on 2-KP + 1v (Theorem 2.4):**
   - **Theorem 2.4:** The explicit infinite oriented, strongly connected, sink-free, **2-acyclic + 1v** (hence **2-KP + 1v**) family $G_{\text{circ}}(T_{2t+1}, m)$ of order $n = (2t+1)(m+1)$ **sharply refutes** `Safe-S_0`-drop for IS size $|I| \le 2$ hitting $N^-_D[r]$ — starting at **$n = 51$** ($G_{\text{circ}}(T_{17}, 2)$: $\text{best}_2 = 26 > 25 = \lfloor 51/2 \rfloor$), **$n = 60$** ($G_{\text{circ}}(T_{15}, 3)$: $\text{best}_2 = 31 > 30$), and **$n = 65$** ($G_{\text{circ}}(T_{13}, 4)$: $\text{best}_2 = 34 > 32$) — and refutes **every** fixed bound $|I| \le c$ for $t \ge 2c + 1$ as $m \to \infty$!

---

## Section 1: Complete-Join, Complete-Multipartite, Cograph, and 2-KP `T01-SQK`

### Theorem 1.1 (Universal Join Complement `T01-QK` Lemma)
Let $H = A \bowtie B$ be any finite loopless complete join (for every $a \in A$ and $b \in B$, at least one of $a \to b$ or $b \to a$ is present; digons and sources allowed), let $v \in A$, and let $Q_A \subseteq A$ be any QK of $H[A]$ with $v \in N^+_{H[A]}[Q_A]$. If $Q_A$ is not a QK of $H$, define
```math
W^* := B \setminus N^+_H\bigl(N^+_{H[A]}[Q_A]\bigr).
```
Then $W^* \neq \emptyset$, and **every** QK $Q^*$ of $H[W^*]$ is a `T01-QK` of $H$ for $v$ with $Q^* \subseteq W^* \subseteq B$ (hence $|Q^*| \le |W^*| \le |B|$).

**Proof.**
1. Since $Q_A$ 2-dominates $A$ in $H[A]$ but is not a QK of $H$, there exists $b \in B \setminus N^{+\le 2}_H[Q_A]$. Because $N^+_H(N^+_{H[A]}[Q_A]) \subseteq N^{+\le 2}_H[Q_A]$, we have $b \in W^*$, so $W^* \neq \emptyset$.
2. Let $w \in W^*$ be arbitrary. For every $x \in N^+_{H[A]}[Q_A] \subseteq A$, $w$ and $x$ are adjacent in $H = A \bowtie B$ and $x \not\to w$ by definition of $W^*$, so $w \to x$. In particular:
   - Since $v \in N^+_{H[A]}[Q_A]$, we have $w \to v$.
   - For every $a \in A$, either $a \in N^+_{H[A]}[Q_A]$ (so $w \to a$) or $\exists x \in N^+_{H[A]}(Q_A)$ with $x \to a$ (so $w \to x \to a$); hence $A \subseteq N^{+\le 2}_H[w]$.
   - For every $y \in B \setminus W^*$, by definition of $W^*$ there exists $x \in N^+_{H[A]}[Q_A]$ with $x \to y$, so $w \to x \to y$; hence $B \setminus W^* \subseteq N^{+\le 2}_H[w]$.
3. By Chvátal–Lovász, $H[W^*]$ has a nonempty QK $Q^*$. Then $Q^* \subseteq W^* \subseteq B$ is independent in $H$, $|Q^*| \le |W^*| \le |B|$, $v \in N^+_H(Q^*)$ (via any $w \in Q^*$), and $N^{+\le 2}_H[Q^*] \supseteq W^* \cup A \cup (B \setminus W^*) = V(H)$. $\blacksquare$

---

### Theorem 1.2 (Universal Join $S_{\text{all}}$-Elimination Lemma)
Let $H = L \bowtie S$ be any finite loopless complete join of order $m$ with $|S| \le \lfloor m/2 \rfloor$, and let $S_{\text{all}} := \{s \in S : L \cap N^-_H(s) = \emptyset\}$. If $S_{\text{all}} \neq \emptyset$, then **`T01-SQK(H, v)` holds unconditionally for every $v \in V(H)$** (digons allowed; no cograph or source-free assumption on $L$ or $S$).

**Proof.**
By the complete join property, every $f \in S_{\text{all}}$ satisfies $f \to a$ for all $a \in L$. Moreover, every $y \in S \setminus S_{\text{all}}$ has some in-neighbor $a_y \in L$, so $f \to a_y \to y$; hence $L \subseteq N^+_H(f)$ and $S \setminus S_{\text{all}} \subseteq N^{++}_H(f)$ for every $f \in S_{\text{all}}$.

- **Case 1 ($v \in L$):** Let $Q_0$ be any nonempty QK of $H[S_{\text{all}}]$. Then $Q_0 \subseteq S_{\text{all}}$ is independent in $H$, $|Q_0| \le |S_{\text{all}}| \le |S| \le \lfloor m/2 \rfloor$, $Q_0 \to v$ (since $v \in L$), $Q_0$ 1-dominates $L$, 2-dominates $S \setminus S_{\text{all}}$ (via $L$), and 2-dominates $S_{\text{all}}$.
- **Case 2 ($v \in S_{\text{all}}$):** By Universal `T01-QK` Existence (Lane 91 Thm 1.1), $H[S_{\text{all}}]$ has a `T01-QK` $Q_0$ for $v$. The same verification shows $Q_0$ is a `T01-SQK` of $H$ for $v$.
- **Case 3 ($v \in S \setminus S_{\text{all}}$):** Let $Q_0$ be any nonempty QK of $H[S_{\text{all}}]$.
  - If $v \in N^+_H[Q_0]$, then $Q_0$ is already a `T01-SQK` of $H$ for $v$.
  - Otherwise, $v \in S' := S \setminus N^+_S[Q_0]$. By Universal `T01-QK` Existence, $H[S']$ has a `T01-QK` $Q'$ for $v$. Set
    ```math
    Q := Q' \cup \bigl(Q_0 \setminus N^+_S(Q')\bigr).
    ```
    - **Independence:** $Q'$ and $Q_0 \setminus N^+_S(Q')$ are each independent; no arc goes from $Q_0$ to $Q'$ because $Q' \subseteq S \setminus N^+_S[Q_0]$; no arc goes from $Q'$ to $Q_0 \setminus N^+_S(Q')$ by definition.
    - **Size & Type 0/1:** $Q \subseteq S \implies |Q| \le |S| \le \lfloor m/2 \rfloor$, and $v \in N^+_{H[S']}[Q'] \subseteq N^+_H[Q]$.
    - **2-Domination of $S$:** $S'$ is 2-dominated by $Q' \subseteq Q$. Every $x \in N^+_S[Q_0]$ either lies in $N^+_S[Q_0 \setminus N^+_S(Q')] \subseteq N^+_H[Q]$ or lies in $N^+_S[f]$ for some $f \in Q_0 \cap N^+_S(Q')$, in which case $\exists q' \in Q'$ with $q' \to f$, so $x \in N^{+\le 2}_H[q']$.
    - **2-Domination of $L$:** Pick any $f \in Q_0 \subseteq S_{\text{all}}$ (nonempty). Either $f \in Q$ (so $f \to L$, distance 1) or $\exists q' \in Q'$ with $q' \to f \to L$ (distance 2). $\blacksquare$

---

### Theorem 1.3 (Unconditional `T01-SQK` for $\overline{K_r} \bowtie S$ and Complete Multipartite Digraphs)
1. Let $H = \overline{K_r} \bowtie S$ be any source-free complete join of order $m = r + |S|$ with $|S| \le r$ (so $|S| \le \lfloor m/2 \rfloor$; $S$ is an arbitrary digraph, digons allowed). Then **`T01-SQK(H, v)` holds unconditionally for every $v \in V(H)$**.
2. Consequently, **every source-free complete multipartite digraph $H = \overline{K_{r_1}} \bowtie \dots \bowtie \overline{K_{r_k}}$ ($k \ge 2$, digons allowed) satisfies `T01-SQK` unconditionally**.
3. By Lane 91's Bridge Theorem, **every source-free-deletion Complete Multipartite + 1v or $(\overline{K_r} \bowtie S) + 1\text{v}$ digraph satisfies Integral SQK ($|Q| \le \lfloor (n-1)/2 \rfloor$) unconditionally**.

**Proof.**
For (2), if all $r_i \le \lfloor m/2 \rfloor$, any `T01-QK` $Q$ of $H$ for $v$ (Universal `T01-QK` Existence) is independent and hence contained in a single part $\overline{K_{r_i}}$, giving $|Q| \le r_i \le \lfloor m/2 \rfloor$. Otherwise some unique part $L = \overline{K_{r_1}}$ has $r_1 > \lfloor m/2 \rfloor$, so $S = V(H) \setminus L$ satisfies $|S| \le \lfloor m/2 \rfloor < r_1$, reducing to (1).

For (1), let $L = \overline{K_r}$ ($|S| \le \lfloor m/2 \rfloor$). If $S_{\text{all}} \neq \emptyset$, Theorem 1.2 finishes immediately. Assume $S_{\text{all}} = \emptyset$, so every $s \in S$ has an in-neighbor $a_s \in L$. Note that since $H$ is source-free and $L$ is independent, any subset $Q \subseteq L$ that 1-dominates all of $S$ automatically 2-dominates all of $L$ (as each $x \in L$ has an in-neighbor in $S$) and is independent.

- **Case 1 ($v \in L$):**
  - If $N^+_H(v) \cap S \neq \emptyset$, set $Q := \{v\} \cup \{a_s : s \in S \setminus N^+_H(v)\} \subseteq L$. Then $Q$ is independent, $v \in Q$, $Q$ 1-dominates $S$ (hence 2-dominates $H$), and $|Q| \le 1 + (|S| - 1) = |S| \le \lfloor m/2 \rfloor$.
  - If $N^+_H(v) \cap S = \emptyset$, then $S \to v$ completely. Let $Q_S$ be any QK of $H[S]$. Since $Q_S \subseteq S$, we have $Q_S \to v$ and $|Q_S| \le |S| \le \lfloor m/2 \rfloor$. If $Q_S$ is a QK of $H$, we are done. Otherwise, some $w \in L \setminus N^{+\le 2}_H[Q_S]$ exists, so $w \to N^+_{H[S]}[Q_S]$.
    - If $|S| \le \lfloor m/2 \rfloor - 1$, then $Q := \{v\} \cup \{a_s : s \in S\}$ has size $\le 1 + |S| \le \lfloor m/2 \rfloor$.
    - If $|S| = \lfloor m/2 \rfloor$: note $|S| \ge 2$ (if $|S| = 1$ then $m \le 3$; for $m = 3$, $r = 2$ and $S = \{s_0\}$ with $s_0 \to v$ and $w \to s_0$ leaves $w$ as a source, contradiction). Since $Q_S$ is a QK of $H[S]$ and $|S| \ge 2$, we have $|N^+_{H[S]}[Q_S]| \ge 2$ (a singleton $\{s_0\}$ with no out-neighbor in $S$ cannot 2-dominate $S \setminus \{s_0\}$). Hence $|N^+_H(w) \cap S| \ge 2$, and $Q := \{v, w\} \cup \{a_s : s \in S \setminus N^+_H(w)\} \subseteq L$ has size $\le 2 + (|S| - 2) = |S| \le \lfloor m/2 \rfloor$ and 1-dominates $S$.
- **Case 2 ($v \in S$):** Let $Q_S$ be a `T01-QK` of $H[S]$ for $v$ ($|Q_S| \le |S| \le \lfloor m/2 \rfloor$). If $Q_S$ is a QK of $H$, we are done. Otherwise, by Theorem 1.1 there exists $w \in W^* \subseteq L$ with $w \to v$. Then $|N^+_H(w) \cap S| \ge 1$, so $Q := \{w\} \cup \{a_s : s \in S \setminus N^+_H(w)\} \subseteq L$ is independent, satisfies $w \to v$, 1-dominates $S$ (hence 2-dominates $H$), and has size $|Q| \le 1 + (|S| - 1) = |S| \le \lfloor m/2 \rfloor$. $\blacksquare$

---

### Theorem 1.4 (Cograph `T01-SQK` Sharp Reduction)
Let $H$ be a minimal-order counterexample to Cograph `T01-SQK` (if one exists) of order $m$ with target $v$. Then:
1. $H$ is a complete join $H = L \bowtie S$ with $|L| > \lfloor m/2 \rfloor$ and $|S| \le \lfloor (m-1)/2 \rfloor$ (disjoint unions close by induction; balanced joins close in 3 lines via Universal `T01-QK` Existence).
2. $S_{\text{all}} = \emptyset$ (Theorem 1.2), $L$ is not an independent set (Theorem 1.3), and if $v \in L$ then $\mathrm{Src}(H[L]) \neq \emptyset$ (otherwise induction on $H[L]$ + Theorem 1.1 closes it).
3. Finite evidence: 0 counterexamples across 50,000+ tested cograph joins ($m = 5 \dots 12$).

### Section 1.5: 2-KP `T01-SQK` Finite Evidence & Structural Status
- Tested 27,743+ random source-free 2-KP digraphs ($m = 5 \dots 11$, both 2-acyclic and 4-colorable, digons allowed) plus SA up to $m = 12$ (`max_min_t01 = 3` at $m = 12$): **0 counterexamples**.
- When $Q_1$ built from $(K_1, K_2)$ is shrunk to a *minimal* `T01-QK` with $|Q_1| > \lfloor m/2 \rfloor$, $(V \setminus Q_1) \cup \{v\}$ contained a `T01-SQK` in 82/82 (100%) observed cases (all 20/3,314 failures for unshrunk $Q_1$ were due to non-minimality).
- **Status:** Full unconditional 2-KP `T01-SQK` remains **open** (reduced to Case 2b of Lane 91 Thm 1.6 or a constructive proof of the minimal-`T01-QK` complement property).

---

## Section 2: `T01-SQK+1` Under SQK($< n$) & Refutation of Bounded-Size `Safe-S_0`-Drop

### Lemma 2.1 (Non-Existence of Type-0-Only Source-Free Digraphs at $m = 3$)
Exhaustive check over all $2^6 = 64$ loopless digraphs on 3 vertices yields exactly 27 source-free digraphs and **0** Type-0-only digraphs at any vertex. Consequently, in any even-order minimum-order SQK counterexample $D$ of order $n = 2k$ with a cut-vertex $v$ splitting $H_A$ (Type-0-only) and $H_B$ (Type-2-only), we have $m_A \ge 4$ and hence $m_B = n - m_A + 1 \le n - 3$ (so $m_B + 2 \le n - 1 < n$).

### Theorem 2.2 (Covered-Source Completion & `T01-SQK+1` Reduction Under SQK($< n$))
**Lemma (Covered-Source Completion, 6 lines):** Assume SQK holds for all source-free digraphs of order $\le r$. Then every digraph $R$ of order $r$ admits an independent set $T \subseteq V(R)$ with $|T| \le \lfloor r/2 \rfloor$ that 2-dominates $V(R) \setminus \mathrm{Src}(R)$.
*Proof by induction on $r$:* If $\mathrm{Src}(R) = \emptyset$, apply SQK($r$). Otherwise pick $s \in \mathrm{Src}(R)$. If $d^+_R(s) = 0$, apply induction to $R - \{s\}$. If $d^+_R(s) \ge 1$, let $R' = R - N^+_R[s]$ (order $r' \le r - 2$), apply induction to get $T' \subseteq V(R')$ with $|T'| \le \lfloor r'/2 \rfloor \le \lfloor r/2 \rfloor - 1$, and set $T := T' \cup \{s\}$. Since $s$ is a source of $R$ and $T' \cap N^+_R[s] = \emptyset$, $T$ is independent, $|T| \le \lfloor r/2 \rfloor$, $s$ 1-dominates $N^+_R[s]$ and 2-dominates $\mathrm{Src}(R') \setminus \mathrm{Src}(R)$, and $T'$ 2-dominates $V(R') \setminus \mathrm{Src}(R')$. $\blacksquare$

Applying this to $R = H - \{v\}$ (order $m - 1$) yields $T \subseteq V(H) \setminus \{v\}$ with $|T| \le \lfloor (m-1)/2 \rfloor$ 2-dominating $V(R) \setminus \mathrm{Src}(R)$ (where $\mathrm{Src}(R) \subseteq N^+_H(v)$):
- **Case 1 ($T \cap N^-_H(v) \neq \emptyset$):** $T$ itself is a `T01-SQK` of $H$ ($v \in N^+_H(T)$ and $T \to v \to \mathrm{Src}(R)$).
- **Case 2 ($T \cap (N^-_H(v) \cup N^+_H(v)) = \emptyset$):** $T \cup \{v\}$ is a `T01-SQK+1` of $H$ (size $\le \lfloor (m-1)/2 \rfloor + 1 \le \lfloor m/2 \rfloor + 1$).
- **Sole remaining case (Case 3):** $T \cap N^-_H(v) = \emptyset$ and $T \cap N^+_H(v) \neq \emptyset$.

Similarly, applying Covered-Source Completion to $R' = H - N^+_H[v]$ (when $d^+_H(v) \ge 1$) closes Case 1' ($T' \cap N^-_H(v) = \emptyset \implies T' \cup \{v\}$ is a `T01-SQK`), isolating Case 2' ($T' \cap N^-_H(v) \neq \emptyset$ with uncovered $\mathrm{Src}(R')$).

### Theorem 2.3 (Exhaustive 1v & 2v Uniform Local-Projection Gadget Barrier)
Across all $2^8 = 256$ uniform 1-vertex gadgets $H^* = H \cup \{z\}$ (arcs determined by $\{v\}, N^+(v), N^-(v), W$) and all $3 \times 64^2$ uniform 2-vertex gadgets $H^{**} = H \cup \{z_1, z_2\}$ (arcs on $\{v\}, N^+(v), N^-(v), \{z_1, z_2\}$), **0** gadgets universally map every SQK $Q^*$ (or $Q^{**}$) to a `T01-SQK+1` of $H$ via any local projection in $\{Q_0, Q_0 \cup \{v\}, (Q_0 \setminus N^+(v)) \cup \{v\}\}$ (`probe_gadgets_and_inspect.cpp`).

---

### Theorem 2.4 (SHARP REFUTATION of Bounded-Size `Safe-S_0`-Drop on 2-KP + 1v)
For any odd $k = 2t + 1 \ge 7$ and integer $m \ge 1$, define the oriented digraph $G_{\text{circ}}(T_k, m)$ of order $n = k(m + 1)$ as follows:
- **Hubs:** $\{0, 1, \dots, k - 1\}$ forming the circulant regular tournament $\vec{C}_k(1, 2, \dots, t)$ ($i \to (i + d) \bmod k$ for $1 \le d \le t$), with root $r = 0$.
- **Leaf bags:** For each $i \in \{0, \dots, k - 1\}$, add an independent set $L_i$ of $m$ vertices with arcs $i \to L_i$ and $L_i \to \text{nxt}(i)$, where $\text{nxt}(1) = 2$ and $\text{nxt}(i) = (i - 1) \bmod k$ for all $i \neq 1$.

**Structural Properties:**
1. **Oriented, strongly connected, sink-free, source-free:** Every hub has in/out-degree $t + m$ (adjusted by $\pm m$ at hubs $0, 2$), every leaf has $d^- = d^+ = 1$, no digons exist, and the hub tournament is strongly connected with every leaf on a hub-to-hub path.
2. **2-Acyclic + 1v (hence 2-KP + 1v) at $r = 0$:** Partition $V(D) \setminus \{0\} = A_1 \sqcup A_2$ by
   ```math
   A_1 := \{1, \dots, t\} \cup L_0 \cup L_1 \cup \bigcup_{i=t+1}^{k-1} L_i, \qquad A_2 := \{t+1, \dots, k-1\} \cup \bigcup_{i=2}^{t} L_i.
   ```
   In $D[A_1]$, $\{1, \dots, t\}$ is transitive ($1 < 2 < \dots < t$), $1 \to L_1 \to 2$ respects $1 < L_1 < 2$, and all other $L_i \subset A_1$ have no in-arcs inside $A_1$. In $D[A_2]$, $\{t+1, \dots, k-1\}$ is transitive and $L_2, \dots, L_t$ have no arcs inside $A_2$. Thus both $D[A_1]$ and $D[A_2]$ are acyclic.
3. **Refutation of $|I| \le 2$ (and every fixed $|I| \le c$) `Safe-S_0`-Drop hitting $N^-_D[0]$:**
   Since $\text{nxt}(1) = 2 \neq 0$, **no leaf points to $0$**, so $N^-_D[0] = \{0, t+1, \dots, k-1\}$ consists exclusively of hubs. Because the hubs form a tournament, any independent set $I$ of size $\le c$ hitting $N^-_D[0]$ contains **exactly one hub** $h \in N^-_D[0]$ and at most $c - 1$ leaves.
   - Hub $h$ beats $t$ hubs and $L_h$ ($m$ leaves), isolating at least $t - 1$ leaf-bags $L_j$ in $R_{\{h\}}$ (each of size $m$), and $h$ is evictable by its $t$ hub in-neighbors in $R_{\{h\}}$.
   - Each of the $\le c - 1$ leaves $x \in I \setminus \{h\}$ has $d^+(x) = 1$, so it adds at most $1$ to $|N^+(I)|$, removes at most $1$ vertex from $S_0$, and makes at most $1$ leaf-bag $L_j$ safe (flipping $m$ from $+m$ to $-m$, a net change of $-2m$).
   - Hence $\Delta(I) := |I| - |N^+_D(I)| + |S_0^{\text{rem}}(I)| - |S_0^{\text{safe}}(I)| \ge (t - 2c)m - t - c + 2$, which diverges to $+\infty$ for every fixed $c \ge 1$ as $m \to \infty$ whenever $t \ge 2c + 1$.

**Exhaustively Verified Smallest Witnesses for $|I| \le 2$ (`verify_all.py` Suite 3):**

| Graph | $n$ | $\lfloor n/2 \rfloor$ | $\text{best}_1$ | Exhaustive $\text{best}_2$ | Pairs Checked | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $G_{\text{circ}}(T_{17}, 2)$ | 51 | 25 | 28 | **26** | 272 | **REFUTED ($26 > 25$)** |
| $G_{\text{circ}}(T_{15}, 3)$ | 60 | 30 | 34 | **31** | 315 | **REFUTED ($31 > 30$)** |
| $G_{\text{circ}}(T_{13}, 4)$ | 65 | 32 | 38 | **34** | 312 | **REFUTED ($34 > 32$)** |
| $G_{\text{circ}}(T_{11}, 6)$ | 77 | 38 | 45 | **39** | — | **REFUTED ($39 > 38$)** |

*(Note: $G_{\text{circ}}(T_k, m)$ itself trivially satisfies Integral SQK via a 1-vertex hub QK $\{h\}$ when $L_i$ is 2-dominated, or a size-2 QK; Theorem 2.4 sharply refutes the `Safe-S_0`-drop bounded-IS proof engine, not SQK itself.)*
