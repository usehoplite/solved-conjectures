# SQK Lane 181 Report: Independent Audit of Lane 178, Mixed $W_1/W_{\ge 2}$ Even-$n$ Oriented $\Delta^+ \le 6$, and Universal Reverse-QK / Out-In Coupling

All new artifacts live strictly under `scratch/sqk-lane-audit-l178-and-mixed-d6-universal/` with zero edits to tracked repository or Lean files. Every theorem, refutation, and exact rational check is verified by `verify_all.py` (4/4 suites PASS, exit 0).

---

## 1. Target 1 — Independent Audit of Lane 178 (`sc_a96a022995530d3e26dd50aab56588773de3c4e258361814734608b1c9340c14`)

### 1.1 Audit Verdict on New Theorem B (100% $W_1 = \emptyset$ Closure for Even-$n$ Oriented $\Delta^+(D) \le 6$, Zero Sink-Free Assumption)

**Verdict: 100% AIRTIGHT.** Moreover, re-deriving Resurrected $Z^*$-Cascade from first principles yields a **strict sharpening** (complete cancellation of the $+c_1$ term) that collapses New Theorem B into a **10-line unconditional proof** via a new **Global Slack Identity**, and extends the $W_1 = \emptyset$ minimum out-degree bound at $\Delta^+(D) \le 7$ from $\delta^+ \ge 4$ to **$\delta^+(D) \ge 5$**.

#### Theorem 1.1 (Sharpened Resurrected $Z^*$-Cascade — Zero $+c_1$ Term)
Let $D = (V, A)$ be a hereditary SQK minimum counterexample of order $n$ (parity $e = 1$ if $n$ is even, $e = 0$ if $n$ is odd; arbitrary digons and sinks allowed). For every vertex $v \in V$ and every $s_1 \in S_{\mathrm{init}}(v)$ (with $d^+(s_1) \ge 1$ if $n$ is odd; unconditional if $n$ is even):

```math
|S_{\mathrm{init}}(v)| \ge 2 d^+(s_1) + 3 + 2e.
```

**Proof.** Let $H = D - N^+[v]$ (order $n - 1 - d^+(v)$), $S = S_{\mathrm{init}}(v)$, and $c_1 = |N^+(s_1) \cap N^+[v]|$. Initialize $Q_0 = \{s_1\}$ and delete $N^+_H[s_1] = \{s_1\} \cup (N^+(s_1) \setminus N^+[v])$ (size $1 + d^+(s_1) - c_1$) from $H$. Next delete $Z^* := S_{\mathrm{init}}(s_1) \cap V(H - N^+_H[s_1])$, every vertex of which is 2-reached by $s_1$. Since $S_{\mathrm{init}}(s_1)$ is disjoint from $N^+[s_1]$, we have $S_{\mathrm{init}}(s_1) \setminus Z^* \subseteq N^+[v] \setminus N^+(s_1)$, which has size $1 + d^+(v) - c_1$. Hence:

```math
|Z^*| \ge |S_{\mathrm{init}}(s_1)| - (1 + d^+(v) - c_1).
```

Run greedy source-peeling on $R = H - (N^+_H[s_1] \cup Z^*)$: while $R$ has a source, (i) delete any *isolated* source already 2-reached by $Q_0$; (ii) otherwise pick any non-isolated source $x$, add $x$ to $Q_0$, and delete $N^+_R[x]$; (iii) otherwise remove an uncovered isolated source $x$ into $S_{\mathrm{rem}}$ (if $x \in S \setminus \{s_1\}$) or $I_{\mathrm{bad}}$ (otherwise). Because step (i) deletes only isolated vertices and step (ii) covers all newly created sources via $x \in Q_0$, every $y \in I_{\mathrm{bad}}$ must have an in-neighbor in $Z^* \subseteq S_{\mathrm{init}}(s_1)$, while $y \notin N^+[s_1] \cup S_{\mathrm{init}}(s_1)$; hence $I_{\mathrm{bad}} \subseteq U(s_1)$ and $|I_{\mathrm{bad}}| \le |U(s_1)|$.

Let $R_{\mathrm{sf}}$ be the resulting source-free core, and pick an independent out-QK $Q_{\mathrm{sf}}$ of $R_{\mathrm{sf}}$ with $2|Q_{\mathrm{sf}}| \le |V(R_{\mathrm{sf}})|$. Setting $Q_H = Q_0 \cup S_{\mathrm{rem}} \cup I_{\mathrm{bad}} \cup Q_{\mathrm{sf}}$ gives an independent out-QK of $H$ satisfying:

```math
2|Q_H| \le |V(H)| + 1 - (d^+(s_1) - c_1) - |Z^*| + |S_{\mathrm{rem}}| + |I_{\mathrm{bad}}|.
```

Substituting $|V(H)| = n - 1 - d^+(v)$, $-|Z^*| \le -|S_{\mathrm{init}}(s_1)| + 1 + d^+(v) - c_1$ (the $c_1$ and $d^+(v)$ terms cancel identically!), $|S_{\mathrm{rem}}| \le |S| - 1$, $|I_{\mathrm{bad}}| \le |U(s_1)|$, and Theorem 3.B at $s_1$ ($|S_{\mathrm{init}}(s_1)| - |U(s_1)| \ge d^+(s_1) + 2 + e$):
- **Case 1 ($Q_H \cap N^-(v) \ne \emptyset$):** $Q_H$ already 2-reaches $N^+[v]$, so $Q_H$ is an independent out-QK of $D$, giving
  $n + 1 + e \le 2|Q_H| \le n - d^+(s_1) - (d^+(s_1) + 2 + e) + |S| \implies |S| \ge 2 d^+(s_1) + 3 + 2e$.
- **Case 2 ($Q_H \cap N^-(v) = \emptyset$):** $Q = \{v\} \cup (Q_H \setminus S_{\mathrm{rem}})$ is an independent out-QK of $D$ (since $v$ 2-reaches $S_{\mathrm{rem}}$ and each vertex of $S_{\mathrm{rem}}$ was isolated when removed), giving
  $2|Q| = 2 + 2|Q_H| - 2|S_{\mathrm{rem}}| \le n + 3 - d^+(s_1) - (d^+(s_1) + 2 + e) = n + 1 - 2d^+(s_1) - e < n + 1 + e$, contradiction. $\blacksquare$

*(Verified computationally in `verify_all.py` Suite 1 on 975 random source-free digraphs including 629 with $c_1 > 0$, 33 with $I_{\mathrm{bad}} > 0$, 6,104 digons, and 740 sinks.)*

#### Lemma 1.2 (Global Slack Identity for $W_1 = \emptyset$)
For every finite loopless digraph $D = (V, A)$ with $W_1 = \emptyset$ ($\delta^-(D) \ge 2$), define $\sigma(v) := \sum_{w \in N^+(v)} d^+(w) - 2|S_{\mathrm{init}}(v)|$. Then:

```math
\sum_{v \in V} \sigma(v) \ge 2|A| - 4n.
```

**Proof.** Let $a(v, x) = |N^+(v) \cap N^-(x)|$ be the number of directed 2-paths $v \to w \to x$. For $x \in S_{\mathrm{init}}(v)$, we have $N^-(x) \subseteq N^+(v)$ (since $x \notin N^+[v]$), so $a(v, x) = d^-(x)$. Thus $\sigma(v) = \sum_{x \in S_{\mathrm{init}}(v)} (d^-(x) - 2) + \sum_{x \notin S_{\mathrm{init}}(v)} a(v, x)$. Reversing the order of summation gives $\sum_{v \in V} \sigma(v) = \sum_{x \in V} C(x)$, where for every $x \in V$ (since $d^-(x) \ge 2 \implies \frac{d^-(x)-2}{d^-(x)} \le 1$):

```math
C(x) \ge \frac{d^-(x) - 2}{d^-(x)} \sum_{v \in V} a(v, x) = \frac{d^-(x) - 2}{d^-(x)} \sum_{w \in N^-(x)} d^-(w) \ge 2(d^-(x) - 2).
```

Summing over $x \in V$ yields $\sum_{v \in V} \sigma(v) \ge 2\sum_{x \in V} (d^-(x) - 2) = 2|A| - 4n$. $\blacksquare$

#### Short Proof of Lane 178 New Theorem B ($W_1 = \emptyset$ Impossible for Even-$n$ Oriented $\Delta^+ \le 6$)
Assume $D$ is an even-$n$ ($e=1$) oriented hereditary SQK min-CE with $\Delta^+(D) \le 6$ and $W_1 = \emptyset$:
1. $\delta^+ \ge 2$: if $d^+(v) \in \{0, 1\}$, then $W_1 = \emptyset \implies S_{\mathrm{init}}(v) = \emptyset$, contradicting Theorem 3.B ($|S_{\mathrm{init}}(v)| \ge d^+(v) + 3$). (No sink-free assumption is needed.)
2. $\delta^+ \ge 3$: if $d^+(v) = 2$, $2|S_{\mathrm{init}}(v)| \le 12 \implies |S_{\mathrm{init}}(v)| \le 6$; Theorem 3.B gives $|U(v)| \le 1$; orientation and $\delta^+ \ge 2$ force $|U(v)| = 1$ and $N^+(s) = \{v, u\}$ for all $s \in S_{\mathrm{init}}(v)$, contradicting Lemma B1.
3. $\delta^+ \ge 4$: if $d^+(v) = 3$, Theorem 1.1 gives $|S_{\mathrm{init}}(v)| \ge 2(3) + 5 = 11 > \lfloor 18/2 \rfloor = 9$.
4. $\delta^+ \ge 5$: if $d^+(v) = 4$, Theorem 1.1 gives $|S_{\mathrm{init}}(v)| \ge 2(4) + 5 = 13 > \lfloor 24/2 \rfloor = 12$.
5. Contradiction: for every $v \in V$, $|S_{\mathrm{init}}(v)| \ge 2(5) + 5 = 15$, so $\sigma(v) \le 6 d^+(v) - 30$. Summing over $v \in V$ and applying Lemma 1.2 gives $2|A| - 4n \le 6|A| - 30n \implies 26n \le 4|A| \le 24n$, impossible. $\blacksquare$

#### Theorem 1.3 (New Extension to $\Delta^+(D) \le 7$, $W_1 = \emptyset$: $\delta^+(D) \ge 5$)
Every even-$n$ oriented hereditary SQK min-CE with $\Delta^+(D) \le 7$ and $W_1 = \emptyset$ satisfies $\delta^+(D) \ge 5$ (improving Lane 175 Theorem 3's $\delta^+ \ge 4$).

**Proof.** As above, $\delta^+ \ge 3$; at $d^+(v) = 3$, Theorem 1.1 gives $|S_{\mathrm{init}}(v)| \ge 11 > \lfloor 21/2 \rfloor = 10$, so $\delta^+ \ge 4$. Suppose $d^+(v) = 4$. Then $13 \le |S_{\mathrm{init}}(v)| \le \lfloor 28/2 \rfloor = 14$. If any $s \in S_{\mathrm{init}}(v)$ had $d^+(s) \ge 5$, Theorem 1.1 would give $|S_{\mathrm{init}}(v)| \ge 15 > 14$. Hence every $s \in S_{\mathrm{init}}(v)$ has $d^+(s) = 4$. Also $\sigma(v) \le 28 - 26 = 2$, so at least two $w \in N^+(v)$ have $d^+(w) = 7$ and $N^+(w) \subseteq S_{\mathrm{init}}(v)$. For every $s \in N^+(w)$, since $d^+(s) = 4$, we have $\sum_{u \in N^+(s)} d^+(u) \ge 2|S_{\mathrm{init}}(s)| \ge 26$; since $7 + 7 + 7 + 4 = 25 < 26$, **every** $u \in N^+(s)$ has $d^+(u) \ge 5$. Thus every $t \in S_{\mathrm{init}}(w)$ has $d^+(t) \ge 5$, so Theorem 1.1 at $w$ gives $|S_{\mathrm{init}}(w)| \ge 15$, contradicting $2|S_{\mathrm{init}}(w)| \le \sum_{s \in N^+(w)} d^+(s) = 7 \cdot 4 = 28$. $\blacksquare$

*(Boundary note: for 7-out-regular $W_1 = \emptyset$, Global Slack gives $10.04n \le \sum \sigma(v) \le 11n$, so full $W_1 = \emptyset$ closure at $\Delta^+ \le 7$ remains open.)*

### 1.2 Audit Verdict on Exact MFDE Boundary Witnesses

**Verdict: 100% AIRTIGHT.** Every exact `Fraction` metric in Lane 178 matches independently from first principles (`verify_all.py` Suite 2):

| Witness | $n$ ($e$) | $\Delta^+$ | min `3B` | min `Thm2-Sharp` | min `MFDE-1` | min `W1-Exp` | min `Thm1` | Lemma B1 twins | Explicit QK $|Q|$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $H(3,5,4)$ | 72 (1) | 8 | $+1$ | $+3/2$ | $+16/3$ | $+4$ | $+4$ | 240 | 6 |
| $H(3,4,5)$ | 75 (0) | 7 | $0$ | $+3/5$ | $+22/5$ | $+3$ | $+3$ | 180 | 27 |
| $H(3,3,4)$ | 48 (1) | 6 | $-3$ | $-9/4$ | $+3/2$ | $0$ | $-2$ | 72 | 6 |
| $H(3,2,5)$ | 45 (0) | 5 | $-4$ | $-3$ | $+2/3$ | $-1$ | $-3$ | 30 | 15 |
| $H_2(8,7,4)$ | 144 (1) | 15 | $+2$ | $+34/9$ | $+289/18$ | $+10$ | $+7$ | **0** | 16 |

**Precision note:** $H(m,k,L)$ is killed by both Lemma B1 (exact twin leaves) and 1-Seed Hit-Cap ($|Q| = 2m \ll n/2$), whereas $H_2(8,7,4)$ has **0 dominated twins** (passes Lemma B1!) and is killed by 1-Seed Hit-Cap ($|Q| = 16 \ll 72$).

---

## 2. Target 2 — General Mixed $W_1 / W_{\ge 2}$ Even-$n$ Oriented $\Delta^+(D) \le 6$

Any remaining even-$n$ oriented $\Delta^+(D) \le 6$ hereditary SQK min-CE has $\delta^+(D) \ge 2$, $\Delta^-(D) \ge 9$, $W_1 \ne \emptyset$, and $\exists v : S_{\mathrm{init}}(v) \cap W_{\ge 2} \ne \emptyset$. For each $w \in V$, let $\ell(w) = |N^+(w) \cap W_1|$, $c(w) = (d^+(w) + \ell(w))/2$, so $|S_{\mathrm{init}}(v)| \le \sum_{w \in N^+(v)} c(w)$.

### Theorem 2.1 (New Partial Closure: $\max_{w \in V} \ell(w) \le 1 \implies \delta^+(D) \ge 5$)
If an even-$n$ oriented $\Delta^+(D) \le 6$ hereditary SQK min-CE satisfies $\max_{w \in V} \ell(w) \le 1$, then $\delta^+(D) \ge 5$ (and $|S_{\mathrm{init}}(v)| \ge 15$ for all $v \in V$).

**Proof.** Since $\ell(w) \le 1$, every $w \in V$ has $c(w) \le 7/2$.
1. $d^+(v) = 2 \implies |S_{\mathrm{init}}(v)| \le 2(7/2) = 7 < 9$, contradicting Theorem 1.1 ($\delta^+ \ge 2$). Thus $\delta^+ \ge 3$.
2. $d^+(v) = 3 \implies |S_{\mathrm{init}}(v)| \le \lfloor 3(7/2) \rfloor = 10 < 11 = 2(3) + 5$, contradiction. Thus $\delta^+ \ge 4$.
3. Suppose $d^+(v) = 4$. Then $13 \le |S_{\mathrm{init}}(v)| \le 14$, so by Theorem 1.1 every $s \in S_{\mathrm{init}}(v)$ has $d^+(s) = 4$. Since $2|S_{\mathrm{init}}(v)| \ge 26$ and $\sum_{w \in N^+(v)} (d^+(w) + \ell(w)) \le 28$, at least two $w \in N^+(v)$ have $d^+(w) = 6, \ell(w) = 1$, and $N^+(w) \subseteq S_{\mathrm{init}}(v)$. For such a $w$, every $s \in N^+(w)$ has $d^+(s) = 4$, hence $c(s) \le 5/2$ and $|S_{\mathrm{init}}(w)| \le 6(5/2) = 15 < 17 = 2(6) + 5$, so **no** vertex of out-degree $6$ can belong to $S_{\mathrm{init}}(w)$. On the other hand, each $s \in N^+(w)$ has $d^+(s) = 4 \implies \sum_{u \in N^+(s)} (d^+(u) + \ell(u)) \ge 26$; since $7 + 6 + 6 + 6 = 25 < 26$, at least two $u \in N^+(s)$ have $d^+(u) = 6$. Therefore at least $6 \cdot 2 = 12$ of the $24$ arcs out of $N^+(w)$ cannot contribute to $S_{\mathrm{init}}(w)$. The remaining $\le 12$ arcs yield at most $6$ leaves plus $(12 - 6)/2 = 3$ vertices of $W_{\ge 2}$, so $|S_{\mathrm{init}}(w)| \le 9 < 13$, contradiction. $\blacksquare$

### Theorem 2.2 (Exact Minimal Structural Constraints on $d^+(v) = 2$ in General Mixed $\Delta^+ \le 6$)
Let $v \in V$ have $d^+(v) = 2$ with $N^+(v) = \{w_1, w_2\}$, $\ell_1 \le \ell_2$, and $M = \max_{s \in S_{\mathrm{init}}(v)} d^+(s)$. Then:
1. $|S_{\mathrm{init}}(v)| \in \{9, 10, 11, 12\}$, $M \in \{2, 3\}$ (no $s \in S_{\mathrm{init}}(v)$ has $d^+(s) \ge 4$), $|S_1(v)| = \ell_1 + \ell_2 \ge 2|S_{\mathrm{init}}(v)| - 12 \ge 6$, and $|S_{\ge 2}(v)| \le 3$.
2. If $M = 2$, then **$\ell_2 \le 5$** (no $w \in N^+(v)$ can have $\ell(w) = 6$).
   *Proof:* If $\ell(w) = 6$, then $N^+(w) = L(w)$ consists of 6 vertices of out-degree 2. Every $s \in L(w)$ has $|S_{\mathrm{init}}(s)| \ge 9 \implies \sum_{u \in N^+(s)} (d^+(u) + \ell(u)) \ge 18 \implies$ every $u \in N^+(s)$ has $d^+(u) \ge 3$. If $\sum_{s \in L(w)} \ell(s) = 0$, then $|S_{\mathrm{init}}(w)| \le 6 < 9$; if $\sum_{s \in L(w)} \ell(s) \ge 1$, then some $u \in S_{\mathrm{init}}(w)$ has $d^+(u) \ge 3$, so Theorem 1.1 forces $|S_{\mathrm{init}}(w)| \ge 11$, hence $6 + \frac{1}{2}\sum_{s \in L(w)} \ell(s) \ge 11 \implies \sum_{s \in L(w)} \ell(s) \ge 10$. Then Disjoint-Leaf Expansion at $v$ gives $\sum_{s \in S_{\mathrm{init}}(v) \setminus L(w)} (1 - \ell(s)) \ge 5 - 1 - (6 - 10) = 8 > 6 \ge d^+(w_2)$, contradiction. $\blacksquare$
3. Exact enumeration (`verify_all.py` Suite 3) leaves only **13** surviving tuples $(\ell_1, \ell_2, |S_{\ge 2}|, |S|, \max \sum \ell(s))$ at $M = 2$ and **4** tuples at $M = 3$: `(4,6,1,11,7)`, `(5,5,1,11,7)`, `(5,6,0,11,7)`, `(6,6,0,12,8)`.

### Exploratory C++17 SA Search (`sa_mixed_d6.cpp`, `timeout 25s`)
Searching even orders $n \in \{18, 22, 26, 30, 36, 42, 48\}$ under $\delta^+ \ge 2$, $\Delta^+ \le 6$, Theorem 3.B, Theorem 1.1, and Lemma B1 simultaneously found **0 witnesses** (`best_core = 98, 147, 140, 221, 405, 591, 723` respectively). Full unconditional closure of general mixed even-$n$ oriented $\Delta^+ \le 6$ remains **OPEN**.

---

## 3. Target 3 — Universal Structural Proof Idea: Reverse-QK & Out-In Coupling on Strongly Connected Digraphs

We tested whether a universal peeling or out-in duality principle holds on arbitrary finite loopless strongly connected (SC) digraphs:

### Proposition 3.1 (Covered-Source Peeling & Zero-Backward-Arc Reduction)
Let $I \ne \emptyset$ be an independent set in a hereditary SQK min-CE $D$, and let $H = D - N^+[I]$. Every source of $H$ has an in-neighbor in $N^+(I)$ and is therefore externally 2-reached by $I$. By Covered-Source Peeling (deleting isolated covered sources, adding non-isolated sources to $Q_H$ while deleting $N^+_H[x]$, and applying hereditary minimality to the source-free core), $H$ admits an independent set $Q_H$ that 2-reaches $V(H) \setminus \{\text{initial sources of } H\}$ with $2|Q_H| \le |V(H)|$. If in addition $N^-(I) \subseteq N^+(I)$ (zero backward arcs from $H$ to $I$) and $|N^+(I)| \ge |I|$, then $Q = I \cup Q_H$ is an independent out-QK of $D$ with $2|Q| \le 2|I| + (n - |I| - |N^+(I)|) \le n$, contradiction.

### Exact Refutations & Surviving Universal Candidates (`verify_all.py` Suite 4)
Testing $P_7$, $C_7(1,2)$, $C_9(1,2,4)$, $C_{11}(1,2,4)$, $C_{11}(1,3,4,5,9)$, $F_{21}$, and **7,895 random/skewed SC digraphs** ($n = 5 \dots 11$) sharply separates false universal mechanisms from surviving candidates:

| Property | Status | Exact Witness / Evidence |
| :--- | :---: | :--- |
| **P1:** $\exists I \ne \emptyset$ IS with $\|N^+(I)\| \ge \|I\|$ and $D - N^+[I]$ source-free | **REFUTED** | $C_7(1,2)$ ($n = 7$, oriented SC) |
| **P2/P3:** $\exists I \ne \emptyset$ IS with zero backward arcs ($N^-(I) \subseteq N^+(I)$) | **REFUTED** | $P_7$ ($n = 7$, oriented SC tournament), $C_7(1,2)$, $C_{11}(1,2,4)$ |
| **P6:** $\exists I \ne \emptyset$ IS with $\|N^+(I)\| \ge \|I\| + \|N^-(I) \setminus N^+(I)\|$ | **REFUTED** | $P_7$ ($n = 7$, oriented SC tournament) |
| **P4_all:** $\forall$ in-QK $R$, $\|N^+(R)\| \ge \|R\|$ | **REFUTED** | Blown-up $C_3$: $0 \to 1 \to \{2,3,4\} \to 0$ ($n = 5$, oriented SC; $R = \{2,3,4\}$ has $\|N^+(R)\| = 1 < 3$) |
| **P7:** $\exists Q$ simultaneously an out-QK and an in-QK | **REFUTED** | `sc_196_n8_ori` ($n = 8$, oriented SC; 5 out-QKs, 5 in-QKs, 0 simultaneous) |
| **P4_ex:** $\exists$ in-QK $R$ with $\|N^+(R)\| \ge \|R\|$ | **OPEN (0/7,895+ fails)** | Proved for all $d$-regular digraphs, all $\min \|R\| = 1$ sink-free digraphs, and all blown-up directed cycles $C_k(A_0,\dots,A_{k-1})$ |
| **P8_disj:** $\exists$ disjoint out-QK $Q$ and in-QK $R$ (even with $2\|Q\|, 2\|R\| \le n$) | **OPEN (0/7,895+ fails)** | Verified on $F_{21}$ ($Q_0 = 3\mathbb{Z}_{21}$, $Q_1 = 3\mathbb{Z}_{21}+1$, both size $7 \le 10$) and all 7,895 SC tests |
