# Lane 103 Report: $\Delta^-(D) \le 4$ Pure-Deletion & $\Delta^-(D') \le 3$ Simultaneous `Sim(D')`

All artifacts live under `scratch/sqk-lane-delta4-t2-and-delta3-sim/` (zero tracked repository file modifications). All theorems, finite case verifications, benchmarks, and witnesses are checked with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (exit code `0`).

---

## Executive Summary

| Target | Proved Unconditionally | Sharp Obstructions / Refutations | Remaining Open Core & Finite Evidence |
| :--- | :--- | :--- | :--- |
| **Target 1:** Oriented sink-free $\Delta^-(D) \le 4$ under $t \le 2$ Pure-Deletion | **Thm 1.1–1.2:** Clow $t = 1$ holds unconditionally for ALL oriented source-free $\Delta^-(D) \le 4$ digraphs with **$\delta^+(D) \ge 2$** (allowing $d^-(v)=1$!) AND all oriented sink-free **$2 \le d^-(v) \le 4$** digraphs.<br>**Thm 1.3:** Exact Out-Degree-1 Predecessor Arc Upgrade ($\text{margin}_{2,\text{arc}}(u \to v) = \text{margin}_1(v) + 1$ when $d^+(u)=1, a_1(v)=1, u \notin E(v)$), closing all $C_k[I_2]+2\text{partner}$. | 13v unweighted-sum CE ($\sum(|S|-d^+-|E|)=+4$, yet $\text{margin}_1(p)=+5$); 10v $\delta^-\ge 2, \delta^+=1$ local-discharge CE (closed by 2-line Kill Lemma); Rich-Hub+Absorber & tightly packed shared-absorber $\Delta^- \le 4$ constructions all have `BEST >= +5`. | Oriented sink-free $\Delta^- \le 4$ with **both** $\delta^-(D)=1$ and $\delta^+(D)=1$ (and every $d^+(u)=1$ arc pointing into a $\text{margin}_1(v) \le -2$ or $u \in E(v)$ vertex). **0 CEs** across all structured blowups ($n \le 264$) and 40,978 SA evals ($n = 18 \dots 36$), `min BEST = +1` (even `max(t1, t2_arc) >= +1` and `max(t1, lh-arc) >= 0`). |
| **Target 2:** `Sim(D')` for oriented sink-free $\Delta^-(D') \le 3$ (closes ALL $\Delta^-(D) \le 3$ Integral SQK) | **Thm 2.1:** Universal OKP 1-Cover QK Lemma (5 lines, all digraphs incl. digons/sources).<br>**Thm 2.2:** Unconditional `Sim(D')` for all **regular tournaments** ($t^* = -1/(2n)$, incl. $P_7$), all **source-free $\Delta^-(D') \le 1$** digraphs, all **OKP-complement QK** digraphs, and exact **Vertex-Transitive `Sim(D')` Equivalence**. | Refuted **6-perm 3-acyclic CL QKs** ($P_7$ & `P7->C3` $t^*=+1/6$, 57/300 random fails), **uniform random-perm CL** (17/200 fails, min cov $0.406$), **naive symmetric OKP 1-Cover** $|Q_1|+|Q_2|\le n$ (6v 2-acyclic $H_6^{\text{2a}}$ gives $8 > 6$), **2-step OKP 1-Cover** (38/1,220 one order, 2/1,220 both), and **2-disjoint-QK $N^+$-cover** on $\Delta^- \le 3$ (`P7 -> C3`, $n=10$, `0` pairs, yet `Sim` $t^* = -1/14$). | General oriented sink-free $\Delta^-(D') \le 3$ (and 2-OKP) `Sim(D')`. **0 CEs** across 735 oriented 3-regular circulants ($n=7\dots 15$, worst $t^*=-1/14$ at $P_7$; only 4/735 fail 2-disjoint-QK $N^+$-cover, all $P_7$ or $P_7 \sqcup P_7$), 300 random 3-in-regular (0/300 fails for both `Sim` and 2-disjoint-QK), and **0/9,269 SA evals** for the strictly stronger **Small-QK WLQK** ($\|Q\| \le \lfloor n/2 \rfloor$, min $3/5$). |

---

## Part 1: Target 1 — Oriented Sink-Free $\Delta^-(D) \le 4$ under $t \le 2$ Pure-Deletion

### Notation and Exact Pure-Deletion Margins
For a finite loopless digraph $D = (V, A)$ and seed $X \subseteq V$ (either a $t$-IS or a directed arc $X = \{u, v\}$ with $u \to v$):
- $S(X) := \{s \in V \setminus N^+[X] : N^-(s) \subseteq N^+[X]\}$ (sources of $D - N^+[X]$; automatically an independent set),
- $E(X) := N^+(S(X)) \setminus N^+[X]$ (note $E(X) \cap S(X) = \emptyset$),
- $U(X) := N^+[X] \sqcup S(X) \sqcup E(X)$,
- $a_{\text{is}}(X) := |X \setminus N^+(S(X))|$ for an independent set $X$, and $a_{\text{arc}}(u, v) := 0$ if $\{u, v\} \subseteq N^+(S(\{u, v\}))$ else $1$,
- $\text{margin}(X) := |U(X)| - 2(|S(X)| + a(X))$.

For $t = 1$ ($X = \{v\}$), since $|N^+[v]| = d^+(v) + 1$,
$$\text{margin}_1(v) = d^+(v) + 1 + |E(v)| - |S(v)| - 2 a_1(v),$$
so $\text{margin}_1(v) \le -1$ holds if and only if
$$|S(v)| - d^+(v) - |E(v)| - 2(1 - a_1(v)) \ge 0, \qquad (1)$$
with equality iff $a_1(v) = 1$ and $\text{margin}_1(v) = -1$.

### Theorem 1.1 (2-Line $\delta^-(D) \ge 2, \delta^+(D) = 1$ Kill Lemma)
Let $D$ be any oriented digraph with $\delta^-(D) \ge 2$ (arbitrary $\Delta^-$). If $D$ has a vertex $v$ with $d^+(v) = 1$ (say $v \to w$), then $S(v) = \emptyset$ and $\text{margin}_1(v) = 0$.

**Proof.** Any $s \in S(v)$ satisfies $s \notin N^+[v] = \{v, w\}$ and $N^-(s) \subseteq \{v, w\}$. Since $s \notin N^+[v]$, we have $v \not\to s$, hence $N^-(s) \subseteq \{w\}$ and $d^-(s) \le 1$, contradicting $\delta^-(D) \ge 2$. Thus $S(v) = \emptyset$, $|U(v)| = 2$, and $\text{margin}_1(v) = 2 - 2(0 + 1) = 0$. $\blacksquare$

### Theorem 1.2 (Unconditional Clow $t = 1$ for Oriented Source-Free $\delta^+(D) \ge 2, \Delta^-(D) \le 4$)
Every finite loopless **oriented, source-free** digraph $D = (V, A)$ with $\delta^+(D) \ge 2$ and $\Delta^-(D) \le 4$ (allowing $d^-(v) = 1$) has a vertex $v \in V$ with $\text{margin}_1(v) \ge 0$.

**Corollary 1.1 (Unconditional Clow $t = 1$ for Oriented Sink-Free $2 \le d^-(v) \le 4$).**
Every finite loopless oriented sink-free digraph $D$ with $2 \le d^-(v) \le 4$ for all $v \in V$ satisfies Clow $t = 1$ ($\max_v \text{margin}_1(v) \ge 0$). *(Immediate from Theorem 1.1 when $\delta^+(D) = 1$ and Theorem 1.2 when $\delta^+(D) \ge 2$.)*

**Proof of Theorem 1.2.**
Suppose for contradiction that $\text{margin}_1(v) \le -1$ for all $v \in V$, so $(1)$ holds for every $v \in V$. Define for every $s, w \in V$:
$$R(s) := \{v \in V \setminus N^-[s] : N^-(s) \subseteq N^+[v]\}, \qquad F(w) := \left(\bigcup_{s \in N^-(w)} R(s)\right) \setminus N^-[w].$$
Double-counting $(v, s)$ with $s \in S(v)$ and $(v, w)$ with $w \in E(v)$ gives the exact identities $\sum_v |S(v)| = \sum_s |R(s)|$, $\sum_v d^+(v) = \sum_s d^-(s)$, and $\sum_v |E(v)| = \sum_w |F(w)|$. Letting $\sigma(s) := \max(0, |R(s)| - d^-(s))$, each $s \in V$ satisfies $|R(s)| - d^-(s) = \min(0, |R(s)| - d^-(s)) + \sigma(s)$. Discharging $\sigma(s)/d^+(s)$ along each of the $d^+(s) \ge 2$ outgoing arcs of $s$, we obtain the exact identity
$$\sum_{v \in V} \big(|S(v)| - d^+(v) - |E(v)| - 2(1 - a_1(v))\big) = \sum_{w \in V} \big(\Phi_{\text{loc}}(w) - 2(1 - a_1(w))\big),$$
where
$$\Phi_{\text{loc}}(w) := \min\big(0, |R(w)| - d^-(w)\big) - |F(w)| + \sum_{s \in N^-(w)} \frac{\sigma(s)}{d^+(s)}.$$

**Claim 1.** *For every $w \in V$, $\Phi_{\text{loc}}(w) - 2(1 - a_1(w)) \le 0$; moreover, equality holds only when $a_1(w) = 1$ and either (i) $I^+(w) := \{s \in N^-(w) : \sigma(s) > 0\} = \emptyset$ with $|R(w)| = d^-(w)$ and $F(w) = \emptyset$, or (ii) $w$ has $d^-(w) = 4$, $N^-(w) = \{s_0, s_1, s_2, s_3\} \subseteq V_1$, $d^+(s_i) = 2$, partitioned into two sibling pairs $\{s_0, s_1\}$ (parent $p_1$) and $\{s_2, s_3\}$ (parent $p_2$) with $N^-(p_1) = \{s_2, s_3, x, y\}$ and $N^-(p_2) = \{s_0, s_1, x, y\}$ ($|F(w)| = |\{x, y\}| = 2$).*

*Proof of Claim 1.* Fix $w \in V$ with $k = d^-(w) \in \{1, 2, 3, 4\}$. First assume $a_1(w) = 1$. Then $w \notin N^+(S(w))$, which means $w \notin R(s)$ for every $s \in N^-(w)$. For each $s_i \in I^+(w)$, let $d_i = d^-(s_i) \in \{1, 2, 3\}$, $r_i = |R(s_i)| \in \{d_i + 1, \dots, 4\}$, and $A_i = R(s_i) \cap N^-(w) \subseteq N^-(w) \setminus \{s_i\}$.
1. **Oriented out-degree lower bounds:** If $s_j \in A_i$, then $N^-(s_i) \subseteq N^+(s_j)$ (since $s_j \notin N^-[s_i]$) and $w \in N^+(s_j) \setminus N^-(s_i)$ (since $s_i \to w$ and $D$ is oriented), so $d^+(s_j) \ge d_i + 1$. Furthermore, for any $s_i \in V_1$ with unique parent $p_i$, orientation gives $R(s_i) = N^-(p_i)$, so two $V_1$ vertices with distinct $(r_i, A_i)$ have distinct parents $p_i$; hence $d^+(s_j) \ge (\text{\# distinct } (r_i, A_i) \text{ with } d_i = 1 \text{ and } s_j \in A_i) + 1$.
2. **Distinct-$V_1$-parent bound on $|R(w)|$:** Always $|R(w)| \le \min_{s \in N^-(w)} d^-(s)$; moreover, if $I^+(w)$ contains two $V_1$ vertices with distinct $(r_i, A_i)$, their parents $p_1 \ne p_2$ are disjoint, forcing $|R(w)| = 0$.
3. **External bound:** $|F(w)| \ge \max_{s_i \in I^+(w)} (r_i - |A_i|)$ (since $w \notin R(s_i)$).

Exhaustive exact rational evaluation over all $k \in \{1,2,3,4\}$, all $d \in \{1,2,3,4\}^k$, and all active $(r_i, A_i)$ configurations (Suite 1 of `verify_all.py`) confirms $\Phi_{\text{loc}}(w) \le 0$ universally, with equality $\Phi_{\text{loc}}(w) = 0$ for $I^+(w) \ne \emptyset$ attained **solely** by the 3 permutations of configuration (ii).
Finally, if $a_1(w) = 0$, allowing $w \in \bigcup_{s \in N^-(w)} R(s)$ can decrease $|F(w)|$ by at most $1$, so $\Phi_{\text{loc}}(w) \le 1$, hence $\Phi_{\text{loc}}(w) - 2(1 - a_1(w)) \le 1 - 2 = -1 < 0$. $\square$

By $(1)$ and Claim 1, every vertex $w \in V$ must satisfy $a_1(w) = 1$, $|S(w)| - d^+(w) - |E(w)| = 0$, and $\Phi_{\text{loc}}(w) = 0$.
- **Case A:** $I^+(w) = \emptyset$ for all $w \in V$. Then $F(w) = \emptyset$ for all $w$, so $E(v) = \emptyset$ and $|S(v)| = d^+(v) \ge 2$ for all $v \in V$. Pick $v \in V$ minimizing $d^+(v)$, and pick any $s \in S(v)$. Since $E(v) = \emptyset$ and $a_1(v) = 1$, we have $N^+(s) \subseteq N^+(v)$, so $d^+(s) \le d^+(v)$; by minimality of $v$, $N^+(s) = N^+(v)$. Then every $x \in S(v) \setminus \{s\}$ satisfies $N^-(x) \subseteq N^+(v) = N^+(s)$ and hence $x \in S(s)$. Since $|S(s)| = d^+(s) = d^+(v) = |S(v)|$, there exists $t \in S(s) \setminus S(v)$. As $N^-(t) \subseteq N^+(s) = N^+(v)$ and $t \notin S(v)$, we must have $t = v$, so $N^-(v) \subseteq N^+(v)$, contradicting that $D$ is oriented.
- **Case B:** $I^+(w) \ne \emptyset$ for some $w \in V$. Then $w$ satisfies configuration (ii) with parents $p_1$ (of $s_0, s_1$) and $p_2$ (of $s_2, s_3$) and $N^-(p_1) = \{s_2, s_3, x, y\}$, $N^-(p_2) = \{s_0, s_1, x, y\}$. Since $s_2 \in I^+(p_1)$, $p_1$ must also satisfy configuration (ii), so $x, y \in V_1$ share a parent $p_3 \ne p_2$ with $s_2, s_3 \in N^-(p_3)$ and $d^+(x) = d^+(y) = 2$. Since $D$ is oriented and $x \to p_1$ while $p_3 \to x$, $p_3 \ne p_1$. Because $d^+(s_2) = 2$ and $N^+(s_2) = \{p_1, w\}$ while $s_2 \to p_3$, we must have $p_3 = w$. Now examine $s_0$: $N^+[s_0] = \{s_0, p_2, w\}$ ($d^+(s_0) = 2$), and $\{s_2, s_3, x, y\} \subseteq S(s_0)$ with $N^+(\{s_2, s_3, x, y\}) \setminus N^+[s_0] = \{p_1\}$ (size $1$). Any additional vertex $z \in S(s_0) \setminus \{s_2, s_3, x, y\}$ satisfies $N^-(z) \subseteq \{p_2, w\}$:
  - If $d^-(z) = 1$, then $R(z) = N^-(p_2)$ or $N^-(w)$ has size $4$, so $z \in I^+(t)$ for all $t \in N^+(z)$; configuration (ii) at $t$ forces $d^+(z) = 2$ and a sibling $z' \in S(s_0)$ sharing both out-neighbors of $z$, so every such pair adds $+2$ to $|S(s_0)|$ and at most $+2$ to $|E(s_0)|$.
  - If $d^-(z) = 2$ ($N^-(z) = \{p_2, w\}$), then $R(z) = N^-(p_2) \cap N^-(w) = \{s_0, s_1\}$ (size $2$), so any $t \in N^+(z)$ has $z \in N^-(t) \setminus V_1$ and cannot satisfy configuration (ii); hence $I^+(t) = \emptyset$ and $F(t) = \emptyset$, forcing $\{s_0, s_1\} = R(z) \subseteq N^-[t]$, impossible since $N^+(s_0) = N^+(s_1) = \{p_2, w\}$ and $d^-(s_0) = 1$ with parent $p_1 \ne z$.
  Thus $|S(s_0)| - d^+(s_0) - |E(s_0)| \ge 4 - 2 - 1 = +1 > 0$, contradicting $|S(s_0)| - d^+(s_0) - |E(s_0)| = 0$. $\blacksquare$

### Theorem 1.3 (Out-Degree-1 Predecessor Arc Upgrade Lemma)
Let $D$ be any oriented digraph and $u \in V$ a vertex with $d^+(u) = 1$, unique out-neighbor $v$ ($u \to v$). If $a_1(v) = 1$ and $u \notin E(v)$, then $S(\{u, v\}) = S(v)$ and
$$\text{margin}_{2,\text{arc}}(u \to v) = \text{margin}_1(v) + 1.$$

**Proof.** Orientation gives $u \notin N^+[v]$, so $N^+[\{u, v\}] = \{u\} \sqcup N^+[v]$. Since $N^+(u) = \{v\} \subseteq N^+[v]$, no vertex outside $N^+[\{u, v\}]$ has $u$ as an in-neighbor; and $u \notin S(v)$ because $u \to v$ and $a_1(v) = 1$ ($v \notin N^+(S(v))$). Hence $S(\{u, v\}) = S(v)$. Since $u \notin E(v) = N^+(S(v)) \setminus N^+[v]$, we have $U(\{u, v\}) = \{u\} \sqcup U(v)$ and $a_{\text{arc}}(u, v) = 1 = a_1(v)$, giving $\text{margin}_{2,\text{arc}}(u \to v) = |U(v)| + 1 - 2(|S(v)| + 1) = \text{margin}_1(v) + 1$. $\blacksquare$

### Target 1 Stress-Testing & Finite Evidence
- **Structured $\Delta^- \le 4$ blowups tested (0 CEs):** $C_k[I_2]+2\text{partner}$ ($k = 3 \dots 10$, $n = 18 \dots 60$, `t1 = -1`, `t2_is = 0`, `t2_arc = +1/+2`, leaf-to-hub `lh-arc = 0`); circulants $C_H(S) + m\text{ leaves}$ ($|S|+m \le 4, n \le 60$); Rich-Hub+Absorber families ($n \le 140$, `BEST >= +11`); tightly packed 2-level shared-absorber $C_k[I_3]$ ($n = 198, 264$, `BEST >= +5`).
- **Seeded + Random SA ($n = 18 \dots 36$, 40,978 evals):** **0 CEs** for $t \le 2$ (`min BEST = +1`), **0 CEs** for `Cand 1A: max(t1, t2_arc)` (`min = +1`), and **0 CEs** for `Cand 1B: max(t1, d^-(u)=1 arc)` (`min = 0`).
- **Sharp obstructions to naive global sums:** 13-vertex gadget ($p \to 8\text{ leaves} \to 4\text{ }w_i \to p$) has $\sum(|S|-d^+-|E|) = +4 > 0$ (yet $\text{margin}_1(p) = +5$); 10-vertex $\delta^- \ge 2, \delta^+ = 1$ gadget breaks naive local discharging (yet closed at $0$ by Theorem 1.1).

---

## Part 2: Target 2 — `Sim(D')` for Oriented Sink-Free $\Delta^-(D') \le 3$ Digraphs

Recall `Sim(D')`: $\exists \lambda \in \Delta(\mathcal{Q}(D'))$ with $\mathbb{E}_\lambda[|Q|] \le |V(D')|/2$ AND $\Pr_\lambda[v \in N^+[Q]] \ge 1/2$ for all $v \in V(D')$. By Lane 95 Thm 1.3 + Lane 101 Cor 1.1, `Sim(D')` for all oriented sink-free $\Delta^-(D') \le 3$ digraphs immediately implies unconditional Full Integral SQK for ALL $\Delta^-(D) \le 3$ digraphs.

### Theorem 2.1 (Universal OKP 1-Cover QK Lemma, 5 lines, all digraphs incl. digons & sources)
Let $D = (V, A)$ be any finite loopless digraph and $C \subseteq V$ any subset such that $D[C]$ is out-kernel-perfect (OKP). Then $D$ has a quasi-kernel $Q \in \mathcal{Q}(D)$ with $C \subseteq N^+[Q]$.

**Proof.** Let $W := V \setminus N^+[C]$ and let $Q_W \in \mathcal{Q}(D[W])$ (by Chvátal–Lovász). Since $D[C]$ is OKP, $D[C \setminus N^+(Q_W)]$ has an out-kernel $K'$. Set $Q := Q_W \cup K'$. There are no arcs from $K' \subseteq C$ to $W = V \setminus N^+[C]$, and no arcs from $Q_W$ to $K' \subseteq C \setminus N^+(Q_W)$, so $Q$ is independent. Every $c \in C$ lies in $N^+(Q_W) \cup N^+[K'] \subseteq N^+[Q]$, so $C \subseteq N^+[Q]$ and $N^+(C) \subseteq N^{\le 2}[Q]$, while $W \subseteq N^{\le 2}[Q_W] \subseteq N^{\le 2}[Q]$. $\blacksquare$

### Theorem 2.2 (Unconditional `Sim(D')` Families & Vertex-Transitive Equivalence)
1. **OKP-Complement QK $\implies$ 2-Disjoint-QK $N^+$-Cover $\implies$ `Sim(D')`:** If a source-free digraph $D'$ has a QK $Q_1$ such that $D' - Q_1$ has an out-kernel $Q_2$, then $Q_2 \in \mathcal{Q}(D')$ (each $q \in Q_1$ has an in-neighbor in $V \setminus Q_1 \subseteq N^+[Q_2]$), $Q_1 \cap Q_2 = \emptyset$, and $N^+[Q_1] \cup N^+[Q_2] = V(D')$, so $\lambda = \frac{1}{2} \mathbf{1}_{Q_1} + \frac{1}{2} \mathbf{1}_{Q_2}$ certifies `Sim(D')`.
2. **Source-Free $\Delta^-(D') \le 1$:** Every component is a directed cycle $C_k$ ($k \ge 2$), admitting disjoint QKs $Q_1 = \{0, 2, \dots, 2\lfloor k/2 \rfloor - 2\}$ and $Q_2 = \{1, 3, \dots, 2\lfloor k/2 \rfloor - 1\}$ with $N^+[Q_1] \cup N^+[Q_2] = V(C_k)$, certifying `Sim(D')` via product distributions.
3. **All Regular Tournaments (incl. $P_7$):** Every regular tournament $T$ of order $n = 2k+1$ has $d^+(v) = d^-(v) = k$ for all $v$, so every vertex is a 2-king (singleton QK). The uniform distribution over all $n$ singletons satisfies $\mathbb{E}[|Q|] = 1 \le n/2$ and $\Pr[v \in N^+[Q]] = (k+1)/(2k+1) = 1/2 + 1/(2n)$, certifying `Sim(T)` with exact margin $t^* = -1/(2n)$ ($-1/14$ on $P_7$).
4. **Vertex-Transitive Equivalence:** A vertex-transitive digraph $D'$ satisfies `Sim(D')` iff $\exists \lambda \in \Delta(\mathcal{Q}(D'))$ with $\mathbb{E}_\lambda[|Q|] \le n/2 \le \mathbb{E}_\lambda[|N^+[Q]|]$ (in particular, any single QK $Q$ with $|Q| \le n/2 \le |N^+[Q]|$ certifies `Sim(D')` by averaging over $\mathrm{Aut}(D')$).

### Target 2 Sharp Obstructions & Finite Evidence
- **Exhaustive oriented 3-regular circulants ($n = 7 \dots 15$, 735 graphs):** **735/735** satisfy `Sim(D')` (worst $t^* = -1/14$ at $P_7$ and $P_7 \sqcup P_7$); **731/735** admit a 2-disjoint-QK $N^+$-cover (the ONLY 4 failures are $P_7$, $P_7^{\text{rev}}$, $P_7 \sqcup P_7$, $P_7^{\text{rev}} \sqcup P_7^{\text{rev}}$); **725/735** are 2-acyclic (only $P_7$, $P_7 \sqcup P_7$, and $C_9(1,4,6)$ are non-2-acyclic, and $C_9(1,4,6)$ admits the disjoint $N^+$-cover $Q_1=\{0,2\}, Q_2=\{1,3\}$).
- **Connected non-$P_7$ obstruction to 2-disjoint-QK $N^+$-cover on $\Delta^- \le 3$:** `P7 -> C3` ($n=10$, oriented sink-free $\Delta^-=3$) has **0** 2-disjoint-QK $N^+$-covers (as $P_7$ is a source component), yet satisfies `Sim` with exact $t^* = -1/14$ via a 7-QK uniform certificate (`verify_all.py` Suite 3).
- **Random 3-in-regular oriented sink-free ($n = 8 \dots 13$, 300 graphs):** **0/300** failures for BOTH `Sim(D')` and 2-disjoint-QK $N^+$-cover.
- **Small-QK WLQK ($\exists \lambda$ supported ONLY on $|Q| \le \lfloor n/2 \rfloor$ with $\Pr[v \in N^+[Q]] \ge 1/2$):** **0/400** random failures (`min = 2/3`) and **0/9,269** SA failures ($n = 7 \dots 12$, `min = 3/5` at $n = 7$, `2/3` for $n = 8 \dots 12$; `4/7` on $P_7$ and `P7 -> C3`, `7/9` on $C_9(1,4,6)$).
- **Refuted naive Target 2 engines:**
  - 6-perm 3-acyclic topological CL QKs: fails on $P_7$ ($t^* = +1/6$), `P7 -> C3` ($t^* = +1/6$), and 57/300 random oriented sink-free $\Delta^- \le 3$.
  - Uniform random-perm CL: fails `Pr[N^+[Q]] >= 1/2` on 17/200 random oriented sink-free $\Delta^- \le 3$ (min $0.4060$, while $\mathbb{E}[|Q|]/n \le 0.3904$).
  - Naive symmetric OKP 1-Cover pair $(Q_1, Q_2)$ on 2-acyclic digraphs: refuted by 6-vertex $H_6^{\text{2a}}$ ($A_1=\{0,1,2,3\}, A_2=\{4,5\}$, $Q_1 = Q_2 = \{1,2,3,5\}$, $|Q_1|+|Q_2| = 8 > 6$; closed by OKP-complement $Q_3 = \{0, 4\}$).
  - 2-step OKP 1-Cover ($Q_1$ for $A_1$, then $Q_2$ for $A_2 \setminus Q_1$ in $D' - Q_1$): fails on 38/1,220 (one order) and 2/1,220 (both orders) random 2-acyclic source-free digraphs.
