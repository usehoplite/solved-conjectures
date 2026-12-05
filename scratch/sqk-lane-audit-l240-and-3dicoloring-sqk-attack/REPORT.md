# SQK Lane 241 Report: Independent Audit of Lane 240, 3-Dicoloring Dichotomy, Refutations, and Universal Acyclic + Kernel-Perfect Strong-$P$

**Scope:** Research scratch report under `scratch/sqk-lane-audit-l240-and-3dicoloring-sqk-attack/` (zero tracked repository or Lean files modified). All audits, proofs, refutations, and witnesses are verified using exact bitmask/integer arithmetic in `verify_all.py` (`ALL 6 GATES PASSED`, exit code `0`).

---

## Executive Summary

| Item | Result | Evidence / Gate |
| :--- | :--- | :--- |
| **Audit: Lane 240 Thm 2.1** (Dichromatic Brooks for $\Delta^+ \le 2$ or $\Delta^- \le 2$) | **AIRTIGHT** | Self-contained proof + Gate 1 (330 adversarial SF digraphs) |
| **Audit: Lane 240 Thm 2.2** ($\Delta^+ \le 2$ Strong-$P$ & SQK) | **AIRTIGHT** | Complete proof + Gate 1 (165 adversarial SF digraphs) |
| **Audit: Lane 240 Thm 2.3** ($\Delta^- \le 2$ Strong-$P$ & SQK, $S_0$-freezing) | **AIRTIGHT** | Complete proof incl. $C_{2k+1}^\leftrightarrow - \{z_i\}$ endpoint lemma + Gate 1 (165 adversarial SF digraphs) |
| **Audit: Lane 240 Thm 3.A** ($k$-Color Block-Swap & No-$U \to V_k \to U$) | **AIRTIGHT** | Full line-by-line proof (Trap Lemma + 9-line descent) + Gate 2 (230 $k \in \{3,4\}$ SF digraphs) |
| **Audit: Lane 240 Cor 3.B–3.C** & 9v obstruction | **AIRTIGHT** (minor precision note on $\operatorname{src}(D[W])$ in Cor 3.C) | Proof + Gate 2 (9v obstruction + 115 $k=3$ runs) |
| **Theorem 3.D** (Theorem 3.A Counterexample Dichotomy) | **PROVED** | Exact proof: $|K_k| > n/2 \implies |W| \le \lfloor (n-1)/2 \rfloor$ and $D[W]$ kernel-free |
| **Conjecture 3.2** (3-Rotation Min-$|K_i|$ / Kernel-of-$D[W_i]$) | **REFUTED** ($n=39$) | Exact 39v cyclically symmetric witness: all 3 rotations have $|K_i|=20 > 39/2$ and kernel-free $D[W_i]$ ($|W_i|=17$) (Gate 3) |
| **Strong-$P$ for $(1,2)$-dicolorable SF digraphs** | **REFUTED** ($n=7$) | Paley tournament $P_7$: $(1,2)$-dicolorable, $D_2$ holds, Strong-$P$ fails (max 1-dom coverage $6/7$) (Gate 4) |
| **Conjecture 3.1** ($D_2$ for $\vec{\chi} \le 3$ and $(1,2)$-dicolorable) | **OPEN** (0 failures) | C++17: 20,000 rand + 43,947 SA ($\vec{\chi} \le 3$); 15,000 rand + 26,556 SA ($(1,2)$-dicol) |
| **NEW Theorem 4.1** (Acyclic + Kernel-Perfect Partition $\implies$ Strong-$P$ & SQK) | **PROVED** | Complete proof (generalizes Thm B to odd-cycle-free+acyclic, symmetric+acyclic, arbitrary $\vec{\chi}$) + Gate 5 (152 adversarial SF digraphs incl. 9v & 39v) |
| **Theorem 4.2** (3-Color Kernel-Peeling Reduction, Conjecture 3.3) | **PROVED** | Exact sufficient conditions + Gate 6 (23/150 qualifying instances) |

---

## Conventions & Notation

Throughout, $D = (V, A)$ is a finite loopless digraph with $n = |V(D)|$. For $v \in V$ and $S \subseteq V$:
- $N^+_D(v) = \{w : v \to w\}$, $N^-_D(v) = \{u : u \to v\}$, $N^+_D[S] = S \cup \bigcup_{v \in S} N^+_D(v)$, and $N^{+2}_D[S] = N^+_D[N^+_D[S]]$.
- $D$ is **source-free (SF)** if $d^-_D(v) \ge 1$ for all $v \in V$.
- An **out-kernel** (or **kernel** in our out-domination convention) of $D$ is an independent set $K \subseteq V$ with $N^+_D[K] = V$. Every finite DAG $H$ has a unique out-kernel $\ker^+(H)$, computed greedily by repeatedly adding $\operatorname{src}(H)$ to $K$ and deleting $N^+_H[\operatorname{src}(H)]$.
- $D$ is **kernel-perfect** if every induced subdigraph $D[H]$ ($H \subseteq V$) admits an out-kernel.
- A **quasi-kernel (QK)** of $D$ is an independent set $Q \subseteq V$ with $N^{+2}_D[Q] = V$. It is **small** if $2|Q| \le n$.
- A **Strong-$P$ pair** is a pair of disjoint QKs $(Q_1, Q_2)$ of $D$ such that $N^+_D[Q_1] \cup N^+_D[Q_2] = V$. Every Strong-$P$ pair yields a small QK $\arg\min(|Q_1|, |Q_2|)$.
- $D$ satisfies **$D_2$** if it has two disjoint QKs.
- A **$k$-dicoloring** of $D$ is a partition $V = V_1 \sqcup \dots \sqcup V_k$ into $k$ induced acyclic subdigraphs; $\vec{\chi}(D)$ is the minimum such $k$. $D$ is **$(1,2)$-dicolorable** if $V = I \sqcup V_1 \sqcup V_2$ with $I$ independent and $D[V_1], D[V_2]$ acyclic.

---

## Part 1: Independent Audit of Lane 240 (`thr_8f37113d72fd432e92781e625631c069`)

### 1.1 Theorem 2.1 (Self-Contained Dichromatic Brooks Lemma) — **AIRTIGHT**

**Statement:** *Every finite loopless digraph $D$ with $\Delta^+(D) \le 2$ or $\Delta^-(D) \le 2$ satisfies $\vec{\chi}(D) \le 2$ if and only if no strongly connected component (SCC) of $D$ is an odd symmetric cycle $C_{2k+1}^\leftrightarrow$ ($k \ge 1$).*

**Independent Proof (induction on $|V(D)|$):**
- **Necessity:** On $C_{2k+1}^\leftrightarrow$, every edge is a digon, so any 2-dicoloring is a proper undirected 2-coloring of an odd cycle, impossible.
- **Sufficiency:**
  1. **Non-SC reduction:** If $D$ is not strongly connected, 2-dicolor each SCC independently by induction. Since the condensation is a DAG, no directed cycle crosses SCC boundaries, so the union of color classes is acyclic.
  2. **Low-degree reduction:** Assume $D$ is strongly connected and $D \not\cong C_{2k+1}^\leftrightarrow$. If $|V(D)| = 1$, trivial. If some $v \in V(D)$ has $d^+(v) \le 1$ (resp. $d^-(v) \le 1$), then $D - v$ cannot contain an odd symmetric cycle SCC $C$: every vertex of $C$ already has $d^+_C = d^-_C = 2$, so if $\Delta^+(D) \le 2$ (resp. $\Delta^-(D) \le 2$) then $C$ has no arcs to $v$ (resp. from $v$), contradicting strong connectivity of $D$. By induction, 2-dicolor $D - v$ and assign $v$ a color different from its $\le 1$ out-neighbor (resp. in-neighbor).
  3. **2-regular SC case:** Every vertex satisfies $d^+(v) = d^-(v) = 2$.
     - If every arc is a digon, the underlying undirected graph is connected and 2-regular, hence a cycle; since $D \not\cong C_{2k+1}^\leftrightarrow$, it is an even symmetric cycle $C_{2k}^\leftrightarrow$, which is bipartite and 2-dicolorable.
     - Otherwise, choose a maximal acyclic subset $M \subseteq V(D)$. If $V(D) \setminus M$ is acyclic, $(M, V(D) \setminus M)$ is a 2-dicoloring. Otherwise $D - M$ contains a directed cycle $T$. By maximality of $M$, every $u \in V(T)$ creates a directed cycle in $M \cup \{u\}$, so $d^+_M(u) \ge 1$ and $d^-_M(u) \ge 1$. Since $d^+(u) = d^-(u) = 2$ and $u$ already has one in-neighbor and one out-neighbor in $T$, each $u \in V(T)$ has a unique in-neighbor $x(u) \in M$ and unique out-neighbor $y(u) \in M$, and $T$ is an induced chordless directed cycle with no arcs to $(V \setminus M) \setminus V(T)$.
     - **Case A ($\exists u \in V(T)$ with $x(u) \neq y(u)$):** Let $H' = (D - T) + (x(u) \to y(u))$. Deleting $u$ frees one out-arc at $x(u)$ and one in-arc at $y(u)$, so $\Delta^+(H'), \Delta^-(H') \le 2$.
       - *Subcase A1 ($H'$ has no $C_{2k+1}^\leftrightarrow$ SCC):* 2-dicolor $H'$ by induction. Walk $T \setminus \{u\}$ from $u^+$ to $u^-$ assigning each $w$ the color opposite to $y(w) \in M$; finally assign $u$ the color opposite to $u^-$. No vertex $w \in T \setminus \{u\}$ has a monochromatic out-arc into $M$, and $u^- \to u$ is bichromatic, so any monochromatic cycle using $T$ must use $u \to y(u) \leadsto x(u) \to u$ with $y(u) \leadsto x(u)$ inside $H'$, which together with $x(u) \to y(u)$ would already be a monochromatic cycle in $H'$, contradiction.
       - *Subcase A2 ($H'$ has a $C_{2k+1}^\leftrightarrow$ SCC $C$):* $C$ must contain the added arc $x(u) \to y(u)$ (with $y(u) \to x(u)$ already in $D - T$), and all vertices of $C \setminus \{x(u), y(u)\}$ have both in- and out-neighbors inside $C$, while $x(u)$'s only external out-arc is to $u$ and $y(u)$'s only external in-arc is from $u$. Delete $C$: $D - C$ has no $C_{2m+1}^\leftrightarrow$ SCC (since $D$ is SC), so 2-dicolor $D - C$ by induction. Let $c_u$ be the color of $u$, and alternate colors along the odd symmetric path $C \setminus \{x(u) \leftrightarrow y(u)\}$ so both $x(u)$ and $y(u)$ get $3 - c_u$. Then no monochromatic arc crosses between $C$ and $D - C$, and $C \setminus \{x(u) \to y(u)\}$ has only the single monochromatic arc $y(u) \to x(u)$ with no monochromatic return path inside $C$.
     - **Case B ($\forall u \in V(T),\; x(u) = y(u)$, i.e., $u \leftrightarrow x(u)$):** Since $d^+(x) = 2$ for every $x \in M$, at most two vertices of $T$ can share the same $x(u) = x$; and if $|T| = 2$ with $x(u_1) = x(u_2) = x$, then $T \cup \{x\} \cong C_3^\leftrightarrow$ has no arcs to $D \setminus (T \cup \{x\})$, contradicting $D \not\cong C_3^\leftrightarrow$ and strong connectivity. Hence there exist $u_1, u_2 \in V(T)$ with $x_1 = x(u_1) \neq x(u_2) = x_2$. Let $H' = (D - T) + (x_1 \leftrightarrow x_2)$ (still $\Delta^+, \Delta^- \le 2$).
       - *Subcase B1 ($H'$ has no $C_{2k+1}^\leftrightarrow$ SCC):* 2-dicolor $H'$ by induction. Since $x_1 \leftrightarrow x_2$ is a digon in $H'$, $x_1$ and $x_2$ receive opposite colors. Color each $u \in V(T)$ opposite to $x(u)$: every digon $u \leftrightarrow x(u)$ is bichromatic and $u_1, u_2$ receive opposite colors, breaking $T$.
       - *Subcase B2 ($H'$ has a $C_{2k+1}^\leftrightarrow$ SCC $C$):* $C$ contains the added digon $x_1 \leftrightarrow x_2$. Note $|T| \ge 3$ (if $|T| = 2$, then $T \cup C$ is an odd symmetric cycle $C_{2k+3}^\leftrightarrow$ with no external arcs, contradicting $D \not\cong C_{2m+1}^\leftrightarrow$). Delete $C \cup T$ and 2-dicolor $D - (C \cup T)$ by induction. Color every $w \in T \setminus \{u_1, u_2\}$ (nonempty) opposite to $x(w) \in D - (C \cup T)$. Choose a color $c \in \{1,2\}$ that is not the sole color appearing on $T \setminus \{u_1, u_2\}$, assign color $c$ to both $u_1$ and $u_2$, and alternate colors along the odd-length symmetric path $C \setminus \{x_1 \leftrightarrow x_2\}$ so $x_1$ and $x_2$ both get $3 - c$. Every digon $u \leftrightarrow x(u)$ and every edge of $C \setminus \{x_1 \leftrightarrow x_2\}$ is bichromatic, and $T$ is non-monochromatic. $\blacksquare$

### 1.2 Theorem 2.2 ($\Delta^+(D) \le 2$ Strong-$P$ & SQK) — **AIRTIGHT**

**Statement:** *Every finite loopless SF digraph $D$ with $\Delta^+(D) \le 2$ admits a Strong-$P$ pair $(Q_1, Q_2)$ (hence a small QK).*

**Audit Proof:** Let $\mathcal{C}$ be all $C_{2k+1}^\leftrightarrow$ SCCs of $D$. Since $\Delta^+(D) \le 2$ and every $v \in C \in \mathcal{C}$ has $d^+_C(v) = 2$, no arc leaves any $C \in \mathcal{C}$ (every $C$ is a sink SCC). Thus $D' = D - \bigcup \mathcal{C}$ is still SF with $\Delta^+(D') \le 2$ and no $C_{2k+1}^\leftrightarrow$ SCC. By Theorem 2.1 and Theorem B, $D'$ (if nonempty) admits a Strong-$P$ pair $(Q_1', Q_2')$. For each $C \in \mathcal{C}$, let $A_j = N^+_D(Q_j') \cap C$ ($j \in \{1, 2\}$), choose a maximal independent set $I_1$ of $C \setminus A_1$, and a maximal independent set $I_2$ of $C \setminus (A_2 \cup I_1)$. Set $Q_j = Q_j' \cup \bigcup_{C \in \mathcal{C}} I_j$.
- $Q_1 \cap Q_2 = \emptyset$ and both $Q_1, Q_2$ are independent in $D$ (no arcs leave $C$, and $I_j \cap A_j = \emptyset$).
- Since $C$ is symmetric, $I_1$ 1-dominates $C \setminus A_1$, so $C \subseteq N^+_D[Q_1]$ (hence $Q_1$ is a QK of $D$ and $N^+_D[Q_1] \cup N^+_D[Q_2] = V(D)$).
- For $Q_2$: every $v \in C \setminus I_1$ lies in $A_2 \cup N^+_C[I_2] \subseteq N^+_D[Q_2]$. Every $v \in I_1 \setminus A_2$ has both cycle neighbors in $C \setminus I_1$ (since $I_1$ is independent) and $C$ is symmetric, so $v \in N^{+2}_D[Q_2]$. Hence $Q_2$ is also a QK of $D$. $\blacksquare$

### 1.3 Theorem 2.3 ($\Delta^-(D) \le 2$ Strong-$P$ & SQK, with $S_0$-Freezing) — **AIRTIGHT**

**Statement:** *Every finite loopless SF digraph $D$ with $\Delta^-(D) \le 2$ admits a Strong-$P$ pair $(Q_1, Q_2)$ (hence a small QK).*

**Audit Proof (checking $S_0$-freezing and pendant sinks in detail):**
Let $\mathcal{C} = \{C_1, \dots, C_r\}$ be all $C_{2k_i+1}^\leftrightarrow$ SCCs of $D$. Since $\Delta^-(D) \le 2$ and every $v \in C_i$ has $d^-_{C_i}(v) = 2$, no arc enters any $C_i$ (every $C_i$ is a source SCC). Pick one vertex $z_i \in C_i$ per cycle, set $Z = \{z_1, \dots, z_r\}$, and let $D' = D - Z$. Then $D'$ has no $C_{2m+1}^\leftrightarrow$ SCC, so by Theorem 2.1, $D'$ is 2-dicolorable.

Let $S_0 = \operatorname{src}(D') = \{v \in V(D') : N^-_{D'}(v) = \emptyset\}$. Because $D$ is SF, every $s \in S_0$ has $\emptyset \neq N^-_D(s) \subseteq Z$, and $S_0$ has no incoming arcs in $D'$. Thus moving all of $S_0$ into $V_1$ preserves acyclicity of both $V_1$ and $V_2$. Run cross-in-coverage initialization on $V_1 \setminus S_0$ (moving any $v \in V_1 \setminus S_0$ with $N^-_{D'}(v) \cap V_2 = \emptyset$ to $V_2$ preserves acyclicity of $V_2$ since $v$ is a source in $D'[V_2 \cup \{v\}]$), then run Theorem A on $D'$ with $S_0$ **frozen** in $V_1$ ($S(P^{(t)}) = \{v \in V_1^{(t)} \setminus S_0 : N^-_{D'}(v) \cap V_2^{(t)} \subseteq P^{(t)}\}$).
- **Validity & Termination:** Every $p \in P^{(t)} \subseteq V_2^{(t)}$ satisfies $p \notin S_0$, so $p$ has an in-neighbor in $D'$; hence $V_1^{(t)} \setminus S_0 \subseteq N^+_{D'}(V_2^{(t)})$ is preserved. In the 9-line No-$V_1 \to V_2 \to V_1$ proof, $S_0 \cap M = \emptyset$, and any $q \in V_2^{(t_0)} \setminus X^{(t_0)}$ whose in-neighbor $u \in V_1^{(t_0)}$ lies in $S_0$ can never enter $X^{(t_q)}$ at any $t_q > t_0$ (since $u$ never leaves $V_1$). Thus Theorem A terminates in $\le |V_2^{(0)}|$ steps with $Q_1 = K_2 = \ker^+(D'[V_2])$ and $Q_2 = \ker^+(D'[W])$, where $W = V_1 \cup (X \setminus K_2)$ is acyclic and $N^+_{D'}[W] = V(D')$.
- **Critical Check — Covering $Z$ and $S_0$:** For each $i \in \{1, \dots, r\}$, $C_i \setminus \{z_i\}$ is an even-order symmetric path $a_i = p_1 \leftrightarrow p_2 \leftrightarrow \dots \leftrightarrow p_{2k_i} = b_i$ ($k_i \ge 1$). In the terminal 2-dicoloring $(V_1, V_2)$ of $D'$, adjacent vertices of this symmetric path have opposite colors, so without loss of generality $a_i \in V_2$ and $b_i \in V_1$ (and neither is in $S_0$, since $p_2 \to a_i$ and $p_{2k_i-1} \to b_i$ in $D'$).
  - Since $\Delta^-(D) \le 2$, $N^-_{D'}(a_i) = \{p_2\} \subseteq V_1$ (opposite color to $a_i \in V_2$). Hence $a_i$ has in-degree $0$ in $D'[V_2]$, forcing **$a_i \in K_2 = Q_1$**!
  - Similarly, $N^-_{D'}(b_i) = \{p_{2k_i-1}\} \subseteq V_2$. Moreover, $b_i \to p_{2k_i-1}$ with $b_i \in V_1$, so $p_{2k_i-1} \in N^+_{D'}(V_1)$ and therefore $p_{2k_i-1} \notin X$. Hence $b_i$ has in-degree $0$ in $D'[W]$, forcing **$b_i \in \ker^+(D'[W]) = Q_2$**!
  - Since $a_i \to z_i$ and $b_i \to z_i$, we get **$Z \subseteq N^+_D(Q_1) \cap N^+_D(Q_2)$**!
  - Consequently, every $s \in S_0$ (which has an in-neighbor in $Z$) lies in $N^{+2}_D[Q_1]$ (and in fact $S_0 \subseteq Q_2 \subseteq N^+_D[Q_2]$ because $S_0$ consists of sources of $D'[W]$). Thus $Q_1$ and $Q_2$ are disjoint independent QKs of $D$ with $N^+_D[Q_1] \cup N^+_D[Q_2] \supseteq V_2 \cup W \cup Z = V(D)$. $\blacksquare$

### 1.4 Theorem 3.A (Universal $k$-Color Block-Swap & No-$U \to V_k \to U$, all $k \ge 2$) — **AIRTIGHT**

**Statement:** *Let $D$ be any finite loopless SF digraph with a $k$-dicoloring $(V_1, \dots, V_k)$ ($k \ge 2$). Starting from a cross-in-covered state $U^{(0)} = \bigcup_{i=1}^{k-1} V_i^{(0)} \subseteq N^+_D(V_k^{(0)})$, repeatedly choose any nonempty $P^{(t)} \subseteq K_k^{(t)} \cap \operatorname{src}(D[X^{(t)}])$, where $K_k^{(t)} = \ker^+(D[V_k^{(t)}])$ and $X^{(t)} = V_k^{(t)} \setminus N^+_D(U^{(t)})$. Define sequentially for $i = 1, \dots, k-1$:*
```math
S_i^{(t)} = \left\{ v \in V_i^{(t)} : N^-_D(v) \cap \left(V_k^{(t)} \cup \bigcup_{j < i} S_j^{(t)}\right) \subseteq P^{(t)} \right\}, \qquad S^{(t)} = \bigcup_{i=1}^{k-1} S_i^{(t)},
```
*and update $V_1^{(t+1)} = (V_1^{(t)} \setminus S_1^{(t)}) \cup P^{(t)}$, $V_i^{(t+1)} = V_i^{(t)} \setminus S_i^{(t)}$ ($2 \le i \le k-1$), and $V_k^{(t+1)} = (V_k^{(t)} \setminus P^{(t)}) \cup S^{(t)}$. Then:*
1. *Every step preserves acyclicity of all $k$ classes and cross-in-coverage $U^{(t)} \subseteq N^+_D(V_k^{(t)})$.*
2. *(**No-$U \to V_k \to U$**): No vertex can ever move $U \to V_k$ at some step and later pivot $V_k \to U$.*
3. *The process terminates in at most $|V_k^{(0)}| \le n - 1$ steps with $K_k$ a QK of $D$ and $W = U \cup (X \setminus K_k)$ a $(k-1)$-dicolorable 1-dominating set disjoint from $K_k$ ($N^+_D[W] = V(D)$).*

**Complete Line-by-Line Audit Proof:**
- **Initialization:** Repeatedly move any single vertex $v \in V_i$ ($i < k$) with $N^-_D(v) \cap V_k = \emptyset$ into $V_k$. At the moment of transfer, $v$ has in-degree $0$ in $D[V_k \cup \{v\}]$, so adding $v$ cannot create a directed cycle in $V_k$; removing $v$ from $V_i$ preserves acyclicity of $V_i$. Each move increases $|V_k|$ by $1$, terminating in $\le n - 1$ moves with $U^{(0)} \subseteq N^+_D(V_k^{(0)})$. Since $D$ is SF and $V_k^{(0)}$ is acyclic, $V_k^{(0)} \neq V(D)$, so $|V_k^{(0)}| \le n - 1$.
- **Acyclicity preservation:**
  - $D[V_1^{(t+1)}] = D[(V_1^{(t)} \setminus S_1^{(t)}) \cup P^{(t)}]$: $P^{(t)} \subseteq K_k^{(t)}$ is independent, and since $P^{(t)} \subseteq X^{(t)} = V_k^{(t)} \setminus N^+_D(U^{(t)})$, no arc enters $P^{(t)}$ from $V_1^{(t)} \setminus S_1^{(t)}$. Thus $P^{(t)}$ consists of sources in $D[V_1^{(t+1)}]$, so $V_1^{(t+1)}$ is acyclic.
  - $V_i^{(t+1)} \subseteq V_i^{(t)}$ ($2 \le i \le k-1$) is acyclic.
  - $D[V_k^{(t+1)}] = D[(V_k^{(t)} \setminus P^{(t)}) \cup S_1^{(t)} \cup \dots \cup S_{k-1}^{(t)}]$: By definition of $S_i^{(t)}$, no vertex of $(V_k^{(t)} \setminus P^{(t)}) \cup \bigcup_{j<i} S_j^{(t)}$ has an arc into $S_i^{(t)}$. Ordering the blocks as $S_{k-1}^{(t)}, \dots, S_1^{(t)}, V_k^{(t)} \setminus P^{(t)}$, every block is acyclic and all inter-block arcs go strictly forward; hence $V_k^{(t+1)}$ is acyclic.
- **Cross-in-coverage preservation:**
  - If $u \in V_i^{(t)} \setminus S_i^{(t)}$, then $N^-_D(u) \cap (V_k^{(t)} \cup \bigcup_{j<i} S_j^{(t)}) \not\subseteq P^{(t)}$, so $u$ has an in-neighbor in $(V_k^{(t)} \setminus P^{(t)}) \cup \bigcup_{j<i} S_j^{(t)} \subseteq V_k^{(t+1)}$.
  - If $u \in P^{(t)}$, since $D$ is SF, $u$ has an in-neighbor $w \in V(D)$; $w \notin U^{(t)}$ (as $u \in X^{(t)}$) and $w \notin P^{(t)}$ (as $P^{(t)} \subseteq K_k^{(t)}$ is independent), so $w \in V_k^{(t)} \setminus P^{(t)} \subseteq V_k^{(t+1)}$.
- **9-Line Proof of No-$U \to V_k \to U$:** Suppose for contradiction that some vertex moves $U \to V_k$ and later pivots $V_k \to U$. Let $t' > 0$ be the **minimum** step at which some $v \in P^{(t')}$ belongs to $M = \{w \in V(D) : w \text{ moved } U \to V_k \text{ at some step } < t'\}$. By minimality of $t'$, once any $w \in M$ enters $V_k$ at step $t_w < t'$, it remains in $V_k^{(\tau)} \setminus P^{(\tau)}$ for all $t_w < \tau < t'$ (so $M \subseteq V_k^{(t')}$).
  1. **Trap Lemma:** If $q \in V_k^{(t)} \setminus X^{(t)}$ ($t < t'$) pivots $V_k \to U$ at some step $t_q \in (t, t')$, then $q \in U^{(t')}$. *Proof:* Pick $u \in U^{(t)}$ with $u \to q$. Since $q \in P^{(t_q)} \subseteq X^{(t_q)}$, we have $u \notin U^{(t_q)}$, so $u$ moved $U \to V_k$ at some step $t_u \in [t, t_q)$. Thus $u \in M$, so $u \in V_k^{(\tau)} \setminus P^{(\tau)}$ for all $\tau \in (t_q, t')$, blocking $q \in S_j^{(\tau)}$ for every $j < k$. Hence $q$ never returns to $V_k$ before $t'$, so $q \in U^{(t')}$.
  2. Let $t_0 < t'$ be the step at which $v \in P^{(t')} \cap M$ moved $U \to V_k$ ($v \in S_i^{(t_0)}$). By cross-in-coverage and definition of $S_i^{(t_0)}$, $v$ has an in-neighbor $p \in P^{(t_0)}$.
  3. Since $p \in U^{(t_0+1)}$ while $v \in P^{(t')} \subseteq X^{(t')}$ and $p \to v$, we have $p \notin U^{(t')}$; hence $p$ moved $U \to V_k$ at some step $t_1 \in (t_0, t')$, and $p \in V_k^{(t')}$.
  4. Since $v \in K_k^{(t')}$, $p \in V_k^{(t')}$, and $p \to v$, independence of $K_k^{(t')}$ forces $p \notin K_k^{(t')}$. Because $K_k^{(t')} = \ker^+(D[V_k^{(t')}])$, there exists $q \in K_k^{(t')} \subseteq V_k^{(t')}$ with $q \to p$ (and $q \neq v$ by acyclicity of $D[V_k^{(t')}]$).
  5. At step $t_0$, since $p \in P^{(t_0)} \subseteq \operatorname{src}(D[X^{(t_0)}])$ and $q \to p$, we have $q \notin U^{(t_0)}$ and $q \notin X^{(t_0)}$, so $q \in V_k^{(t_0)} \setminus X^{(t_0)}$ (in particular $q \notin P^{(t_0)}$).
  6. At step $t_1 \in (t_0, t')$, $p$ moved $U \to V_k$, so $q \notin V_k^{(t_1)} \setminus P^{(t_1)}$. Hence $q$ pivoted $V_k \to U$ at some step $t_q \in (t_0, t_1] \subseteq (t_0, t')$.
  7. By the Trap Lemma (at $t = t_0$), $q \in U^{(t')}$, contradicting $q \in K_k^{(t')} \subseteq V_k^{(t')}$. $\blacksquare$
- **Termination & Endpoint:** All $P^{(t)}$ are pairwise disjoint nonempty subsets of $V_k^{(0)}$, so termination occurs in $\le |V_k^{(0)}| \le n - 1$ steps with $K_k \cap \operatorname{src}(D[X]) = \emptyset$. At termination:
  - $K_k$ is independent, 1-dominates $V_k$, and hence 2-dominates $U \subseteq N^+_D(V_k)$, so $K_k$ is a QK of $D$.
  - $W = U \cup (X \setminus K_k)$ is disjoint from $K_k$ and $(k-1)$-dicolorable via $(V_1 \cup (X \setminus K_k), V_2, \dots, V_{k-1})$ (since no arc goes from $V_1$ into $X \setminus K_k$).
  - $N^+_D[W] = V(D)$: $W$ covers itself and $V_k \setminus X = V_k \cap N^+_D(U)$; every $x \in K_k \cap X$ is not a source of $D[X]$, so $x$ has an in-neighbor $y \in X$, and independence of $K_k$ forces $y \in X \setminus K_k \subseteq W$. $\blacksquare$

### 1.5 Corollaries 3.B–3.C & 9-Vertex Obstruction — **AIRTIGHT** (with precision note on Cor 3.C)

- **Corollary 3.B:** If $D[W]$ has an out-kernel $Q_2$, then $(K_k, Q_2)$ is a Strong-$P$ pair of $D$ ($Q_2$ is disjoint from $K_k$, independent in $D$, 1-dominates $W$, hence 2-dominates $V(D)$ since $N^+_D[W] = V(D)$, and $N^+_D[K_k] \cup N^+_D[Q_2] \supseteq V_k \cup W = V(D)$).
- **Corollary 3.C (precision note):** For $k = 3$, $D[W]$ is 2-dicolorable with $W_1 = V_1 \cup (X \setminus K_3)$ and $W_2 = V_2$. Note that $D[W]$ need **not** be source-free (vertices in $W$ may have all in-neighbors in $V_3 \setminus W$). Even when $\operatorname{src}(D[W]) \neq \emptyset$, either (i) freezing $S_0 = \operatorname{src}(D[W])$ in $W_1$ and running Theorem A/B on $D[W]$, or simply (ii) taking $Q_2 = \ker^+(D[W_1])$ and $Q_3 = \ker^+(D[W_2])$, yields three pairwise disjoint independent sets $(K_3, Q_2, Q_3)$ with $N^+_D[K_3] \cup N^+_D[Q_2] \cup N^+_D[Q_3] = V(D)$.
- **9-Vertex Obstruction (verified in Gate 2):** $V = \{0,\dots,8\}$ with arcs $0 \to 1 \to 2 \to 0$, $0 \to \{3,4\}$, $1 \to \{5,6\}$, $2 \to \{7,8\}$, and $3 \to 0, 5 \to 1, 7 \to 2$. With $V_1 = \{0\}, V_2 = \{1,2\}, V_3 = \{3,\dots,8\}$, Theorem 3.A terminates in $0$ steps with $|K_3| = 6 > 9/2$, $W = \{0,1,2\}$ inducing $C_3$ (kernel-free), no subset of $W$ is a QK of $D$, yet $\{0,7,8\}, \{1,3,4\}, \{2,5,6\}$ are three pairwise disjoint QKs of size $3$.

---

## Part 2: Theorem 3.D Dichotomy & Exact Refutation of Conjecture 3.2

### 2.1 Theorem 3.D (Theorem 3.A Counterexample Dichotomy)

**Theorem 3.D:** *Let $D$ be a finite loopless SF digraph of order $n$ admitting no small QK ($2|Q| > n$ for every QK $Q$ of $D$). Then for **every** $k$-dicoloring $(V_1, \dots, V_k)$ ($k \ge 2$) and **every** Theorem 3.A terminal state $(K_k, W)$:*
1. $|K_k| \ge \lfloor n/2 \rfloor + 1$ and $|W| \le n - |K_k| \le \lfloor (n-1)/2 \rfloor$;
2. $N^+_D[W] = V(D)$ and $\vec{\chi}(D[W]) \le k - 1$;
3. **$D[W]$ is kernel-free** (in particular, by Richardson's Theorem, $D[W]$ contains an odd directed cycle).

**Proof:** By Theorem 3.A, $K_k$ is a QK of $D$ disjoint from $W$, $N^+_D[W] = V(D)$, and $\vec{\chi}(D[W]) \le k - 1$. Since $D$ has no small QK, $|K_k| \ge \lfloor n/2 \rfloor + 1$, whence $|W| \le n - |K_k| \le \lfloor (n-1)/2 \rfloor$. If $D[W]$ admitted an out-kernel $Q_W$, then by Corollary 3.B, $Q_W$ would be a QK of $D$ of size $|Q_W| \le |W| \le \lfloor (n-1)/2 \rfloor$, contradicting the hypothesis. $\blacksquare$

### 2.2 Refutation of Conjecture 3.2 (Exact 39-Vertex Cyclically Symmetric Witness)

**Conjecture 3.2 asked:** *Given a 3-dicoloring $(V_1, V_2, V_3)$ of a SF digraph $D$, if we run Theorem 3.A in all three rotations (putting $V_1, V_2, V_3$ last), can all three rotations simultaneously have $|K_i| > n/2$ AND $D[W_i]$ kernel-free?*

**Answer: YES — Conjecture 3.2 is FALSE!** (Note: Lane 240's 27-vertex $C_3$ + 2-step sink-chain witness achieves $|K_i| = 16 > 27/2$ in all 3 rotations, but as verified in Gate 3, $D[W_i]$ **admits a kernel** in all 3 rotations.)

**39-Vertex Counterexample ($s = 8$, verified in Gate 3):**
- **Vertices ($n = 15 + 3s = 39$):**
  - Core $K_3^\leftrightarrow$: $\{0, 1, 2\}$ (all 6 arcs $0 \leftrightarrow 1 \leftrightarrow 2 \leftrightarrow 0$).
  - Three bridge vertices $\{3, 4, 5\}$ with arcs $\{0,1\} \to 3$, $\{1,2\} \to 4$, $\{2,0\} \to 5$.
  - Three disjoint directed 3-cycles $T_0 = \{6,7,8\}$, $T_1 = \{9,10,11\}$, $T_2 = \{12,13,14\}$, with $r \to T_r$ (all 3 arcs from vertex $r$ into $T_r$) for $r \in \{0,1,2\}$.
  - Three groups of $s = 8$ pendant sinks: $A_s = \{15,\dots,22\}$ with $3 \to A_s$, $B_s = \{23,\dots,30\}$ with $4 \to B_s$, $C_s = \{31,\dots,38\}$ with $5 \to C_s$.
- **3-Dicoloring $(V_0, V_1, V_2)$:**
  - $V_0 = \{0, 4, 11, 12, 13\} \cup C_s$ ($|V_0| = 13$),
  - $V_1 = \{1, 5, 6, 7, 14\} \cup A_s$ ($|V_1| = 13$),
  - $V_2 = \{2, 3, 8, 9, 10\} \cup B_s$ ($|V_2| = 13$).
- **Exact Result (all 3 rotations, $\mathbb{Z}_3$-symmetric):**
  - Putting $V_r$ last, initialization absorbs the two sink groups not already in $V_r$ whose bridges lie outside $V_r$, and Theorem 3.A terminates in $0$ steps with $|K_r| = 20 > 39/2$ and $|W_r| = 17 < 39/2$.
  - Crucially, $T_r \subseteq W_r$ is an induced $C_3$ with **no in-neighbors inside $W_r$** (its sole external in-neighbor is $r \in V_r$), so $D[W_r]$ is **kernel-free** for all $r \in \{0, 1, 2\}$!
  - Meanwhile, $D$ itself has the size-2 QK $Q = \{0, 4\}$ (and is solved directly by Theorem 4.1 in Gate 5).

---

## Part 3: C++17 Stress-Testing & Paley $P_7$ Refutation

### 3.1 C++17 Random & Simulated Annealing Probes (`probe_t3.cpp`, `sa_t3.cpp`)

| Probe | Graph Class | Method | Evaluations | Failures / Best Found |
| :--- | :--- | :--- | ---: | :--- |
| Conjecture 3.1 ($D_2$) | $\vec{\chi}(D) \le 3$ SF ($n = 6\dots 14$) | Random | 20,000 | **0** $D_2$ failures |
| Conjecture 3.1 ($D_2$) | $\vec{\chi}(D) \le 3$ SF ($n = 7\dots 14$) | Targeted SA | 43,947 | **0** $D_2$ failures (min 1 disjoint QK pair) |
| Conjecture 3.2 (3-rot) | $\vec{\chi}(D) \le 3$ SF ($n = 7\dots 14$) | Random + SA | 263,149 | 0 on $n \le 14$ (refuted analytically at $n = 39$ above) |
| $(1,2)$-dicolorable $D_2$ | $(1,2)$-dicolorable SF | Random | 15,000 | **0** $D_2$ failures, **0** random Strong-$P$ failures |
| $(1,2)$-dicolorable $D_2$ | $(1,2)$-dicolorable SF | Targeted SA | 26,556 | **0** $D_2$ failures (min 1 disjoint QK pair) |

*(Random and SA non-failures provide empirical guidance only and do not establish $D_2$ universally.)*

### 3.2 Refutation of Universal Strong-$P$ for $(1,2)$-Dicolorable SF Digraphs (Gate 4)

**Theorem 3.E:** *Not every $(1,2)$-dicolorable SF digraph satisfies Strong-$P$. The Paley tournament $P_7$ on $\mathbb{Z}_7$ ($u \to u + d \pmod 7$ for $d \in \{1, 2, 4\}$) is $(1,2)$-dicolorable, satisfies $D_2$ and SQK, and **fails Strong-$P$**.*

**Proof (verified exhaustively in Gate 4):**
1. $V(P_7) = I \sqcup V_1 \sqcup V_2$ with $I = \{0\}$ (independent), $V_1 = \{1, 2, 3\}$ (acyclic: $1 \to 2 \to 3$, $1 \to 3$), and $V_2 = \{4, 5, 6\}$ (acyclic: $4 \to 5 \to 6$, $4 \to 6$). Hence $P_7$ is $(1,2)$-dicolorable.
2. Since $P_7$ is a tournament, every independent set has size $\le 1$; every singleton $\{v\}$ is a QK (each vertex is a 2-king in $P_7$), so $P_7$ has exactly $7$ QKs (hence satisfies $D_2$ and SQK).
3. For any two distinct vertices $i \neq j$, $|N^+[i]| = |N^+[j]| = 4$ and $|N^+[i] \cap N^+[j]| = 2$, so $|N^+[i] \cup N^+[j]| = 6 < 7$. Thus no disjoint pair of QKs 1-dominates $P_7$. $\blacksquare$

---

## Part 4: New Universal Theorems

### 4.1 NEW Theorem 4.1 (Acyclic + Kernel-Perfect Partition $\implies$ Strong-$P$ & SQK)

**Theorem 4.1:** *Let $D$ be any finite loopless source-free digraph whose vertex set admits a partition $V(D) = U \sqcup T$ such that $D[T]$ is **acyclic** and $D[U]$ is **kernel-perfect**. Then $D$ admits a **Strong-$P$ pair** $(Q_1, Q_2)$, and hence a small quasi-kernel $Q$ with $2|Q| \le |V(D)|$.*

**Complete Proof:**
1. If $T = \emptyset$, move one arbitrary vertex $v \in U$ into $T$ ($\{v\}$ is acyclic, and $D[U \setminus \{v\}]$ remains kernel-perfect as an induced subdigraph of $D[U]$). Since $D$ is SF and $D[T]$ is acyclic, $U \neq \emptyset$.
2. Form the $(|U| + 1)$-dicoloring $V_1^{(0)} = \{u_1\}, \dots, V_{k-1}^{(0)} = \{u_{k-1}\}, V_k^{(0)} = T$ (where $U = \{u_1, \dots, u_{k-1}\}$ and $k = |U| + 1 \ge 2$), and run **Theorem 3.A**.
3. By Theorem 3.A, the process terminates in $\le |V_k^{(0)}| \le n - 1$ steps with a QK $Q_1 = K_k = \ker^+(D[V_k])$, $U_{\mathrm{fin}} = \bigcup_{i=1}^{k-1} V_i$, $X = V_k \setminus N^+_D(U_{\mathrm{fin}})$, and $W = U_{\mathrm{fin}} \cup (X \setminus K_k)$ disjoint from $K_k$ with $N^+_D[W] = V(D)$.
4. **Key Claim: $D[U_{\mathrm{fin}}]$ is kernel-perfect.**
   Split $U_{\mathrm{fin}} = U_0 \sqcup P_{\mathrm{all}}$, where $U_0 = U_{\mathrm{fin}} \cap U$ and $P_{\mathrm{all}} = U_{\mathrm{fin}} \setminus U = U_{\mathrm{fin}} \cap T$.
   - Every $u \in U_0$ started in $U^{(0)}$ and remained in $U^{(t)}$ at **every** step $t$ (by Theorem 3.A's No-$U \to V_k \to U$, had $u$ ever moved $U \to V_k$, it could never have returned to $U$).
   - Every $p \in P_{\mathrm{all}}$ entered $U$ by pivoting $p \in P^{(t_p)} \subseteq X^{(t_p)} = V_k^{(t_p)} \setminus N^+_D(U^{(t_p)})$ at some step $t_p$. Since $u \in U^{(t_p)}$ for all $u \in U_0$, **there are NO arcs from $U_0$ into $P_{\mathrm{all}}$!**
   - Moreover, every pivot enters $V_1$, so $P_{\mathrm{all}} \subseteq V_1$ and **$D[P_{\mathrm{all}}]$ is acyclic**.
   - Now let $H \subseteq U_{\mathrm{fin}}$ be any subset. Since no arc goes from $H \cap U_0$ into $H \cap P_{\mathrm{all}}$, first compute $K_P = \ker^+(D[H \cap P_{\mathrm{all}}])$ (exists since $D[P_{\mathrm{all}}]$ is a DAG). Next set $H_0 = (H \cap U_0) \setminus N^+_D(K_P) \subseteq U$. Since $D[U]$ is kernel-perfect, $D[H_0]$ has an out-kernel $K_0$. Then $K_P \cup K_0$ is independent (no arcs $K_P \to K_0$ by definition of $H_0$, and no arcs $K_0 \to K_P$ since there are no arcs $U_0 \to P_{\mathrm{all}}$) and 1-dominates $H$. Thus $D[U_{\mathrm{fin}}]$ is kernel-perfect.
5. **Constructing $Q_2$ as an out-kernel of $D[W]$:**
   Since $X \setminus K_k \subseteq V_k$ is acyclic and $X = V_k \setminus N^+_D(U_{\mathrm{fin}})$, there are **no arcs from $U_{\mathrm{fin}}$ into $X \setminus K_k$**. Compute $K_X = \ker^+(D[X \setminus K_k])$, set $U_{\mathrm{rem}} = U_{\mathrm{fin}} \setminus N^+_D(K_X)$, and pick an out-kernel $K_U$ of $D[U_{\mathrm{rem}}]$ (exists by Step 4). Then $Q_2 = K_X \cup K_U$ is an out-kernel of $D[W]$. By **Corollary 3.B**, $(Q_1, Q_2) = (K_k, K_X \cup K_U)$ is a **Strong-$P$ pair** of $D$. $\blacksquare$

**Immediate Corollaries of Theorem 4.1:**
- **Corollary 4.1a (Acyclic Odd-Cycle Transversal / Odd-Cycle-Free + Acyclic):** *Every finite loopless SF digraph $D$ admitting an acyclic subset $T$ such that $D - T$ has no odd directed cycle (e.g., $D - T$ is bipartite with arbitrary digons) satisfies Strong-$P$ and SQK.* (By Richardson's Theorem, $D - T$ is kernel-perfect.)
- **Corollary 4.1b (Symmetric + Acyclic, Arbitrary $\vec{\chi}(D)$):** *Every finite loopless SF digraph $D$ admitting a partition $V = U \sqcup T$ with $D[U]$ symmetric (arbitrary cliques $K_m^\leftrightarrow$) and $D[T]$ acyclic satisfies Strong-$P$ and SQK.* (Every symmetric digraph is kernel-perfect.)
- **Corollary 4.1c:** Directly subsumes Theorem B (all 2-dicolorable SF digraphs) and solves both Lane 240's 9-vertex obstruction ($T = \{0,4,5,6,7,8\}$, $U = \{1,2,3\}$) and our 39-vertex Conjecture 3.2 refutation ($T = \{6,9,12\} \cup \{15,\dots,38\}$, $U = V \setminus T$).

### 4.2 Theorem 4.2 (3-Color Kernel-Peeling Reduction — Conjecture 3.3)

**Theorem 4.2:** *Let $D$ be a finite loopless SF digraph of order $n$ with a 3-dicoloring $(V_1, V_2, V_3)$. Let $K_3 = \ker^+(D[V_3])$ and $R = V(D) \setminus (N^+_D[K_3] \cup N^-_D(K_3))$. Then $R \subseteq V_1 \cup V_2$ is 2-dicolorable. Moreover, if (i) $D[R]$ is source-free, (ii) $N^-_D(K_3) \setminus N^+_D[K_3] \subseteq N^+_D(N^+_D[K_3])$, and (iii) $2|K_3| \le n - |R|$, then $D$ has a small QK $Q = K_3 \cup Q_R$ with $2|Q| \le n$.*

**Proof:** Since $V_3 \subseteq N^+_D[K_3]$, $R \subseteq V_1 \cup V_2$ is 2-dicolorable. By (i) and Theorem B, $D[R]$ admits a QK $Q_R$ with $2|Q_R| \le |R|$. By definition of $R$, there are no arcs between $K_3$ and $R$ in either direction, so $Q = K_3 \cup Q_R$ is independent. $K_3$ 1-dominates $N^+_D[K_3]$ and by (ii) 2-dominates $N^-_D(K_3) \setminus N^+_D[K_3]$, while $Q_R$ 2-dominates $R$; hence $Q$ is a QK of $D$, and $2|Q| = 2|K_3| + 2|Q_R| \le (n - |R|) + |R| = n$. $\blacksquare$

---

## Part 5: Exact Verification Summary (`verify_all.py`)

Running `python3 scratch/sqk-lane-audit-l240-and-3dicoloring-sqk-attack/verify_all.py` passes all 6 exact-integer gates (`exit 0`):

- **Gate 1 PASS:** Audited Theorems 2.1–2.3 on 165 adversarial $\Delta^+ \le 2$ and 165 adversarial $\Delta^- \le 2$ SF digraphs (incl. $C_3^\leftrightarrow, C_5^\leftrightarrow, C_7^\leftrightarrow$, multiple odd symmetric SCCs, digons, and pendant sinks in $S_0$) $\to$ 100% Strong-$P$.
- **Gate 2 PASS:** Audited Theorem 3.A and Corollaries 3.B–3.C on 115 $k=3$ and 115 $k=4$ adversarial SF digraphs (0 violations) + verified the 9-vertex obstruction ($|K_3|=6, D[W]=C_3$, 3 disjoint size-3 QKs).
- **Gate 3 PASS:** Verified the 39-vertex refutation of Conjecture 3.2 (all 3 rotations have $|K_i|=20 > 39/2$ and kernel-free $D[W_i]$ of size $17$, while $Q=\{0,4\}$ is a size-2 QK) and confirmed Lane 240's 27-vertex witness has kernel-admitting $D[W_i]$ in all 3 rotations.
- **Gate 4 PASS:** Verified Paley $P_7$ is $(1,2)$-dicolorable, satisfies $D_2$/SQK, and fails Strong-$P$ (max 1-domination coverage $6/7$).
- **Gate 5 PASS:** Constructively verified NEW Theorem 4.1 on 152 adversarial SF digraphs (9v obstruction, 39v refutation, 80 bipartite+acyclic with digons, and 70 high-$\vec{\chi} \in \{3,4,5\}$ symmetric+acyclic) $\to$ 100% Strong-$P$.
- **Gate 6 PASS:** Verified Theorem 4.2 (3-Color Kernel-Peeling Reduction) on 23/150 qualifying instances (0 failures).
