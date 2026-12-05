# SQK Lane 188 — Independent Audit of Lane 184, $\alpha(D) = 2$ ($\mathrm{diam} \ge 3$) $\mathrm{JointStrongSim}$, and Source-Absorbed $R(u)$ Closure

**Workspace:** `scratch/sqk-lane-audit-l184-and-alpha2-diam3-jss/` (no tracked repository or Lean files modified).

---

## Executive Summary

| Target | Result | Verification |
|---|---|---|
| **1.1** L184 6-Line $\alpha(D) = 1$ Complete Closure | **AIRTIGHT** (all edge cases: digons, sinks, non-SC, zero weights) | `verify_all.py` Suite 1.1 (105 semicomplete digraphs, 77 $\mathrm{diam}\ge 3$, 20 non-SC) |
| **1.2** L184 Generalized Non-Adjacent In-Domination | **AIRTIGHT with precision note**: $N(v) \subseteq N(u)$ **must** be undirected $N^+(v)\cup N^-(v)\subseteq N^+(u)\cup N^-(u)$; $N^+(v)\subseteq N^+(u)$ alone fails independence (5-vertex refutation) | `verify_all.py` Suite 1.2 (50 asymmetric lifts + 5v refutation) |
| **1.3** L184 $U^*_{\mathrm{peel}}$ Independence & In-Degree 1 Trichotomy | **AIRTIGHT after Full-Coverage strengthening**: naive 50/50 recursion without $\Pr[s \in N^+[Q]] \ge 1/2$ for $s \in S(H)$ fails on 6-vertex $H_6$ ($\Pr = 1/4 < 1/2$); Full-Coverage $S(H)$-Relaxed JSS makes both recursion and $U^*_{\mathrm{peel}}$ coupling 100% airtight | `verify_all.py` Suite 1.3 ($H_6$ witness + 46 Full-Coverage 50/50 + 30 $U^*_{\mathrm{peel}}$ couplings) |
| **2.1** $\alpha(D) = 2$, $\mathrm{diam}(D) \ge 3$ Strong-$P$ Landscape | **Refuted Strong-$P$ universality**: non-Strong-$P$, no-GID SC $\alpha = 2$ witnesses exist at $n = 8$ ($\mathrm{diam}=3$, `exact_t=4/7`), $n = 9$ ($\mathrm{diam}=3$, no-GID & no-GNID, `exact_t=4/7`), and $n = 12$ ($\mathrm{diam}=4$, no-GID & no-GNID, `exact_t=7/12`); all have $|B| \le 2$ and pass kings-only JSS | `probe_alpha2_diam3.cpp`, `probe_diam4_and_highdiam.cpp`, `verify_all.py` Suite 2 |
| **2.2** **New Theorems A1, A2 & B** ($\alpha(D) \le 2$ Non-King Closures) | **PROVED (unconditional)**: (A1) zero-induction $\mathrm{JointStrongSim}(D)$ for all $\alpha(D)\le 2$ with $|V \setminus K(D)| \le 1$ and $U(u) \ne \emptyset$ (seals `W8_nonSP_diam3`); (A2) minimal counterexample with $\alpha\le 2, \delta^-\ge 2$ has $|V \setminus K(D)| \ge 2$; (B) for semicomplete non-king set $B$, every Farkas witness has $w(B\cap P) > w(P)/2$ and unique heavy king $v^*\in K\cap M$ with $w(v^*) > w(M)/2$ | `verify_all.py` Suite 2 (35 $|B|=1$ + $29\times 3$ semicomplete-$B$ dual checks) |
| **3** **New Theorems C & C2** (Universal Source-Absorbed & Double-Covered $R(u)$ Reductions) | **PROVED (unconditional, arbitrary $|R(u)| \ge 1$)**: (C) $R(u) \cap S(H_u) \ne \emptyset$ and $R(u) \subseteq S(H_u) \cup N^+_{H_2}(S(H_2))$ directly yields $\mathrm{JointStrongSim}(D)$ via 50/50 Full-Coverage lift (fires on 40%–57% of random $\Delta^-\le 3$ SC digraphs $n=7..10$); (C2) $R(u) \subseteq N^+_{H_u}(S(H_u)) \cap N^+_{H_2}(S(H_2))$ gives $q_u = 1$ lift placing $u \in U^{**}_{\mathrm{peel}}(D)$ | `probe_alpha2_kings_and_d1.cpp`, `verify_all.py` Suite 3 (57 Thm C incl. 15 $|R|\ge 2$, 25 Thm C2) |

---

## Target 1: Independent Audit of Lane 184 (`sc_5730c34566e809d4088cd351da05870ef3d45ed61fc3fb181872846c3ea276ca`)

### 1.1. 6-Line $\alpha(D) = 1$ Complete Closure for $\mathrm{JointStrongSim}(D)$ — **VERDICT: 100% AIRTIGHT**

**Theorem (Lane 184).** Every finite loopless source-free semicomplete digraph $D$ ($\alpha(D) = 1$, arbitrary digons, sinks, and non-SC components allowed) satisfies $\mathrm{JointStrongSim}(D)$.

**Independent Proof:** By induction on $|V(D)|$. For $|V(D)| \le 1$ there are no source-free loopless digraphs (empty digraph is vacuous); for $|V(D)| = 2$ the unique source-free semicomplete digraph is a digon $0 \leftrightarrow 1$, which has Strong $P$ via $\{0\}, \{1\}$. For $|V(D)| \ge 3$:
1. **Case $\mathrm{diam}(D) \le 2$:** Every vertex $v \in V$ is a king ($\{v\} \in \mathcal{Q}(D)$). In any Farkas witness $(P, M, w)$ ($P \cap M = \emptyset$, $w \ge 0$, $w(P \cup M) > 0$):
   - If $w(P) = 0$, then $w(M) > 0$ and the uniform distribution on $\{\{v\} : v \in V\}$ gives $\Pr[v \in Q] = 1/n \le 1/2$, contradicting Farkas.
   - If $w(P) > 0$, double counting over $D[P]$ gives $\sum_{u \in P} w(u) w(N^+[u] \cap P) \ge \sum_{u \in P} w(u)^2 + \sum_{\{u, v\} \subseteq P} w(u)w(v) = \frac{1}{2}w(P)^2 + \frac{1}{2}\sum_{u \in P} w(u)^2 > \frac{1}{2}w(P)^2$, so some $u \in P$ (hence $u \notin M$) has $w(N^+[\{u\}] \cap P) - w(\{u\} \cap M) > w(P)/2 \ge (w(P) - w(M))/2$, contradicting Farkas.
2. **Case $\mathrm{diam}(D) \ge 3$:** Pick $x, y \in V$ with $\mathrm{dist}_D(x, y) \ge 3$ (possibly $\infty$ if $D$ is not SC).
   - $x \not\to y$ and $D$ semicomplete $\implies y \to x$.
   - For any $z \in N^-(y) \setminus \{x\}$, we have $x \not\to z$ (else $x \to z \to y$ gives $\mathrm{dist}(x, y) \le 2$), so $D$ semicomplete forces $z \to x$; hence $N^-(y) \setminus \{x\} \subseteq N^-(x)$.
   - If $D - x$ had a source $s$, then $N^-_D(s) = \{x\}$. Since $D$ is semicomplete, $s \to w$ for all $w \in V \setminus \{x, s\}$; if $s = y$ then $x \to y$, and if $s \ne y$ then $x \to s \to y$, both contradicting $\mathrm{dist}_D(x, y) \ge 3$. Thus $D - x$ is source-free.
   By induction, $D - x$ has a $\mathrm{JointStrongSim}$ distribution $\mu$, which lifts identically to $D$ by Generalized In-Domination ($y \to x$, $N^-(y)\setminus\{x\} \subseteq N^-(x)$, $D - x$ source-free). $\blacksquare$

### 1.2. Generalized Non-Adjacent In-Domination — **VERDICT: AIRTIGHT (WITH UNDIRECTED $N(v) \subseteq N(u)$ PRECISION NOTE)**

**Theorem (Lane 184).** Let $u, v \in V(D)$ be non-adjacent ($u \not\to v, v \not\to u$) with $N^-(u) \subseteq N^-(v)$, **$N(v) \subseteq N(u)$ (undirected open neighborhood $N^+(v) \cup N^-(v) \subseteq N^+(u) \cup N^-(u)$)**, and $D - v$ source-free. Then $\phi(Q) = Q \cup (\{v\} \text{ if } u \in Q)$ maps $\mathcal{Q}(D - v) \to \mathcal{Q}(D)$ and preserves both $\mathrm{JointStrongSim}$ and Strong $P$.

**Audit Verification:**
- *Independence:* If $u \notin Q$, $\phi(Q) = Q$ is independent. If $u \in Q$, independence of $Q$ in $D - v$ gives $Q \cap N(u) = \emptyset$; since $N(v) \subseteq N(u)$ and $u, v$ are non-adjacent, $Q \cap N(v) = \emptyset$, so $Q \cup \{v\}$ is independent in $D$.
- *2-reachability & marginals:* Every $x \ne v$ is 2-reached by $Q \subseteq \phi(Q)$ with $\Pr[x \in \phi(Q)] = \Pr[x \in Q] \le 1/2$ and $\Pr[x \in N^+_D[\phi(Q)]] \ge \Pr[x \in N^+_{D-v}[Q]] \ge 1/2$. For $v$: $u \in Q \implies v \in \phi(Q)$; $w \in Q, w \to u \implies w \to v$; $w_1 \in Q, w_1 \to w_2 \to u \implies w_1 \to w_2 \to v$. Thus $\phi(Q) \in \mathcal{Q}(D)$, $\Pr[v \in \phi(Q)] = \Pr[u \in Q] \le 1/2$, and $\Pr[v \in N^+_D[\phi(Q)]] \ge \Pr[u \in N^+_{D-v}[Q]] \ge 1/2$.
- **Precision Catch (Why $N^+(v) \subseteq N^+(u)$ alone FAILS):** If we only assume $N^+(v) \subseteq N^+(u)$ without $N^-(v) \subseteq N(u)$, then $v$ can have an extra in-neighbor $w \notin N(u)$, so a QK $Q$ of $D - v$ containing $\{u, w\}$ lifts to $Q \cup \{v\}$ containing the arc $w \to v$ (not independent!). Explicit 5-vertex refutation verified in `verify_all.py`: $D - 4 = C_4$ ($0 \to 1 \to 2 \to 3 \to 0$), add $v = 4$ with $N^-(4) = \{3, 2\} \supseteq N^-(0) = \{3\}$ and $N^+(4) = \{1\} = N^+(0)$; then $Q = \{0, 2\} \in \mathcal{Q}(D - 4)$ lifts to $\{0, 2, 4\}$ containing arc $2 \to 4$.

### 1.3. Extended $|R(u)| = 1$ Source-Allowing Peeling ($U^*_{\mathrm{peel}}$ Independent) & In-Degree 1 Trichotomy — **VERDICT: AIRTIGHT AFTER FULL-COVERAGE STRENGTHENING**

**Critical Audit Catch ($H_6$ witness):**
In the recursive 50/50 proof of $S(H)$-Relaxed $\mathrm{JointStrongSim}(H)$ (where $H_1 = H - N^+_H[S(H)]$, $H_2 = H - S(H)$, $H_2' = H_2 - N^+_{H_2}[S(H_2)]$, and $\nu = \frac{1}{2}\tilde{\nu}_1 + \frac{1}{2}\tilde{\nu}_2$ with $Q^{(1)} = S(H) \cup Q_1$ and $Q^{(2)} = S(H_2) \cup Q_2'$), if the inductive hypothesis only requires $\Pr[v \in N^+_H[Q]] \ge 1/2$ for $v \in V(H) \setminus S(H)$ (omitting $S(H)$), then:
1. The recursion **breaks** on the 6-vertex digraph $H_6 = (\{0..5\}, \{0\to 1, 1\to 2, 2\to 3, 3\to 4, 4\leftrightarrow 5, 4\to 2\})$: here $S(H_6) = \{0\}$, $H_1 = \{2, 3, 4, 5\}$ (source-free) admits valid $\mathrm{JointStrongSim}$ distribution $\nu_1 = \frac{1}{2}\delta_{\{4\}} + \frac{1}{2}\delta_{\{3, 5\}}$ with $\Pr_{\nu_1}[3 \in N^+[Q_1]] = 1/2$, while $H_2' = \{3, 4, 5\}$ has $S(H_2') = \{3\}$ and admits non-Full-Coverage distribution $\nu_2' = \frac{1}{2}\delta_{\{4\}} + \frac{1}{2}\delta_{\{5\}}$ with $\Pr_{\nu_2'}[3 \in N^+[Q_2']] = 0$. Their 50/50 mixture gives $\Pr[3 \in N^+_{H_6}[Q]] = \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot 0 = 1/4 < 1/2$!
2. Likewise, in $U_{\mathrm{dig}}(D)$ and $U^{(1)}_{\mathrm{src}}(D)$, vertices $s \in S(H_u)$ are NOT 1-reached by $u$, so $\Pr[s \in N^+_D[\phi_u(Q_2)]] \ge 1/2$ requires $\Pr[s \in N^+_{H_u}[Q_2]] \ge 1/2$!

**Repaired Lemma (Full-Coverage $S(H)$-Relaxed $\mathrm{JointStrongSim}(H)$):**
Suppose every source-free digraph of order $< n$ satisfies $\mathrm{JointStrongSim}$. Then every finite loopless digraph $H$ of order $< n$ admits a distribution $\nu$ over $S(H)$-relaxed QKs of $H$ such that $\Pr[v \in Q] \le 1/2$ AND $\Pr[v \in N^+_H[Q]] \ge 1/2$ for **ALL** $v \in V(H)$ (including $v \in S(H)$, which forces $\Pr[s \in Q] = 1/2$ for $s \in S(H)$).
*Proof:* By induction on $|V(H)|$. If $S(H) = \emptyset$, immediate by hypothesis. If $S = S(H) \ne \emptyset$, apply IH to $H_1 = H - N^+_H[S]$ (obtaining $\nu_1$) and to $H_2' = H_2 - N^+_{H_2}[S(H_2)]$ where $H_2 = H - S$ (obtaining $\nu_2'$). Form $\nu = \frac{1}{2}\tilde{\nu}_1 + \frac{1}{2}\tilde{\nu}_2$ with $Q^{(1)} = S \cup Q_1$ (a full QK of $H$) and $Q^{(2)} = S(H_2) \cup Q_2'$ (a full QK of $H_2$, hence an $S(H)$-relaxed QK of $H$). Partitioning $V(H)$ into $S(H)$, $S(H_2) \subseteq N^+_H(S)$, $N^+_H(S)\setminus S(H_2)$, $V(H_1)\cap N^+_{H_2}(S(H_2))$, and $V(H_1)\cap V(H_2')$, every part achieves $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+_H[Q]] \ge 1/2$ (crucially, on $V(H_1)\cap V(H_2')$, Full-Coverage IH gives $\ge 1/2$ in both branches even for $v \in S(H_1) \cup S(H_2')$). $\blacksquare$

With Full-Coverage $S(H)$-Relaxed $\mathrm{JointStrongSim}$, for every $u \in U^*_{\mathrm{peel}}(D) = U_{\mathrm{dig}}(D) \cup U_{\mathrm{peel}}(D) \cup \{u : R(u) = \{w\},\; \mathrm{dist}_D(w, S(H_u)) \le 2\}$, the lift $\phi_u(Q_2) = Q_2 \text{ if } Q_2 \cap R(u) \ne \emptyset \text{ else } \{u\} \cup Q_2$ yields a distribution $\tilde{\nu}_u$ over $\mathcal{Q}(D)$ with $q_u = \Pr_{\tilde{\nu}_u}[u \in Q] \in [1/2, 1]$, $\Pr_{\tilde{\nu}_u}[x \in Q] \le 1/2$ for all $x \ne u$, $\Pr_{\tilde{\nu}_u}[x \in Q] = 0$ for $x \in N^+(u)$, and $\Pr_{\tilde{\nu}_u}[x \in N^+_D[Q]] \ge 1/2$ for ALL $x \in V(D)$. For any arc $u \to v$ with $u, v \in U^*_{\mathrm{peel}}(D)$, since $u \to v$ implies either $v \to u$ (so $\Pr_{\tilde{\nu}_v}[u \in Q] = 0$) or $u \in R(v)$ (so $\Pr_{\tilde{\nu}_v}[u \in Q] \le 1 - q_v$), the primal mixture
$$\mu = \left(1 - \frac{1}{2 q_v}\right)\tilde{\nu}_u + \frac{1}{2 q_v}\tilde{\nu}_v$$
gives $\Pr_\mu[v \in Q] = \frac{1}{2}$ and $\Pr_\mu[u \in Q] \le \left(1 - \frac{1}{2q_v}\right)\cdot 1 + \frac{1 - q_v}{2q_v} = \frac{1}{2}$, proving $\mathrm{JointStrongSim}(D)$ directly! Thus $U^*_{\mathrm{peel}}(D)$ is an independent set in any minimal counterexample, and the In-Degree 1 Trichotomy follows immediately.

---

## Target 2: $\alpha(D) = 2$, $\mathrm{diam}(D) \ge 3$ Landscape & New Unconditional Closures

### 2.1. Exact Empirical Landscape (`probe_alpha2_diam3.cpp` & `probe_diam4_and_highdiam.cpp`)

Bounded C++17 searches across $n = 7 \dots 13$ answered both empirical questions decisively:
1. **Non-Strong-$P$, no-GID, $\alpha(D) = 2$, $\mathrm{diam}(D) \ge 3$ SC digraphs DO exist starting at $n = 8$**, and even with **$\mathrm{diam}(D) = 4$, no-GID, no-GNID, $\delta^-(D) \ge 3$** starting at $n = 12$ (and $n = 9$ with GID):

| Witness | $n$ | $\mathrm{diam}$ | GID | GNID | $|V \setminus K(D)|$ | $\#\mathcal{Q}$ | Strong-$P$ pairs | Exact JSS $t^*$ | Kings-only $t^*$ |
|---|---:|---:|---|---|---:|---:|---:|---:|---:|
| `W8_nonSP_diam3_noGID` | 8 | 3 | No | Yes | 1 | 8 | 0 | `4/7` | `4/7` |
| `W9_nonSP_diam3_noGID` | 9 | 3 | No | No | 2 | 11 | 0 | `4/7` | `1/2` |
| `W9_nonSP_diam4` | 9 | 4 | Yes | Yes | 2 | 8 | 0 | `4/7` | `4/7` |
| `W12_nonSP_diam4_noGID_noGNID` | 12 | 4 | No | No | 2 | 18 | 0 | `7/12` | `4/7` |

2. **Structural discovery:** Every non-Strong-$P$ $\alpha(D) = 2$ SC digraph discovered has **almost all vertices as kings** ($|B| = |V \setminus K(D)| \in \{1, 2\}$) and already achieves $\mathrm{JointStrongSim}(D)$ on its kings alone!

### 2.2. New Theorem A1 & Corollary A2 (Almost-All-King $\alpha(D) \le 2$ Closure)

Let $K(D) = \{v \in V : \forall x \in V,\; \mathrm{dist}_D(v, x) \le 2\}$ be the king set, $B(D) = V \setminus K(D)$ the non-king set, and $U(u) = V \setminus N[u]$ the non-neighbors of $u$.

**Theorem A1 (Zero-Induction Almost-All-King Closure for $\alpha(D) \le 2$).**
Let $D$ be any finite loopless source-free digraph with $\alpha(D) \le 2$ (arbitrary digons, sinks, non-SC allowed) such that $|B(D)| \le 1$, and if $B(D) = \{u\}$ then $U(u) \ne \emptyset$. Then $\mathrm{JointStrongSim}(D)$ holds.

**Proof:** If $B(D) = \emptyset$, $\mathrm{diam}(D) \le 2$, proved by Lane 182. Otherwise $B(D) = \{u\}$ and $U(u) \ne \emptyset$. Suppose $(P, M, w)$ is a single-vector Farkas witness ($P \cap M = \emptyset$, $w(P \cup M) > 0$, $w(N^+[Q] \cap P) - w(Q \cap M) < (w(P) - w(M))/2$ for all $Q \in \mathcal{Q}(D)$).
1. **$w(P) > 0$:** Pick $v \in U(u)$ and $x \in N^-(u)$ (source-free). Since $v \ne u$, $x \ne u$, and $v \ne x$ (as $v \notin N(u)$), both $\{v\}$ and $\{x\}$ are disjoint singleton QKs; their 50/50 mixture contradicts Farkas if $w(P) = 0$.
2. **Weighted IS Domination on $P$:** Since $\alpha(D) \le 2$ and $w(P) > 0$, there exists an independent $I \subseteq P$ ($|I| \in \{1, 2\}$) with $w(N^+[I] \cap P) > w(P)/2$. Since $B(D) = \{u\}$, every size-2 independent set and every singleton $\{x\}$ ($x \ne u$) contains a king and is a QK with $I \cap M = \emptyset$. Thus $I = \{u\}$, giving $u \in P$, $w(u) > 0$, and $w(N^+[u] \cap P) > w(P)/2$.
3. **Unique heavy non-neighbor $v^*$:** For every $v \in U(u)$, $v \in K(D)$, so $\{u, v\} \in \mathcal{Q}(D)$. By Farkas on $\{u, v\}$,
   $$\frac{w(P)}{2} - w(\{v\}\cap M) < w(N^+[u]\cap P) - w(\{v\}\cap M) \le w(N^+[\{u, v\}]\cap P) - w(\{u, v\}\cap M) < \frac{w(P) - w(M)}{2},$$
   forcing $v \in M$ and $w(v) > w(M)/2$ (hence $w(M) > 0$). At most one vertex can satisfy $w(v) > w(M)/2$, so $U(u) = \{v^*\}$ with $v^* \in K(D) \cap M$, $w(v^*) > w(M)/2$, and $w(N^+[u] \cap P) < (w(P) - w(M))/2 + w(v^*) \le (w(P) + w(M))/2$.
4. **Case $w(u) > w(P)/2$:** Pick any $x \in N^-(u)$. Then $x \notin \{u, v^*\}$, so $x \in K(D)$ ($\{x\} \in \mathcal{Q}(D)$), $w(N^+[\{x\}] \cap P) \ge w(u) > w(P)/2$, and $w(\{x\} \cap M) \le w(M) - w(v^*) < w(M)/2$, contradicting Farkas.
5. **Case $w(u) \le w(P)/2$:** Let $P' = P \setminus \{u\}$ ($w(P') \ge w(P)/2 > 0$). If $w(M) \ge w(P)$, any $x \in P'$ with $w(x) > 0$ gives $\{x\} \in \mathcal{Q}(D)$ with $w(N^+[\{x\}]\cap P) > 0 \ge (w(P)-w(M))/2$, contradiction. Normalize $w(P) = 1$, $a = w(u) \in (0, 1/2]$, $m = w(M) \in (0, 1)$. Since $U(u) = \{v^*\}$ and $v^* \in M \implies v^* \notin P'$, every $x \in P'$ is adjacent to $u$, so $A := N^-(u) \cap P'$ satisfies $w(A) \ge w(P') - w(N^+(u) \cap P') = 1 - w(N^+[u] \cap P) > (1 - m)/2$. For each $x \in P'$, form $I_x \subseteq P'$ as in Weighted IS Domination ($I_x = \{x, y_x\}$ if $U_{P'}(x) \ne \emptyset$ with $w(N^+[y_x] \cap U_{P'}(x)) > w(U_{P'}(x))/2$, else $I_x = \{x\}$). Every $I_x \subseteq P' \subseteq K(D)$ is a QK of $D$ with $I_x \cap M = \emptyset$, and
   $$\sum_{x \in P'} w(x) w(N^+[I_x] \cap P) \ge \frac{1}{2} w(P')^2 + \frac{1}{2}\sum_{x \in P'} w(x)^2 + a \cdot w(A) > \frac{(1 - a)^2}{2} + \frac{a(1 - m)}{2}.$$
   Dividing by $w(P') = 1 - a > 0$ yields $x \in P'$ with
   $$w(N^+[I_x] \cap P) > \frac{1 - a}{2} + \frac{a(1 - m)}{2(1 - a)} = \frac{1 - m}{2} + \frac{a^2 + m(1 - 2a)}{2(1 - a)} > \frac{1 - m}{2},$$
   contradicting Farkas! $\blacksquare$

**Corollary A2.** In any minimal counterexample $D$ to $\mathrm{JointStrongSim}(D)$ with $\alpha(D) \le 2$ and $\delta^-(D) \ge 2$, we have $|V(D) \setminus K(D)| \ge 2$.
*Proof:* If $B(D) = \{u\}$ and $U(u) = \emptyset$, any $y$ with $\mathrm{dist}_D(u, y) \ge 3$ has $y \to u$ and $N^-(y) \setminus \{u\} \subseteq N^-(u)$, and $\delta^-(D) \ge 2$ makes $D - u$ source-free, contradicting minimality by Generalized In-Domination. If $U(u) \ne \emptyset$, Theorem A1 applies directly. $\blacksquare$

### 2.3. New Theorem B (Semicomplete Non-King Half-Weight Obstruction for $\alpha(D) \le 2$)

**Theorem B.** Let $D$ be a minimal counterexample to $\mathrm{JointStrongSim}(D)$ with $\alpha(D) \le 2$, $\delta^-(D) \ge 2$, and $D[B(D)]$ semicomplete (no non-adjacent pair of non-kings). Then every Farkas witness $(P, M, w)$ satisfies:
1. $w(B(D) \cap P) > \frac{1}{2} w(P)$,
2. there is a unique heavy king $v^* \in K(D) \cap M$ with $w(v^*) > \frac{1}{2} w(M)$, and
3. every $u \in B(D) \cap P$ with $w(N^+[u] \cap P) > w(P)/2$ has $U(u) = \{v^*\}$.

**Proof:** Since $D[B]$ is semicomplete, every size-2 independent set contains a king and is a QK of $D$. By Weighted IS Domination on $P$, some $u_0 \in B \cap P$ satisfies $w(N^+[u_0] \cap P) > w(P)/2$; by the exact Step 3 argument of Theorem A1 (since $\delta^-(D) \ge 2 \implies U(u) \ne \emptyset$ for all $u \in B$), $U(u_0) = \{v^*\}$ with $v^* \in K \cap M$ and $w(v^*) > w(M)/2$ (proving (2) and (3)). For (1), let $B_P = B \cap P$, $K_P = K \cap P$, normalize $w(P) = 1$, $a = w(B_P)$, $m = w(M) \in (0, 1)$. For every $u \in B_P$: if $U_P(u) \ne \emptyset$, pick $z_u \in U_P(u) \subseteq K_P$ with $w(N^+[z_u] \cap U_P(u)) > w(U_P(u))/2$, so QK $\{u, z_u\} \subseteq P$ gives $w(N^+[u] \cap P) + \frac{1}{2}w(U_P(u)) < (1 - m)/2 < (1 + m)/2$; if $U_P(u) = \emptyset$, pick $v \in U(u) \subseteq K$, so QK $\{u, v\}$ gives $w(N^+[u] \cap P) < (1 + m)/2$. Summing over $u \in B_P$ and using $\sum_{u \in B_P} w(u)w(N^+[u]\cap B_P) > a^2/2$ (as $D[B_P]$ is semicomplete) yields $\sum_{u \in B_P} w(u)\big(w(N^+[u]\cap K_P) + \frac{1}{2}w(U_{K_P}(u))\big) < a(1+m)/2 - a^2/2$. Meanwhile, for each $x \in K_P$, forming $I_x \subseteq P$ using $U_P(x)$ (always a QK since $x \in K$, with $I_x \cap M = \emptyset$) gives
$$\sum_{x \in K_P} w(x) w(N^+[I_x] \cap P) > \frac{(1 - a)^2}{2} + (1 - a)a - \left(a\frac{1+m}{2} - \frac{a^2}{2}\right) = \frac{1 - a - am}{2}.$$
Dividing by $1 - a$ gives $\max_{x \in K_P} w(N^+[I_x] \cap P) > \frac{1 - m}{2} + \frac{m(1 - 2a)}{2(1 - a)}$, which is $\ge (1 - m)/2$ whenever $a \le 1/2$, contradicting Farkas! Thus $a = w(B_P) > 1/2$. $\blacksquare$

---

## Target 3: Universal Source-Absorbed & Double-Covered $R(u)$ Reductions

Let $D$ be a finite loopless source-free digraph such that every smaller source-free digraph satisfies $\mathrm{JointStrongSim}$. For any $u \in V(D)$, let $R(u) = N^-(u) \setminus N^+(u)$, $H_u = D - N^+[u]$, $S_0 = S(H_u)$, $H_2 = H_u - S_0$, and $S_1 = S(H_2)$.

**Theorem C (Source-Absorbed $R(u)$ Direct 50/50 Closure — Arbitrary $|R(u)| \ge 1$).**
If there exists $u \in V(D)$ with $R(u) \ne \emptyset$ such that
$$R(u) \cap S_0 \ne \emptyset \quad \text{and} \quad R(u) \subseteq S_0 \cup N^+_{H_2}(S_1)$$
(in particular, whenever $\emptyset \ne R(u) \subseteq S(H_u)$, i.e. every $w \in R(u)$ has $N^-_D(w) \subseteq N^+(u)$), then $\mathrm{JointStrongSim}(D)$ holds directly!

**Proof:** Apply our Full-Coverage $S(H_u)$-Relaxed $\mathrm{JointStrongSim}$ Lemma to $H_u$ ($|V(H_u)| < |V(D)|$), obtaining the 50/50 distribution $\nu = \frac{1}{2}\tilde{\nu}_1 + \frac{1}{2}\tilde{\nu}_2$ where every $Q^{(1)} \in \mathrm{supp}(\tilde{\nu}_1)$ satisfies $S_0 \subseteq Q^{(1)}$ and is a full QK of $H_u$, and every $Q^{(2)} \in \mathrm{supp}(\tilde{\nu}_2)$ satisfies $Q^{(2)} \cap (S_0 \cup N^+_{H_2}(S_1)) = \emptyset$ and is an $S_0$-relaxed QK of $H_u$.
Define $\phi(Q^{(1)}) = Q^{(1)}$ and $\phi(Q^{(2)}) = \{u\} \cup Q^{(2)}$:
- In Branch 1 ($\tilde{\nu}_1$): since $R(u) \cap S_0 \ne \emptyset$ and $S_0 \subseteq Q^{(1)}$, some $w \in R(u)$ lies in $Q^{(1)}$, so $Q^{(1)}$ 1-reaches $u$, 2-reaches $N^+(u)$, and already 2-reaches all of $H_u$; thus $Q^{(1)} \in \mathcal{Q}(D)$.
- In Branch 2 ($\tilde{\nu}_2$): since $R(u) \subseteq S_0 \cup N^+_{H_2}(S_1)$, we have $Q^{(2)} \cap R(u) = \emptyset$, so $\{u\} \cup Q^{(2)}$ is independent in $D$; $u$ 1-reaches $N^+[u]$ and 2-reaches $S_0$, while $Q^{(2)}$ 2-reaches $V(H_u) \setminus S_0$; thus $\{u\} \cup Q^{(2)} \in \mathcal{Q}(D)$.
- Marginals of $\phi_*\nu$: $\Pr[u \in \phi(Q)] = \frac{1}{2}(0) + \frac{1}{2}(1) = \frac{1}{2}$; $\Pr[u \in N^+_D[\phi(Q)]] = 1$; for $v \in N^+(u)$, $\Pr[v \in \phi(Q)] = 0$ and $\Pr[v \in N^+_D[\phi(Q)]] \ge \frac{1}{2}$; for $v \in V(H_u)$, $\Pr[v \in \phi(Q)] \le \frac{1}{2}$ and $\Pr[v \in N^+_D[\phi(Q)]] \ge \frac{1}{2}$ by Full-Coverage on $H_u$. $\blacksquare$

**Theorem C2 (Double-Covered $R(u)$ Peeling Extension).**
If $R(u) \subseteq N^+_{H_u}(S_0) \cap N^+_{H_2}(S_1)$, then $Q \cap R(u) = \emptyset$ holds with probability 1 under $\nu = \frac{1}{2}\tilde{\nu}_1 + \frac{1}{2}\tilde{\nu}_2$, so $\phi(Q) = \{u\} \cup Q \in \mathcal{Q}(D)$ yields a $q_u = 1$ peeling lift placing $u$ into the extended independent set $U^{**}_{\mathrm{peel}}(D) = U^*_{\mathrm{peel}}(D) \cup \{u : R(u) \subseteq N^+_{H_u}(S_0) \cap N^+_{H_2}(S_1)\}$ in any minimal counterexample.

**Impact on $\Delta^-(D) \le 3$ and $\delta^-(D) = 1$:**
- Immediately eliminates every $d^-(u) = 1$ vertex $w \to u$ with $N^-(w) \subseteq N^+(u)$ (including every 3-cycle $w \to u \to z \to w$ with $d^-(u) = d^-(w) = 1$).
- In random $\Delta^-(D) \le 3$ SC digraphs (`probe_alpha2_kings_and_d1.cpp`), Theorem C fires on **57.1%** at $n=7$ (360/630), **52.1%** at $n=8$ (273/524), **48.8%** at $n=9$ (234/480), and **40.3%** at $n=10$ (156/387), with **0** non-Strong-$P$ digraphs across all 2,021 SC samples.

---

## Reproduction

```bash
python3 scratch/sqk-lane-audit-l184-and-alpha2-diam3-jss/verify_all.py
```
All 3 exact integer / `fractions.Fraction` verification suites pass with exit code 0.
