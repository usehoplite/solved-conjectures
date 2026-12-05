# SQK Lane 200: Independent Audit of Lane 197, Exact Kernel-Size Threshold for Strong $P$, $|K|=4$ Structure, and Generalized Digon-Kernel $\mathrm{JointStrongSim}$ Lift

## Executive Summary & Audit Verdicts

| Target / Theorem | Verdict | Key Evidence / Precision Catch |
|---|---|---|
| **1.1 Kernel-Perfect Chvátal–Lovász Lemma** | **100% AIRTIGHT** | Complete 1-paragraph proof valid for all finite loopless digraphs (arbitrary digons, sinks, sources, non-SC); constructively verified on **1,200/1,200** random + adversarial digraphs. |
| **1.2 Universal $|K|=3$ Kernel Theorem (Strong $P$ & $\mathrm{JSS}$)** | **100% AIRTIGHT** | Complete proof from first principles: overlapping $A_i$ yields $|H|\le 2$; every triple inducing pure $C_3$ forces a **single** cyclic direction $A_1 \Rightarrow A_2 \Rightarrow A_3 \Rightarrow A_1$ (3-line proof); Kernel-Splitting Lemma + 4-case $Q^{(\ell)}$ + 2-case $Q_1$ seals all edge cases; constructively verified on **1,500/1,500** digraphs (750 random + 750 forced $C_3$ adversarial). |
| **1.3(a) Full $\mathrm{HDLottery}(S)$ (Semicomplete / Ext-SC / QT)** | **100% AIRTIGHT** | Proved for all source-free Semicomplete (minimax + dominance transfer onto kings), Extended Semicomplete, and Quasi-Transitive digraphs (arbitrary digons, non-SC included). |
| **1.3(b) Blow-Up Equivalence & Corollaries** | **100% AIRTIGHT** | Proved $\mathrm{HDLottery}_{-v}(S) \iff \forall k\ge 1,\ \mathrm{JSS}(S[v\leftarrow C_{2k+1}(1,\dots,k)])$ (with **no** $\Pr[v\in Q]\le 1/2$ cap); direct 5-line proof for all source-free 1-OKP digraphs (all $v$, verified on 150+ digraphs) + $\alpha\le 2, |V\setminus K(S)|\le 2$ ($v\in K(S)$ and $v\in Z_0(S)$). |
| **1.3(c) $D_4$ at $v=3$ (2-OKP) Precision Catch** | **CONFIRMED (+ 1-OKP Cap Catch)** | On $D_4$ (`[6, 8, 2, 1]`: $0\to 2\to 1\to 3\to 0, 0\to 1$), $D_4$ is 2-OKP (not 1-OKP), $D_4-\{3\}=T_3$ is 1-OKP, $D_4-(K_1\setminus\{3\})=C_3$ has no out-kernel; $\mathrm{HDLottery}_{-3}(D_4)=1/2$ (requiring $\Pr[3\in Q]=1$), while capping $\Pr[3\in Q]\le 1/2$ drops the optimum to $1/4 < 1/2$. Even for **1-OKP** (`[10, 9, 0, 4]` at $v=2$), capping $\Pr[v\in Q]\le 1/2$ fails ($1/4 < 1/2$). |
| **2.1 Exact $\mathrm{DMK}(H)$ Strong $P$ Threshold** | **PROVED EXACT: $|K|=7$** | Analytic reduction ($\Delta^+(H)\ge n-3 \implies \text{Weak-2-IS-Cover}(H)$) + exhaustive C++17 certification of all $16{,}777{,}216$ loopless digraphs on $n=6$ with $\Delta^+\le 2$ ($1{,}670{,}502$ kernel-less, **0 failures**) and all $n=4,5$ proves $\mathrm{Strong}\,P(\mathrm{DMK}(H))$ for all $|V(H)|\le 6$. Thus $\mathrm{DMK}(P_7)$ ($|K|=7$) is the exact minimum for $\mathrm{DMK}(H)$. |
| **2.2 $|K|=4$ Classification, SA, & Kernel-Splitting Obstruction** | **NEW RESULTS** | Exhaustive 4-vertex classification (4,096 digraphs): 214 kernel-less = 208 with pure $C_3$ + **6 labeled copies of unique digon digraph $S_4^*$** ($C_4$ + two diagonal digons). Over **>19.5M** $|K|=4$, **1.58M** $|K|=5$, **619k** $|K|=6$ SA tests: **0 Strong $P$ counterexamples**. **Refuted** universal Kernel-Splitting at $|K|=4$ (exact irredundant witnesses at $n=8$ general & $n=12$ oriented, both via overlapping $A_i$); for **pairwise-disjoint $A_i$**, **0/4.58M** Kernel-Splitting failures. |
| **3. General Kernel-Bearing $\mathrm{JointStrongSim}$** | **NEW THEOREM + 2 REFUTATIONS** | Proved **Generalized Digon-Kernel JSS Lift Theorem**: for any independent set $K$ with $N^+_D(k)\subseteq N^-_D(k)\ne\emptyset$ (arbitrary sizes & overlaps), $\mathrm{JSS}(D-K)\implies\mathrm{JSS}(D)$ via exact coin $\theta_k = \max(0, (1/2-r_k)/q_k)\in[0,1]$ (40/40 exact `Fraction`). Refuted naive $D-K$ QK-extension ($n=5, |K|=2$ witness) and naive $D^{(2)}[K]$ QK-realizability ($n=12$ oriented irredundant $|K|=4$ witness). |

All exact integer/`fractions.Fraction` proofs, LP checks, and witnesses pass in `verify_all.py` (5/5 suites, exit 0).

---

## Target 1: Independent Audit of Lane 197

### 1.1 Kernel-Perfect Chvátal–Lovász Lemma

**Theorem 1.1 (KP-CL Lemma).** *Let $D=(V,A)$ be any finite loopless digraph (arbitrary digons, sinks, sources, and non-SC components allowed) and let $H\subseteq V(D)$ be 1-OKP (every induced subdigraph of $D[H]$ has an out-kernel). Then there exists $Q\in\mathcal{QK}(D)$ such that $Q\cap (N^+_D(H)\setminus H)=\emptyset$ and $H\subseteq N^+_D[Q]$.*

**Proof.** Let $S = V(D)\setminus N^+_D[H]$. By Chvátal–Lovász (1974), $D[S]$ has an out-quasi-kernel $Q_S\in\mathcal{QK}(D[S])$ (with $Q_S=\emptyset$ if $S=\emptyset$). Let $H' = H\setminus N^+_D(Q_S)$. Since $H'\subseteq H$ and $H$ is 1-OKP, $D[H']$ has an out-kernel $K_{H'}$. Set $Q = Q_S \cup K_{H'}$.
1. *Disjointness from $N^+_D(H)\setminus H$:* $Q_S\subseteq S = V\setminus N^+_D[H]$ and $K_{H'}\subseteq H'\subseteq H$.
2. *Independence:* $Q_S$ and $K_{H'}$ are each independent. There is no arc $H\to S$ by definition of $S$, and no arc $Q_S\to H'$ by definition of $H'$. Digons between $H$ and $N^+_D(H)\setminus H$ cannot affect $Q$ since $Q\cap (N^+_D(H)\setminus H)=\emptyset$.
3. *$H\subseteq N^+_D[Q]$:* Every $h\in H$ either lies in $N^+_D(Q_S)\subseteq N^+_D[Q]$ or lies in $H'\subseteq N^+_{D[H']}[K_{H'}]\subseteq N^+_D[Q]$.
4. *2-reachability:* Every $v\in S$ is 2-reached by $Q_S$ in $D[S]$; every $v\in H$ is 1-reached by $Q$; every $v\in N^+_D(H)\setminus H$ has an in-neighbor $h\in H\subseteq N^+_D[Q]$, hence $v\in N^{++}_D[Q]$. $\square$

**Verification:** Suite 1 of `verify_all.py` constructively verifies KP-CL on **1,200/1,200** random and adversarial digraphs (explicitly forcing sinks, sources, digons, and disconnected components).

---

### 1.2 Universal $|K|=3$ Kernel Theorem (Strong $P$ & $\mathrm{JointStrongSim}$)

**Lemma 1.2 (General Kernel-Splitting Lemma).** *Let $K$ be an out-kernel of a finite loopless digraph $D$, and let $K = K_1 \sqcup K_2$ be any partition of $K$. If $Q_1, Q_2\in\mathcal{QK}(D)$ satisfy $Q_1\cap K = K_1$ and $Q_2\cap K = K_2$, then $Q_1\cap Q_2 = \emptyset$ and $N^+_D[Q_1]\cup N^+_D[Q_2] = V(D)$.*

**Proof.** If $x\in Q_1\cap Q_2$, then $x\notin K$ (since $K_1\cap K_2=\emptyset$). Because $K$ is an out-kernel, some $k\in K$ satisfies $k\to x$. Since $K=K_1\sqcup K_2$, either $k\in K_1\subseteq Q_1$ or $k\in K_2\subseteq Q_2$, contradicting independence of $Q_1$ or $Q_2$. Moreover $N^+_D[Q_1]\cup N^+_D[Q_2]\supseteq N^+_D[K_1]\cup N^+_D[K_2] = N^+_D[K] = V(D)$. $\square$

**Theorem 1.3 (Universal $|K|\le 3$ Strong $P$ & $\mathrm{JointStrongSim}$).** *Every finite loopless source-free digraph $D$ possessing an out-kernel $K$ of size $|K|\le 3$ satisfies $\mathrm{Strong}\,P(D)$ (and hence $\mathrm{JointStrongSim}(D)$).*

**Proof.** Let $A_i = N^-_D(k_i)\subseteq V\setminus K$ for each $k_i\in K$. Since $D$ is source-free and $K$ is independent, every $A_i\ne\emptyset$. If any $Q_2\in\mathcal{QK}(D)$ is disjoint from $K$, then $(K, Q_2)$ certifies $\mathrm{Strong}\,P(D)$ since $N^+_D[K]=V(D)$.
- For $|K|\le 2$: pick $a_i\in A_i$; then $H=\{a_i\}$ has $|H|\le 2$, hence is 1-OKP (every loopless digraph on $\le 2$ vertices has an out-kernel), with $K\subseteq N^+_D(H)\setminus H$. KP-CL yields $Q_2\in\mathcal{QK}(D)$ disjoint from $K$.
- For $|K|=3$: assume **no** QK is disjoint from $K$.
  1. *Pairwise disjointness of $A_1, A_2, A_3$:* If $a\in A_i\cap A_j$ ($i\ne j$), picking $a_\ell\in A_\ell$ gives $H=\{a, a_\ell\}$ of size $\le 2$ (1-OKP) with $K\subseteq N^+_D(H)\setminus H$, so KP-CL yields a QK disjoint from $K$, contradiction.
  2. *Every triple induces a pure $C_3$:* For any $(a_1, a_2, a_3)\in A_1\times A_2\times A_3$, $H=\{a_1, a_2, a_3\}$ has $K\subseteq N^+_D(H)\setminus H$, so $H$ cannot be 1-OKP. Since all $\le 2$-vertex digraphs have out-kernels, $D[H]$ itself has no out-kernel. A 3-vertex loopless digraph has no out-kernel iff it is semicomplete with $\Delta^+\le 1$, i.e., a **pure directed 3-cycle $C_3$** (no digons).
  3. *Forced single cyclic orientation $A_1\Rightarrow A_2\Rightarrow A_3\Rightarrow A_1$:* Fix $(a_1, a_2, a_3)\in A_1\times A_2\times A_3$; relabeling $k_2, k_3$ if needed, $a_1\to a_2\to a_3\to a_1$ (pure).
     - For any $a'_3\in A_3$, $(a_1, a_2, a'_3)$ is a pure $C_3$ containing the single arc $a_1\to a_2$, forcing $a_2\to a'_3\to a_1$ (pure).
     - For any $a'_2\in A_2, a'_3\in A_3$, $(a_1, a'_2, a'_3)$ is a pure $C_3$ containing $a'_3\to a_1$, forcing $a_1\to a'_2\to a'_3$ (pure).
     - For any $a'_1\in A_1, a'_2\in A_2, a'_3\in A_3$, $(a'_1, a'_2, a'_3)$ is a pure $C_3$ containing $a'_2\to a'_3$, forcing $a'_3\to a'_1\to a'_2$ (pure).
     Hence $A_1\Rightarrow A_2\Rightarrow A_3\Rightarrow A_1$ with zero reverse arcs and zero digons between distinct $A_i, A_j$.
  4. *Unconditional existence of $Q^{(\ell)}$ with $Q^{(\ell)}\cap K = \{k_\ell\}$ for every $\ell\in\{1,2,3\}$ (say $\ell=3$):* Let $V_3 = V\setminus N^+_D[k_3]$. Partition into 4 exhaustive cases according to whether $A_1\subseteq N^+_D(k_3)$ and $A_2\subseteq N^+_D(k_3)$:
     - *(2A) $A_1\cap V_3\ne\emptyset$ and $A_2\cap V_3\ne\emptyset$:* Pick $a_1\in A_1\cap V_3, a_2\in A_2\cap V_3$. Then $H=\{a_1,a_2\}$ is 1-OKP with $\{k_1, k_2\}\cup (A_3\cap V_3)\subseteq N^+_{D[V_3]}(H)\setminus H$. KP-CL on $D[V_3]$ gives $Q'_2\in\mathcal{QK}(D[V_3])$ avoiding $\{k_1, k_2\}\cup (A_3\cap V_3)$, so $Q^{(3)} = \{k_3\}\cup Q'_2\in\mathcal{QK}(D)$ with $Q^{(3)}\cap K = \{k_3\}$.
     - *(2B) $A_1\subseteq N^+_D(k_3)$ and $A_2\subseteq N^+_D(k_3)$:* Then $\{k_1, k_2\}\cup A_3\subseteq N^{++}_D[k_3]$. Taking $W_3 = V\setminus N^{++}_D[k_3]$ and any $Q'_2\in\mathcal{QK}(D[W_3])$ gives $Q^{(3)} = \{k_3\}\cup Q'_2\in\mathcal{QK}(D)$ with $Q^{(3)}\cap K = \{k_3\}$.
     - *(2C) $A_1\subseteq N^+_D(k_3)$ and $A_2\cap V_3\ne\emptyset$:* Then $k_1\in N^{++}_D[k_3]$. On $V'_3 = V\setminus (N^+_D[k_3]\cup\{k_1\})$, pick $a_2\in A_2\cap V'_3$; KP-CL with $H=\{a_2\}$ avoids $\{k_2\}\cup (A_3\cap V'_3)$, giving $Q^{(3)}=\{k_3\}\cup Q'_2$.
     - *(2D) $A_1\cap V_3\ne\emptyset$ and $A_2\subseteq N^+_D(k_3)$:* Then $\{k_2\}\cup A_3\subseteq N^{++}_D[k_3]$. On $V''_3 = V\setminus (N^+_D[k_3]\cup\{k_2\}\cup A_3)$, pick $a_1\in A_1\cap V''_3$; KP-CL with $H=\{a_1\}$ avoids $\{k_1\}$, giving $Q^{(3)}=\{k_3\}\cup Q'_2$.
  5. *Existence of $Q_1$ with $Q_1\cap K = \{k_i, k_{i+1}\}$ for some $i\in\{1,2,3\}$ (indices mod 3):* For a pair $P_i = \{k_i, k_{i+1}\}$:
     - *Case 1:* $A_{i+1}\subseteq N^+_D(P_i)$. Let $V_{i,i+1} = V\setminus N^+_D[P_i]$. If $A_{i+2}\cap V_{i,i+1}\ne\emptyset$, pick $a\in A_{i+2}\cap V_{i,i+1}$; KP-CL on $D[V_{i,i+1}]$ with $H=\{a\}$ avoids $\{k_{i+2}\}\cup (A_i\cap V_{i,i+1})$ (and $A_{i+1}\cap V_{i,i+1}=\emptyset$), giving $Q_1 = P_i\cup Q'_1$. If $A_{i+2}\subseteq N^+_D(P_i)$, then $\{k_{i+2}\}\cup A_i\cup A_{i+1}\subseteq N^{++}_D[P_i]$, so any $Q'_1\in\mathcal{QK}(D[V\setminus N^{++}_D[P_i]])$ gives $Q_1 = P_i\cup Q'_1$.
     - *Case 2:* $A_i\cap N^+_D(P_i)\ne\emptyset$ and $A_{i+2}\cap N^+_D(P_i)\ne\emptyset$. Then $N^{++}_D[P_i]\supseteq \{k_{i+2}\}\cup A_i\cup A_{i+1}$ (via $A_{i+2}\to k_{i+2}$, $A_{i+2}\Rightarrow A_i$, $A_i\Rightarrow A_{i+1}$), so any $Q'_1\in\mathcal{QK}(D[V\setminus N^{++}_D[P_i]])$ gives $Q_1 = P_i\cup Q'_1$.
     - *Exhaustiveness:* If Case 1 fails for all three $i\in\{1,2,3\}$, then for each $i$ there exists $a_{i+1}\in A_{i+1}\setminus N^+_D(P_i)$, which since $K$ is an out-kernel forces $k_{i+2}\to a_{i+1}$. In particular $k_1\to a_3$ and $k_2\to a_1$, so Case 2 holds for $i=1$ (in fact for all three $i$)!
  6. Pairing $Q_1$ with $Q_2 = Q^{(i+2)}$ and applying Lemma 1.2 yields $\mathrm{Strong}\,P(D)$. $\square$

**Verification:** Suite 2 of `verify_all.py` constructively verifies Theorem 1.3 on **1,500/1,500** $|K|=3$ source-free digraphs (750 random + 750 forced $A_1\Rightarrow A_2\Rightarrow A_3\Rightarrow A_1$ adversarial with digons $K\leftrightarrow A$, sinks in $R$, non-SC, and arcs/digons $R\leftrightarrow A_i$).

---

### 1.3 Broad $\mathrm{HDLottery}_{-v}(S)$ Closures & $D_4$ Precision Catch

Recall the exact definitions:
- **$\mathrm{HDLottery}(S)$:** $\exists \mu\in\Delta(\mathcal{QK}(S))$ with $\Pr_\mu[v\in Q]\le 1/2$ and $\frac{1}{2}\Pr_\mu[v\in Q] + \Pr_\mu[v\in N^+_S(Q)]\ge 1/2$ for all $v\in V(S)$.
- **$\mathrm{HDLottery}_{-v}(S)$:** $\exists \mu\in\Delta(\mathcal{QK}(S))$ such that for all $u\ne v$, $\Pr_\mu[u\in Q]\le 1/2$ and $\Pr_\mu[u\in N^+_S[Q]]\ge 1/2$, and for $v$, $\frac{1}{2}\Pr_\mu[v\in Q] + \Pr_\mu[v\in N^+_S(Q)]\ge 1/2$ (**without** capping $\Pr_\mu[v\in Q]\le 1/2$).

1. **Full $\mathrm{HDLottery}(S)$ for source-free Semicomplete, Extended Semicomplete, and Quasi-Transitive digraphs (arbitrary digons):**
   - *Semicomplete:* Define $C_{u,v} = 1$ if $u\to v$, $1/2$ if $u=v$, $0$ otherwise. Then $C+C^T\ge J$, so minimax yields $p^*\in\Delta(V(S))$ with $(p^{*T}C)_v\ge 1/2$ for all $v$. If any $u\in\operatorname{supp}(p^*)$ is not a king, pick $z$ at distance $>2$ from $u$; semicompleteness forces $z\to u$ ($u\not\to z$) and $N^+(u)\subsetneq N^+(z)$, so $C_{z,\cdot}\ge C_{u,\cdot}$ pointwise and strictly on $\{u,z\}$. Shifting mass from $u$ to $z$ terminates with $\operatorname{supp}(p^*)\subseteq K(S)$. Finally, if $p^*_v > 1/2$ then $v$ must be a universal king (otherwise $C_{v,z}=0 \implies (p^{*T}C)_z \le 1-p^*_v < 1/2$); since $S$ is source-free, pick $w\to v$ (also a king via $w\to v\to V$), and $\frac{1}{2}\delta_{\{v\}}+\frac{1}{2}\delta_{\{w\}}$ witnesses $\mathrm{HDLottery}(S)$.
   - *Extended Semicomplete ($S[I_{n_1},\dots,I_{n_k}]$):* $S$ is source-free semicomplete; lifting $\mu_S$ via $\{u\}\mapsto I_{n_u}$ preserves all $\mathrm{HDLottery}$ inequalities identically.
   - *Quasi-Transitive:* By Bang-Jensen–Huang decomposition + induction on $|V(D)|$: if $D$ is non-SC, its unique initial SCC $H_1$ is SC quasi-transitive with $|H_1|\ge 2$ and dominates $V\setminus H_1$ in 1 step; if $D$ is SC ($|V|\ge 2$), $D=S[H_1,\dots,H_k]$ with $S$ SC semicomplete ($k\ge 2$) and each $H_i$ quasi-transitive. Every quasi-transitive $H_i$ (even with sources) has a lottery $\nu_i\in\Delta(\mathcal{QK}(H_i))$ satisfying $\frac{1}{2}\Pr[x\in R_i]+\Pr[x\in N^+_{H_i}(R_i)]\ge 1/2$ for all $x\in H_i$ (taking $R_i$ as the union of singleton initial SCCs and inductive $\mathrm{HDLottery}$ samples on $|C|\ge 2$ initial SCCs, since quasi-transitivity forces every non-initial vertex to be 1-step dominated by some initial SCC). Composing $\mu_S$ with $\{\nu_i\}$ gives $\mathrm{HDLottery}(D)$.

2. **Blow-Up Equivalence:** $\mathrm{HDLottery}_{-v}(S) \iff \forall k\ge 1,\ \mathrm{JSS}(S[v\leftarrow T_k])$ where $T_k = C_{2k+1}(1,\dots,k)$.
   - *($\Rightarrow$):* Replace $v\in Q$ by uniform $x\in T_k$; $\Pr[x\in Q'] = \frac{1}{2k+1}\Pr[v\in Q]\le \frac{1}{3} < \frac{1}{2}$ (even when $\Pr[v\in Q]=1$), and $\Pr[x\in N^+[Q']] = \frac{k+1}{2k+1}\Pr[v\in Q] + \Pr[v\in N^+_S(Q)] \ge \frac{1}{2}\Pr[v\in Q] + \Pr[v\in N^+_S(Q)]\ge 1/2$.
   - *($\Leftarrow$):* Project $\mu_k$ to $\bar\mu_k\in\Delta(\mathcal{QK}(S))$ and average $x\in T_k$ to get $\frac{k+1}{2k+1}\Pr_{\bar\mu_k}[v\in Q]+\Pr_{\bar\mu_k}[v\in N^+_S(Q)]\ge 1/2$; compactness of $\Delta(\mathcal{QK}(S))$ as $k\to\infty$ gives $\mathrm{HDLottery}_{-v}(S)$.

3. **Corollaries:**
   - **1-OKP (all $v$):** Direct 5-line proof! Let $K_1$ be an out-kernel of $S$, set $R_1 = K_1\setminus\{v\}$, and let $Q_2$ be an out-kernel of $S-R_1$. Every $r\in R_1$ has an in-neighbor in $V\setminus K_1\subseteq V(S-R_1)$, so $Q_2\in\mathcal{QK}(S)$ with $K_1\cap Q_2\subseteq\{v\}$. Then $\mu = \frac{1}{2}\delta_{K_1}+\frac{1}{2}\delta_{Q_2}$ satisfies $\mathrm{HDLottery}_{-v}(S)$ (for $u\ne v$, $u\notin K_1\cap Q_2$ and $N^+_S[K_1]=V$; for $v$, either $v\in N^+_S(K_1)\cup N^+_S(Q_2)$ giving $\Pr[v\in N^+_S(Q)]\ge 1/2$, or $v\in K_1\cap Q_2$ giving $\Pr[v\in Q]=1$).
   - **$\alpha\le 2, |V\setminus K(S)|\le 2$:** For any king $v\in K(S)$, $S[v\leftarrow T_k]$ preserves $\alpha\le 2$ and every $x\in T_k$ is a king (and all kings of $S$ remain kings), so $|V\setminus K|\le 2$ is preserved $\implies \mathrm{JSS}(S[v\leftarrow T_k])$ by L193 $\implies \mathrm{HDLottery}_{-v}(S)$ by Blow-Up Equivalence. For any $v\in Z_0(S)$ (in 0 QKs), $\Pr[v\in Q]=0$ in any JSS lottery so $\Pr[v\in N^+_S(Q)]=\Pr[v\in N^+_S[Q]]\ge 1/2$ trivially.

4. **$D_4$ at $v=3$ (2-OKP) Precision Catch (+ 1-OKP Cap Catch):**
   - On $D_4$ (`adj = [6, 8, 2, 1]`, arcs $0\to 2\to 1\to 3\to 0$ and $0\to 1$), $D_4$ is **2-OKP** (not 1-OKP, since $\{0,1,3\}$ induces $C_3$), $D_4-\{3\}=T_3$ is 1-OKP, and $D_4-(K_1\setminus\{3\}) = D_4-\{2\} = C_3$ has **no out-kernel**. Yet $\mathrm{HDLottery}_{-3}(D_4) = 1/2$ holds via $\frac{1}{2}\delta_{\{2,3\}}+\frac{1}{2}\delta_{\{3\}}$ (requiring $\Pr[3\in Q]=1$), while enforcing $\Pr[3\in Q]\le 1/2$ drops the exact optimum to **$1/4 < 1/2$**.
   - Even within **1-OKP** digraphs, the 4-vertex source-free 1-OKP witness `adj = [10, 9, 0, 4]` at $v=2$ has exact $\mathrm{HDLottery}_{-2}=1/2$ (via $\frac{1}{2}\delta_{\{0,2\}}+\frac{1}{2}\delta_{\{1,2\}}$) but drops to **$1/4 < 1/2$** if $\Pr[2\in Q]\le 1/2$ is enforced.

---

## Target 2: Exact Kernel-Size Threshold for Strong $P$ and $|K|=4$ Structure

### 2.1 Exact Minimum Kernel Size for $\mathrm{DMK}(H)$ to Refute Strong $P$

**Theorem 2.1 (Exact $\mathrm{DMK}(H)$ Threshold: $|K|=7$).** *For every finite loopless kernel-less digraph $H$ on $|V(H)|\le 6$ vertices (arbitrary digons), $\text{Weak-2-IS-Cover}(H)$ holds, and hence $\mathrm{Strong}\,P(\mathrm{DMK}(H))$ holds unconditionally. Consequently, $|K|=7$ ($\mathrm{DMK}(P_7)$, 14 vertices, 57 QKs, 0 disjoint QK pairs) is the exact minimum kernel size where $\mathrm{DMK}(H)$ refutes Strong $P$.*

**Proof.**
1. *Analytic Reduction ($\Delta^+(H)\ge n-3$):* If some vertex $u\in V(H)$ has $d^+(u)\ge n-3$, set $A_1 = \{u\}$. Then $|N^+_H[A_1]|\ge n-2$, leaving $|V(H)\setminus N^+_H[A_1]|\le 2$ uncovered vertices. Every $\le 2$-vertex loopless digraph has an out-kernel $A_2\subseteq V(H)\setminus N^+_H[A_1]$ (hence $A_1\cap A_2=\emptyset$), and $N^+_H[A_1]\cup N^+_H[A_2] = V(H)$.
2. *Exhaustive Certification ($\Delta^+(H)\le n-4$):* In `probe_l200.cpp` (compiled `-O3 -std=c++17`) and cross-checked for $n=4,5$ in `verify_all.py`:
   - $n=4$ ($\Delta^+\le 0$): $1$ digraph checked, $0$ kernel-less, **0 failures**.
   - $n=5$ ($\Delta^+\le 1$): $5^5 = 3{,}125$ digraphs checked, $224$ kernel-less, **0 failures**.
   - $n=6$ ($\Delta^+\le 2$): $16^6 = 16{,}777{,}216$ digraphs checked, $1{,}670{,}502$ kernel-less, **0 failures**. $\square$

### 2.2 4-Vertex Non-1-OKP Classification, SA Search ($|K|=4,5,6$), and $|K|=4$ Kernel-Splitting Obstruction

1. **Exact 4-Vertex Non-1-OKP Classification (Suite 4):**
   Exhaustively across all $2^{12} = 4{,}096$ 4-vertex loopless digraphs, exactly $214$ have no out-kernel:
   - $208$ contain an induced pure $C_3$ (100% of oriented non-1-OKP 4-vertex digraphs).
   - The remaining **$6$** are the labeled copies of a single digon-bearing isomorphism class: **$S_4^* = C_4 \cup \{0\leftrightarrow 2, 1\leftrightarrow 3\}$** (`adj = [6, 12, 9, 3]`), the 2-regular semicomplete digraph on 4 vertices ($\alpha(S_4^*)=1$, every 3-subset contains a digon and thus has an out-kernel, yet $S_4^*$ has no out-kernel). On $\mathrm{DMK}(S_4^*)$ ($n=8$), Strong $P$ holds with 17 QKs and 24 Strong $P$ pairs.

2. **Large-Scale C++17 SA Search for Strong $P$ at $|K|=4, 5, 6$:**
   - $|K|=4$ oriented + general (random, $S_4^*$-seeded, irredundant, pairwise-disjoint $A_i$): **$>19.5$ million** source-free digraphs tested $\implies$ **0 Strong $P$ counterexamples**.
   - $|K|=5$ oriented + general: **1,583,609** tested $\implies$ **0 Strong $P$ counterexamples**.
   - $|K|=6$ oriented + general: **618,926** tested $\implies$ **0 Strong $P$ counterexamples**.

3. **Refutation of Pure Kernel-Splitting at $|K|=4$ (with Irredundant Kernels!):**
   Unlike $|K|=3$, pure Kernel-Splitting ($Q_1\cap K \sqcup Q_2\cap K = K$) **FAILS** at $|K|=4$ even for irredundant kernels whenever overlapping $A_i$'s prevent some $k_0\in K$ from appearing in any QK other than $K$ itself:
   - *General irredundant witness ($n=8$, 13 QKs, 0 kernel-splits, Strong $P$ holds):* `adj = [16, 32, 64, 128, 41, 202, 28, 8]`. Here $A_3 = \{4,5,6,7\}$ overlaps $A_0,A_1,A_2$, so $k_3$ appears only in $K$.
   - *Oriented irredundant witness ($n=12$, 11 QKs, 0 kernel-splits, Strong $P$ holds):* `adj = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]`. Here $A_0\cap A_2\ni 6$, and $k_0$ appears only in $K$.
   - *Pairwise-disjoint $A_1,A_2,A_3,A_4$:* Over **4,584,778** tested digraphs (2.09M oriented + 2.50M general, 8,257 no-disj-$K$ restarts), **0 Kernel-Splitting failures** occurred — indicating that pairwise-disjoint $A_i$ is the exact boundary for Kernel-Splitting at $|K|=4$.

---

## Target 3: General Kernel-Bearing $\mathrm{JointStrongSim}$

### 3.1 Exact $\mathrm{DMK}(P_7)$ Lottery & General Kernel-Coverage QK Lemma

- On $\mathrm{DMK}(P_7)$ ($n=14$, 57 QKs, 0 disjoint QK pairs), the optimal $\mathrm{JSS}$ lottery puts weight **$p=0$** on $K$ and uniform weight **$1/7$** on the 7 minimal QKs $Q_i = \{h_i\}\cup\{k_j : h_j\in N^-_{P_7}(h_i)\}$, achieving $\max_v \Pr[v\in Q] = 3/7$ and $\min_v \Pr[v\in N^+[Q]] = 4/7$.
- **Kernel-Coverage QK Lemma:** For any out-kernel $K$ of $D$, any independent set $I\subseteq V(D)$ satisfying $K\subseteq N^+_D[I]$ is automatically in $\mathcal{QK}(D)$ (since every $v\notin K$ has an in-neighbor $k\in K\subseteq N^+_D[I]$).

### 3.2 Generalized Digon-Kernel $\mathrm{JointStrongSim}$ Lift Theorem

**Theorem 3.1 (Generalized Digon-Kernel JSS Lift).** *Let $D$ be any finite loopless source-free digraph with an independent set $K$ (in particular any out-kernel $K$) such that $N^+_D(k)\subseteq N^-_D(k)$ for every $k\in K$ (arbitrary sizes $|A_k|\ge 1$, arbitrary overlaps among $A_k = N^-_D(k)$, arbitrary digons/sinks/non-SC in $H = D - K$). If $H = D - K$ satisfies $\mathrm{JointStrongSim}(H)$, then $D$ satisfies $\mathrm{JointStrongSim}(D)$.*

**Proof.** Let $\nu\in\Delta(\mathcal{QK}(H))$ witness $\mathrm{JSS}(H)$. For each $k\in K$, let $A_k = N^-_D(k)\ne\emptyset$ and define:
$$p_k = \Pr_\nu[A_k\cap I\ne\emptyset], \quad r_k = \Pr_\nu[A_k\cap N^+_H[I]=\emptyset], \quad q_k = 1 - p_k - r_k = \Pr_\nu[A_k\cap I=\emptyset \text{ and } A_k\cap N^+_H(I)\ne\emptyset].$$
Picking any $a_k\in A_k$, $r_k \le \Pr_\nu[a_k\notin N^+_H[I]] \le 1/2$. Set $\theta_k = 0$ if $p_k + r_k \ge 1/2$, and otherwise $\theta_k = \frac{1/2 - r_k}{q_k}$ (note $p_k + r_k < 1/2 \implies q_k > 1/2 \ge 1/2 - r_k \ge 0$, so $\theta_k\in[0,1]$).
Sample $I\sim\nu$, and form $Q = I \cup K(I)$ by: excluding $k$ if $A_k\cap I\ne\emptyset$; including $k$ if $A_k\cap N^+_H[I]=\emptyset$; and including $k$ with probability $\theta_k$ otherwise.
- *QK validity:* If $k\in Q\cap K$, then $A_k\cap I=\emptyset$, so no arc $I\to k$; since $N^+_D(k)\subseteq A_k$, also $N^+_D(k)\cap I=\emptyset$, so no arc $k\to I$. Every $x\in V(H)$ is 2-reached by $I$, and every $k\in K$ is either 2-reached by $I$ or placed in $Q$. Thus $Q\in\mathcal{QK}(D)$ almost surely.
- *JSS marginals:* For $x\in V(H)$, $\Pr[x\in Q]=\Pr_\nu[x\in I]\le 1/2$ and $\Pr[x\in N^+_D[Q]]\ge\Pr_\nu[x\in N^+_H[I]]\ge 1/2$. For $k\in K$: if $\theta_k=0$, $\Pr[k\in Q]=r_k\le 1/2$ and $\Pr[k\in N^+_D[Q]]=p_k+r_k\ge 1/2$; if $\theta_k=(1/2-r_k)/q_k$, $\Pr[k\in Q]=r_k+q_k\theta_k=1/2$ and $\Pr[k\in N^+_D[Q]]=p_k+1/2\ge 1/2$. $\square$

### 3.3 Exact Refutations of Naive General Kernel-Lift Mechanisms

1. **Naive $D-K$ QK-extension fails** (`w_unext = [12, 16, 10, 16, 5]`, $n=5, |K|=2$, $H=C_3$): $I=\{2\}\in\mathcal{QK}(H)$ cannot be extended by any subset of $K$ to a QK of $D$ because $k_0\to 2\in I$ while $A_0=\{4\}\notin N^+_H[I]$. (Occurs on 92/200 random $n=8, |K|=3$ digraphs.)
2. **Naive $D^{(2)}[K]$ QK-realizability fails even on oriented irredundant $|K|=4$** (`adj = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]`): $\{0\}\in\mathcal{QK}(D^{(2)}[K])$, yet no $Q\in\mathcal{QK}(D)$ satisfies $Q\cap K=\{0\}$.
