# Independent Audit of Lane 145, Composite-Order 3-Regular Oriented Circulants, and Universal $n \le 8$ `StrongSim` Closure

**Directory:** `scratch/sqk-lane-audit-l145-and-circulants/`  
**Verifier:** `verify_all.py` (self-contained, pure `int` / `fractions.Fraction`, zero floating-point arithmetic; 5/5 suites PASS, exit code 0)  
**Tracked repo edits:** None (`git status -s` shows only `?? scratch/`).

---

## Executive Summary (Strict Epistemic Separation)

### (A) PROVED Theorems & Independent Audits
1. **Independent Audit of Lane 145 (`sc_599e9a9b00b6295dfdfc8ed47dd09950f9f608d8f4810f0257770f54a8f82bf1`, `thr_f11deec2495d48ebae86560130b74810`):**
   - **Theorem 1.1 (Multi-Layer Core-Sink Lifting):** **100% AIRTIGHT** across arbitrary digons, multi-layer downstream DAGs, and even/odd parity. Both $\mathrm{Sim}(D_0) \implies \mathrm{Sim}(D) \implies |Q| \le \lfloor n/2 \rfloor$ and $\mathrm{StrongSim}(D_0) \implies \mathrm{StrongSim}(D)$ hold unconditionally via iterative 1-sink $\alpha$-randomization.
   - **Theorem 1.2 (Sink-Bearing Min-CE Barriers):**
     - **(a) Odd-order barrier** ($|V(D)|$ odd) and **(b) Depth-1 sink barrier** ($D_0 = D - Z$ is already sink-free, proved by deleting $N^+_D[u]$): **100% AIRTIGHT** with arbitrary digons.
     - **(c) Private-sink barrier ($k \ge 2$ private sinks $Z_u$):** **AIRTIGHT WITH ONE MINOR SCOPING REFINEMENT.** Every QK $Q'$ of $D' = D - Z_u$ of size $\le \lfloor n/2 \rfloor - 1$ must satisfy $u \notin N^+_{D'}[Q']$ and $Q' \cap N^+_{D'}(u) \neq \emptyset$. Note that $N^+_{D'}(u) = N^+_{D_0}(u) \cup (N^+_D(u) \cap (Z \setminus Z_u))$, so if $u$ also has a *shared* (non-private) sink $z' \in Z \setminus Z_u$, then $Q'$ can intersect $\{z'\}$ rather than $N^+_{D_0}(u)$ (verified by an explicit 5-vertex $D'$ witness in `verify_all.py` Suite 1). When all sinks of $u$ are private (e.g., `P7_3sinks`), $N^+_{D'}(u) = N^+_{D_0}(u)$ holds verbatim.
   - **Theorem 1.3 & Corollary 1.4 (Universal $n \le 7$ `StrongSim` Closure):** **100% AIRTIGHT** (independently re-enumerated and verified in Suite 2).
   - **Theorem 2.1 (All Prime-Order 3-Regular Oriented Circulants $\mathrm{Circ}(p, \{a,b,c\}), p \ge 7$):** **100% AIRTIGHT.** Verified exact identity $8N_+ = (p-1) + D(r_1) + D(r_2) + D(r_3)$, impossibility of all three ratios lying in $\{-3, -3^{-1}\}$ for $p \ge 11$, closed-form $D(-3) = -(p-1)/3$ ($p \equiv 1 \pmod 6$) and $-(p-5)/3$ ($p \equiv 5 \pmod 6$), Parseval evaluation $I(a,b) = \frac{\mathrm{sgn}(a)}{|a|b}\mathbf{1}[a,b\text{ odd}]$, Riemann-sum error $< 8/\sqrt{p}$, exact rational threshold check $8/\sqrt{3701} + 1/(3\cdot 3701) < 2/15$, and all 512 primes $11 \le p \le 3700$ (0 violations; worst non-$\{-3,-3^{-1}\}$ ratio $-1/4$ at $p=17, r=10$).
   - **Proposition 2.2 (Vertex-Transitive $d$-Regular `StrongSim` Characterization):** **100% AIRTIGHT** (holds for arbitrary digons as well).
2. **NEW Theorem 2.2 (Unconditional Composite-Order 3-Regular Oriented Circulant Reductions & Quotient Half-Circle Equivalence):**
   - **Equivalence Lemma (Unrestricted Multiplier $\iff$ Quotient Half-Circle):** For any integer $n \ge 2$ and $S = \{a,b,c\} \subseteq \{1, \dots, n-1\}$, there exists a divisor $q \mid n$ ($q \ge 2$) and $u' \in \mathbb{Z}_q^\times$ with $u' S \bmod q \subseteq \{1, \dots, \lfloor q/2 \rfloor\}$ **if and only if** there exists an unrestricted multiplier $u \in \{1, \dots, n-1\}$ with $u S \bmod n \subseteq \{1, \dots, \lfloor n/2 \rfloor\}$. Any such $(q, u')$ yields an explicit 2-acyclic partition $A = \{x : (u'x \bmod q) < \lceil q/2 \rceil\}, B = V \setminus A$, hence a 2-Disjoint-QK $N^+$-Cover and `StrongSim`.
   - **Unconditional Closure Families:** $\mathrm{Circ}(n, \{a, b, c\})$ is unconditionally closed (2-acyclic $\implies$ `StrongSim` $\implies$ Full Integral SQK) whenever:
     1. $\gcd(a, b, c, n) = d > 1$ (reduces by vertex-disjoint union of $d$ copies to $n/d$),
     2. $n$ has any prime divisor $p \ge 11$ with $p \nmid abc(a+b)(a+c)(b+c)$ (via $q = p$ + Lane 145 Theorem 2.1 for $|S \bmod p|=3$, or the 1-line pair lemma for $|S \bmod p| \le 2$),
     3. $2 \mid n$ and either (i) $a, b, c$ are all odd ($q = 2$, bipartite), or (ii) some pair differs by $n/2$ (pullback from $\mathrm{Circ}(n/2, S \bmod (n/2))$ which has $|S \bmod (n/2)| \le 2$ and no $K_3^{\leftrightarrow}$, hence is 2-acyclic), or
     4. any divisor $q \mid n$ has $0 \notin S \bmod q$ and $\mathrm{Circ}(q, S \bmod q)$ is 2-acyclic.
3. **NEW Theorem 3.1 & Corollary 3.2 (Universal $n \le 8$ `StrongSim` Closure — Zero Degree Bound):**
   - **Every** finite loopless source-free digraph $D$ on $n \le 8$ vertices (arbitrary digons, arbitrary sinks, zero degree bound) satisfies **`StrongSim(D)`** (and hence Full Integral SQK).
   - **Corollary 3.2:** By Theorem 1.1 (Multi-Layer Core-Sink Lifting), **every** minimum-order counterexample $D$ to Full Integral SQK (arbitrary digons & sinks, zero degree bound) has maximal sink-free core $D_0 = D - Z$ of order **$|V(D_0)| \ge 9$** (strengthening Lane 145 Corollary 1.4's $|V(D_0)| \ge 8$ unconditionally).

### (B) Exact Finite Certificates
1. **Universal $n \le 8$ `StrongSim` Certificate (`verify_all.py` Suites 2 & 5):**
   - Non-isomorphic tournaments $n = 1 \dots 8$: `1, 1, 2, 4, 12, 56, 456, 6880` (exact match to OEIS A000568).
   - Exhaustive non-2-acyclic oriented isomorphism classes via tournament-to-subdigraph arc-deletion BFS:
     - $n \le 6$: **0** classes.
     - $n = 7$: **5** classes (4 with 2-Disjoint-QK $N^+$-Cover + $P_7$ with exact $\beta = 4/7$).
     - $n = 8$: **11,420** classes: **11,052** admit a 2-Disjoint-QK $N^+$-Cover, **348** have a source vertex, and **all 20** remaining source-free classes satisfy `StrongSim` in exact `Fraction` arithmetic ($\min \beta = 1/2$).
2. **Prime-Order 3-Regular Circulants (`verify_all.py` Suite 3):**
   - All **512** primes $11 \le p \le 3700$: 0 violations of $3D(r) > -(p-1)$ ($r \notin \{-3, -3^{-1}\}$) and 0 violations of $3D(r) \ge -(p-1)$ ($r \in \{-3, -3^{-1}\}$).
3. **Composite-Order 3-Regular Oriented SC Circulants (`verify_all.py` Suite 4 + C++17 exhaustive scans):**
   - $7 \le n \le 30$ (pure Python `verify_all.py` Suite 4): **1,760** SC orbits; exact **5** fail Quotient Half-Circle:
     - $(7, \{1,2,4\})$ ($P_7$: non-2-acyclic, `StrongSim` $\beta = 4/7$, $Q_0 = \{0\}$),
     - $(9, \{1,4,6\})$ (non-2-acyclic, `StrongSim` $\beta = 7/9$, $Q_0 = \{0, 2\}$; also admits 2-Disjoint-QK $N^+$-Cover $Q_1 = \{0,2\}, Q_2 = \{5,7\}$),
     - $(12, \{1,4,9\})$ (**2-acyclic**, `StrongSim` $\beta = 8/12$, $Q_0 = \{0,2\}$),
     - $(15, \{1,6,10\})$ (**2-acyclic**, `StrongSim` $\beta = 8/15$, $Q_0 = \{0,2\}$),
     - $(15, \{1,10,12\})$ (**2-acyclic**, `StrongSim` $\beta = 11/15$, $Q_0 = \{0,2,4,6\}$).
   - $7 \le n \le 60$ (`probe_composite_circulants.cpp`): **17,324** SC orbits, exact same **5** Quotient-HC exceptions (0 for $16 \le n \le 60$).
   - $61 \le n \le 120$ (exhaustive C++17 scan): **6,867,064** raw oriented SC triples, **0** Quotient-HC failures.
   - **Hence ALL 3-regular oriented circulants $\mathrm{Circ}(n, \{a,b,c\})$ for $7 \le n \le 120$ are certified `StrongSim` (and 2-acyclic except $P_7$ and $\mathrm{Circ}(9, \{1,4,6\})$).**

### (C) Remaining Open Frontier (NOT Proved Unconditionally)
- **General composite-order 3-regular oriented circulants ($n > 120$)** in the residual case where *every* prime divisor $p \mid n$ either lies in $\{2, 3, 5, 7\}$ or divides $abc(a+b)(a+c)(b+c)$ (and $2 \mid n$ is neither all-odd nor has a pair differing by $n/2$). While 0/6,867,064 triples fail Quotient Half-Circle for $61 \le n \le 120$ (and 0 for $16 \le n \le 120$), an unconditional analytic proof for all composite $n > 120$ remains open.
- **Universal `StrongSim` at $n \ge 9$** remains open (forcing $|V(D_0)| \ge 9$ for any Full Integral SQK counterexample).

---

## Detailed Proofs

### 1. Proof of Theorem 2.2 (Quotient Half-Circle Equivalence & Unconditional Composite Closures)
**Equivalence Lemma:** Let $n \ge 2$ and $u \in \{1, \dots, n-1\}$. Set $d = \gcd(u, n) < n$, $q = n/d \ge 2$, and $u' = u/d \in \mathbb{Z}_q^\times$. For any integer $s$:
```math
(u s) \bmod n = d \cdot \big((u' s) \bmod q\big).
```
Clearly $(u s) \bmod n \ge 1 \iff (u' s) \bmod q \ge 1$. Moreover, since $(u s) \bmod n$ is a multiple of $d$, writing $r = (u' s) \bmod q$:
- If $q = 2k$ is even, $d r \le \lfloor d q / 2 \rfloor = d k \iff r \le k = \lfloor q/2 \rfloor$.
- If $q = 2k + 1$ is odd, $\lfloor d q / 2 \rfloor = d k + \lfloor d/2 \rfloor \lt d(k+1)$, so $d r \le \lfloor d q / 2 \rfloor \iff r \le k = \lfloor q/2 \rfloor$.

Hence $u S \bmod n \subseteq \{1, \dots, \lfloor n/2 \rfloor\} \iff u' S \bmod q \subseteq \{1, \dots, \lfloor q/2 \rfloor\}$.

**2-Acyclicity of Quotient Half-Circle:** Given $(q, u')$ with $u' S \bmod q \subseteq \{1, \dots, \lfloor q/2 \rfloor\}$, partition $V(\mathbb{Z}_n) = A \sqcup B$ by $A = \{x \in \mathbb{Z}_n : (u' x \bmod q) \lt \lceil q/2 \rceil\}$ and $B = V \setminus A$. Let $y = u' x \bmod q$ and $r = u' s \bmod q \in \{1, \dots, \lfloor q/2 \rfloor\}$:
- Inside $A$: $0 \le y \le \lceil q/2 \rceil - 1$. Then $y + r \le (\lceil q/2 \rceil - 1) + \lfloor q/2 \rfloor = q - 1 \lt q$, so no wrap-around modulo $q$ occurs; every arc staying in $A$ strictly increases $y$, hence $A$ is acyclic.
- Inside $B$: $\lceil q/2 \rceil \le y \le q - 1$. If $y + r \ge q$, then $(y + r) \bmod q = y + r - q \le \lfloor q/2 \rfloor - 1 \lt \lceil q/2 \rceil$, landing in $A$. Thus every arc staying in $B$ has $y + r \lt q$ and strictly increases $y$, hence $B$ is acyclic.

**Unconditional Composite Families:**
1. If $d = \gcd(a,b,c,n) > 1$, the cosets of $d\mathbb{Z}_n$ decompose $\mathrm{Circ}(n, S)$ into $d$ vertex-disjoint copies of $\mathrm{Circ}(n/d, \{a/d, b/d, c/d\})$.
2. If $p \mid n$, $p \ge 11$, and $p \nmid abc(a+b)(a+c)(b+c)$, then $S_p = S \bmod p \subseteq \{1, \dots, p-1\}$ has no $0$ and no digon. If $|S_p| = 3$, Lane 145 Theorem 2.1 gives $u' \in \mathbb{Z}_p^\times$ with $u' S_p \bmod p \subseteq \{1, \dots, (p-1)/2\}$. If $|S_p| = 1$, $u' = a^{-1} \bmod p$ gives $\{1\}$. If $|S_p| = 2$ (say $\{1, r\}$ after scaling by $a^{-1}$, with $r \in \{2, \dots, p-2\}$): if $r \le (p-1)/2$ take $u' = 1$; else let $s = p - r \in \{2, \dots, (p-1)/2\}$ and $u' = \lfloor (p-1)/(2s) \rfloor + 1$: then $1 \le u' \le (p-1)/2$ (for $p \ge 5$) and $(p-1)/2 \lt u' s \le p - 1$, so $u' r \equiv p - u' s \in \{1, \dots, (p-1)/2\}$.
3. If $2 \mid n$ and $a,b,c$ are all odd, $(q, u') = (2, 1)$ gives $S \bmod 2 = \{1\}$. If $2 \mid n$ and $b - a \equiv n/2 \pmod n$, then $0 \notin S \bmod (n/2)$ and $a + c \not\equiv 0 \pmod{n/2}$ (since $a + c \equiv n/2 \pmod n$ would imply $b + c \equiv 0 \pmod n$, contradicting orientation). Thus $\mathrm{Circ}(n/2, S \bmod (n/2))$ has out-degree $\le 2$, no loops, and no $K_3^{\leftrightarrow}$, hence is 2-acyclic; pulling back its 2-acyclic coloring via $\mathbb{Z}_n \to \mathbb{Z}_{n/2}$ proves $\mathrm{Circ}(n, S)$ is 2-acyclic.

---

### 2. Proof of Theorem 3.1 & Corollary 3.2 (Universal $n \le 8$ `StrongSim` Closure)
Suppose for contradiction that $D$ is a minimum-order counterexample to Universal `StrongSim` on $n \le 8$ vertices (source-free, arbitrary digons & sinks, zero degree bound).
1. **Strongly Connected:** By Lane 122 Theorem A (SCC Reduction, audited airtight in Lane 125 `sc_1c850ee6d8a2c1cf1d90251752b6b94b9053914d437b18f3f163c83b31df4c8d`), $D$ must be strongly connected.
2. **Strictly Oriented (Zero Digons):** Suppose $D$ contains a digon $u \leftrightarrow v$. Since $D$ is strongly connected and $|V(D)| \ge 3$ (as $K_2^{\leftrightarrow}$ satisfies `StrongSim` via uniform $\{\{u\}, \{v\}\}$), at least one endpoint, say $v$, has an in-neighbor outside $\{u, v\}$, so $d^-_D(v) \ge 2$. Then $D' = D - (u, v)$ is source-free. Every QK $Q \in \mathcal{Q}(D')$ remains independent in $D$ (since $(v, u) \in A(D')$ forbids $\{u, v\} \subseteq Q$) and satisfies $N^+_D[Q] \supseteq N^+_{D'}[Q]$, $N^{++}_D[Q] \supseteq N^{++}_{D'}[Q] = V(D)$. Thus $\mathrm{StrongSim}(D') \implies \mathrm{StrongSim}(D)$ (matching Lane 128 Theorem 1.1). Repeating eliminates all digons, so $D$ is oriented.
3. **Non-2-Acyclic:** By Lane 101 (`sc_fd2e2b303907ef18120ed1dc464d711ffe4911258d28e7a24a84b342b84ecda4`, audited in Lane 104 `sc_4a59177f987147d87abfc5dc86ff3b55a572ae8e75801de874aa1938792b6fae`), every 2-acyclic (2-OKP) source-free digraph admits a 2-Disjoint-QK $N^+$-Cover and hence satisfies `StrongSim`. Thus $\vec{\chi}(D) \ge 3$.
4. **Exhaustive $n \le 8$ Closure:** Every oriented $n$-vertex digraph is a spanning subdigraph of an $n$-vertex tournament, and non-2-acyclicity is monotone under arc addition. Therefore arc-deletion BFS starting from all non-isomorphic non-2-acyclic $n$-vertex tournaments visits every isomorphism class of non-2-acyclic oriented $n$-vertex digraphs. By `verify_all.py` Suites 2 & 5 (exact canonical labeling verified against OEIS A000568 `1, 1, 2, 4, 12, 56, 456, 6880`), for $n \le 6$ there are 0 classes; for $n = 7$ all 5 classes satisfy `StrongSim`; and for $n = 8$, among all 11,420 classes, 11,052 admit a 2-Disjoint-QK $N^+$-Cover, 348 have a source, and all 20 remaining source-free classes satisfy `StrongSim` in exact `Fraction` arithmetic ($\min \beta = 1/2$). Contradiction!
5. **Corollary 3.2:** If $D$ is any minimum-order counterexample to Full Integral SQK, then by Theorem 1.1 its maximal sink-free core $D_0$ must fail `StrongSim(D_0)`, forcing $|V(D_0)| \ge 9$.

---

## Artifacts in `scratch/sqk-lane-audit-l145-and-circulants/`
- `verify_all.py`: Self-contained pure integer / `fractions.Fraction` verifier (5/5 suites PASS, exit code 0).
- `probe_composite_circulants.cpp`: C++17 exhaustive Quotient Half-Circle & `StrongSim` scanner for $7 \le n \le 60$ (17,324 SC orbits).
- `probe_n7_n8_strongsim.cpp`: C++17 exhaustive tournament & non-2-acyclic oriented digraph classifier for $n \le 8$.
- `REPORT.md`: This report.
