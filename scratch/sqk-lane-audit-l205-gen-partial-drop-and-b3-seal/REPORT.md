# SQK Lane 208 — Independent Audit of Lane 205, Two-Sided Covered-Source Generalized Partial-Drop ($\Delta^- \le 2$), & Final Micro-Cases of $|V \setminus K(D)| \le 3$

**Directory:** `scratch/sqk-lane-audit-l205-gen-partial-drop-and-b3-seal/`  
**Verifier:** `verify_all.py` (exact integer / `fractions.Fraction` arithmetic, 4/4 suites PASS, exit 0)  
**C++17 Screen:** `screen_din2.cpp` (exhaustive $n = 3 \dots 6$ $\Delta^- \le 2$ SC + random oriented 2-in-regular SC $n = 7 \dots 12$)

---

## Executive Summary

1. **Target 1 — Independent Audit of Lane 205 (`sc_1f9542b176d04e45ca76ebdfd1faefa0497396eb5ef3a166d25154de9714e978`):**
   - **Repaired Theorem 3.2A''** ($N^-(v^*) \ne \emptyset$ and $D[V \setminus K(D)]$ semicomplete $\implies$ Outcome II): **100% AIRTIGHT.** Independently verified all four sharp 4-vertex refutations of unconditioned Outcome II (`W1_C4`, `W2_SC_a2_K1`, `W3_SC_a2_K2`, `W4_SemiB_NonSF`), proved the 5-line $R_2$-Landau-king proof including the $S = \emptyset$ and $b = w^*$ edge cases, and verified 1,000/1,000 random/adversarial instances (225 with $\alpha \ge 3$, 911 with digons, 412 with sinks, 160 with $S = \emptyset$).
   - **New Theorem 2.A (Generalized Partial-Drop $(A_1, A_2)$ JSS Lift):** **100% AIRTIGHT.** Independently verified every region of $V(D)$ (including $x \in N^+(A_1) \setminus N^+[A_2]$ under partial drops, multiple in-neighbors in $A_1$, digons in $A_1 \leftrightarrow A_2$, shared external in-neighbors $u_a$, and empty $D_i$), plus 81 exact `Fraction` constructive lifts (40 purely oriented 2-in-regular SC + 40 general $\Delta^- \le 2$ SC + explicit 7-vertex shared-$u_a$ witness `W7_shared_ua`).
   - **New Theorem 2.B (Covered-Source Partial-Drop Digon Lift):** **100% AIRTIGHT** (noting that $D$ source-free is needed so every $s \in S_2$ has an in-neighbor in $N^+(a_2)$ and is 2-covered by $a_2$ when $u_2 \notin Q_2$). Verified constructively on 20/20 exact `Fraction` lifts (8 with $u_2$ present, 12 with $u_2$ absent).
   - **New Theorem 3.1++ (Unified $z_1$-Closure for $K_2 + K_1$):** **TWO SHARP AUDIT CATCHES IDENTIFIED:**
     - **Catch 1 (Micro-Case 2 is real, not vacuous):** Although unobserved in random sampling (0/200 in L205; 0/500 in our unguided probe), targeted search yields 23 real 8-vertex $K_2 + K_1$ digraphs (explicit witness `W8_MC2`) where $x = 4 \in A_1 \setminus N^-(0)$ has both $N_0^+(4) = \{5\}$ and $N_0^-(4) = \{6\}$ non-empty.
     - **Catch 2 ($N_1 \ne \emptyset$ non-uniform weight gap):** Using $\sigma$ (over $Q_s = \{z_1, s\}$ for $s \in \tilde{S}$) separately from $P'$-SoS $\nu'$ leaves a gap whenever $p(N_1) > p(0)$ and $p(N^+[z_1] \cap P) < p(A_1) < \frac{1}{2} p(P')$. Repaired by embedding $Q_s = \{z_1, s\}$ inside $\nu'$ (and handled globally for $\gamma \le 1/2$ by New Theorem 3.A below).

2. **Target 2 — Pushing Generalized Partial-Drop $(A_1, A_2)$ Toward Universal $\Delta^- \le 2$ `JointStrongSim`:**
   - Exhaustive C++17 screen of all $\Delta^- \le 2$ SC digraphs ($n = 3 \dots 6$; 460,923 sym-broken SC at $n = 6$) and 1,350 random oriented 2-in-regular SC digraphs ($n = 7 \dots 12$) against all audited reductions (Digon + 1-Triangle + Half-Blocker R2, Source-Absorbed Serial-Star R3, Gen-PD R4, Covered-Source Digon R5).
   - **PROVED NEW Theorem 2.C (Two-Sided Covered-Source Generalized Partial-Drop $(A_1, A_2)$ JSS Lift):** Generalizes Theorem 2.A and Theorem 2.B simultaneously to arbitrary disjoint independent sets $(A_1, A_2)$ where **both** $D - N^+[A_1]$ and $D - N^+[A_2]$ may have non-empty source sets $S_1, S_2$ covered by the never-dropped subsets $A_i^{\mathrm{safe}}$. Cuts $n = 6$ exhaustive escapers by **66.2%** (22,860 $\to$ 7,716), cuts $n = 6$ 2-in-regular escapers by **87.1%** (186 $\to$ 24, or 0.0052% of all SC), and cuts $n = 7 \dots 12$ oriented 2-in-regular SC escapers by **88.7%** (10.44% $\to$ 1.19%, reaching **0%** at $n = 12$). Verified on 60/60 exact `Fraction` lifts (27 strictly two-sided $S_1, S_2 \ne \emptyset$).
   - **Anatomy of $d^-(u) = 1$ & remaining escapers:** Directed odd cycles $C_{2k+1}$ (e.g. $C_3$) have $d^-(u) = 1$ everywhere and cannot be reduced to 2-in-regular SC digraphs (though they satisfy JSS directly). At $n = 3, 4$ there are **0** 2-in-regular escapers; at $n = 5$ the only 2-in-regular escaper is $C_5(1, 2)$ (regular tournament); at $n = 6$ only 24/460,923 are 2-in-regular (e.g. the 2-regular oriented octahedron).

3. **Target 3 — Progress & Sharp Obstructions on the Final Two Micro-Cases of $|V \setminus K(D)| \le 3$ ($\alpha \le 2$):**
   - **Sharp Refutation of $v^*$-Avoiding `StrongSim` in Micro-Case 1:** Explicit 8-vertex source-free $\alpha = 2$ $K_2 + K_1$ witness `W8_MC1_2_5` with $U(0) \cap U(1) = \{3\}$ where $v^*$-avoiding `StrongSim` fails on **both** $V \setminus \{v^*\}$ and $P' = V \setminus \{0, v^*\}$ with exact optimum $t^* = \frac{2}{5} < \frac{1}{2}$, whereas the exact Micro-Case 1 JSS LP ($\Pr[v^* \in Q] \le \frac{1}{2}$) achieves $t^* = \frac{5}{8} > \frac{1}{2}$ (and passes 200/200 adversarial singleton-$U(0) \cap U(1)$ instances with $\min t^* = \frac{3}{5}$).
   - **PROVED NEW Theorem 3.A (50/50 $v^*$-Balance + $K_P$-SoS Closure):** For **any** $z_1 \in U(0) \cap U(1)$ and **any** $m(z_1) \in [0, m(M)]$ (including $\beta = m(v^*)/m(M) = 1$), $\mu = \frac{1}{2} \delta_{Q^*(z_1)} + \frac{1}{2} \nu_{K_P}$ (using 4-line randomized 0-FP SoS on $K_P$ alone, which has $m(Q) = 0$) satisfies $\mathbb{E}_\mu[m(Q)] \le \frac{1}{2} m(M)$ unconditionally and seals **both** Micro-Case 1 and Micro-Case 2 whenever $\gamma := p(K_P \setminus N^+[Q^*(z_1)]) / p(K_P) \le \frac{1}{2}$ (or $c_B \ge \min(\frac{1}{2} p(B), (\gamma - \frac{1}{2}) p(K_P))$). Verified on 100/100 exact `Fraction` Farkas checks at $\beta = 1$.

---

## Section 1: Independent Audit of Lane 205 (`sc_1f9542b176d04e45ca76ebdfd1faefa0497396eb5ef3a166d25154de9714e978`)

### 1.1 Repaired Theorem 3.2A'' (Outcome II for $N^-(v^*) \ne \emptyset$ + Semicomplete $B$)

**Verdict:** **100% AIRTIGHT.**

**Theorem (Repaired 3.2A'').** Let $D = (V, A)$ be a finite loopless digraph (arbitrary $\alpha(D)$, digons and sinks allowed), $v^* \in V(D)$, and $S \subseteq V(D)$ with $v^* \in \bigcap_{b \in S} U(b)$. If (i) $N^-(v^*) \ne \emptyset$ and (ii) $D[B]$ is semicomplete where $B := V(D) \setminus K(D)$, then there exists $w \in K(D) \setminus \{v^*\}$ with $N^-(w) \cap S = \emptyset$.

**Proof (5 lines, all edge cases checked).**
Let $R := \{x \in V(D) \setminus \{v^*\} : N^-(x) \cap S = \emptyset\}$ and assume for contradiction that $R \cap K(D) = \emptyset$, so $R \subseteq B$. Note $S \subseteq B$ (every $b \in S$ has $v^* \in U(b)$). For every $y \in N^-(v^*)$, $y \ne v^*$ (loopless) and $N^-(y) \cap S = \emptyset$ (else $b \to y \to v^*$ contradicts $v^* \in U(b)$); hence $\emptyset \ne N^-(v^*) \subseteq R_2 \subseteq R \subseteq B$, where $R_2 := \{x \in R : d_D(x, v^*) \le 2\}$. Since $D[B]$ is semicomplete, $D[R_2]$ is non-empty and semicomplete, so by Landau's Theorem $D[R_2]$ has a king $w^* \in R_2$. For any $z \in V(D)$:
- If $z = v^*$ or $z \in R_2$: $d_D(w^*, z) \le 2$ directly.
- If $z \notin R \cup \{v^*\}$: there exists $b \in S \subseteq B$ with $b \to z$ (vacuous if $S = \emptyset$). If $b = w^*$, then $w^* \to z$; otherwise $b \not\to w^*$ (as $w^* \in R$) and semicompleteness of $D[B]$ force $w^* \to b \to z$, so $d_D(w^*, z) \le 2$.
- If $z \in R \setminus R_2$: then $z \in B$ and $d_D(z, v^*) > 2$. Either $w^* \to v^*$ (so $z \not\to w^*$, forcing $w^* \to z$ in $D[B]$) or $\exists y \in N^-(v^*) \subseteq R_2 \subseteq B$ with $w^* \to y \to v^*$ (so $z \ne y$ and $z \not\to y$, forcing $y \to z$ in $D[B]$ and hence $w^* \to y \to z$).
Thus $w^* \in K(D) \cap R$, contradiction. $\square$

**Four Sharp 4-Vertex Refutations of Unconditioned Outcome II** (verified in Suite 1.1):
- `W1_C4`: $0 \to 1 \to 2 \to 3 \to 0$ (SF, oriented, $K = \emptyset$, $v^* = 0$, $S = \{1\}$).
- `W2_SC_a2_K1`: $0 \to 1, 2;\ 1 \to 0;\ 2 \to 3;\ 3 \to 1$ (SF, SC, $\alpha = 2$, $K = \{0\}$, $v^* = 0$, $S = \{2\}$).
- `W3_SC_a2_K2`: $0 \to 1, 3;\ 1 \to 2, 3;\ 2 \to 1;\ 3 \to 0$ (SF, SC, $\alpha = 2$, $K = \{0, 1\}$, $B = \{2, 3\}$ non-adjacent, $v^* = 0$, $S = \{2\}$; only other king $1$ has $2 \to 1$).
- `W4_SemiB_NonSF`: $0 \to 1, 2, 3;\ 1 \to 2 \to 3 \to 1$ (non-SF source $v^* = 0$, $B = \{1, 2, 3\}$ semicomplete, $S = \{1, 2, 3\}$).

### 1.2 New Theorem 2.A (Generalized Partial-Drop $(A_1, A_2)$ JSS Lift)

**Verdict:** **100% AIRTIGHT.**

Let $A_1, A_2 \subseteq V(D)$ be disjoint non-empty independent sets with $A_2 \subseteq N^+(A_1)$, $A_1 \subseteq N^+(A_2)$, $|N^-(a) \setminus N^+[A_i]| \le 1$ for all $a \in A_i$ (automatic when $\Delta^-(D) \le 2$, since every $a \in A_i$ has an in-neighbor in $A_{3-i} \subseteq N^+(A_i)$), and $D_i := D - N^+[A_i]$ source-free with $\mathrm{JSS}(D_i)$ witnessed by $\mu_i$ ($i = 1, 2$). Setting $Q'_i := Q_i \cup (A_i \setminus N^+(Q_i))$ and $\mu := \frac{1}{2} \tilde{\mu}_1 + \frac{1}{2} \tilde{\mu}_2$:
- **QK validity:** $Q'_i$ is independent (no arcs from $A_i$ to $V(D_i)$ and any $a \in A_i \cap N^+(Q_i)$ is dropped); every $v \in V(D_i)$ is 2-covered by $Q_i$, every $a \in A_i$ is 0- or 1-covered, and every $x \in N^+(A_i)$ with $a \to x$ ($a \in A_i$) is 1-covered if $a \in Q'_i$ or 2-covered via $u \to a \to x$ if $a \in N^+(Q_i)$.
- **$\Pr_\mu[x \in Q'] \le \frac{1}{2}$:** For $x \in A_i$, $\Pr[x \in Q'_i] \le 1$ and $\Pr[x \in Q'_{3-i}] = 0$ (since $A_i \subseteq N^+(A_{3-i})$ and $A_1 \cap A_2 = \emptyset$). For $x \notin A_1 \cup A_2$, $\Pr[x \in Q'_i] \le \frac{1}{2}$ in each branch.
- **$\Pr_\mu[x \in N^+[Q']] \ge \frac{1}{2}$:**
  - $x \in A_i$: $\Pr[x \in N^+[Q'_i]] = 1$ (either $x \in Q'_i$ or $x \in N^+(Q_i)$), so average $\ge \frac{1}{2}$.
  - $x \in V(D_1) \cap V(D_2)$: $\ge \frac{1}{2}$ in both branches.
  - $x \in N^+(A_1) \setminus N^+[A_2]$ (critical partial-drop case): pick any single $a \in A_1 \cap N^-(x)$. Since $|N^-(a) \cap V(D_1)| \le 1$, $\Pr[a \in Q'_1] = \Pr[N^-(a) \cap Q_1 = \emptyset] \ge 1 - \frac{1}{2} = \frac{1}{2}$, so $\Pr[x \in N^+[Q'_1]] \ge \frac{1}{2}$ (multiple in-neighbors in $A_1$ only increase this probability; shared $u_a$ across different $a \in A_1$ does not affect the per-$x$ marginal!). In Branch 2, $x \in V(D_2)$ gives $\Pr[x \in N^+[Q'_2]] \ge \frac{1}{2}$. Average $\ge \frac{1}{2}$.
  - $x \in (N^+(A_1) \cap N^+(A_2)) \setminus (A_1 \cup A_2)$: $\ge \frac{1}{2}$ in both branches by the same single-in-neighbor bound.
- Verified in Suite 2.1 on 40 purely oriented 2-in-regular SC + 40 general $\Delta^- \le 2$ SC + explicit 7-vertex shared-$u_a$ / digon / multi-in-$A_1$ witness `W7_shared_ua` (81/81 exact `Fraction` PASS).

### 1.3 New Theorem 2.B (Covered-Source Partial-Drop Digon) & New Theorem 3.1++ (Unified $z_1$-Closure)

- **Theorem 2.B Verdict:** **100% AIRTIGHT** (explicitly noting $D$ must be source-free so every $s \in S_2$ has an in-neighbor in $N^+(a_2)$ and is 2-covered by $a_2$ when $u_2 \notin Q_2$). When $u_2$ exists and $u_2 \in Q_2$, $N^+(S_2) \cap V(D_2) \subseteq N[u_2] \setminus \{u_2\}$ guarantees $Q_2 \cup S_2$ is independent; when $u_2$ does not exist, $a_2$ is never dropped and $S_2$ is never added. Verified on 20/20 exact `Fraction` lifts in Suite 2.2 (8 with $u_2$ present, 12 with $u_2$ absent).
- **Theorem 3.1++ Verdict:** **PARTIAL / TWO CATCHES IDENTIFIED & ADDRESSED** (see Section 3 for the explicit real Micro-Case 2 witness `W8_MC2`, the $N_1 \ne \emptyset$ non-uniform weight gap repair, and New Theorem 3.A).

---

## Section 2: Pushing $\Delta^- \le 2$ `JointStrongSim` (Screen + New Theorem 2.C)

### 2.1 Exhaustive & Random Screen (`screen_din2.cpp`, `timeout 20s`)

We screened all symmetry-broken $\Delta^- \le 2$ SC digraphs for $n = 3 \dots 6$ and 1,350 random oriented 2-in-regular SC digraphs for $n = 7 \dots 12$ against the audited reductions:
- **R2:** Digon + 1-Triangle + Half-Blocker Independent-Set JSS Lift (L202 / L204)
- **R3:** Source-Absorbed Serial-Star JSS Lift (L204)
- **R4:** Generalized Partial-Drop $(A_1, A_2)$ JSS Lift (L205 Thm 2.A; subsumes `Pair-5050`)
- **R5:** Covered-Source Partial-Drop Digon Lift (L205 Thm 2.B)
- **NEW Thm 2.C:** Two-Sided Covered-Source Generalized Partial-Drop $(A_1, A_2)$ JSS Lift (proved below)

| Class / Order | SC Count | Prior Comb (R2–R5) Escapers | Prior Esc % | 2-in-reg Escapers (Prior) | Killed by **NEW Thm 2.C** | Remaining Escapers | Remaining Esc % | 2-in-reg Rem |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Exh $\Delta^- \le 2$ SC, $n=3$ | 13 | 1 | 7.69% | 0 | 0 / 1 | 1 | 7.69% | 0 |
| Exh $\Delta^- \le 2$ SC, $n=4$ | 217 | 8 | 3.69% | 0 | 0 / 8 | 8 | 3.69% | 0 |
| Exh $\Delta^- \le 2$ SC, $n=5$ | 7,645 | 312 | 4.08% | 4 | 222 / 312 (71.2%) | 90 | 1.18% | 4 |
| Exh $\Delta^- \le 2$ SC, $n=6$ | 460,923 | 22,860 | 4.96% | 186 | 15,144 / 22,860 (66.2%) | 7,716 | 1.67% | **24** (0.0052%) |
| Rand ori 2-in-reg SC, $n=7$ | 300 | 25 | 8.33% | 25 | 21 / 25 (84.0%) | 4 | 1.33% | 4 |
| Rand ori 2-in-reg SC, $n=8$ | 300 | 33 | 11.00% | 33 | 28 / 33 (84.8%) | 5 | 1.67% | 5 |
| Rand ori 2-in-reg SC, $n=9$ | 300 | 39 | 13.00% | 39 | 38 / 39 (97.4%) | 1 | 0.33% | 1 |
| Rand ori 2-in-reg SC, $n=10$ | 300 | 33 | 11.00% | 33 | 28 / 33 (84.8%) | 5 | 1.67% | 5 |
| Rand ori 2-in-reg SC, $n=11$ | 100 | 7 | 7.00% | 7 | 6 / 7 (85.7%) | 1 | 1.00% | 1 |
| Rand ori 2-in-reg SC, $n=12$ | 50 | 4 | 8.00% | 4 | 4 / 4 (100.0%) | **0** | **0.00%** | **0** |
| **Total Rand Ori 2-in-reg ($n=7\dots 12$)** | **1,350** | **141** | **10.44%** | **141** | **125 / 141 (88.7%)** | **16** | **1.19%** | **16** |

**Anatomy of remaining escapers & $d^-(u)=1$ question:**
- Directed odd cycles $C_{2k+1}$ (e.g., $C_3$, the sole escaper at $n=3$) have $d^-(u) = 1$ at every vertex, so a $\Delta^- \le 2$ SC digraph with a $d^-(u)=1$ vertex cannot always be reduced to a 2-in-regular SC digraph (though $C_{2k+1}$ satisfies JSS directly via uniform maximum independent sets).
- At $n = 3, 4$, **0** 2-in-regular SC digraphs escape. At $n = 5$, all 4 2-in-regular escapers are isomorphic to the regular 5-vertex tournament $C_5(1, 2)$ ($\alpha = 1$, trivially JSS). At $n = 6$, 99.2% of prior escapers have $d^-(u) = 1$, and after New Theorem 2.C only 24/460,923 (0.0052%) are 2-in-regular (e.g., the 2-regular oriented octahedron `0->3,5; 1->0,4; 2->0,1; 3->1,5; 4->2,3; 5->2,4`).

### 2.2 NEW Theorem 2.C (Two-Sided Covered-Source Generalized Partial-Drop $(A_1, A_2)$ JSS Lift)

**Theorem 2.C.** Let $D = (V, A)$ be a finite loopless digraph (arbitrary digons and sinks allowed). Suppose there exist disjoint non-empty independent sets $A_1, A_2 \subseteq V(D)$ such that:
1. $A_2 \subseteq N^+(A_1)$ and $A_1 \subseteq N^+(A_2)$;
2. For each $i \in \{1, 2\}$, let $S_i$ be the set of sources of $D - N^+[A_i]$ (possibly empty) and $D_i := (D - N^+[A_i]) - S_i$. Suppose $D_i$ is source-free (possibly empty) and satisfies $\mathrm{JSS}(D_i)$ via $\mu_i$;
3. For each $i \in \{1, 2\}$ and all $a \in A_i$, $|N^-(a) \cap V(D_i)| \le 1$ (automatic whenever $\Delta^-(D) \le 2$, since $a$ has an in-neighbor in $A_{3-i} \subseteq N^+(A_i)$ disjoint from $V(D_i)$);
4. Let $A_i^{\mathrm{safe}} := \{a \in A_i : N^-(a) \cap V(D_i) = \emptyset\}$. Suppose $S_2 \subseteq N^+(A_1^{\mathrm{safe}})$, $S_1 \subseteq N^+(A_2^{\mathrm{safe}})$, and $S_i \subseteq N^+(N^+(A_i^{\mathrm{safe}}))$ for $i = 1, 2$.

Then $\mathrm{JSS}(D)$ holds via $\mu := \frac{1}{2} \tilde{\mu}_1 + \frac{1}{2} \tilde{\mu}_2$, where in Branch $i$ we sample $Q_i \sim \mu_i$ and set $Q'_i := Q_i \cup (A_i \setminus N^+(Q_i))$.

**Proof.**
- **Independence:** $Q_i \subseteq V(D_i) \subseteq V(D) \setminus N^+[A_i]$, so no arcs go from $A_i$ to $Q_i$, and every $a \in A_i \cap N^+(Q_i)$ is dropped; since $A_i$ and $Q_i$ are independent, $Q'_i$ is independent.
- **2-step coverage:** $V(D_i)$ is 2-covered by $Q_i \subseteq Q'_i$; every $a \in A_i$ is 0- or 1-covered and every $x \in N^+(A_i)$ is 1- or 2-covered; every $s \in S_i$ satisfies $a \to y \to s$ for some $a \in A_i^{\mathrm{safe}}$, and since $N^-(a) \cap V(D_i) = \emptyset$, $a \in Q'_i$ holds deterministically, so $s$ is 2-covered. Since $V(D) = V(D_i) \sqcup S_i \sqcup N^+[A_i]$, $Q'_i$ is a valid QK of $D$.
- **$\Pr_\mu[x \in Q'] \le \frac{1}{2}$:** For $x \in A_i$, $\Pr[x \in Q'_i] \le 1$ and $\Pr[x \in Q'_{3-i}] = 0$. For $x \notin A_1 \cup A_2$, $x \in Q'_i \iff x \in Q_i$ (0 if $x \notin V(D_i)$, else $\le \frac{1}{2}$).
- **$\Pr_\mu[x \in N^+[Q']] \ge \frac{1}{2}$:**
  - $x \in A_i$: $\Pr[x \in N^+[Q'_i]] = 1$, average $\ge \frac{1}{2}$.
  - $x \in S_{3-i}$: $x \in N^+(A_i^{\mathrm{safe}})$, and every $a \in A_i^{\mathrm{safe}}$ lies in $Q'_i$ with probability $1$, so $\Pr[x \in N^+[Q'_i]] = 1$, average $\ge \frac{1}{2}$.
  - $x \notin A_1 \cup A_2 \cup S_1 \cup S_2$: in each branch $i \in \{1, 2\}$, either $x \in V(D_i)$ (so $\Pr[x \in N^+[Q'_i]] \ge \frac{1}{2}$) or $x \in N^+(A_i)$ (pick $a \in A_i \cap N^-(x)$; by (3), $\Pr[a \in Q'_i] \ge 1 - \frac{1}{2} = \frac{1}{2}$). Average $\ge \frac{1}{2}$. $\square$

Verified constructively in Suite 3.1 on 60/60 exact `Fraction` lifts (30 purely oriented 2-in-regular SC + 30 general $\Delta^- \le 2$ SC, including 27 strictly two-sided $S_1, S_2 \ne \emptyset$).

---

## Section 3: Final Micro-Cases of $|V \setminus K(D)| \le 3$ ($\alpha(D) \le 2$, $K_2 + K_1$)

In the remaining subcase of $K_2 + K_1$ ($B = \{0, 1, 2\}$, $0 \not\sim 1, 2$, $1 \to 2$, $B \subseteq P$, $M \subseteq K$, $P \cap M = \emptyset$, $U(0) \cap U(1) \ne \emptyset$, $U(0) \cap U(2) \ne \emptyset$):

### 3.1 Sharp Obstruction to $v^*$-Avoiding `StrongSim` in Micro-Case 1 (`W8_MC1_2_5`)

Consider the 8-vertex source-free $\alpha(D) = 2$ $K_2 + K_1$ digraph `W8_MC1_2_5` with out-neighbor bitmasks `[64, 4, 224, 231, 15, 83, 146, 51]` ($B = \{0, 1, 2\}$, $K = \{3, 4, 5, 6, 7\}$, $U(0) \cap U(1) = U(0) \cap U(2) = \{3\} = \{v^*\}$).
- Exact `Fraction` LP shows that $v^*$-avoiding `StrongSim` fails on **both** $V \setminus \{v^*\}$ and $P' = V \setminus \{0, v^*\}$ with exact optimum **$t^* = \frac{2}{5} < \frac{1}{2}$** (witnessed by the directed 3-cycle $5 \to 6 \to 7 \to 5$ beating $4$, with $2 \to \{5, 6, 7\}$ and $p(2) = 2, p(5) = p(6) = p(7) = 1$).
- However, allowing $Q^*(v^*) = \{3\}$ with $\Pr[v^* \in Q] \le \frac{1}{2}$ achieves exact optimum **$t^* = \frac{5}{8} > \frac{1}{2}$** (Suite 4.1). Across 200 adversarial singleton-$U(0) \cap U(1)$ instances, the exact Micro-Case 1 LP ($\Pr[v^* \in Q] \le \frac{1}{2}$) passes **200/200** with $\min t^* = \frac{3}{5} > \frac{1}{2}$ (Suite 4.4).

### 3.2 Real Witness for Micro-Case 2 (`W8_MC2`)

Targeted search refutes the hope that Micro-Case 2 ($N_0^+(x) \ne \emptyset$ and $N_0^-(x) \ne \emptyset$ for $x \in A_1 \setminus N^-(0)$) is vacuously empty: `W8_MC2` (`adj = [32, 36, 96, 167, 14, 192, 139, 95]`) is a real 8-vertex source-free $\alpha = 2$ $K_2 + K_1$ digraph with $z_1 = 3 \in U(0) \cap U(1)$, $x = 4 \in A_1 \setminus N^-(0)$, $5 \in N_0^+(4)$, and $6 \in N_0^-(4)$. Exact Simplex certifies $\mathrm{JSS}(\mathrm{W8\_MC2})$ with $t^* = \frac{2}{3} > \frac{1}{2}$ (Suite 4.2).

### 3.3 NEW Theorem 3.A (50/50 $v^*$-Balance + $K_P$-SoS Closure)

**Theorem 3.A.** In the remaining subcase of $K_2 + K_1$, let $z_1 \in U(0) \cap U(1)$ be **arbitrary** (including singleton $U(0) \cap U(1) = \{v^*\}$ with $m(v^*) = m(M)$, $\beta = 1$!), let $Q^*(z_1) \in \{\{z_1\}, \{z_1, 0\}, \{z_1, 1\}, \{z_1, 2\}\}$ be its universal $B$-covering QK, and let $U^* := K_P \setminus N^+[Q^*(z_1)]$, $\gamma := p(U^*) / p(K_P)$ (with $\gamma = 0$ if $K_P = \emptyset$). Let $\nu_{K_P}$ be the 4-line randomized 0-FP SoS distribution on $K_P$ alone (pick $u \in K_P$ with prob $p(u)/p(K_P)$; if $R_u := N_{\mathrm{non}}(u) \cap K_P \ne \emptyset$, pick $v \in R_u$ with prob $p(v)/p(R_u)$ and output $\{u, v\}$, else $\{u\}$), and let $c_B := \mathbb{E}_{\nu_{K_P}}[p(N^+[Q] \cap B)]$. Then:
1. Every $Q \in \mathrm{supp}(\nu_{K_P})$ is a valid QK with $Q \subseteq K_P \subseteq P$, so $m(Q) = 0$; and $m(Q^*(z_1)) = m(z_1) \le m(M)$. Hence for every $\lambda \in [0, \frac{1}{2}]$, $\mu_\lambda := \lambda \delta_{Q^*(z_1)} + (1 - \lambda) \nu_{K_P}$ satisfies $\mathbb{E}_{\mu_\lambda}[m(Q)] = \lambda m(z_1) \le \frac{1}{2} m(M)$ **unconditionally**.
2. At $\lambda = \frac{1}{2}$:
   $$\mathbb{E}_{\mu_{1/2}}[p(N^+[Q])] \ge \frac{1}{2}\big(p(B) + (1 - \gamma) p(K_P)\big) + \frac{1}{2}\big(c_B + \frac{1}{2} p(K_P)\big) = \frac{1}{2} p(B) + \frac{1}{2} c_B + \frac{3 - 2\gamma}{4} p(K_P).$$
   Hence $\mu_{1/2}$ closes the Farkas dual unconditionally whenever **$\gamma \le \frac{1}{2}$** (or whenever $c_B \ge (\gamma - \frac{1}{2}) p(K_P)$), and $\mu_0 = \nu_{K_P}$ closes it whenever **$c_B \ge \frac{1}{2} p(B)$**.

This simultaneously seals **all** $\gamma \le \frac{1}{2}$ instances of **both** Micro-Case 1 (arbitrary $\beta \in (1/2, 1]$) and Micro-Case 2 (arbitrary $N_0^+(x), N_0^-(x)$ and $N_1 \ne \emptyset$), narrowing the final analytic residual of $|V \setminus K(D)| \le 3$ strictly to the regime $\gamma > \frac{1}{2}$ with $c_B < \min(\frac{1}{2} p(B), (\gamma - \frac{1}{2}) p(K_P))$. Verified on 100/100 exact `Fraction` Farkas checks at $\beta = 1$ in Suite 4.3.
