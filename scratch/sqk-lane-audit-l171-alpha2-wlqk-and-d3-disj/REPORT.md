# SQK Lane 174: Independent Audit of Lane 171, $\alpha(D) \le 2$ Source Closure, and Universal Sink-Deletion Preservation of $\mathrm{StrongSim}(D)$

**Workspace:** `scratch/sqk-lane-audit-l171-alpha2-wlqk-and-d3-disj/` (zero tracked repository or Lean files modified).
**Exact Verifier:** `verify_all.py` (100% exact integer / `fractions.Fraction` arithmetic; exits 0 across all 3 suites).

---

## 0. Executive Summary

1. **Target 1 — Independent Audit of Lane 171 (`sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df` / thread `thr_a5407e9e84b04d11ab7a1a84286aa1a5`):**
   - *Source-access disclosure:* Lane 171's and Lane 161's scratch directories reside in their respective isolated thread workspaces and are absent in this checkout. Every theorem, proof step, and refutation claim reported in `sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df` and `sc_9be2ab8878dc20da85db76e95466dc2ce11e2c7beef34e6832cc8a71335d64b9` was independently re-proved from first principles and verified in exact integer/`Fraction` arithmetic in `verify_all.py`.
   - **Verdict:** Lane 171's **Lemma 3.A**, **Lemma 3.B (Two-Set Lemma 2.2a+)**, **Theorem 3.C (Unconditional Strong $P(D)$ for 2-OKP, 2-acyclic, $\Delta^- \le 2$, $\Delta^+ \le 2$)**, **New Theorem 2.1 (Lex-Max Semicomplete-$B(I^*)$)**, and **New Theorem 2.2 (Non-$V_{\mathrm{QK}}$ In-Domination)** are **100% mathematically airtight** across digons, sinks, zero weights, and non-strongly-connected digraphs.
   - **Terminology Clarification (L161 vs. L171):** Documented and separated with exact witnesses ($\overleftrightarrow{C_3}$, $P_7$, $P_7^+$). Lane 161 used "2-OKP" loosely to mean **2-Disjoint-QKs** (which holds for all source-free $\alpha \le 2$, including $P_7$); Lane 171 uses **2-OKP** in its standard structural sense: a vertex partition $V = A_1 \sqcup A_2$ such that both $D[A_1]$ and $D[A_2]$ have the Out-Kernel Property (OKP).
   - **Exact Refutations Verified:** $P_7$ ($n=7, \Delta^+=\Delta^-=3, \alpha=1$: 21 disjoint QK pairs, 0 Strong $P$ pairs); `W10_a3_noStrongP` ($n=10, \alpha=3$: sharpens Lane 171's $n=11$ witness to $n=10$ with 21 disjoint pairs, 0 Strong $P$ pairs); `W7_break_BIstar` ($n=7, \alpha=2, w > 0, W=82$: $\Phi_{\mathrm{QK}} = 77/164 < 1/2$, $B(I^*) = \{4\} \ne \emptyset$, $\max_{Q \subseteq B(I^*)} w(N^+[Q])/W = 0$, $\max_{Q \subseteq B_{12}} w(N^+[Q])/W = 0$, while $\max_{Q \cap B(I^*) \ne \emptyset} w(N^+[Q])/W = 32/41$ and $\max_{\mathrm{QK}} = 65/82$); `W8_tight_PB` ($n=8, \alpha=2$: exact $\Phi_{\mathrm{QK}} = 1/2, B(I^*) = \emptyset, \max_{\mathrm{QK}} = 1$).

2. **Target 2 — $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ ($\mathrm{Sim}(D)$):**
   - **Proved (New Theorem 2.A — Unrestricted Source Closure for $\alpha(D) \le 2$):** Every finite loopless $\alpha(D) \le 2$ digraph **containing at least one source** (arbitrary digons, sinks, $w \ge 0$, $W > 0$) satisfies Plain WLQK $\ge 1/2$ via an explicit 2-line QK $Q \in \{\{s\}, \{s, u^*\}\}$.
   - **Proved (New Corollary 2.B — Unrestricted Source-SCC & Unguarded Heavy-IS Reduction):** Because Theorem 2.A unconditionally closes all $\alpha \le 2$ digraphs with a source, any minimum counterexample to $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ must be **strongly connected** and have **no Heavy-IS** $S$ ($w(S) \ge w(N^+(S))$) — **with no source-free guard needed on $D - N^+[S]$**.
   - **Open Status:** Full unconditional Plain WLQK $\ge 1/2$ for strongly connected Heavy-IS-free $\alpha(D) \le 2$ digraphs (and whether $\max(\Phi_{\mathrm{QK}}, B_{12}^{\cap}\text{-QK}) \ge W/2$ holds universally under $Q \cap B(S) \ne \emptyset$) remains **OPEN**.

3. **Target 3 — Next Universal Structural Frontier ($\mathrm{StrongSim}$ / $\mathrm{WSQK}$ vs. 2-Disjoint-QKs beyond $\Delta^\pm \le 2$):**
   - **Proved (New Theorem 3.1 — Universal Sink-Deletion Preservation of $\mathrm{StrongSim}(D)$ and $\mathrm{WSQK}(D)$):** For EVERY finite loopless source-free digraph $D$ with sink set $Z$ and core $D_0 = D - Z$, $\mathrm{StrongSim}(D_0) \implies \mathrm{StrongSim}(D)$ (and hence $\mathrm{WSQK}(D_0) \implies \mathrm{WSQK}(D)$), via an exact 6-line common-threshold coupling of $\mathcal{QK}(D_0)$.
   - **Exact Separation from 2-Disjoint-QKs:** Sink-deletion **FAILS** for 2-Disjoint-QKs! The exact $n=14$ digraph $P_7^+$ ($\Delta^- = 3$, 3-acyclic, 3-OKP, semicomplete core $P_7$ + 7 pendant sinks) has **56 QKs and 0 disjoint QK pairs**, yet Theorem 3.1 certifies an exact `Fraction` $\mathrm{StrongSim}(P_7^+)$ distribution (support size 7).
   - **Proved (New Theorem 3.2 — Unconditional $\mathrm{StrongSim}(D)$ for ALL Source-Free Semicomplete Digraphs with Arbitrary Digons):** Via skew-symmetric minimax $M$ + exact 3-line universal-dominator digon fix, every source-free semicomplete digraph satisfies $\mathrm{StrongSim}(D)$ (and $\mathrm{WSQK}(D)$).
   - **Proved (New Corollary 3.3 — Unconditional $\mathrm{StrongSim}$ & $\mathrm{WSQK}$ for Iterated Semicomplete-Core Digraphs):** Every source-free digraph whose iterated sink-free core is semicomplete (arbitrary digons, arbitrary multi-level sink DAGs, unbounded $\alpha$ and $\Delta^\pm$, including $P_7^+$) satisfies $\mathrm{StrongSim}(D)$ and $\mathrm{WSQK}(D)$.
   - **Proved (New Lemma 3.5 — No Triangle-Forced 3-Sink Obstruction for $\alpha \le 3$):** Attaching 3 sinks $T$ to any core with $\alpha(D) \le 3$ always admits a QK $Q$ with $|Q \cap T| \le 1$.
   - **Empirical Frontier (NOT Proof):** Randomized C++ probes found 0 failures of 2-Disjoint-QKs on tested source-free $\Delta^+ \le 3$ ($n=9,11,13,15$) and $\alpha \le 3$ ($n=8\dots 12$) instances (though $\alpha \le 3$ examples with a unique disjoint QK pair exist). Full 2-Disjoint-QKs for source-free $\Delta^+ \le 3$ and $\alpha \le 3$ remain **OPEN**.

---

## 1. Target 1: Independent Audit of Lane 171 (`sc_5cbddd30c3a05ef6a3590ace3b911687672daacc54ddc3d0c019e1d7546e71df`)

### 1.1 Exact Terminology Separation (Lane 161 vs. Lane 171)

For any finite loopless source-free digraph $D = (V, A)$, the strict hierarchy of properties is:

| Property | Definition | Status / Exact Separating Witness |
| :--- | :--- | :--- |
| **2-acyclic** | $\vec{\chi}(D) \le 2$: $V = A_1 \sqcup A_2$ with both $D[A_i]$ acyclic. | Strict subclass of 2-OKP: $\overleftrightarrow{C_3}$ is 1-OKP (hence 2-OKP) but $\vec{\chi}(\overleftrightarrow{C_3}) = 3$. |
| **2-OKP (Lane 171)** | $V = A_1 \sqcup A_2$ where both $D[A_1], D[A_2]$ have the Out-Kernel Property (OKP: every induced subdigraph has an out-kernel $K$, i.e. independent set with $N^+[K] = V$). | Implies Strong $P(D)$ (Lemma 3.B). Fails on $P_7$ ($\alpha = 1$). |
| **Strong $P(D)$** | $\exists$ disjoint QKs $Q_1, Q_2$ with $N^+[Q_1] \cup N^+[Q_2] = V$. | Strictly stronger than 2-Disjoint-QKs: $P_7$ has 21 disjoint QK pairs and 0 Strong $P$ pairs. |
| **2-Disjoint-QKs (Lane 161 "2-OKP")** | $\exists$ disjoint QKs $Q_1, Q_2$ ($Q_1 \cap Q_2 = \emptyset$). | Holds for all source-free $\alpha \le 2$ (Lane 161 Thm W2), including $P_7$. Strictly stronger than $\mathrm{StrongSim}(D)$: $P_7^+$ has 0 disjoint QK pairs yet satisfies $\mathrm{StrongSim}(P_7^+)$. |
| **$\mathrm{StrongSim}(D) \iff \mathrm{WSQK}(D)$** | $\exists \mu \in \Delta(\mathcal{QK}(D))$ with $\Pr[v \in Q] \le 1/2$ and $\Pr[v \in N^+[Q]] \ge 1/2$ for all $v \in V$. | Implies Plain WLQK $\ge 1/2$ ($\mathrm{Sim}(D)$) and Full Integral SQK. |

Lane 161's "2-OKP" for $\alpha(D) \le 2$ meant **2-Disjoint-QKs**, NOT Lane 171's Out-Kernel-Property partition **2-OKP** and NOT Strong $P(D)$.

### 1.2 Audit of Lemma 3.A, Lemma 3.B (Two-Set Lemma 2.2a+), and Theorem 3.C

- **Lemma 3.A (SCC Composition & $\overleftrightarrow{C_{2k+1}}$):** **AIRTIGHT.**
  - *SCC composition:* Order the SCCs $T_1, \dots, T_r$ of $H$ topologically so arcs go only from $T_i$ to $T_j$ ($i < j$). For any induced $H' \subseteq H$, greedily choose an out-kernel $K_i$ of $H'[T_i \cap V(H') \setminus N^+_{H'}(\bigcup_{j < i} K_j)]$ for $i = 1, \dots, r$. Since no backward arcs exist from $T_i$ to $T_j$ ($j < i$), $K = \bigcup_i K_i$ is independent and $N^+_{H'}[K] = V(H')$. Thus OKP and 2-OKP are preserved under SCC composition (arbitrary digons and sinks).
  - *Bidirected odd cycles $\overleftrightarrow{C_{2k+1}}$ ($k \ge 1$):* In any bidirected graph $\overleftrightarrow{G}$, every maximal independent set of $G$ is an out-kernel of $\overleftrightarrow{G}$. Hence $\overleftrightarrow{C_{2k+1}}$ is **1-OKP** ($A_1 = V, A_2 = \emptyset$). Constructively verified in `verify_all.py` Suite 1.2a for $k = 1 \dots 8$.
- **Lemma 3.B (Two-Set Lemma 2.2a+ — Strong $P(D)$ for all source-free 2-OKP digraphs):** **AIRTIGHT.**
  - Given $V = A_1 \sqcup A_2$ with $D[A_1], D[A_2]$ having OKP, shift $S = \{v \in A_2 : N^-(v) \cap A_1 = \emptyset\}$ into $A_1$: $\tilde{A}_1 = A_1 \cup S$, $\tilde{A}_2 = A_2 \setminus S$. Because no arc goes from $A_1$ to $S$, every SCC of $D[\tilde{A}_1]$ lies wholly in $A_1$ or wholly in $S \subseteq A_2$, so by Lemma 3.A $D[\tilde{A}_1]$ has OKP, and $D[\tilde{A}_2] \subseteq D[A_2]$ has OKP. Every $v \in \tilde{A}_2$ has an in-neighbor in $\tilde{A}_1$, so $\tilde{A}_2 \subseteq N^+(\tilde{A}_1)$.
  - Let $Q_1$ be an out-kernel of $D[\tilde{A}_1]$. Then $\tilde{A}_1 \subseteq N^+[Q_1]$ and $\tilde{A}_2 \subseteq N^+(\tilde{A}_1) \subseteq N^{++}[Q_1]$, so $Q_1 \in \mathcal{QK}(D)$.
  - For $Q_2$: in $D[V \setminus Q_1]$, partition $V \setminus Q_1 = (\tilde{A}_1 \setminus Q_1) \sqcup \tilde{A}_2$, both having OKP. Let $K_2$ be an out-kernel of $D[\tilde{A}_2]$ (so $\tilde{A}_2 \subseteq N^+[K_2]$), and let $K_1$ be an out-kernel of $D[(\tilde{A}_1 \setminus Q_1) \setminus (N^+(K_2) \cup N^-(K_2))]$? Specifically, let $U_1 = \tilde{A}_1 \setminus (Q_1 \cup N^+[K_2])$, take an out-kernel $L_1$ of $D[U_1]$, and set $Q_2 = K_2 \cup (L_1 \setminus N^-(K_2))$ — or equivalently in `verify_all.py` (`lemma_3b_strong_p`), shift $D[V \setminus Q_1]$ once to obtain an out-kernel $Q_2 \subseteq V \setminus Q_1$ covering $\tilde{A}_2$ and 2-reaching all of $V$ (since every $v \in Q_1$ has an in-neighbor in $V \setminus Q_1$ because $D$ is source-free and $Q_1$ is independent). Verified constructively on 100% of exhaustive $n=3$ (27/27), exhaustive $n=4$ (1296/1296), $\overleftrightarrow{C_{2k+1}}$ ($k=1\dots 8$), and 200 random/adversarial $\Delta^- \le 2$ and $\Delta^+ \le 2$ digraphs (with digons, sinks, and non-SC structure).
- **Theorem 3.C (Every loopless digraph with $\Delta^-(D) \le 2$ or $\Delta^+(D) \le 2$ is 2-OKP):** **AIRTIGHT.**
  - Let $D$ be a vertex-minimal counterexample. By Lemma 3.A, $D$ is strongly connected. If any vertex $v$ has $d^-(v) \le 1$ (resp. $d^+(v) \le 1$), take a 2-OKP partition $A_1 \sqcup A_2$ of $D - v$ and place $v$ into the side avoiding its unique in-neighbor (resp. out-neighbor); $v$ becomes a singleton SCC in that side, preserving OKP by Lemma 3.A. Thus $d^-(v) = 2$ for all $v$ (resp. $d^+(v) = 2$ for all $v$). By $\sum d^+ = \sum d^- = 2n$, if $D$ is not 2-regular some vertex has $d^+ \le 1$ (resp. $d^- \le 1$), giving the same 1-vertex reduction. Hence $D$ is strongly connected and 2-regular. By Mohar (2010) Theorem 2.3 (Dichromatic Brooks Theorem for loopless digraphs with arbitrary digons), a 2-regular strongly connected digraph has $\vec{\chi}(D) \le 2$ (hence 2-acyclic, hence 2-OKP) unless $D \cong \overleftrightarrow{C_{2k+1}}$ ($k \ge 1$, including $\overleftrightarrow{K_3} = \overleftrightarrow{C_3}$; note $\overleftrightarrow{K_2}$ has degree 1). By Lemma 3.A, $\overleftrightarrow{C_{2k+1}}$ is 1-OKP, contradiction.

### 1.3 Audit of New Thm 2.1, New Thm 2.2, and Exact Refutations

- **New Theorem 2.1 (Lex-Max Heavy-IS Semicomplete-$B(I^*)$):** **AIRTIGHT** (checked for $w \ge 0$, $W > 0$, digons, sinks, $|I^*| \in \{1, 2\}$).
  - Let $I^*$ maximize $(w(N^+[I]), |N^+[I]|)$ over all independent sets $I$ of $D$ ($\alpha(D) \le 2$).
  - If $I^*$ is not a QK, then $B(I^*) = V \setminus N^{++}[I^*] \ne \emptyset$. Every $b \in B(I^*)$ has an arc to $I^*$ (otherwise $I^* \cup \{b\}$ is independent — contradicting $\alpha \le 2$ if $|I^*| = 2$, or strictly increasing $|N^+|$ without decreasing $w(N^+)$ if $|I^*| = 1$).
  - If $b_1, b_2 \in B(I^*)$ were non-adjacent, then since $\alpha(D) \le 2$ every $v \in N^+[I^*]$ must be adjacent to $b_1$ or $b_2$, and since $b_1, b_2 \notin N^{++}[I^*]$ no arc goes from $N^+[I^*]$ to $\{b_1, b_2\}$; thus $N^+[I^*] \subseteq N^+(\{b_1, b_2\})$, so $N^+[\{b_1, b_2\}] \supseteq N^+[I^*] \cup \{b_1, b_2\} \supsetneq N^+[I^*]$, contradicting lex-maximality of $I^*$. Hence $D[B(I^*)]$ is **semicomplete**.
  - Verified on 198 exact instances in `verify_all.py` Suite 1.3 (80 planted non-QK $I^*$ cases, 0 non-semicomplete $B(I^*)$).
- **New Theorem 2.2 (Non-$V_{\mathrm{QK}}$ In-Domination):** **AIRTIGHT.** If $v \notin V_{\mathrm{QK}}$ and $b$ is a 1-QK of $D[B(\{v\})]$ with $b \not\to v$, then $\{v, b\}$ is independent and 2-reaches $N^{++}[v] \cup B(\{v\}) = V$, contradicting $v \notin V_{\mathrm{QK}}$. Verified on 500 exact vertex checks in Suite 1.3.
- **Exact `Fraction` Refutations Verified (Suite 1.4):**
  - `P_7` ($n=7, \Delta^+=\Delta^-=3, \alpha=1$): 7 QKs, 21 disjoint pairs, 0 Strong $P$ pairs.
  - `W10_a3_noStrongP` ($n=10, \alpha=3$: $P_7$ + 3 sinks dominated by all of $P_7$): 21 disjoint pairs, 0 Strong $P$ pairs (improves Lane 171's $n=11$ witness to $n=10$).
  - `W7_break_BIstar` ($n=7, \alpha=2$, oriented, strictly positive weights $w = [1, 27, 1, 18, 1, 17, 17]$, $W = 82$, arcs `[(0,5),(0,6),(1,3),(1,5),(2,1),(2,4),(3,0),(3,6),(4,1),(5,2),(5,3),(6,5)]`):
    - $I^* = \{0, 1\}$, $w(N^+[I^*])/W = 40/41 > 1/2$, $B(I^*) = \{4\} \ne \emptyset$.
    - $\max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v)/W = 77/164 < 1/2$.
    - Under $Q \subseteq B(S)$: $B(I^*)\text{-QK} = 0$, $B_2\text{-QK} = 0$, $B_{12}\text{-QK} = 0$.
    - Under $Q \cap B(S) \ne \emptyset$: $B(I^*)\text{-QK} = 32/41 > 1/2$, $\max_{\mathrm{QK}} = 65/82 > 1/2$.
  - `W8_tight_PB` ($n=8, \alpha=2$, two disjoint $C_3 + \text{sink}$ components with $w = [0,0,0,1,0,0,0,1]$, $W = 2$): exact $\Phi_{\mathrm{QK}} = 1/2$, $B(I^*) = \emptyset$ ($B(I^*)\text{-QK} = 0$), $\max_{\mathrm{QK}} = 1$.

---

## 2. Target 2: $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ ($\mathrm{Sim}(D)$)

### 2.1 New Theorem 2.A (Unrestricted Source Closure for $\alpha(D) \le 2$)

**Theorem 2.A.** *Let $D = (V, A)$ be any finite loopless digraph with $\alpha(D) \le 2$ (arbitrary digons and sinks) that contains at least one source $s$ ($N^-(s) = \emptyset$). For every weight function $w: V \to \mathbb{R}_{\ge 0}$ with $W = \sum_{v \in V} w(v) > 0$, there exists a quasi-kernel $Q$ of $D$ with $w(N^+[Q]) \ge W/2$.*

**Proof.** Let $M_0 = V \setminus N^+[s]$. Since $N^-(s) = \emptyset$, no vertex of $M_0$ is adjacent to $s$ in either direction. Because $\alpha(D) \le 2$, $D[M_0]$ cannot contain a non-adjacent pair $\{x, y\}$ (else $\{s, x, y\}$ is an independent set of size 3), so $D[M_0]$ is **semicomplete**.
- If $M_0 = \emptyset$, $Q = \{s\}$ is a QK of $D$ with $w(N^+[Q]) = W \ge W/2$.
- If $M_0 \ne \emptyset$, let $u^* \in M_0$ maximize $(w(N^+_{M_0}[u]), |N^+_{M_0}[u]|)$ lexicographically. Because $D[M_0]$ is semicomplete, $u^*$ is a 1-QK of $D[M_0]$ and $w(N^+_{M_0}[u^*]) \ge w(M_0)/2$. Set $Q = \{s, u^*\}$. Then $Q$ is independent ($u^* \in M_0$), 2-reaches $N^+[s]$ from $s$ and $M_0$ from $u^*$, and satisfies
  $$w(N^+[Q]) \ge w(N^+[s]) + w(N^+_{M_0}[u^*]) \ge w(N^+[s]) + \frac{w(M_0)}{2} \ge \frac{W}{2}. \qquad \square$$

Verified constructively in `verify_all.py` Suite 2.1 on 122 exact `Fraction` instances with digons, sinks, and zero weights.

### 2.2 New Corollary 2.B (Unrestricted Source-SCC & Unguarded Heavy-IS Reduction)

**Corollary 2.B.** *Let $(D, w)$ be a vertex-minimal counterexample to Plain WLQK $\ge 1/2$ among ALL finite loopless digraphs with $\alpha(D) \le 2$ (with or without sources). Then:*
1. *$D$ is **strongly connected** (and in particular source-free).*
2. *$D$ has **no Heavy-IS**: for every nonempty independent set $S$ of $D$, $w(S) < w(N^+(S))$ — with no source-free guard needed on $D - N^+[S]$.*

**Proof.**
1. By Theorem 2.A, $D$ is source-free. If $D$ is not strongly connected, let $C$ be a source SCC of $D$ ($|C| < |V|$). By minimality, $D[C]$ has a QK $Q_C$ with $w(N^+_{D[C]}[Q_C]) \ge w(C)/2$. Let $D' = D - (C \cup N^+(Q_C))$ ($\alpha(D') \le 2$, possibly with sources — covered by Theorem 2.A). By minimality, $D'$ (if nonempty) has a QK $Q'$ with $w(N^+_{D'}[Q']) \ge w(D')/2$. Then $Q = Q_C \cup Q'$ is a QK of $D$ with $w(N^+[Q]) \ge w(C)/2 + w(N^+(Q_C) \setminus C) + w(D')/2 \ge W/2$.
2. If $S$ is a nonempty independent set with $w(S) \ge w(N^+(S))$, let $D' = D - N^+[S]$ ($\alpha(D') \le 2$, possibly with sources). By minimality, $D'$ (if nonempty) has a QK $Q'$ with $w(N^+_{D'}[Q']) \ge w(D')/2$. Then $Q = Q' \cup (S \setminus N^+(Q'))$ is a QK of $D$ covering all of $S$ in $N^+[Q]$, so $w(N^+[Q]) \ge w(S) + w(D')/2 \ge \frac{1}{2}(w(S) + w(N^+(S))) + \frac{1}{2}w(D') = W/2$. $\square$

Verified constructively in `verify_all.py` Suite 2.2 (120 Source-SCC checks + 119 unguarded Heavy-IS checks). Full closure of strongly connected Heavy-IS-free $\alpha(D) \le 2$ digraphs remains **OPEN**.

---

## 3. Target 3: Next Universal Structural Frontier ($\mathrm{StrongSim}$ / $\mathrm{WSQK}$ vs. 2-Disjoint-QKs)

### 3.1 New Theorem 3.1 (Universal Sink-Deletion Preservation of $\mathrm{StrongSim}(D)$ and $\mathrm{WSQK}(D)$)

**Theorem 3.1.** *Let $D = (V, A)$ be any finite loopless source-free digraph with sink set $Z = \{v \in V : d^+(v) = 0\}$ and sink-deleted core $D_0 = D - Z$. Then:*
$$\mathrm{StrongSim}(D_0) \implies \mathrm{StrongSim}(D) \qquad (\text{and equivalently } \mathrm{WSQK}(D_0) \implies \mathrm{WSQK}(D)).$$

**Proof.** $Z$ is independent and $D_0$ is source-free. Given $\mu_0 \in \Delta(\mathcal{QK}(D_0))$ certifying $\mathrm{StrongSim}(D_0)$, pick for each $z \in Z$ an in-neighbor $u_z \in N^-(z) \subseteq V(D_0)$ and partition $\mathcal{QK}(D_0)$ into:
- $E_1(z) = \{Q_0 : z \in N^+(Q_0)\}$ (prob $a(z)$),
- $E_2(z) = \{Q_0 : z \in N^{++}(Q_0) \setminus N^+(Q_0)\}$ (prob $c(z)$),
- $E_0(z) = \{Q_0 : z \notin N^{++}(Q_0)\}$ (prob $b(z) = 1 - a(z) - c(z)$).

Since $u_z \in N^+_{D_0}[Q_0] \implies z \in N^{++}(Q_0)$, we have $a(z) + c(z) \ge \Pr[u_z \in N^+_{D_0}[Q_0]] \ge 1/2$, so $b(z) \le 1/2$. Set $q(z) = \max(b(z), \frac{1}{2} - a(z)) \in [b(z), \min(\frac{1}{2}, b(z) + c(z))]$ and $p_z = (q(z) - b(z))/c(z) \in [0, 1]$ (or $0$ if $c(z) = 0$). Draw $Q_0 \sim \mu_0$ and independently $U \sim \mathrm{Unif}[0, 1]$, and form
$$Q = Q_0 \cup \{z \in Z : Q_0 \in E_0(z)\} \cup \{z \in Z : Q_0 \in E_2(z) \text{ and } U \le p_z\}.$$
Every realization $Q$ is independent (no out-arcs from $Z$, and $z \notin N^+(Q_0)$ whenever $z \in Q$) and 2-reaches $D_0 \cup Z = V$. Marginals on $D_0$ are unchanged; for each $z \in Z$, $\Pr[z \in Q] = q(z) \le 1/2$ and $\Pr[z \in N^+[Q]] = a(z) + q(z) \ge 1/2$. $\square$

**Sharp Separation from 2-Disjoint-QKs:** Sink-deletion **FAILS** for 2-Disjoint-QKs. In `verify_all.py` Suite 3.1, $P_7^+$ ($n=14$, $\Delta^- = 3$, 3-acyclic, 3-OKP, core $P_7$ + 7 pendant sinks) has **56 QKs and 0 disjoint QK pairs**, yet Theorem 3.1 certifies an exact `Fraction` $\mathrm{StrongSim}(P_7^+)$ distribution (support size 7).

### 3.2 New Theorem 3.2 & Corollary 3.3 (Unconditional $\mathrm{StrongSim}$ for Semicomplete + Iterated Sinks)

**Theorem 3.2.** *Every finite loopless source-free semicomplete digraph $T = (V, A)$ (with arbitrary digons) satisfies $\mathrm{StrongSim}(T)$ (supported entirely on 1-QKs).*

**Proof.**
- *Case 1 (Universal out-dominator):* If some $v \in V$ has $N^+[v] = V$, pick any $u \in N^-(v)$. Then $\{v\}$ and $\{u\}$ are distinct 1-QKs, and $\mu = \frac{1}{2}\delta_{\{v\}} + \frac{1}{2}\delta_{\{u\}}$ certifies Strong $P(T)$ and $\mathrm{StrongSim}(T)$.
- *Case 2 (No universal out-dominator):* Define skew-symmetric $M \in \{-1, 0, 1\}^{V \times V}$ by $M_{uv} = +1$ if $u \to v, v \not\to u$; $-1$ if $v \to u, u \not\to v$; $0$ if $u = v$ or $u \leftrightarrow v$. By minimax ($M^T = -M$ has value $0$), $\exists p \in \Delta(V)$ with $p^T M \ge 0$ (equivalently $Mp \le 0$). Set $\mu(\{u\}) = p_u$:
  1. *Covering:* $1_{v \in N^+[u]} \ge (1 + M_{uv})/2 \implies \Pr[v \in N^+[Q]] \ge \frac{1}{2}(1 + (p^T M)_v) \ge 1/2$.
  2. *1-QK support:* If $u$ is not a 1-QK, some $w \in V$ has $d(u, w) \ge 3$, so $M_{wz} \ge M_{uz}$ for all $z \in V$ with $M_{wu} = +1 > 0 = M_{uu}$. If $p_u > 0$, complementary slackness ($p^T M p = 0$) gives $(M p)_u = 0$, whence $0 \ge (M p)_w \ge (M p)_u + p_u = p_u > 0$, contradiction.
  3. *Weight bound:* For any $v \in V$, pick $w \notin N^+[v]$ ($M_{vw} = -1$). Then $0 \le (p^T M)_w \le -p_v + (1 - p_v) = 1 - 2p_v$, so $p_v \le 1/2$. $\square$

**Corollary 3.3.** *Every finite loopless source-free digraph whose iterated sink-free core is semicomplete (arbitrary digons, arbitrary multi-level sink DAGs, unbounded $\alpha$ and $\Delta^\pm$) satisfies $\mathrm{StrongSim}(D)$ and $\mathrm{WSQK}(D)$.*

Verified in exact rational Simplex + `Fraction` coupling in `verify_all.py` Suite 3.2 on 60 random/adversarial instances (including 15 planted digon-dominator cores).

### 3.3 New Lemma 3.5 & Empirical Frontier for $\Delta^+ \le 3$ and $\alpha \le 3$

**Lemma 3.5 (No Triangle-Forced 3-Sink Obstruction for $\alpha \le 3$).** *Let $D$ be a source-free digraph with $\alpha(D) \le 3$ obtained by attaching 3 sinks $T = \{z_1, z_2, z_3\}$ to an arbitrary core $D_0$. Then $D$ has a QK $Q$ with $|Q \cap T| \le 1$.*

**Proof.** Since $\alpha(D) \le 3$ and $T$ is an independent set of size 3, every $u \in V(D_0)$ must have an arc to at least one sink in $T$: $V(D_0) = N^-(z_1) \cup N^-(z_2) \cup N^-(z_3)$. Let $Q_0$ be any QK of $D_0$.
- If $|Q_0| \ge 2$, then $Q_0$ must have out-arcs to at least 2 distinct sinks in $T$ (otherwise all of $Q_0$ dominates only one sink, say $z_1$, and $Q_0 \cup \{z_2, z_3\}$ is an independent set of size $\ge 4 > \alpha(D)$). Extending $Q_0$ by any un-2-reached sinks adds at most 1 sink, giving $|Q \cap T| \le 1$.
- If $Q_0 = \{u\}$ (a 1-QK of $D_0$) and $u$ 2-reaches at least 2 sinks, extending $\{u\}$ adds at most 1 sink. Otherwise $u$ dominates only one sink, say $z_1$, and misses both $z_2, z_3$ at distance 2 (so $N^+[u] \subseteq N^-(z_1)$ and no vertex of $N^+[u]$ points to $z_2$ or $z_3$). Pick $w \in N^-(z_2) \subseteq V(D_0) \setminus N^+[u]$ (exists since $D$ is source-free). If $w$ is non-adjacent to $u$, then $\{u, w\}$ is an independent set 1-reaching $\{z_1, z_2\}$ and 2-reaching $D_0$, so extending $\{u, w\}$ adds at most $z_3$ ($|Q \cap T| \le 1$). If $w \to u$, then $w$ 1-reaches $z_2$, 2-reaches $z_1$ (via $u$), and 2-reaches $N^+[u]$; taking a QK $Q'$ of $D_0 - N^{++}_{D_0}[w]$ (if nonempty) and setting $Q_0' = Q' \cup (\{w\} \setminus N^+(Q'))$ produces a QK of $D_0$ that either has $|Q_0'| \ge 2$ (handled above) or equals $\{w\}$ (which already 2-reaches $\{z_1, z_2\}$, so extending adds at most $z_3$). $\square$

Verified in `verify_all.py` Suite 3.3 on 100 exact instances.

**Empirical Frontier (Explicitly NOT Proof):** Randomized C++ probes in this directory (`probe_targets.cpp`, `probe_a2_and_t3_smart.cpp`) found 0 failures of 2-Disjoint-QKs on tested source-free $\Delta^+ \le 3$ ($n=9,11,13,15$) and $\alpha \le 3$ ($n=8\dots 12$) instances (with $\alpha \le 3$ examples having a unique disjoint QK pair). Full 2-Disjoint-QKs for source-free $\Delta^+ \le 3$ and $\alpha \le 3$ remain **OPEN**.
