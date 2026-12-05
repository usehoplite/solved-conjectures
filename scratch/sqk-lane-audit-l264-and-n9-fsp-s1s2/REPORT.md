# SQK Lane 269 — Independent Audit & Repair of Lane 264 ($n \le 8$ SF FSP), Arbitrary-$n$ $(5,1)$/$(4,2)$/$(3,3)$ Closures, and $K_3 \cup S$

**Workspace:** `scratch/sqk-lane-audit-l264-and-n9-fsp-s1s2/`  
**Verifier:** `verify_all.py` (8/8 exact integer / `fractions.Fraction` gates PASS, exit 0)  
**Tracked repo files modified:** None (`git status --short` is `?? scratch/`).

---

## Executive Summary

1. **Target 1 — Independent Audit & Repair of Lane 264 (`thr_13c87eac9f244e3499a7a95a8a34fdd8`):**
   - **Lemma 2.1 (No $d^+ \le 1$ Vertex Lemma):** **Confirmed 100% airtight** for arbitrary $n$ and arbitrary digons via the Sink-Addition OKP Lemma.
   - **Theorem 2.2 ($\delta^-(D) \le 1$, $|N_{\overline{D}}(u^*)| \le 4$):** **Confirmed airtight** with a simplified 15-line elementary proof (no quadratic forms needed), plus an unconditional half-universal extension to **arbitrary $|N_{\overline{D}}(u^*)|$** whenever $w(m) \ge w(A)$.
   - **Theorem 2.3 ($(|B_{\text{all}}|, |M^-|) = (3, 2)$, arbitrary $n$, arbitrary $|A|$):** **Confirmed airtight under $\delta^-(M^-) \ge 2$** via a 1-page elementary pure-math proof (mostly Strong-$P$) and an exhaustive 1,767/1,767 exact $\widetilde{H}(3,2)$ certificate. **Precision audit finding:** if $d^-(m_2) = 1$ ($N^-(m_2) = \{m_1\}$) and $|A|$ is large ($|N_{\overline{D}}(m_2)| \ge 6$), 64 configurations of the $A$-contraction $\widetilde{H}(3,2)$ fail because no $\{u^*, b\}$ reaches $m_2$; at $n \le 8$ (and $n = 9$ with $\delta^+(D) \ge 2$), $\delta^-(M^-) \ge 2$ is automatically discharged by Theorem 2.2 (and our new Theorem 2.5).
   - **Theorem 2.4 (100% Universal $n \le 8$ SF FSP) — CRITICAL AUDIT FINDING & COMPLETE PURE-MATH REPAIR:** Lane 264 applied Digon-Elimination (Prop 2.5a) to an 8-vertex vertex-critical non-Two-OKP digraph $D$ to get an oriented $D' \subseteq D$, and then invoked Lemma 2.1 ($\delta^+(D') \ge 2$) without justifying that $D'$ stays vertex-critical non-Two-OKP. We **repair this gap completely in 4 lines of pure math** (zero 8-vertex enumeration): if $D'$ is non-Two-OKP and NOT vertex-critical, then some $D' - v$ is a 7-vertex oriented non-Two-OKP digraph, hence either $S_7$ ($D' = \{v\} \cup S_7$, closed by Theorem 4.1) or **$N_7^*$**, which has a **unique non-edge $\{2, 5\}$** — so $H_2 = \{v, 2\}$ leaves $D' - H_2$ a 6-tournament $S_6$, making $D' = H_2 \cup S_6$, closed pure-math by Theorem 3.1 ($\ge 9/16$)!
   - **Theorem 3.1 ($H_2 \cup S$) & Sharpened Theorem 5.1 ($|S| \ge k+2$ without SF):** Independently reproved and verified airtight in exact `Fraction`.

2. **Target 2 — Breakthrough Extension via the $A$-Contraction $\widetilde{H}$ to Arbitrary-$n$ Families $(5, 1)$, $(4, 2)$, $(3, 3)$ and $n = 9$ $\alpha(D) \le 2$:**
   - **Lemma 2.0 ($A$-Contraction Reduction):** For any oriented SC $\alpha(D) \le 2$ digraph $D$ with $V = \{u^*\} \sqcup B \sqcup A \sqcup M^-$, contracting $A$ to a single virtual vertex $a^*$ (with $u^* \to a^*$ and $a^* \to m$ iff $\exists a \in A, a \to m$) and restricting to QKs $Q \subseteq \{u^*\} \cup B \cup M^-$ yields a $(2 + |B| + |M^-|)$-vertex digraph $\widetilde{H}$ such that $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(\widetilde{H})$ — **completely independent of $|A|$ and $n$!**
   - **Theorem 2.5 (Universal $(5, 1)$ Closure, arbitrary $n$, arbitrary $|A|$):** Exhaustive exact verification of all **2,916 / 2,916** $\widetilde{H}(5, 1)$ configurations (all 12 non-isomorphic 5-tournaments $\times 3^5$ attachments) proves $t_{\mathrm{WLQK}}(D) \ge 1/2$ unconditionally.
   - **Theorem 2.6 (Universal $(4, 2)$ Closure under $\delta^-(M^-) \ge 2$, arbitrary $n$, arbitrary $|A|$):** Exhaustive exact verification of all **42,840 / 42,840** $\widetilde{H}(4, 2)$ configurations ($B \in \{C_3 \to s, T_4\}$) proves $t_{\mathrm{WLQK}}(D) \ge 1/2$ unconditionally.
   - **Theorem 2.7 (Exact $(3, 3)$ Dichotomy & $11/24$ $A$-Contraction Barrier):**
     - For ALL 5 non-$C_3$ induced types of $D[M^-]$ ($T_3, P_3, \text{OutStar}, \text{InStar}, K_2+v$), exhaustive exact verification of all **16,038 / 16,038** $\widetilde{H}(3, 3)$ configurations ($\delta^-(M^-) \ge 2$, arbitrary $|A|$) proves $t_{\mathrm{WLQK}}(D) \ge 1/2$ unconditionally.
     - For $D[M^-] \cong C_3$, we discover an **exact $11/24 < 1/2$ barrier** for the $A$-Contraction method ($B = C_3, M^- = C_3, M^- \to B, a^* \to M^-$, at $w = (0, \frac{1}{24}, \frac{1}{24}, \frac{1}{24}, \frac{1}{6}, \frac{1}{6}, \frac{1}{6}, \frac{3}{8})$ satisfying $u^* \in U$), proving that closing $M^- \cong C_3$ genuinely requires QKs intersecting $A$.
   - **Corollary 2.8 ($n = 9$ $\alpha(D) \le 2$ Reduction):** Every 9-vertex oriented SC $\alpha(D) \le 2$ digraph with $\delta^+(D) \ge 2$ (in particular, every 9-vertex vertex-critical non-Two-OKP $\alpha(D) \le 2$ SF digraph) is **unconditionally closed** except the single remaining shape $(|B|, |A|, |M^-|) = (3, 2, 3)$ with $D[M^-] \cong C_3$ (where 200/200 adversarial realizations pass with $\min t_{\mathrm{WLQK}} = 5/8$).

3. **Target 3 — $K_3 \cup S$ ($S_1 \cup S_2$ with $|S_1| = 3$, arbitrary $|S_2|$, digons, no SF):**
   - Digon-Elimination + Non-SC $\to$ SC reduces $K_3 \cup S$ to oriented SC $T_3 \cup S$ and $C_3 \cup S$.
   - On $T_3 \cup S$, the Master $C_3$-Obstruction forces $U \cap S = \emptyset$ (every uncovered vertex lies in $T_3$); our Bad-Set Weight-Transfer proof closes all $T_3 \cup S$ outside the single cyclic configuration $h_1 \to y \to h_2 \to h_3 \to y$ ($y \in S_{\text{good}}$).
   - Exact `Fraction` verification on **160 / 160** adversarial $K_3 \cup S$ instances (120 $C_3/T_3 \cup S$ with digons and no SF + 40 $K_3 \cup \text{Paley-7}$ at $n = 10$) achieves $\min t_{\mathrm{WLQK}} = 3/5$ and $\min \frac{t_{\mathrm{WLQK}}}{(n+1)/(2n)} = 21/20 \ge 1$.

---

## Section 1: Independent Audit & Repair of Lane 264 (Target 1)

### 1.1 Lemma 2.1 (No $d^+ \le 1$ Vertex Lemma) — **CONFIRMED AIRTIGHT**

**Lemma 1.1 (Sink-Addition OKP Lemma).** *Let $H$ be an OKP digraph (arbitrary digons allowed), and let $H'$ be obtained from $H$ by adding a vertex $v$ with $d^+_{H'}(v) = 0$ (arbitrary incoming arcs from $H$, zero outgoing arcs to $H$). Then $H'$ is OKP.*

*Proof.* Let $F$ be an induced subdigraph of $H'$. If $v \notin V(F)$, then $F \subseteq H$ has an out-kernel since $H$ is OKP. If $v \in V(F)$, let $K_0$ be an out-kernel of $F - v \subseteq H$.
- If some $u \in K_0$ satisfies $u \to v$, then $K_0$ is independent in $F$ and $N^+_F[K_0] = N^+_{F-v}[K_0] \cup \{v\} = V(F)$, so $K_0$ is an out-kernel of $F$.
- Otherwise, there is no arc from $K_0$ to $v$. Because $d^+_{H'}(v) = 0$, there is also no arc from $v$ to $K_0$ (in particular, $v$ is incident to no digons). Hence $K = K_0 \cup \{v\}$ is independent in $F$ and $N^+_F[K] \supseteq N^+_{F-v}[K_0] \cup \{v\} = V(F)$, so $K$ is an out-kernel of $F$. $\square$

**Theorem 1.2 (Lane 264 Lemma 2.1).** *Every vertex-critical non-Two-OKP digraph $D$ (arbitrary $n$, arbitrary digons) satisfies $\delta^+(D) \ge 2$.*

*Proof.* Suppose some $v \in V(D)$ has $d^+_D(v) \le 1$. By vertex-criticality, $V(D) \setminus \{v\} = A \sqcup B$ with $D[A], D[B]$ both OKP. If $d^+_D(v) = 0$, then $d^+_{A \cup \{v\}}(v) = 0$. If $d^+_D(v) = 1$ with unique out-neighbor $u$ (even if $u \leftrightarrow v$ is a digon), assume WLOG $u \in B$; then $v$ has zero out-neighbors in $A$, so $d^+_{A \cup \{v\}}(v) = 0$. By Lemma 1.1, $D[A \cup \{v\}]$ is OKP, giving a Two-OKP partition $(A \cup \{v\}, B)$ of $D$, contradiction. $\square$

---

### 1.2 Theorem 2.2 (Universal $\delta^-(D) \le 1$ Closure for $|N_{\overline{D}}(u^*)| \le 4$) — **CONFIRMED & SIMPLIFIED**

**Theorem 1.3 (Lane 264 Theorem 2.2, simplified proof).** *Let $D$ be an oriented strongly connected digraph with $\alpha(D) \le 2$ containing a vertex $u^*$ with $d^-(u^*) = 1$ ($M^- = \{m\}$) and $|B| \le 4$, where $B = N_{\overline{D}}(u^*)$ and $A = N^+(u^*)$. Then $D$ satisfies $\mathrm{WLQK}(D)$ (for every $w \ge 0$ with $w(V) = 1$, there exists a QK $Q$ with $w(N^+[Q]) \ge 1/2$).*

*Proof.* Since $\alpha(D) \le 2$ and $D$ is oriented, $D[B]$ is a tournament. Partition $B = B^- \sqcup B^+ \sqcup B^0$ relative to $m$ ($b \to m$, $m \to b$, $b \sim_G m$). Write $w_u = w(u^*)$, $w_A = w(A)$, $w_m = w(m)$, $w_B = w(B)$.

- **Case 1 ($B^- = \emptyset$):** Since $D$ is SC, $m$ has an in-neighbor $a \in A$. By Semicomplete Quantitative Coverage on $D[B]$, there is a king $b^*$ of $D[B]$ with $w(N^+_B[b^*]) \ge \frac{1}{2} w_B$ (or $Q_1 = \{u^*\}$ if $B = \emptyset$). Then $Q_1 = \{u^*, b^*\}$ is a QK of $D$ (since $u^* \to a \to m$) with $w(N^+[Q_1]) \ge w_u + w_A + \frac{1}{2} w_B$. Similarly, pick a king $k_0$ of $D[B^0]$ with $w(N^+_{B^0}[k_0]) \ge \frac{1}{2} w(B^0)$ (or $Q_2 = \{m\}$ if $B^0 = \emptyset$); then $Q_2 = \{m, k_0\}$ is a QK (since $m \to u^* \to A$, $m \to B^+$, $k_0$ king of $B^0$) with $w(N^+[Q_2]) \ge w_m + w_u + w(B^+) + \frac{1}{2} w(B^0) \ge w_m + w_u + \frac{1}{2} w_B$. Summing gives $w(N^+[Q_1]) + w(N^+[Q_2]) \ge 1 + w_u \ge 1$. *(Valid for arbitrary $|B|$!)*
- **Case 2 ($B^-$ contains a king $b_1$ of $D[B]$):** Since $|B| \le 4$ and $b_1$ is a king of $D[B]$, $b_1$ is not a sink when $|B| = 4$, so $L = N^-_B(b_1)$ has $|L| \le 2$. Hence $D[L]$ has a source $s_L$ (if $L = \emptyset$, $Q_1 = \{u^*, b_1\}$ covers all of $V$). Now $Q_1 = \{u^*, b_1\}$ is a QK covering $V \setminus L$, and $Q_2 = \{u^*, s_L\}$ is a QK (since $s_L \to b_1 \to m$ and $s_L \to b_1 \to N^+_B(b_1)$) covering $L$. Thus $N^+[Q_1] \cup N^+[Q_2] = V$ (Strong-$P$).
- **Case 3 ($B^- \ne \emptyset$ contains no king of $D[B]$):** Since $|B| \le 4$, there are only three possibilities for $D[B]$:
  - **(3a) $D[B]$ has a source $r \notin B^-$:** Then $r \to b$ for all $b \in B^-$ so $Q_1 = \{u^*, r\}$ is a QK covering $V \setminus \{m\}$. If $r \in B^+$ then $Q_2 = \{m\}$ is a QK (as $m \to r \to B \setminus \{r\}$); if $r \in B^0$ then $Q_2 = \{m, r\}$ is a QK. In both cases $N^+[Q_1] \cup N^+[Q_2] = V$ (Strong-$P$).
  - **(3b) $D[B] = C_3 \to s$ ($B^- = \{s\}$):** Every $x \in C_3$ has $x \to s \to m$, so $Q_1 = \{u^*, x^*\}$ (choosing $x^* \in C_3$ with $w(N^+_{C_3}[x^*]) \ge \frac{2}{3} w(C_3)$) is a QK with $w(N^+[Q_1]) \ge w_u + w_A + w(s) + \frac{2}{3} w(C_3)$. Also $C_3 = B^+ \cup B^0 \ne \emptyset$, so $Q_2 = \{m, k_0\}$ ($k_0$ king of $D[B^0]$ with $w(N^+_{B^0}[k_0]) \ge \frac{2}{3} w(B^0)$) reaches $s$ via $C_3 \cap N^+[Q_2] \ne \emptyset$ and has $w(N^+[Q_2]) \ge w_m + w_u + \frac{2}{3} w(C_3)$. Summing gives $\ge 1 + w_u + \frac{1}{3} w(C_3) \ge 1$.
  - **(3c) $D[B] = T_4$ ($0 \to 1,2$; $1 \to 2,3$; $2 \to 3$; $3 \to 0$; unique non-king $B^- = \{2\}$):** Both $Q_0 = \{u^*, 0\}$ and $Q_1 = \{u^*, 1\}$ are QKs (as $0, 1 \to 2 \to m$) with $\frac{1}{2}(w(N^+[Q_0]) + w(N^+[Q_1])) \ge w_u + w_A + w(2) + \frac{1}{2} w(\{0,1,3\})$. Since $\{0,1,3\} = B^+ \cup B^0$ is a $C_3$, any king $k_0$ of $D[B^0]$ puts $\{0,1\} \cap N^+[Q_m] \ne \emptyset$ for $Q_m = \{m, k_0\}$, hence $2 \in N^{++}[Q_m]$, making $Q_m$ a QK with $w(N^+[Q_m]) \ge w_m + w_u + \frac{2}{3} w(\{0,1,3\})$. Taking $\frac{1}{4} Q_0 + \frac{1}{4} Q_1 + \frac{1}{2} Q_m$ gives $\ge \frac{1}{2}(1 + w_u + \frac{1}{6} w(\{0,1,3\})) \ge \frac{1}{2}$. $\square$

**Remark (Half-Universal Arbitrary-$|B|$ Extension).** For *arbitrary* $|B|$, whenever $w_m \ge w_A$, defining $\tilde{w}(m) = w_m - w_A \ge 0$ and $\tilde{w}(b) = w(b)$ on $D' = D[\{m\} \cup B]$ (which is $I_1 \cup S$) and applying Theorem 4.1 yields a QK $Q'$ of $D'$ with $\tilde{w}(N^+_{D'}[Q']) \ge \frac{1}{2}(1 - w_u - 2w_A)$; lifting $Q' = \{b\} \mapsto \{u^*, b\}$ and $m \in Q' \mapsto Q'$ gives $w(N^+_D[\widehat{Q}]) \ge \frac{1}{2} + \frac{1}{2} w_u \ge \frac{1}{2}$ in both cases!

---

### 1.3 Theorem 2.3 (Universal $(|B_{\text{all}}|, |M^-|) = (3, 2)$ Closure) — **CONFIRMED UNDER $\delta^-(M^-) \ge 2$**

**Theorem 1.4 (Lane 264 Theorem 2.3, refined statement & pure-math proof).** *Let $D$ be an oriented SC $\alpha(D) \le 2$ digraph with $V = \{u^*\} \sqcup B \sqcup A \sqcup M^-$ where $D[B] \cong C_3 = (b_1 \to b_2 \to b_3 \to b_1)$, $|M^-| = 2$ ($M^- = \{m_1, m_2\}$), and $d^-_D(m_1), d^-_D(m_2) \ge 2$. Then $\mathrm{WLQK}(D)$ holds (for arbitrary $|A|$ and arbitrary $n$, without even requiring $u^* \in U$).*

*Proof.* Write $B^-(m) = B \cap N^-(m)$, $B^+(m) = B \cap N^+(m)$, $B^0(m) = B \cap N_G(m)$, and let $a^* \to m$ mean $\exists a \in A, a \to m$.

**Case A ($m_1 \to m_2$):** Since $d^-(m_1), d^-(m_2) \ge 2$, $m_1$ has $\ge 2$ in-neighbors in $A \cup B$ and $m_2$ has $\ge 1$ in-neighbor in $A \cup B$.
- **A1 ($B^-(m_1) = \emptyset$):** Then $a^* \to m_1$. Pick a king $k_0$ of $D[B^0(m_1)]$ with $w(N^+_{B^0(m_1)}[k_0]) \ge \frac{2}{3} w(B^0(m_1))$; then $Q_m = \{m_1, k_0\}$ is a QK with $w(N^+[Q_m]) \ge w_M + w_u + \frac{2}{3} w_B$.
  - If $a^* \to m_2$, pick $b^* \in B$ with $w(N^+_B[b^*]) \ge \frac{2}{3} w_B$; then $Q_1 = \{u^*, b^*\}$ is a QK and $\frac{1}{2}(Q_1 + Q_m) \ge \frac{1}{2}(1 + w_u + \frac{1}{3} w_B) \ge \frac{1}{2}$.
  - If $a^* \not\to m_2$, some $b_1 \in B$ has $b_1 \to m_2$. Then $Q_1 = \{u^*, b_1\}$ (covering $V \setminus \{b_3, m_1\}$) and $Q_2 = \{u^*, b_3\}$ (since $b_3 \to b_1 \to m_2$, covering $\{u^*\} \cup A \cup \{b_3, b_1\}$) are both QKs, and $\frac{1}{4} Q_1 + \frac{1}{4} Q_2 + \frac{1}{2} Q_m$ covers $u^*$ ($1$), $A$ ($\frac{1}{2}$), $m_1$ ($\frac{1}{2}$), $m_2$ ($\frac{3}{4}$), and $B$ ($\frac{1}{4} + \frac{1}{3} = \frac{7}{12} \ge \frac{1}{2}$).
- **A2 ($B^-(m_1) \ne \emptyset$, say $b_1 \to m_1$):** Then $Q_1 = \{u^*, b_1\}$ is a QK (since $b_1 \to m_1 \to m_2$) covering $V \setminus \{b_3, m_2\}$.
  - If $Q_2 = \{u^*, b_3\}$ is a QK (i.e., $a^* \to m_2$ or $b_1 \to m_2$ or $b_3 \to m_2$): if $b_1 \to m_2$ or $b_3 \to m_2$, then $N^+[Q_1] \cup N^+[Q_2] = V$ (Strong-$P$). Otherwise $a^* \to m_2$ and $b_1, b_3 \notin B^-(m_2)$. If $b_2 \to m_2$ and $Q_3 = \{u^*, b_2\}$ is a QK, then $N^+[Q_1] \cup N^+[Q_3] = V$; if $b_2 \to m_2$ and $Q_3$ is not a QK, then $a^* \not\to m_1$ and $b_2, b_3 \not\to m_1$, giving $d^-(m_1) = 1$, contradiction. If $B^-(m_2) = \emptyset$, then $b_1 \in B^+(m_2) \cup B^0(m_2)$: if $b_1 \in B^0(m_2)$ then $Q_3 = \{m_2, b_1\}$ is a QK with $N^+[Q_2] \cup N^+[Q_3] = V$; if $b_1 \in B^+(m_2)$ then $|B^0(m_2)| \le 2$ has a source $s_0$, making $Q_3 = \{m_2, s_0\}$ a QK covering $\{m_2, u^*\} \cup B$ so $N^+[Q_1] \cup N^+[Q_3] = V$.
  - If $Q_2 = \{u^*, b_3\}$ is not a QK: then $a^* \not\to m_2$ and $b_1, b_3 \not\to m_2$, so $d^-(m_2) \ge 2$ forces $b_2 \to m_2$. Then $d^-(m_1) \ge 2$ forces $a^* \to m_1$ or $b_2 \to m_1$ or $b_3 \to m_1$, so $Q_3 = \{u^*, b_2\}$ is a QK and $N^+[Q_1] \cup N^+[Q_3] = V$ (Strong-$P$).

**Case B ($m_1 \sim_G m_2$):** Since $\alpha(D) \le 2$, no $b \in B$ is non-adjacent to both $m_1, m_2$. Let $B_M^+ = B \cap (N^+(m_1) \cup N^+(m_2))$.
- **$|B_M^+| = 3$:** $Q_M = \{m_1, m_2\}$ is a QK covering $V \setminus A$, and $d^-(m_i) \ge 1$ forces $a^* \to m_1, m_2$, so $Q_1 = \{u^*, b_1\}$ gives $N^+[Q_1] \cup N^+[Q_M] = V$.
- **$|B_M^+| = 2$ (say $b_3 \notin B_M^+$):** $b_2 \to b_3$ makes $Q_M = \{m_1, m_2\}$ a QK covering $V \setminus (A \cup \{b_3\})$, and $d^-(m_i) \ge 2$ forces $a^* \to m_1, m_2$, so $Q_1 = \{u^*, b_3\}$ gives $N^+[Q_1] \cup N^+[Q_M] = V$.
- **$|B_M^+| = 1$ (say $B_M^+ = \{b_1\}$):** If $b_3$ (or $b_2$) beats both $m_1, m_2$, then $\{u^*, b_3\}, \{u^*, b_2\}$ (or $\{u^*, b_2\}, \{u^*, b_1\}$) give Strong-$P$. Otherwise WLOG $b_3 \to m_1$ and $b_3 \sim_G m_2$; then $Q_1 = \{m_2, b_3\}$ is a QK covering $V \setminus (A \cup \{b_2\})$. If $b_2 \to m_2$ then $Q_2 = \{u^*, b_2\}$ gives Strong-$P$; else $b_2 \to m_1, b_2 \sim_G m_2$, so $d^-(m_2) \ge 2$ forces $a^* \to m_2$ and $b_1 \to m_2$, making $Q_2 = \{u^*, b_1\}$ a QK with $N^+[Q_1] \cup N^+[Q_2] = V$.
- **$|B_M^+| = 0$:** If any $b_i$ beats both $m_1, m_2$, then $\{u^*, b_i\}$ and $\{u^*, b_{i-1}\}$ give Strong-$P$. Otherwise every $b_i$ beats one of $m_1, m_2$ and is non-adjacent to the other; WLOG $b_1 \to m_1, b_1 \sim_G m_2$ and at least one of $b_2, b_3$ beats $m_1$. Then $Q_1 = \{m_2, b_1\}$ is a QK covering $V \setminus (A \cup \{b_3\})$, and $Q_2 = \{u^*, b_3\}$ (if $b_3 \to m_2$, or if $b_1,b_2,b_3 \to m_1$ where $d^-(m_2) \ge 1 \implies a^* \to m_2$) or $Q_2 = \{u^*, b_2\}$ (if $b_2 \to m_2, b_3 \to m_1$) gives $N^+[Q_1] \cup N^+[Q_2] = V$. $\square$

*Precision Audit Note:* Exhaustive check of $\widetilde{H}(3,2)$ (Gate 3) confirms all **1,767/1,767** configurations with $\delta^-(M^-) \ge 2$ pass, while **64** configurations with $d^-(m_2) = 1$ ($N^-(m_2) = \{m_1\}$, $B^-(m_1) = B^-(m_2) = \emptyset$, $a^* \to m_1, a^* \not\to m_2$) fail in $\widetilde{H}(3,2)$. For $n \le 8$ (and $n = 9$ with $\delta^+(D) \ge 2$), $d^-(m_2) = 1$ is immediately eliminated by Theorem 2.2 (and Theorem 2.5 below).

---

### 1.4 Theorem 2.4 (100% Universal $n \le 8$ SF FSP) — **CRITICAL GAP IDENTIFIED & REPAIRED**

**Audit Finding:** After Lane 261 Theorem 4.2 reduces $n = 8$ SF FSP to an 8-vertex SC, sink-free, vertex-critical non-Two-OKP digraph $D$ with $\alpha(D) = 2$, Lane 264 applies Digon-Elimination (Prop 2.5a) to obtain an oriented spanning subdigraph $D' \subseteq D$ (with $\alpha(D') = 2$) and invokes Lemma 2.1 to get $\delta^+(D') \ge 2$. However, deleting one arc of a digon can break vertex-criticality of non-Two-OKP (if some $D' - v$ becomes non-Two-OKP), so Lemma 2.1 cannot be applied directly to $D'$ without ruling out the non-vertex-critical case.

**Complete Pure-Math Repair (Zero 8-Vertex Enumeration):**
Given the oriented 8-vertex $\alpha(D') = 2$ spanning subdigraph $D' \subseteq D$:
1. If $D'$ is non-SC: Lane 255 Theorem 2.1 reduces $\mathrm{WLQK}(D')$ to a source SCC of size $\le 7$, closed by $n \le 7$ SF FSP (Lane 251 Thm 2.1).
2. If $D'$ is SC and Two-OKP: closed by Strong-$P$.
3. If $D'$ is SC, non-Two-OKP, and **not vertex-critical**: then $\exists v \in V(D')$ such that $D' - v$ is a 7-vertex oriented non-Two-OKP digraph. By Lane 251 Theorem 2.1, $D' - v$ is either:
   - a 7-tournament $S_7$: then $D' = \{v\} \cup S_7$, closed pure-math by Theorem 4.1 ($\ge 9/16$); or
   - isomorphic to $N_7^*$ (adj `[84, 97, 26, 19, 98, 9, 44]`), which has **a unique non-edge** $\{2, 5\}$ (Gate 4). Setting $H_2 = \{v, 2\}$, $S_6 = V(D') \setminus H_2$ is a 6-tournament, so **$D' = H_2 \cup S_6$**, closed pure-math by Theorem 3.1 ($\ge 9/16$)!
4. If $D'$ is SC and **vertex-critical non-Two-OKP**: Lemma 2.1 applies directly to $D'$, giving $\delta^+(D') \ge 2$ ($|A| \ge 2$). Any vertex $x$ with $d^-(x) = 1$ has $|N_{\overline{D'}}(x)| = 8 - 1 - 1 - d^+(x) \le 4$, closed by Theorem 2.2. Thus $\delta^-(D') \ge 2$, and for $u^* \in U = V \setminus N^{++}[J^*]$ we have $|B| \ge 3, |A| \ge 2, |M^-| \ge 2$ with $1 + |B| + |A| + |M^-| = 8$, forcing the unique shape $(3, 2, 2)$, closed by Theorem 2.3! $\square$

---

### 1.5 Theorem 3.1 ($H_2 \cup S$) & Sharpened Theorem 5.1 ($|S| \ge k+2$) — **CONFIRMED AIRTIGHT**

- **Theorem 3.1 ($H_2 \cup S$):** Independently reproved via Bad-Set Weight-Transfer + lexicographic maximizer over $\mathcal{F} = \{J_s : s \in S_{\text{good}}\} \cup \{J_{h_1}, J_{h_2}\}$ (setting $J_{h_2} = \{h_2\}$ if $h_1 \in N^{++}[\{h_2\}]$ and $J_{h_2} = \{h_1\}$ otherwise for $h_1 \to h_2$), giving $w(N^+[J^*]) \ge \frac{n+1}{2n}$ with $|Q| \le 2$ pointwise for $K_2 \cup S$ (and $|Q| \le 3$ for $I_2 \cup S$), arbitrary digons, no SF needed. Verified on 100/100 instances (Gate 5).
- **Sharpened Theorem 5.1 ($I_k \cup S$ Sink-Part FSP Lift):** For $S_{\text{sink}} = I_k \cup S$ ($|S_{\text{sink}}| = k + |S|$) and any $X = N^+(Q_R) \cap S_{\text{sink}}$, the remainder $S_{\text{sink}} \setminus X = I' \cup S'$ has $|I'| \le k$ and $S'$ semicomplete, so Theorem 4.1 gives a QK distribution on $S_{\text{sink}} \setminus X$ with coverage $\ge 1/2$ and $|Q'| \le k + 1 \le \frac{k + |S|}{2} \iff |S| \ge k + 2$ (without SF). Sharpness at $k = 1, |S| \in \{0, 1, 2\}$ ($2 \min |Q| > n$) verified in Gate 5.

---

## Section 2: Breakthrough Extensions via $A$-Contraction $\widetilde{H}$ (Target 2)

### 2.1 The $A$-Contraction Reduction Lemma ($\widetilde{H}$)

**Lemma 2.0 ($A$-Contraction Reduction).** *Let $D$ be an oriented SC $\alpha(D) \le 2$ digraph with $V(D) = \{u^*\} \sqcup B \sqcup A \sqcup M^-$ ($B = N_{\overline{D}}(u^*)$, $A = N^+(u^*)$, $M^- = N^-(u^*)$). Define the $(2 + |B| + |M^-|)$-vertex contracted digraph $\widetilde{H}$ on $\{u^*, a^*\} \sqcup B \sqcup M^-$ by retaining all arcs of $D[\{u^*\} \cup B \cup M^-]$, adding $u^* \to a^*$, and adding $a^* \to m$ iff $\exists a \in A$ with $a \to m$ in $D$. Let $\mathcal{Q}_0(\widetilde{H})$ be the family of QKs of $\widetilde{H}$ contained in $\{u^*\} \cup B \cup M^-$. Then:*
1. *Every $Q \in \mathcal{Q}_0(\widetilde{H})$ is a QK of $D$ (for arbitrary $|A|$ and arbitrary arcs inside $A$ and between $A$ and $B \cup M^-$).*
2. *For any weight $w$ on $V(D)$, defining $\widetilde{w}(a^*) = w(A)$ and $\widetilde{w}(v) = w(v)$ elsewhere gives $w(N^+_D[Q]) \ge \widetilde{w}(N^+_{\widetilde{H}}[Q])$ for all $Q \in \mathcal{Q}_0(\widetilde{H})$, hence $t_{\mathrm{WLQK}}(D) \ge t_{\mathrm{WLQK}}(\widetilde{H}, \mathcal{Q}_0)$.*

*Proof.* Every $Q \in \mathcal{Q}_0(\widetilde{H})$ must intersect $\{u^*\} \cup M^-$ (otherwise $a^* \notin N^{++}_{\widetilde{H}}[Q]$ since $u^*$ is the unique in-neighbor of $a^*$). If $u^* \in Q$, then $A \subseteq N^+_D[Q]$ (covering $w(A) = \widetilde{w}(a^*)$) and any $a^* \to m$ is realized by some $a \in A$ with $a \to m$, putting $m \in N^{++}_D[Q]$. If $u^* \notin Q$ and $m \in Q \cap M^-$, then $m \to u^* \to A$ puts $A \subseteq N^{++}_D[Q]$ while $a^* \notin N^+_{\widetilde{H}}[Q]$, so $w(N^+_D[Q]) \ge \widetilde{w}(N^+_{\widetilde{H}}[Q])$. $\square$

### 2.2 New Arbitrary-$n$ Infinite-Family Closures & Exact $(3, 3)$ Dichotomy

- **Theorem 2.5 (Universal $(|B|, |M^-|) = (5, 1)$ Closure, arbitrary $n$, arbitrary $|A|$):** Every oriented SC $\alpha(D) \le 2$ digraph containing a vertex $u^*$ with $d^-(u^*) = 1$ and $|N_{\overline{D}}(u^*)| = 5$ satisfies $\mathrm{WLQK}(D)$.  
  *Proof:* By Lemma 2.0, it suffices to check $t_{\mathrm{WLQK}}(\widetilde{H}, \mathcal{Q}_0) \ge 1/2$ across all 12 non-isomorphic 5-tournaments $D[B]$ and all $3^5 = 243$ attachment patterns of $m$ to $B$ (with worst-case $a^* \to m$ only when $B^-(m) = \emptyset$). Gate 6 verifies **2,916 / 2,916 PASS (0 failures)**. $\square$

- **Theorem 2.6 (Universal $(|B|, |M^-|) = (4, 2)$ Closure under $\delta^-(M^-) \ge 2$, arbitrary $n$, arbitrary $|A|$):** Every oriented SC $\alpha(D) \le 2$ digraph with a non-QK IS-maximizer $J^*$ and $u^* \in U = V \setminus N^{++}[J^*]$ satisfying $|B| = 4$, $|M^-| = 2$, and $\delta^-(M^-) \ge 2$ satisfies $\mathrm{WLQK}(D)$.  
  *Proof:* Since $u^* \in U$, $D[B]$ has no source, so $D[B] \in \{C_3 \to s, T_4\}$. By Lemma 2.0, Gate 6 exhaustively verifies all **42,840 / 42,840** valid $\widetilde{H}(4, 2)$ configurations (21,420 for $C_3 \to s$ and 21,420 for $T_4$) satisfy $t_{\mathrm{WLQK}}(\widetilde{H}, \mathcal{Q}_0) \ge 1/2$ (0 failures, even without $u^* \in U$). $\square$

- **Theorem 2.7 (Exact $(|B|, |M^-|) = (3, 3)$ Dichotomy & $11/24$ $A$-Contraction Barrier):**
  1. *(Positive — Arbitrary $n$, Arbitrary $|A|$):* Every oriented SC $\alpha(D) \le 2$ digraph with $D[B] \cong C_3$, $|M^-| = 3$, $\delta^-(M^-) \ge 2$, and **$D[M^-] \not\cong C_3$** (all 5 non-$C_3$ types: $T_3, P_3, \text{OutStar}, \text{InStar}, K_2+v$) satisfies $\mathrm{WLQK}(D)$ unconditionally — verified exhaustively on all **16,038 / 16,038** $\widetilde{H}(3, 3)$ orbits mod $C_3$ in Gate 7 (0 failures).
  2. *(Exact Barrier at $D[M^-] \cong C_3$):* On $\widetilde{H}(3, 3)$ with $B = C_3 = (1 \to 2 \to 3 \to 1)$, $M^- = C_3 = (4 \to 5 \to 6 \to 4)$, $M^- \to B$ (all 9 arcs), and $a^* \to M^-$ (all 3 arcs), the exact weight $w = (0, \frac{1}{24}, \frac{1}{24}, \frac{1}{24}, \frac{1}{6}, \frac{1}{6}, \frac{1}{6}, \frac{3}{8})$ (which satisfies the $u^* \in U$ condition $w(u^*) + w(M^-) = \frac{1}{2}$) gives $\max_{Q \in \mathcal{Q}_0(\widetilde{H})} w(N^+[Q]) = \frac{11}{24} < \frac{1}{2}$ (Gate 7). Thus closing $D[M^-] \cong C_3$ genuinely requires QKs intersecting $A$.

- **Corollary 2.8 ($n = 9$ $\alpha(D) \le 2$ Reduction):** Let $D$ be any 9-vertex oriented SC $\alpha(D) \le 2$ digraph with $\delta^+(D) \ge 2$ (in particular, any 9-vertex vertex-critical non-Two-OKP oriented SC $\alpha(D) \le 2$ digraph). If $\delta^-(D) = 1$, then $|N_{\overline{D}}(v)| \le 5$, closed by Theorems 2.2 and 2.5. If $\delta^-(D) \ge 2$, then $1 + |B| + |A| + |M^-| = 9$ with $|B| \ge 3, |A| \ge 2, |M^-| \ge 2$ leaves only $(3, 3, 2)$ (closed by Theorem 2.3), $(4, 2, 2)$ (closed by Theorem 2.6), and $(3, 2, 3)$ with $D[M^-] \not\cong C_3$ (closed by Theorem 2.7). **Only the single shape $(3, 2, 3)$ with $D[M^-] \cong C_3$ remains open**, and 200/200 adversarial realizations of both $M^- = C_3$ obstruction families pass with $\min t_{\mathrm{WLQK}} = 5/8$ (Gate 7).

---

## Section 3: Extension to $K_3 \cup S$ ($S_1 \cup S_2$ with $|S_1| = 3$, Target 3)

Let $D = H_3 \cup S$ where $D[H_3]$ and $D[S]$ are semicomplete ($|H_3| = 3$, arbitrary $|S|$, arbitrary digons, no SF).
1. **Reduction:** Digon-Elimination reduces $\mathrm{WLQK}(D)$ (and $\ge \frac{n+1}{2n}$ coverage with $|Q| \le 2$) to oriented $D' = H_3' \cup S'$ ($H_3' \in \{T_3, C_3\}$), and Lane 255 Thm 2.1 reduces further to oriented SC $H_{\le 3} \cup S''$ (with $|H| \le 2$ already closed by Theorem 3.1).
2. **Exact Master-$C_3$ Structure on $T_3 \cup S$:** If $H_3' \cong T_3 = (h_1 \to h_2 \to h_3, h_1 \to h_3)$ and the lex-max IS $J^*$ is not a QK with $U = V \setminus N^{++}[J^*] \ne \emptyset$, then for any $u^* \in S$ we have $N_{\overline{D'}}(u^*) \subseteq T_3$, which is $C_3$-free — contradicting the Master $C_3$-Obstruction! Hence **$U \cap S = \emptyset$** ($U \subseteq T_3$), so $B = N_{\overline{D'}}(u^*) \subseteq S$ and $B \cup (M^- \cap S) \subseteq S$ is semicomplete.
3. **Bad-Set Weight-Transfer on $T_3 \cup S$:** Defining $S_{\text{good}} = \{s \in S : H_3 \subseteq N^{++}[J_s]\}$ (so $s \in S_{\text{bad}} \implies h_1 \to s$), setting $J_{h_1} = \{h_1\}$, $J_{h_2} = \{h_2\}$ if $H_3 \subseteq N^{++}[\{h_2\}]$ else $\{h_1\}$, and $J_{h_3} = \{h_3\}$ if $H_3 \subseteq N^{++}[\{h_3\}]$ else $\{h_2\}$ if $H_3 \subseteq N^{++}[\{h_2\}]$ else $\{h_1\}$ covers every pair $(u, v)$ *except* the single cyclic configuration $h_1 \to y \to h_2 \to h_3 \to y$ with $y \in S_{\text{good}}$ and $H_3 \subseteq N^{++}[\{h_2\}]$, $H_3 \not\subseteq N^{++}[\{h_3\}]$.
4. **Exact Empirical Verification (Gate 8):** **160 / 160** adversarial $K_3 \cup S$ digraphs (120 $C_3/T_3 \cup S$ with digons and no SF + 40 $K_3 \cup \text{Paley-7}$ at $n = 10$) satisfy $t_{\mathrm{WLQK}}(D) \ge \frac{n+1}{2n}$ ($\min t_{\mathrm{WLQK}} = 3/5$, $\min \text{ratio} = 21/20 \ge 1$). Full unconditional closure of $K_3 \cup S$ (handling the cyclic $T_3$ configuration and $C_3 \cup S$ when $u^* \in S$) remains open.

---

## Verification Receipts (`verify_all.py`)

| Gate | Scope | Exact Result |
|------|-------|--------------|
| Gate 1 | Audit Lemma 2.1 (Sink-Addition OKP & $d^+ \le 1$ Two-OKP w/ digons) | 80/80 + 60/60 PASS |
| Gate 2 | Audit Theorem 2.2 ($d^-(u^*) = 1, \lvert B \rvert \in \{3, 4\}$) | 240/240 PASS ($\min t = 5/8$) |
| Gate 3 | Audit Theorem 2.3 ($\widetilde{H}(3,2)$ exhaustive + 200 full $D$, $n=8\dots 11$) | 1,767/1,767 + 200/200 PASS (64 $d^-=1$ noted) |
| Gate 4 | Repair Theorem 2.4 ($N_7^*$ unique non-edge $(2,5) \implies N_7^* + v = H_2 \cup S_6$) | 50/50 PASS ($\min t = 3/5 \ge 9/16$) |
| Gate 5 | Audit Theorem 3.1 ($H_2 \cup S$) & Sharpened Theorem 5.1 ($\lvert S \rvert \ge k+2$) | 100/100 PASS ($\min \text{ratio} = 16/15$) + sharpness |
| Gate 6 | NEW Target 2 Exhaustive $\widetilde{H}(5,1)$ & $\widetilde{H}(4,2)$ (arbitrary $\lvert A \rvert$) | 2,916/2,916 + 42,840/42,840 PASS |
| Gate 7 | NEW Target 2 $\widetilde{H}(3,3)$ non-$C_3$ + $11/24$ barrier + 200 $n=9$ $(3,2,3)$ | 16,038/16,038 + $11/24$ + 200/200 PASS ($\min t = 5/8$) |
| Gate 8 | NEW Target 3 $K_3 \cup S$ ($C_3/T_3 \cup S$ + $K_3 \cup \text{Paley-7}$) | 160/160 PASS ($\min t = 3/5$, $\min \text{ratio} = 21/20$) |
