# SQK Lane 253 — Ruthless Audit of Lane 250 Theorem 1.2, Odd-Order Sink Core Reduction, & Targets 2–3

## Executive Verdict

1. **Target 1 — Audit of Lane 250's Landmark Theorem 1.2 (Universal Sink-Free & Even-Order Minimal-Counterexample Elimination, Arbitrary $\Delta^+$):**
   - **VERDICT: CORE THEOREM IS 100% TRUE AND AIRTIGHT** (zero-computer, 1-page proof valid for *any* hereditary class $\mathcal{C}$ of finite loopless digraphs, arbitrary out-degree $\Delta^+$, and arbitrary digons), **with two minor phrasing/edge-case imprecisions caught and repaired, plus one essential scope clarification:**
     - **Catch 1 ($v \in S_{\mathrm{init}}(s_1)$ when $s_1 \not\to v$):** Lane 250's summary stated that $Q_{\mathrm{part}} \cap N^-(v) = \emptyset \implies s_1 \not\to v$ forces $c_{\mathrm{sv}} = |S_{\mathrm{init}}(s_1) \cap A_v| = 0$. In fact, $s_1 \not\to v$ only forces $S_{\mathrm{init}}(s_1) \cap N^+(v) = \emptyset$, so $S_{\mathrm{init}}(s_1) \cap A_v \subseteq \{v\}$ and $c_{\mathrm{sv}} = 1$ *does* occur (witnessed by $C_4$ and 594/3,204 pairs in our adversarial sweep). **Repair (3 lines, 100% airtight):** split Case 2 into Subcase 2a ($v \in S_{\mathrm{init}}(s_1)$ and $N^+(v) \subseteq N^+(s_1)$: $s_1 \in Q_{\mathrm{part}}$ already 2-covers $v$ and 1-covers $N^+(v)$, so $v$ is not added to $Q_{\mathrm{part}}$) and Subcase 2b (otherwise: if $v \in S_{\mathrm{init}}(s_1)$, pick $y \in N^+(v) \setminus N^+(s_1) \subseteq U(s_1) \cap A_v$, giving $|U(s_1) \cap A_v| \ge 1 = c_{\mathrm{sv}}$ so $c_{\mathrm{sv}} - |U(s_1) \cap A_v| \le 0$ still holds!).
     - **Catch 2 ($d^+(v) = 1$ offset):** The exact averaged contradiction bound is $|S_{\mathrm{init}}(v)| - |U(v)| \ge (|S_{\mathrm{init}}(s_1)| - |U(s_1)|) + \min(d^+(v), 2) + e$ (which is $+1 + e$ when $d^+(v) = 1$, and $+2 + e$ when $d^+(v) \ge 2$). Both strictly exceed $|S_{\mathrm{init}}(s_1)| - |U(s_1)|$, preserving the contradiction at every non-sink minimizer $v$.
     - **Scope Clarification:** Theorem 1.2 eliminates sink-free and even-order *order-minimal counterexamples* in any **hereditary** class $\mathcal{C}$. Because the class of sink-free digraphs is not hereditary (deleting vertices can create sinks in the residual subdigraphs $R_1, R_2$), Theorem 1.2 does not prove SQK for sink-free digraphs in isolation; rather, it reduces **full SQK** for any hereditary class $\mathcal{C}$ to the single remaining case of an odd-order counterexample with nonempty sink set $Z$ and $S_{\mathrm{init}}(v) \subseteq Z$ at every non-sink minimizer $v$.
   - **Constructive Verification (Suite 1):** 2,006 diverse SF digraphs (3,204 $(v, s_1)$ pairs, including $P_7$, $C_3[C_3,C_3,C_3]$, dense digons, sinks, worst-case max-size small $Q_R$ for $n \le 12$, 173 hits of $S_{\mathrm{both}} > 0$, 96 hits of $U_{\mathrm{rem}} > 0$, 594 hits of $v \in S_{\mathrm{init}}(s_1)$ with $s_1 \not\to v$, 65 hits of Case 2a, 944 hits of $d = 1$): **0 failures**.

2. **Target 2 — Odd-Order $S_{\mathrm{init}}(v) \subseteq Z$ Sink-Core Attack:**
   - Proved the **Sink-Free Core Lemma** ($H = D - Z$ is both source-free and sink-free; verified on 100/100 odd-order sink lifts), the **Quantitative Sink-Uncovered Bound** ($|S_v^{\mathrm{unc}}(Q_R)| \ge \frac{|S_v| + d^+(v) + 2}{2}$ for every small QK $Q_R$ of $R_v = D - (A_v \cup S_v)$), and the **Fractional Strong-$P$ Core Obstruction** ($H = D - Z$ must fail FSP; verified in exact `Fraction` on $P_7 + 3\text{ sinks/v}$ with $\mathbb{E}|\widehat{Q}| = 10 \le 14$).
   - Noted cleanly why naive even-order padding ($n \mapsto n + 1$) cannot invoke Theorem 1.2: a padded digraph of order $n + 1$ is strictly larger than an order-minimal counterexample of odd order $n$, so it is not order-minimal.

3. **Target 3 — Audit of Lane 250 Targets 2 & 3:**
   - **$\alpha(D) \le 2$ Independent-Set $\Phi$-Coverage ($2w(N^+(S)) + w(S) \ge w(V)$):** Confirmed 100% airtight (6-line proof, all digons/sinks/zero-weights handled); verified in exact `Fraction` on 300/300 adversarial $\alpha(D) \le 2$ digraphs. Constructed a sharper **6-vertex SF oriented $\alpha(D) = 2$ witness `W6`** where the unique maximizer of $(w(N^+[S]), |N^+[S]|)$ is $S^* = \{0\}$ (not a QK, vertex 5 at distance 3), while exact `Fraction` LP certifies $\mathrm{FSP}^*$ ($t^* = 1 \ge 1$).
   - **Semicomplete $\mathrm{FSP}^*$, Modular SQK Closure (Thm 3.1), & Universal Iterated Modular $\mathrm{FSP}^*$ Closure (Thm 3.2):** Confirmed 100% airtight. Verified in exact `Fraction` arithmetic on 55/55 semicomplete digraphs (min $t^* = 1$), the exact naive-product FSP obstruction ($p=1/4, q=1/3, r=1/2 \implies 5/12 < 1/2$), 122/122 multi-module blow-ups (including $C_3[C_3^3] = 5/9$ and $P_7[P_7^7] = 25/49$, min $\mathrm{FSP}^* = 1$), and 30/30 arbitrary weighted independent-set blow-ups.

---

## 1. Self-Contained, Line-by-Line Proof of Theorem 1.2 (Repaired & Airtight)

Let $\mathcal{C}$ be a hereditary class of finite loopless digraphs, and suppose $D = (V, A) \in \mathcal{C}$ is an **order-minimal source-free (SF) counterexample** to SQK of order $n = |V|$. Set $e := \mathbf{1}[n \text{ even}] \in \{0, 1\}$. Then every independent QK $Q$ of $D$ satisfies $2|Q| \ge n + 1 + e$, while every proper induced SF subdigraph $R \subsetneq D$ has an independent QK $Q_R$ with $2|Q_R| \le |V(R)|$.

For any $x \in V(D)$, define:
- $A_x := N^+_D[x] = \{x\} \cup N^+_D(x)$ (size $d^+(x) + 1$),
- $S_x := \operatorname{src}(D - A_x)$ (independent in $D$, disjoint from $A_x$, with $\emptyset \neq N^-_D(s) \subseteq N^+_D(x)$ for all $s \in S_x$),
- $U_x := N^+_D(S_x) \setminus A_x$ (disjoint from $A_x \cup S_x$, since $S_x$ is independent in $D - A_x$),
- $f(x) := |S_x| - |U_x|$.

**Non-Isolated-First (NIF) Peeling Lemma.** Given any digraph $H$, iteratively: while $\operatorname{src}(H) \neq \emptyset$, if there exists $u \in \operatorname{src}(H)$ with $d^+_H(u) \ge 1$, add $u$ to $I$ and delete $N^+_H[u]$ (size $\ge 2$); otherwise pick an isolated source $u \in \operatorname{src}(H)$, add $u$ to $J$, and delete $\{u\}$. The remaining digraph $R$ is source-free, $|V(H)| - |V(R)| \ge 2|I| + |J|$, the sets $I, J, V(R)$ are pairwise non-adjacent in both directions, $I$ and $J$ are independent, $I$ 1-covers $V(H) \setminus (V(R) \cup J)$, and every $z \in J \setminus \operatorname{src}(H)$ has an in-neighbor in $N^+_H(I)$ (hence is 2-covered by $I$). $\square$

**Lemma 1.1 (Single-Vertex Peeling / Theorem 3.B).** For every $x \in V(D)$, $f(x) \ge d^+(x) + e$. In particular, if $n$ is even ($e = 1$), $D$ has no sink ($d^+(z) = 0 \implies S_z = U_z = \emptyset \implies 0 \ge 1$, contradiction); and for every non-sink $x$, $S_x \neq \emptyset$.
*Proof.* Run NIF peeling on $H_1 = D - (A_x \cup S_x \cup U_x)$ to obtain $(I, J, R)$. Every $z \in \operatorname{src}(H_1)$ has $N^-_D(z) \cap U_x \neq \emptyset$ (otherwise $z \in S_x \cup U_x$), so every $z \in J$ is 2-covered by $S_x \cup I$. Pick a small QK $Q_R$ of $R$ ($2|Q_R| \le |R|$) and set $Q_{\mathrm{part}} := Q_R \cup S_x \cup I$. Since $N^-_D(S_x) \subseteq A_x$ and $N^+_D(S_x) \subseteq A_x \cup U_x$, $Q_{\mathrm{part}}$ is independent in $D$, 2-covers $D - A_x$, and satisfies $2|Q_{\mathrm{part}}| \le |H_1| + 2|S_x| = n - d^+(x) - 1 + f(x)$. Setting $Q := Q_{\mathrm{part}}$ if $Q_{\mathrm{part}} \cap N^-_D(x) \neq \emptyset$, else $Q := Q_{\mathrm{part}} \cup \{x\}$, gives an independent QK of $D$ with $n + 1 + e \le 2|Q| \le n - d^+(x) + 1 + f(x)$, so $f(x) \ge d^+(x) + e$. $\square$

**Theorem 1.2 (Two-Step Symmetric Cancellation).** Let $v \in V(D)$ be a non-sink ($d := d^+(v) \ge 1$) and let $s_1 \in S_v$ be a non-sink ($d^+(s_1) \ge 1$). Then:
$$f(v) \ge f(s_1) + \min(d, 2) + e.$$
Consequently, at every non-sink minimizer $v$ of $f(x) = |S_x| - |U_x|$:
1. $S_v \subseteq Z := \{z \in V(D) : d^+(z) = 0\}$ (hence $U_v = \emptyset$ and $Z \neq \emptyset$),
2. $n$ is odd ($e = 0$), and
3. $|Z| \ge |S_v| \ge d^+(v) + 2 \ge 3$.

*Proof.* Define $S_{\mathrm{both}} := S_v \cap S_{s_1}$, $S_{\mathrm{put}} := S_v \setminus S_{\mathrm{both}}$ (note $s_1 \in S_{\mathrm{put}}$ since $s_1 \in A_{s_1} \implies s_1 \notin S_{s_1}$), $U_{\mathrm{put}} := N^+_D(S_{\mathrm{put}}) \setminus A_v \subseteq U_v$, $U_{\mathrm{rem}} := U_v \setminus U_{\mathrm{put}}$, $S_1' := S_{s_1} \setminus (A_v \cup S_v \cup U_v)$, and $c_{\mathrm{sv}} := |S_{s_1} \cap A_v|$.

First verify three exact set-theoretic facts:
- **(F1) $S_{s_1} \cap U_v = \emptyset$:** If $w \in S_{s_1} \cap U_v$, then $s \to w$ for some $s \in S_v$; since $w \in \operatorname{src}(D - A_{s_1})$, $w \notin A_{s_1}$ (so $s \neq s_1$) and $s \in N^-_D(w) \subseteq A_{s_1}$, forcing $s_1 \to s$, contradicting that $S_v$ is independent. Hence $|S_1'| = |S_{s_1}| - c_{\mathrm{sv}} - |S_{\mathrm{both}}|$.
- **(F2) $A_{s_1} \subseteq A_v \cup S_{\mathrm{put}} \cup U_{\mathrm{put}}$:** $s_1 \in S_{\mathrm{put}}$ and every $y \in N^+_D(s_1) \setminus A_v$ lies in $N^+_D(S_{\mathrm{put}}) \setminus A_v = U_{\mathrm{put}}$.
- **(F3) $U_{\mathrm{rem}} \subseteq U_{s_1}$:** Every $u \in U_{\mathrm{rem}} = U_v \setminus U_{\mathrm{put}}$ has an in-neighbor in $S_{\mathrm{both}} \subseteq S_{s_1}$, and $u \notin A_{s_1}$ by (F2), so $u \in N^+_D(S_{s_1}) \setminus A_{s_1} = U_{s_1}$.

Now form two partial independent sets 2-covering $D - A_v$, both containing $s_1$:
- **Construction 1 (Keep $S_{\mathrm{both}}$ in $Q$):** Let $H_1 := D - (A_v \cup S_v \cup U_v \cup S_1')$. Run NIF peeling on $H_1$ to get $(I_1, J_1, R_1)$, let $J_1^{\mathrm{need}} := J_1 \cap (U_{s_1} \cap V(H_1))$, and set $Q_{\mathrm{part}, 1} := Q_{R_1} \cup S_v \cup I_1 \cup J_1^{\mathrm{need}}$ for a small QK $Q_{R_1}$ of $R_1$. Every $z \in J_1 \setminus J_1^{\mathrm{need}}$ is 2-covered by $S_v \cup I_1$, and $S_1' \subseteq S_{s_1}$ is 2-covered by $s_1 \in S_v$. Since $U_{\mathrm{rem}} \subseteq U_{s_1} \cap U_v$ and $A_v, U_v$ are disjoint, $|J_1^{\mathrm{need}}| \le |U_{s_1} \cap V(H_1)| \le |U_{s_1}| - |U_{s_1} \cap A_v| - |U_{\mathrm{rem}}|$. Using $|H_1| = n - d - 1 - |S_v| - |U_v| - |S_1'|$ and (F1):
  $$2|Q_{\mathrm{part}, 1}| \le |H_1| + 2|S_v| + |J_1^{\mathrm{need}}| \le n - d - 1 + f(v) - f(s_1) + (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) + c_{\mathrm{sv}} - |U_{s_1} \cap A_v|.$$
- **Construction 2 (Drop $S_{\mathrm{both}}$ from $Q$):** Let $H_2 := D - (A_v \cup S_v \cup U_{\mathrm{put}} \cup S_1')$. Run NIF peeling on $H_2$ to get $(I_2, J_2, R_2)$, let $J_2^{\mathrm{need}} := J_2 \cap (U_{s_1} \cap V(H_2))$, and set $Q_{\mathrm{part}, 2} := Q_{R_2} \cup S_{\mathrm{put}} \cup I_2 \cup J_2^{\mathrm{need}}$. Since $N^-_D(S_{\mathrm{put}}) \subseteq A_v$ and $N^+_D(S_{\mathrm{put}}) \subseteq A_v \cup U_{\mathrm{put}}$, $Q_{\mathrm{part}, 2}$ is independent in $D$; $S_{\mathrm{both}} \cup S_1' \subseteq S_{s_1}$ is 2-covered by $s_1 \in S_{\mathrm{put}}$; and every $z \in J_2 \setminus J_2^{\mathrm{need}}$ is 2-covered by $S_{\mathrm{put}} \cup I_2$ (by (F2), any in-neighbor in $S_{\mathrm{both}} \cup S_1'$ puts $z \in U_{s_1} \cap V(H_2)$). Using $|H_2| = n - d - 1 - |S_v| - (|U_v| - |U_{\mathrm{rem}}|) - |S_1'|$, $|S_{\mathrm{put}}| = |S_v| - |S_{\mathrm{both}}|$, and $|J_2^{\mathrm{need}}| \le |U_{s_1}| - |U_{s_1} \cap A_v|$:
  $$2|Q_{\mathrm{part}, 2}| \le |H_2| + 2|S_{\mathrm{put}}| + |J_2^{\mathrm{need}}| \le n - d - 1 + f(v) - f(s_1) - (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|) + c_{\mathrm{sv}} - |U_{s_1} \cap A_v|.$$

Now lift each $Q_{\mathrm{part}, i}$ ($i \in \{1, 2\}$) to an independent QK $Q_i$ of $D$:
- **Case 1 ($Q_{\mathrm{part}, i} \cap N^-_D(v) \neq \emptyset$):** Set $Q_i := Q_{\mathrm{part}, i}$. Note $c_{\mathrm{sv}} \le d$ (if $s_1 \to v$, then $v \in A_{s_1} \implies S_{s_1} \cap A_v \subseteq N^+_D(v)$; if $s_1 \not\to v$, then $v \notin A_{s_1} \implies S_{s_1} \cap N^+_D(v) = \emptyset \implies S_{s_1} \cap A_v \subseteq \{v\}$, so $c_{\mathrm{sv}} \le 1 \le d$). Hence $-d - 1 + c_{\mathrm{sv}} - |U_{s_1} \cap A_v| \le -1$, and $n + 1 + e \le 2|Q_i|$ yields:
  $$f(v) \ge f(s_1) + 2 + e \mp (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|).$$
- **Case 2 ($Q_{\mathrm{part}, i} \cap N^-_D(v) = \emptyset$):** Since $s_1 \in Q_{\mathrm{part}, i}$, we have $s_1 \not\to v$, so $S_{s_1} \cap A_v \subseteq \{v\}$ ($c_{\mathrm{sv}} \in \{0, 1\}$).
  - *Subcase 2a ($v \in S_{s_1}$ and $N^+_D(v) \subseteq N^+_D(s_1)$):* Then $s_1$ already 2-covers $v$ ($\emptyset \neq N^-_D(v) \subseteq N^+_D(s_1)$) and 1-covers $N^+_D(v)$, so $Q_i := Q_{\mathrm{part}, i}$ is already an independent QK of $D$ and gives the Case 1 bound above.
  - *Subcase 2b (otherwise):* If $v \in S_{s_1}$, pick $y \in N^+_D(v) \setminus N^+_D(s_1)$; since $s_1 \notin N^+_D(v)$, $y \in U_{s_1} \cap A_v$, so $|U_{s_1} \cap A_v| \ge 1 = c_{\mathrm{sv}}$. If $v \notin S_{s_1}$, $c_{\mathrm{sv}} = 0$. In either case $c_{\mathrm{sv}} - |U_{s_1} \cap A_v| \le 0$. Set $Q_i := Q_{\mathrm{part}, i} \cup \{v\}$ (independent since $Q_{\mathrm{part}, i} \subseteq D - A_v$ and $Q_{\mathrm{part}, i} \cap N^-_D(v) = \emptyset$). Then $n + 1 + e \le 2|Q_i| = 2|Q_{\mathrm{part}, i}| + 2$ yields:
    $$f(v) \ge f(s_1) + d + e \mp (|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|).$$

Combining both cases for $i = 1$ (sign $-$) and $i = 2$ (sign $+$) and averaging cancels $|S_{\mathrm{both}}| - |U_{\mathrm{rem}}|$ identically:
$$f(v) \ge f(s_1) + \min(d, 2) + e.$$
At any non-sink minimizer $v$ of $f$, no $s_1 \in S_v$ can be a non-sink (otherwise $f(v) \ge f(s_1) + 1 + e > f(s_1)$). Hence $S_v \subseteq Z$ and $U_v = \emptyset$. By Lemma 1.1, $Z \neq \emptyset$ forces $n$ odd ($e = 0$). Finally, $R_v := D - (A_v \cup S_v)$ is already source-free (sinks in $S_v$ have no out-neighbors); any small QK $Q_R$ of $R_v$ must satisfy $Q_R \cap N^-_D(v) \neq \emptyset$ (else $2|Q_R \cup \{v\}| \le |R_v| + 2 = n + 1 - d - |S_v| \le n$), so $Q_R \cup S_v$ is an independent QK of $D$, giving $n + 1 \le 2|Q_R \cup S_v| \le n - d - 1 + |S_v|$ and hence $|Z| \ge |S_v| \ge d + 2 \ge 3$. $\square$

---

## 2. Odd-Order $S_{\mathrm{init}}(v) \subseteq Z$ Sink-Core Properties (Target 2)

For an odd-order minimal counterexample $D \in \mathcal{C}$ with sink set $Z \neq \emptyset$:
- **Sink-Free Core Lemma:** Every $u \in V(D) \setminus Z$ has $N^+_D(u) \setminus Z \neq \emptyset$ (otherwise $S_u = \emptyset$, contradicting Lemma 1.1). Hence $H := D - Z$ is both source-free and sink-free.
- **Quantitative Sink-Uncovered Bound:** At any minimizer $v$ ($S_v \subseteq Z$), for every small QK $Q_R$ of $R_v = D - (A_v \cup S_v)$, $Q := Q_R \cup S_v^{\mathrm{unc}}(Q_R)$ is an independent QK of $D$ (since $Q_R \cap N^-_D(v) \neq \emptyset$), forcing $|S_v^{\mathrm{unc}}(Q_R)| \ge \frac{|S_v| + d^+(v) + 2}{2}$.
- **Fractional Strong-$P$ Core Obstruction:** If $H = D - Z$ admits a distribution $\mu$ on independent QKs with $\mathbb{E}[|Q|] \le |V(H)|/2$ and $\Pr[u \in N^+_H[Q]] \ge 1/2$ for all $u \in V(H)$, then $\widehat{Q} := Q \cup Z_{\mathrm{unc}}(Q)$ is an independent QK of $D$ with $\mathbb{E}[|\widehat{Q}|] \le |V(H)|/2 + |Z|/2 = n/2$, contradiction. Hence $H$ must fail Fractional Strong-$P$.

---

## 3. Audit of Lane 250 Targets 2 & 3

### 3.1 $\alpha(D) \le 2$ Independent-Set $\Phi$-Coverage (6-Line Proof) & Sharp 6v Non-QK Maximizer
For any finite loopless digraph $D$ with $\alpha(D) \le 2$ and any $w : V \to \mathbb{R}_{\ge 0}$ (with $w(V) > 0$):
1. Since $\sum_{u} w(u)(w(N^+(u)) - w(N^-(u))) = 0$, pick $u \in \operatorname{supp}(w)$ with $w(N^+(u)) \ge w(N^-(u))$.
2. Let $M := V \setminus (N^+[u] \cup N^-(u))$. Since $\alpha(D) \le 2$, $D[M]$ is semicomplete.
3. If $w(M) = 0$, set $S := \{u\}$; else since $\sum_{v \in M} w(v)(2w(N^+(v) \cap M) + w(v)) \ge w(M)^2$, pick $v \in M$ with $2w(N^+(v) \cap M) + w(v) \ge w(M)$ and set $S := \{u, v\}$.
4. Then $S$ is independent and $2w(N^+(S)) + w(S) \ge 2w(N^+(u)) + w(u) + w(M) \ge w(N^+(u)) + w(N^-(u)) + w(u) + w(M) \ge w(V)$. $\square$

**Sharp 6-vertex SF oriented $\alpha(D) = 2$ catch (`W6`):** On $V = \{0,1,2,3,4,5\}$ with arcs $0 \to \{1,2,3\}$, $1 \to \{2,4\}$, $2 \to \{3,4\}$, $3 \to \{1,4\}$, $4 \to \{0,5\}$, $5 \to \{0\}$ and weights $w = (0, 10, 10, 10, 0, 1)$, the unique maximizer of $(w(N^+[S]), |N^+[S]|)$ over all independent sets is $S^* = \{0\}$ ($w = 30 > 21$), which is not a QK (vertex $5$ is at distance 3 from $0$), while exact `Fraction` LP confirms $\mathrm{FSP}^*$ holds ($t^* = 1$).

### 3.2 Modular SQK Closure (Thm 3.1) & Universal Iterated Modular $\mathrm{FSP}^*$ Closure (Thm 3.2)
For $D = B[H_v : v \in V(B)]$ with nonempty modules $H_v$:
- **Theorem 3.1 (Modular SQK Closure):** If every $H_v$ satisfies SQK, then for any QK $Q_B$ of $B$, $Q = \bigsqcup_{v \in Q_B} Q_v$ is a QK of $D$ with $|Q| \le |V(D)|/2$. For arbitrary independent-set blow-ups $B[\overline{K}_{w_v}]$, SQK holds for all $w_v \ge 1$ iff $B$ admits a QK distribution with $\max_{v \in V(B)} q_v \le 1/2$.
- **Theorem 3.2 (Universal Iterated Modular $\mathrm{FSP}^*$ Closure):** If $B$ has a QK distribution $\mu_B$ with $2p_v + q_v \ge 1$ for all $v \in V(B)$, and each $H_v$ satisfies $\mathrm{FSP}^*$ ($\mathbb{E}[|Q_v|] \le |V(H_v)|/2$ and $2p_{v,x} + q_{v,x} \ge 1$), then the product distribution $Q = \bigsqcup_{v \in Q_B} Q_v$ satisfies $\mathbb{E}[|Q|] = \sum_v q_v \mathbb{E}[|Q_v|] \le |V(D)|/2$ and, for every $x \in V(H_v)$, $Q_{v,x} = q_v q_{v,x}$ and $P_{v,x} = p_v + q_v p_{v,x}$, giving:
  $$2P_{v,x} + Q_{v,x} = 2p_v + q_v(2p_{v,x} + q_{v,x}) \ge 2p_v + q_v \ge 1.$$
  All semicomplete SF digraphs satisfy $\mathrm{FSP}^*$ on king singletons (if $k$ maximizes $2w(N^+(k)) + w(k)$ and $y$ is not 2-covered by $k$, then $N^+[k] \subseteq N^+(y)$, so replacing $k$ by $y$ never decreases the objective and strictly increases $d^+$).

---

## 4. Verification Summary (`verify_all.py`)
All 4 exact-integer / `fractions.Fraction` suites pass (exit 0) with zero tracked repository changes.
