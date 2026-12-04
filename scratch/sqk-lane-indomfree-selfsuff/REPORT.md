# In-Domination-Free Self-Sufficiency ($t(x) \ge 1$) & 1-Out-Coveredness ($\mathcal{Q}_{\mathrm{1cov}}(x)$) Report

## Executive Summary

We investigated the **In-Domination-Free Self-Sufficiency ($t(x) \ge 1$)** and **1-Out-Coveredness ($\mathcal{Q}_{\mathrm{1cov}}(x) \neq \emptyset$)** engine alongside **In-Domination Elimination** for Fractional Handshaking (FH), Discrete Handshaking (DH), and Quadratic LQK.

1. **Unconditional Positive Theorems Proved:**
   - **Theorem 1 (Strong In-Domination Elimination for FH, DH, and Quadratic LQK):** In *any* finite loopless digraph $D$ (no source-free or orientation assumption needed), if $u \to v$ and $N^-_D(u) \subseteq N^-_D(v)$, then every $Q \in \mathcal{Q}(D - v)$ belongs to $\mathcal{Q}(D)$ with $u \in N^+_D[Q] \implies v \in N^+_D[Q]$, whence $\mathrm{val}_{\mathrm{FH}}(D) \ge \mathrm{val}_{\mathrm{FH}}(D - v)$ (via $\mu_v := \mu_u$) and $\mathrm{DH}(D - v) \implies \mathrm{DH}(D)$. Weak in-domination ($N^-_D(u) \subseteq N^-_D(v)$ without $u \to v$) is strictly insufficient (sharp 4-vertex witness).
   - **Theorem 2 (Universal In-Domination-Free Blocker Lemma):** In any strong-in-domination-free digraph $D$, every blocker $w \in B(x) = N^-_D(x) \setminus N^{++}_D[x]$ has an in-neighbor $p_w \in M(x)$.
   - **Theorem 3 (Semicomplete All-Kings & Co-Bipartite Opposite-Side King-Unblockedness):**
     - **(3a)** Every vertex of a strong-in-domination-free semicomplete digraph (allowing digons) is a king.
     - **(3b)** In a strong-in-domination-free co-bipartite digraph $V = S_1 \sqcup S_2$, if $x \in S_i$ and $w \in B(x) \cap S_{3-i}$ has no in-neighbor in $N^-_D(x) \cap S_i$, then *every* $m \in M(x)$ 2-dominates $w$ in $D$. Hence any strong-in-domination-free co-bipartite digraph with no same-side blockers and no arcs from $N^-_D(x) \cap S_i$ to $B(x) \cap S_{3-i}$ is King-Unblocked, yielding $t(x) \ge 1$, $\mathrm{val}_{\mathrm{FH}}(D) \ge 1$, and Quadratic LQK unconditionally.

2. **Complete Exact Refutation of In-Domination-Free $t(x) \ge 1$ and $\mathcal{Q}_{\mathrm{1cov}}(x) \neq \emptyset$ Across All Target Classes:**
   Both **$t(x) \ge 1$** and **$\mathcal{Q}_{\mathrm{1cov}}(x) \neq \emptyset$** are **FALSE** even on **oriented, source-free, strong- AND weak-in-domination-free** digraphs (and even out-domination-free), in **co-bipartite**, **$\alpha(D) \le 2$**, **4-colorable**, and **general** digraphs—and even when restricted to **single-blocker $|B(x)| = 1$** in co-bipartite digraphs!
   - **Smallest $t(x) < 1$ witnesses:** $n = 8$ for 4-colorable (`4col_n8`, exact $t(0) = 4/5$) and $n = 8$ for co-bipartite / $\alpha \le 2$ (`alpha2_n8`, exact $t(0) = 4/5$); $n = 9$ for out-domination-free co-bipartite (`cobip_n9_outdomfree`, exact $t(0) = 4/5$); $n = 10$ for weak-indom-free + out-domination-free general (`both_domf_n10`, exact $t(0) = 4/5$).
   - **Empty $\mathcal{Q}_{\mathrm{1cov}}(0) = \emptyset$ witnesses:**
     - `G10_4col_empty_1cov` ($n = 10$, 21 arcs): oriented, source-free, 4-colorable, **strong-in-domination-free, weak-in-domination-free, AND out-domination-free**, with **$\mathcal{Q}_{\mathrm{1cov}}(0) = \emptyset$** and exact $t(0) = 2/3 < 1$.
     - `G11_cobip_empty_1cov` ($n = 11$, 31 arcs): oriented, source-free, **co-bipartite**, strong- AND weak-in-domination-free, with **$\mathcal{Q}_{\mathrm{1cov}}(0) = \emptyset$** and exact $t(0) = 2/3 < 1$ (showing Theorem 3b's no-arc-from-$N^-(x)\cap S_i$-to-$B(x)$ hypothesis is sharp with a single vertex $10 \in N^-(0) \cap S_1$).
   - **Single-blocker $|B(0)| = 1$ refutation:** `G11_cobip_B1_fail_t` ($n = 11$, 32 arcs): oriented, source-free, **co-bipartite**, strong- AND weak-in-domination-free, with $|B(0)| = 1$, $|\mathcal{Q}_{\mathrm{1cov}}(0)| = 4$ (covering all of $M(0)$), yet exact $t_{\mathrm{1cov}}(0) = 4/5 < 1$ and exact $t(0) = 22/23 < 1$.
   - **Crucial Survival Check:** Across **all 7/7** counterexamples, **$\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1) \ge 1$** AND **$\mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x) = 1$** still hold with exact `Fraction` primal=dual certificates!

---

## 1. Proofs of Positive Theorems

### Theorem 1 (Strong In-Domination Elimination for FH, DH, and Quadratic LQK)
Let $D = (V, A)$ be any finite loopless digraph, and let $u, v \in V$ ($u \neq v$) satisfy $u \to v$ and $N^-_D(u) \subseteq N^-_D(v)$. Set $D' = D - v$.
1. **Claim A:** Every $Q \in \mathcal{Q}(D')$ lies in $\mathcal{Q}(D)$ and satisfies $u \in N^+_D[Q] \implies v \in N^+_D[Q]$.
   *Proof:* $Q$ is independent in $D$ and 2-dominates $V \setminus \{v\}$. Since $Q \in \mathcal{Q}(D')$, $Q$ 2-dominates $u$ in $D'$:
   - If $u \in Q$, then $u \to v \implies v \in N^+_D[Q]$.
   - If $q \to u$ for some $q \in Q$, then $q \in N^-_D(u) \subseteq N^-_D(v) \implies q \to v \implies v \in N^+_D[Q]$.
   - If $q \to w \to u$ for $q \in Q, w \in V \setminus \{v\}$, then $w \in N^-_D(u) \subseteq N^-_D(v) \implies q \to w \to v \implies v \in N^{++}_D[Q]$.
   Thus $Q \in \mathcal{Q}(D)$, and the first two cases prove $u \in N^+_D[Q] \implies v \in N^+_D[Q]$. $\square$
2. **Claim B:** $\mathrm{val}_{\mathrm{FH}}(D) \ge \mathrm{val}_{\mathrm{FH}}(D')$ and $\mathrm{DH}(D') \implies \mathrm{DH}(D)$.
   *Proof:* Given $\{\mu_x\}_{x \in V \setminus \{v\}}$ achieving value $c = \mathrm{val}_{\mathrm{FH}}(D') \le 2$ on $D'$, set $\mu_v := \mu_u$. By Claim A, $\mathrm{supp}(\mu_v) \subseteq \mathcal{Q}_1^D(v)$ and $\mathrm{supp}(\mu_x) \subseteq \mathcal{Q}_1^D(x)$ for all $x \neq v$. For any $x \in V \setminus \{u, v\}$,
   $$\Pr_{\mu_v}[x \in N^+_D[Q]] + \Pr_{\mu_x}[v \in N^+_D[Q]] \ge \Pr_{\mu_u}[x \in N^+_D[Q]] + \Pr_{\mu_x}[u \in N^+_D[Q]] \ge c.$$
   For the pair $\{u, v\}$ itself, every $Q \in \mathrm{supp}(\mu_u) = \mathrm{supp}(\mu_v)$ satisfies $u \in N^+_D[Q]$ and hence $v \in N^+_D[Q]$, so $\Pr_{\mu_u}[v \in N^+_D[Q]] + \Pr_{\mu_v}[u \in N^+_D[Q]] = 1 + 1 = 2 \ge c$. Setting $Q_v := Q_u$ gives the identical proof for DH. $\square$
3. **Sharpness (Weak In-Domination Fails):** On $V = \{0, 1, 2, 3\}$ with arcs $0 \to 1, 0 \to 2, 1 \to 3, 3 \to 0$, we have $N^-(1) = \{0\} = N^-(2)$ with $1 \not\to 2$, and $\{1\} \in \mathcal{Q}(D - 2) \setminus \mathcal{Q}(D)$ (since $2$ is at distance 3 from $1$).

### Theorem 2 (Universal In-Domination-Free Blocker Lemma)
In any strong-in-domination-free digraph $D$, for every $x \in V(D)$ and $w \in B(x)$, there exists $p_w \in M(x)$ with $p_w \to w$.
*Proof:* $w \in B(x)$ gives $w \to x$ and $N^-_D(w) \cap N^+_D[x] = \emptyset$. Since $w$ does not in-dominate $x$, $N^-_D(w) \not\subseteq N^-_D(x)$. Any $p_w \in N^-_D(w) \setminus N^-_D(x)$ lies in $V \setminus (N^+_D[x] \cup N^-_D(x)) = M(x)$. $\square$

### Theorem 3 (Semicomplete All-Kings & Co-Bipartite Opposite-Side King-Unblockedness)
- **(3a)** If $T$ is a strong-in-domination-free semicomplete digraph and $m, b \in V(T)$ satisfy $b \notin N^{++}_T[m]$, then $b \to m$ and every $u \in N^-_T(b)$ satisfies $m \not\to u \implies u \to m$, so $N^-_T[b] \subseteq N^-_T(m)$, contradiction. Hence every vertex of $T$ is a king. $\square$
- **(3b)** In a strong-in-domination-free co-bipartite digraph $V = S_1 \sqcup S_2$, let $x \in S_i$ and $w \in B(x) \cap S_{3-i}$. Suppose $N^-_D(w) \cap (N^-_D(x) \cap S_i) = \emptyset$. For any $m \in M(x)$ (necessarily $m \in S_{3-i}$), if $w \notin N^{++}_D[m]$, then $w \to m$ and every $u \in N^-_D(w)$ lies outside $N^+_D[x]$ (since $w \in B(x)$) and outside $N^-_D(x) \cap S_i$ (by hypothesis), hence $u \in S_{3-i}$. Since $S_{3-i}$ is semicomplete and $m \not\to u$, we get $u \to m$, giving $N^-_D[w] \subseteq N^-_D(m)$, contradiction. Thus every $m \in M(x)$ 2-dominates $w$. $\square$

---

## 2. Exact Rational Refutation Certificates (All Verified with Primal=Dual Strong Duality)

All 7 witnesses below are **oriented, source-free, and strong-in-domination-free**, verified in `verify_all.py` with exact `Fraction` simplex (`primal == dual`):

| Witness | $n$ | $\|A\|$ | Class | Weak-IF | Outdom-F | $\|B(0)\|$ | $\|\mathcal{Q}_{\mathrm{1cov}}(0)\|$ | $t_{\mathrm{1cov}}(0)$ | Exact $t(0)$ | $\mathrm{val}_{\mathrm{FH}}(\mathcal{Q}_1)$ | $\mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x)$ |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `4col_n8` | 8 | 16 | 4-colorable | No | No | 2 | 3 | `0` | `4/5` | `1` | `1` |
| `alpha2_n8` | 8 | 17 | Co-bipartite ($\alpha \le 2$) | No | No | 2 | 2 | `0` | `4/5` | `1` | `1` |
| `cobip_n9_outdomfree` | 9 | 23 | Co-bipartite ($\alpha \le 2$) | No | **Yes** | 2 | 3 | `0` | `4/5` | `1` | `1` |
| `both_domf_n10` | 10 | 26 | General | **Yes** | **Yes** | 2 | 3 | `0` | `4/5` | `1` | `1` |
| `G10_4col_empty_1cov` | 10 | 21 | 4-colorable | **Yes** | **Yes** | 3 | **0** | `0` | `2/3` | `1` | `1` |
| `G11_cobip_empty_1cov` | 11 | 31 | Co-bipartite ($\alpha \le 2$) | **Yes** | No | 3 | **0** | `0` | `2/3` | `1` | `1` |
| `G11_cobip_B1_fail_t` | 11 | 32 | Co-bipartite ($\alpha \le 2$) | **Yes** | No | **1** | 4 | `4/5` | `22/23` | `4/3` | `1` |

### Why `G10_4col_empty_1cov` and `G11_cobip_empty_1cov` Kill $\mathcal{Q}_{\mathrm{1cov}}(0)$
- **`G10_4col_empty_1cov` ($n = 10$):** $0 \to \{1,2,3\}$ (3-cycle $1 \to 2 \to 3 \to 1$), $B(0) = \{4,5,6\}$ (3-cycle $4 \to 5 \to 6 \to 4$, all $\to 0$), $M(0) = \{7,8,9\}$ (3-cycle $7 \to 8 \to 9 \to 7$), matching $7 \to 4, 8 \to 5, 9 \to 6$, and $1 \to 7, 2 \to 8, 3 \to 9$.
  - No QK contains $0$ (each $m \in \{7,8,9\}$ leaves one blocker at distance 3).
  - No QK without $0$ can 1-dominate $\{1,2,3\}$ (no arcs enter $\{1,2,3\}$ from $\{4..9\}$, and $\{1,2,3\}$ is a 3-cycle).
  - Strong-indom-free, weak-indom-free, out-domination-free, 4-colorable ($\{0,7\}, \{1,4,8\}, \{2,5,9\}, \{3,6\}$), $\mathcal{Q}_{\mathrm{1cov}}(0) = \emptyset$, $t(0) = 2/3$.
- **`G11_cobip_empty_1cov` ($n = 11$):** Turns $S_2 = \{4..9\}$ into a tournament by adding $4 \to \{8,9\}, 5 \to \{9,7\}, 6 \to \{7,8\}$, and adds a single vertex $10 \in S_1$ with $\{1,2,3\} \to 10 \to \{0,4,5,6\}$ to break the in-dominations $(4,8),(5,9),(6,7)$ while keeping $S_1 = \{0,1,2,3,10\}$ and $S_2 = \{4,5,6,7,8,9\}$ cliques. Result: co-bipartite, weak-indom-free, $\mathcal{Q}_{\mathrm{1cov}}(0) = \emptyset$, $t(0) = 2/3$.
- **`G11_cobip_B1_fail_t` ($n = 11$):** Same $S_1 = \{0,1,2,3,10\}$ with a single blocker $B(0) = \{4\}$ ($10 \to 4 \to 0$) and 5-vertex tournament $M(0) = \{5,6,7,8,9\}$ where $5$ is the unique in-neighbor of $4$ in $M(0)$ and $K_4 = \{5,6,7,8\}$ achieves maximin $2/5 < 1/2$ on $M(0)$, giving $t_{\mathrm{1cov}}(0) = 4/5$ and full $t(0) = 22/23 < 1$.

---

## 3. Verification Artifacts & Reproducibility

- `scratch/sqk-lane-indomfree-selfsuff/sa_indomfree_t.cpp` — Wave 1 C++17 SA (17 configurations across co-bipartite, $\alpha \le 2$, 4-colorable, general, $n = 7..12$; >125k evals).
- `scratch/sqk-lane-indomfree-selfsuff/sa_wave2.cpp` — Wave 2 C++17 SA (empty $\mathcal{Q}_{\mathrm{1cov}}$, small-$n$ bounds, weak-indom-free + outdom-free, $|B(0)| = 1$; >300k evals).
- `scratch/sqk-lane-indomfree-selfsuff/verify_all.py` — Standalone exact `Fraction` verifier:
  - 60/60 exact checks of Theorem 1 ($\mathrm{val}_{\mathrm{FH}}(D) \ge \mathrm{val}_{\mathrm{FH}}(D - v)$ + Claim A) + 4-vertex weak-indom sharpness check.
  - Exact checks of Theorems 2, 3a, 3b.
  - Exact primal=dual strong duality verification of all 7 refutation certificates (`t_1cov(0)`, full `t(0)`, `val_FH(Q_1)`, `val_FH(C_x)`).

## 4. Takeaway for the Universal SQK / FH Campaign

Single-vertex self-sufficiency ($t(x) \ge 1$) and even 1-out-coveredness ($\mathcal{Q}_{\mathrm{1cov}}(x) \neq \emptyset$) are **strictly too strong** even after complete in-domination elimination (and even weak-in-domination + out-domination elimination, and even $|B(x)| = 1$ in co-bipartite digraphs). However, **Theorem 1** permanently reduces FH/DH/Quadratic LQK for every hereditary class to strong-in-domination-free digraphs, and **$\mathrm{val}_{\mathrm{FH}}(\mathcal{C}_x) \ge 1$** (Lane 38's two-sided blocker-transfer family $\mathcal{C}_x = \{Q : x \in Q \text{ or } Q \cap B(x) \neq \emptyset\}$) survived **all 7/7** of our adversarial counterexamples—confirming that future FH proofs for blocked co-bipartite/$\alpha \le 2$ and 4-colorable digraphs must use two-sided transfer (like $\mathcal{C}_x$) rather than single-vertex $t(x) \ge 1$.
