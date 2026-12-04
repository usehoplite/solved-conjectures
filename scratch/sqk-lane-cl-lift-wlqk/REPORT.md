# Chvátal–Lovász Lifted Expectation Engine for Plain WLQK: Complete Analysis & Black-Box No-Go Theorem

## Executive Summary

We investigated the **Chvátal–Lovász Lifted Expectation Engine** (and its 1-line $p_x \le 1/2$ condition, adversarial/cooperative `CL-Avg`/`CL-Max`, deterministic CL-lift, and modified-weight black-box CL-lift) as a universal inductive engine for **Plain Weighted Local Quasi-Kernel (WLQK)**:

```math
\forall H,\; \forall w \in \Delta(V(H)),\; \exists Q \in \mathcal{Q}(H) \text{ with } w(N^+_H[Q]) \ge \frac{1}{2}.
```

**Bottom line:** While the 1-line $p_x \le 1/2$ lemma is unconditionally true and the **cooperative** max-lifts (`CL_Max_Dmax` and `CL_Max_Emax`) survived 59,900+ / 29,760+ SA evaluations with 0 failures, **EVERY black-box inductive variant of the Chvátal–Lovász lift is REFUTED with exact `Fraction` certificates — even on source-free, in-domination-free tournaments ($\alpha = 1$) with strictly positive weights $w > 0$!**

In particular, our **Nuclear No-Go Theorem ($T_{15}^{\mathrm{indom}}$)** proves that no black-box induction using Plain WLQK on $H_x := H - N^+_H[x]$ (even when allowed to choose BOTH $x \in V(H)$ and an arbitrary modified weight vector $\tilde{w}_x \in \Delta(V(H_x))$, or any convex combination $\sum_x \lambda(x) L_x(\mu'_x)$) can prove Plain WLQK — not even for $\alpha(H) = 1$, hence also not for blocked $\alpha(H) \le 2$ or $\alpha(H) \le 3$.

All exact rational proofs and counterexamples are independently verified in `verify_all.py` (exit code 0, 100% exact `Fraction` arithmetic).

---

## 1. Target 1 — The 1-Line $p_x \le 1/2$ Lemma and Its Universal Refutation

### Theorem 1 (1-Line $p_x \le 1/2$ Lemma — Proved & Verified)
Let $H = (V, A)$ be any finite loopless digraph (digons allowed), $x \in V$, and $H_x := H - N^+_H[x]$. Suppose $\mu'_x \in \Delta(\mathcal{Q}(H_x))$ is a WLQK distribution on $H_x$ ($\Pr_{\mu'_x}[z \in N^+_{H_x}[Q']] \ge 1/2$ for all $z \in V(H_x)$) satisfying

```math
p_x(\mu'_x) := \Pr_{Q' \sim \mu'_x}\bigl[Q' \cap N^-_H(x) \neq \emptyset\bigr] \le \frac{1}{2}.
```

Then the Chvátal–Lovász lift $L_x(\mu'_x) \in \Delta(\mathcal{Q}(H))$ is unconditionally a WLQK distribution on $H$:
- For every $v \in V(H_x)$, $Q' \subseteq L_x(Q') \implies \Pr[v \in N^+_H[L_x(Q')]] \ge \Pr[v \in N^+_{H_x}[Q']] \ge 1/2$.
- For $v = x$, either $x \in L_x(Q')$ or $Q' \cap N^-_H(x) \neq \emptyset$, so $\Pr[x \in N^+_H[L_x(Q')]] = 1$.
- For every $v \in N^+_H(x)$, whenever $Q' \cap N^-_H(x) = \emptyset$ we have $x \in L_x(Q')$ and $x \to v$, so $\Pr[v \in N^+_H[L_x(Q')]] \ge 1 - p_x(\mu'_x) \ge 1/2$.

Verified explicitly with exact `Fraction` LP construction on 30 random digraphs (including digons) in `verify_all.py`.

### Theorem 2 (Universal $p_x^* = 1$ Refutation for Every $\alpha \ge 1$)
Define $p_x^* := \min_{\mu'_x \in \mathrm{WLQK}(H_x)} p_x(\mu'_x)$. For every integer $k \ge 1$, the 3-colorable, source-free, in-domination-free oriented graph $H_k := C_3[E_k, E_k, E_k]$ ($n = 3k$, $\alpha(H_k) = k$) satisfies **$p_x^* = 1$ for every vertex $x \in V(H_k)$**.

*Proof.* Let $V(H_k) = A \cup B \cup C$ with all arcs $A \to B \to C \to A$. For any $x \in A$, $N^+_{H_k}[x] = \{x\} \cup B$, so $H_x = (A \setminus \{x\}) \cup C$ with all arcs from $C$ to $A \setminus \{x\}$. Every vertex of $C$ is a source of $H_x$, hence every $Q' \in \mathcal{Q}(H_x)$ must contain $C$, and since $C$ 1-dominates all of $A \setminus \{x\}$, $\mathcal{Q}(H_x) = \{C\}$. Because $C \subseteq N^-_{H_k}(x)$ is nonempty, $p_x^* = 1$. By symmetry, $p_x^* = 1$ for all $x \in V(H_k)$. $\blacksquare$

The smallest non-tournament counterexample is $C_3[1, E_2, 1]$ ($n = 4, \alpha = 2$, sf+indom-free, `adj = [10, 4, 1, 4]`), which also has $p_x^* = 1$ for all $x$. (Likewise, every source-free tournament has $V(H_x) = N^-_H(x) \neq \emptyset$ and hence $p_x^* = 1$ for all $x$.)

---

## 2. Target 2 — Complete Exact Refutation of All Black-Box Chvátal–Lovász Lift Engines

For a fixed $(H, w)$ and $x \in V(H)$, let:
- $E^{\min}_x := \min_{\mu'_x \in \mathrm{WLQK}(H_x)} \mathbb{E}_{\mu'_x}[w(N^+_H[L_x(Q')])]$ (adversarial WLQK distribution on $H_x$),
- $E^{\max}_x := \max_{\mu'_x \in \mathrm{WLQK}(H_x)} \mathbb{E}_{\mu'_x}[w(N^+_H[L_x(Q')])]$ (cooperative WLQK distribution on $H_x$),
- $D^{\min}_x := \min_{Q' \in \mathcal{Q}^{\mathrm{det}}_x} w(N^+_H[L_x(Q')])$ and $D^{\max}_x := \max_{Q' \in \mathcal{Q}^{\mathrm{det}}_x} w(N^+_H[L_x(Q')])$, where $\mathcal{Q}^{\mathrm{det}}_x := \{Q' \in \mathcal{Q}(H_x) : w(N^+_{H_x}[Q']) \ge \frac{1}{2} w(V(H_x))\}$,
- $\mathcal{Q}^{\mathrm{bad}}_x(H, w) := \{Q' \in \mathcal{Q}(H_x) : w(N^+_H[L_x(Q')]) < 1/2\}$.

### Theorem 3 (Nuclear No-Go Theorem: Refutation of Modified-Weight Black-Box CL-Lift on Tournaments)
There exists a **15-vertex source-free, in-domination-free tournament** $T_{15}^{\mathrm{indom}}$ (`adj = [5438, 5940, 29680, 26262, 15776, 13768, 25371, 8771, 6792, 23601, 14788, 239, 26824, 19203, 3507]`) and strictly positive rational weights $w > 0$ (`[4329, 1, 14373, 12467, 1, 17171, 7368, 4839, 1, 16119, 1469, 21859, 1, 1, 1] / 100000`) such that for **EVERY vertex $x \in V(T_{15}^{\mathrm{indom}})$**, the bad sub-QK family $\mathcal{Q}^{\mathrm{bad}}_x$ **already admits an explicit WLQK distribution $\mu'_x \in \Delta(\mathcal{Q}^{\mathrm{bad}}_x)$ on $H_x$** ($\Pr_{Q' \sim \mu'_x}[z \in N^+_{H_x}[Q']] \ge 1/2$ for all $z \in V(H_x)$).

Consequently, on $(T_{15}^{\mathrm{indom}}, w)$:
1. **Modified-Weight Black-Box CL-Lift fails:** For EVERY $x \in V$ and EVERY modified weight vector $\tilde{w}_x \in \Delta(V(H_x))$, $\mathbb{E}_{\mu'_x}[\tilde{w}_x(N^+_{H_x}[Q'])] \ge 1/2$ implies there exists a deterministic $Q'_x \in \mathcal{Q}^{\mathrm{bad}}_x$ satisfying BOTH $\tilde{w}_x(N^+_{H_x}[Q'_x]) \ge 1/2$ AND $w(N^+_H[L_x(Q'_x)]) < 1/2$.
2. **Arbitrary-$\lambda$ Lifted Expectation fails:** Because $E^{\min}_x < 1/2$ for every $x$ (`CL_Max_Emin = 24931/50000` $= 0.49862 < 1/2$), EVERY convex combination $\sum_{x \in V} \lambda(x) L_x(\mu'_x)$ (for any $\lambda \in \Delta(V)$) has expected coverage $< 1/2$.
3. **Adversarial deterministic CL-lift fails:** `CL_Max_Dmin = 49911/100000` $= 0.49911 < 1/2$ simultaneously.

### Complete Exact Scorecard (All 10 Variants)

| Variant | Class / Constraints | Status | Exact `Fraction` Certificate / SA Result |
|---|---|---|---|
| $\min_x p_x^* \le 1/2$ | sf + indom-free, all $\alpha \ge 1$ | **REFUTED** | $C_3[1, E_2, 1]$ ($n=4, \alpha=2$) and $C_3[E_k, E_k, E_k]$ ($n=3k, \alpha=k$): $p_x^* = 1\;\forall x$ |
| Modified-Weight Black-Box CL-Lift | sf + indom-free tournament, $w>0$ | **REFUTED** | $T_{15}^{\mathrm{indom}}$ ($n=15$): $\mathrm{val}_{\mathrm{WLQK}}(H_x, \mathcal{Q}^{\mathrm{bad}}_x) \ge 1/2\;\forall x$ |
| `CL_Max_Emin` ($\max_x E^{\min}_x$) | sf + indom-free tournament, $w>0$ | **REFUTED** | $T_9$ ($n=9$): exact $2452/5003 \approx 0.4901 < 1/2$ (also $T_{13}$: $24941/50007$) |
| `CL_Avg_Emin` ($\sum_x w(x) E^{\min}_x$) | sf + indom-free, $w>0$ | **REFUTED** | $T_9$ ($n=9$): $11872907/25030009 \approx 0.4743$; $G_9$ ($\alpha=3$): $88548439/199960002 \approx 0.4428$ |
| `CL_Max_Dmin` ($\max_x D^{\min}_x$) | sf + indom-free, $w>0$ | **REFUTED** | $G_8$ ($n=8, \alpha=3$): exact $4679/10001 \approx 0.4679 < 1/2$ |
| `CL_Avg_Dmin` ($\sum_x w(x) D^{\min}_x$) | general / sf | **REFUTED** | 1,184 SA fails (`min = 0.3551`); also fails on $T_{15}^{\mathrm{indom}}$ |
| `CL_Avg_Emax` ($\sum_x w(x) E^{\max}_x$) | general sf (indom allowed) | **REFUTED** | $G_6$ ($n=6, \alpha=2$): exact $21688651/50000000 \approx 0.4338 < 1/2$ |
| `CL_Avg_Dmax` ($\sum_x w(x) D^{\max}_x$) | general sf (indom allowed) | **REFUTED** | $G_7$ ($n=7, \alpha=2$): exact $21070951/50000000 \approx 0.4214 < 1/2$ |
| `CL_Max_Emax` ($\max_x E^{\max}_x$) | all digraphs & tournaments | **SURVIVED** | 0 fails / 29,760+ SA evals (`min = 0.5684`) |
| `CL_Max_Dmax` ($\max_x D^{\max}_x$) | all digraphs & tournaments | **SURVIVED** | 0 fails / 59,900+ SA evals (`min = 0.5883`) |

*(Additionally, `CL_Avg_Emax` and `CL_Avg_Dmax` restricted to `sf + indom-free + w > 0` had 0 fails across 10,444 / 10,148 SA evals, `min = 0.5748 / 0.5758`.)*

---

## 3. Target 3 — Structural Implications for Blocked $\alpha(H) \le 2, 3$ and Universal Plain WLQK

1. **Why Lane 42 saw 0 failures:** Lane 42 tested a specific heuristic/LP-chosen $\mu'_x$ rather than minimizing over $\mu'_x \in \mathrm{WLQK}(H_x)$ and only reached $n \le 8$ on general graphs; the adversarial `CL_Max_Emin` failure on tournaments first appears at $n = 9$ ($T_9$), and the full Modified-Weight Black-Box obstruction appears at $n = 15$ ($T_{15}^{\mathrm{indom}}$).
2. **Consequence for blocked $\alpha(H) \le 2, 3$:** Because ALL black-box CL-lift variants (including $p_x^* \le 1/2$, `CL_Max_Emin`, `CL_Max_Dmin`, and Modified-Weight Black-Box CL-Lift) already fail on **tournaments ($\alpha = 1$)**, none of them can close blocked $\alpha(H) \le 2$ or $\alpha(H) \le 3$ Plain WLQK as a black-box induction.
3. **What survives:** The cooperative max-lift properties `CL_Max_Dmax >= 1/2` (0/59,900+ SA) and `CL_Max_Emax >= 1/2` (0/29,760+ SA) remain open as structural properties of optimal quasi-kernels, but exploiting them inductively requires passing **cross-arc information from $V(H_x)$ to $N^+_H(x)$** (i.e., a stronger inductive hypothesis than Plain WLQK on $H_x$ alone).
