# Lane 116 Report — Exact Formalization & Sharp Refutation of Universal Oriented Source-Peeling and Directed-Arc $t = 2$ Engines

**Scope & Status:** Complete, unconditional, algebraic refutations of **all four** universal oriented Integral SQK inductive engines — (a) $t = 1$ exact source-peeling, (b) $t \le 2$ independent-set exact source-peeling, (c) **unbounded independent-set** exact source-peeling, and (d) directed-arc $t = 2$ (both pure-deletion and exact source-peeling) — on **both** oriented strongly connected sink-free digraphs (even with $\delta^+(D) \ge 2$, even order, and $\chi \le 6$) **and** oriented source-free digraphs with $d^-(z) = 1$ sinks (even at $\Delta^-(D) = 3$). All exact integer checks pass in `verify_all.py` (exit code 0); zero tracked repository files were modified.

---

## 1. Exact Inductive Lift of Source-Peeling & Directed-Arc $t = 2$

Let $D = (V, A)$ be a finite loopless **source-free** digraph of order $n$ (arbitrary $\Delta^+, \Delta^-$, sinks and digons allowed in the lift itself). By Lane 101 Corollary 1.1, any minimum-order, minimum-arc counterexample to Full Universal Integral SQK is **oriented**, every sink $z$ has $d^-(z) = 1$, and for even $n$ it is **sink-free and strongly connected**. Since any strictly smaller source-free induced subdigraph $H_{\mathrm{final}}$ of a minimum-order counterexample $D$ already has a quasi-kernel $Q_{\mathrm{final}}$ of size $\le \lfloor |V(H_{\mathrm{final}})| / 2 \rfloor$ (even if $H_{\mathrm{final}}$ acquires sinks of arbitrary in-degree), the following two inductive lifts are 100% rigorous.

### Theorem 1.1 (Exact Source-Peeling Inductive Lift for Nonempty Independent Sets)
Let $I \subseteq V(D)$ be a nonempty independent set. Define:
- $N^+[I] := I \cup N_D^+(I)$,
- $S(I) := \{ s \in V(D) \setminus N^+[I] : N_D^-(s) \subseteq N^+[I] \}$ (the sources of $D - N^+[I]$),
- $U(I) := N^+[I] \cup S(I) \cup N_D^+(S(I))$, and $H_0 := D - U(I)$.

Run **Exact Source-Peeling (Clow's Algorithm 1)** starting from $H := H_0$, $Q_{\mathrm{peel}} := \emptyset$:
- While $H$ has a source $w$ ($N_H^-(w) = \emptyset$):
  - **Isolated-source pruning ($N_H^+(w) = \emptyset$):** delete $w$ from $H$ (do not add to $Q_{\mathrm{peel}}$; net budget gain $+1$).
  - **Positive-out-degree source peeling ($N_H^+(w) \neq \emptyset$):** add $w$ to $Q_{\mathrm{peel}}$ and delete $\{w\} \cup N_H^+(w)$ from $H$ (net budget gain $d_H^+(w) - 1 \ge 0$).

When the loop terminates at a source-free induced subdigraph $H_{\mathrm{final}}$, let $R := V(D) \setminus V(H_{\mathrm{final}})$ and $a_{\mathrm{peel}}(I) := |I \setminus N_D^+(S(I) \cup Q_{\mathrm{peel}})|$. Define:
```math
\operatorname{margin}_{\mathrm{pure}}(I) := |U(I)| - 2\bigl(|S(I)| + |I \setminus N_D^+(S(I))|\bigr),
\qquad
\operatorname{margin}_{\mathrm{peel}}(I) := |R| - 2\bigl(|S(I)| + |Q_{\mathrm{peel}}| + a_{\mathrm{peel}}(I)\bigr).
```
Then $\operatorname{margin}_{\mathrm{peel}}(I) \ge \operatorname{margin}_{\mathrm{pure}}(I)$, and for **any** quasi-kernel $Q_{\mathrm{final}}$ of $H_{\mathrm{final}}$ with $|Q_{\mathrm{final}}| \le \lfloor |V(H_{\mathrm{final}})|/2 \rfloor$, the set
```math
Q := Q_{\mathrm{final}} \cup Q_{\mathrm{peel}} \cup S(I) \cup \bigl(I \setminus N_D^+(S(I) \cup Q_{\mathrm{peel}} \cup Q_{\mathrm{final}})\bigr)
```
is a quasi-kernel of $D$ of size at most $\lfloor (n - \operatorname{margin}_{\mathrm{peel}}(I))/2 \rfloor$. In particular, $\operatorname{margin}_{\mathrm{peel}}(I) \ge 0$ implies $|Q| \le \lfloor n/2 \rfloor$.

**Proof.** Maintain three loop invariants: (L1) $S(I) \cup Q_{\mathrm{peel}}$ is independent with no arcs in either direction to $V(H)$; (L2) every vertex of $V(H_0) \setminus V(H)$ is 2-dominated by $S(I) \cup Q_{\mathrm{peel}}$; (L3) every source of $H$ is 2-dominated by $S(I) \cup Q_{\mathrm{peel}}$. At $H = H_0$: $S(I)$ is independent (all in-neighbors lie in $N^+[I]$), no arcs go $S(I) \to H_0$ (since $N^+(S(I)) \subseteq U(I)$) or $H_0 \to S(I)$ (since $N^-(S(I)) \subseteq N^+[I]$), and any source $w$ of $H_0$ cannot have $N_D^-(w) \subseteq N^+[I]$ (else $w \in S(I)$) nor $N_D^-(w) \cap S(I) \neq \emptyset$ (else $w \in N^+(S(I))$), so $w$ has an in-neighbor $y \in N_D^+(S(I))$, giving distance $\le 2$ from $S(I)$. Isolated-source pruning preserves (L1)–(L3) without creating new sources; positive-out-degree peeling of a source $w$ preserves (L1)–(L2) and any new source $u$ of $H - N_H^+[w]$ must have an in-neighbor $x \in N_H^+(w)$, so $w \to x \to u$ preserves (L3). At termination, $Q$ is independent (no arcs between $Q_{\mathrm{final}}$ and $S(I) \cup Q_{\mathrm{peel}}$ by (L1); no arcs from $I_{\mathrm{keep}}$ to $S(I) \cup Q_{\mathrm{peel}} \cup Q_{\mathrm{final}}$ since $N_D^+(I) \subseteq U(I)$; no arcs in the reverse direction by definition of $I_{\mathrm{keep}}$) and 2-dominates $V(D)$ (every $i \in I \setminus I_{\mathrm{keep}}$ has an in-neighbor in $Q \setminus I_{\mathrm{keep}}$, so $N_D^+(i)$ is at distance $\le 2$ from $Q$). Size bound is immediate from $|I_{\mathrm{keep}}| \le a_{\mathrm{peel}}(I)$ and $|V(H_{\mathrm{final}})| = n - |R|$. $\blacksquare$

### Theorem 1.2 (Exact Source-Peeling Inductive Lift for Directed Arcs $u \to v$)
For any directed arc $(u \to v) \in A(D)$, set $X := \{u, v\}$, $N^+[X] := X \cup N_D^+(u) \cup N_D^+(v)$, $S(X) := \mathrm{sources}(D - N^+[X])$, $U(X) := N^+[X] \cup S(X) \cup N_D^+(S(X))$, and run the same source-peeling loop on $H_0 := D - U(X)$ to obtain $Q_{\mathrm{peel}}$ and source-free $H_{\mathrm{final}}$ ($R := V(D) \setminus V(H_{\mathrm{final}})$). Set
```math
a_{\mathrm{arc,peel}}(u \to v) := \begin{cases} 0 & \text{if } \{u, v\} \subseteq N_D^+(S(X) \cup Q_{\mathrm{peel}}), \\ 1 & \text{otherwise}, \end{cases}
\qquad
\operatorname{margin}_{2,\mathrm{arc,peel}}(u \to v) := |R| - 2\bigl(|S(X)| + |Q_{\mathrm{peel}}| + a_{\mathrm{arc,peel}}(u \to v)\bigr).
```
Given $Q_{\mathrm{final}}$ of $H_{\mathrm{final}}$, let $P := Q_{\mathrm{final}} \cup Q_{\mathrm{peel}} \cup S(X)$ and define $Q := P \cup \{u\}$ if $u \notin N_D^+(P)$, $Q := P \cup \{v\}$ if $u \in N_D^+(P)$ and $v \notin N_D^+(P)$, and $Q := P$ if $\{u, v\} \subseteq N_D^+(P)$. Then $Q$ is a quasi-kernel of $D$, and $\operatorname{margin}_{2,\mathrm{arc,peel}}(u \to v) \ge 0$ implies $|Q| \le \lfloor n/2 \rfloor$.

**Proof.** $P$ is independent, 2-dominates $V(D) \setminus N^+[X]$, and has no incoming arcs from $X$ (since $N_D^+(X) \subseteq N^+[X]$). If $u \notin N_D^+(P)$, adding $u$ keeps $Q$ independent and 2-dominates $N^+[X]$ because $u \to v$ puts $v$ at distance $1$ and $N_D^+(v)$ at distance $\le 2$ from $u$. The other two cases are immediate. $\blacksquare$

---

## 2. Master Refutations on Oriented Strongly Connected Sink-Free Digraphs

### Construction: Same-Layer All-Other Partner Blowups $\mathrm{SL}\text{-}B[I_r] + q\mathrm{pA}$
Given a base oriented digraph $B$ on $k$ vertices and integers $r \ge 2, q \ge 2$, replace each vertex $c \in V(B)$ by an independent set $V_c$ of size $r$ (with all arcs $V_{c_1} \to V_{c_2}$ whenever $c_1 \to c_2$ in $B$), and for every $u \in V_c$, attach an independent set $L_u$ of $q$ partners with $u \to L_u$ and $L_u \to V_c \setminus \{u\}$.

This digraph has $n = kr(q+1)$ vertices and is **oriented, source-free, sink-free, strongly connected** (when $B$ is SC), with $\delta^+(D) = r - 1$ (so $\delta^+(D) \ge 2$ for all $r \ge 3$). Crucially, every untouched layer $V_c \cup L_{V_c}$ is internally source-free even if all other layers are deleted, because $L_u \to V_c \setminus \{u\}$ forces $d^-(w) \ge (r-1)q \ge 2$ inside layer $c$ alone.

### Theorem 2.1 (Unconditional Refutation of Unbounded-IS Source-Peeling & Directed-Arc $t = 2$ Peeling on Oriented SC Sink-Free Digraphs)
For all integers $r \ge 3$ and $q \ge 2$, let $D_{r,q} := \mathrm{SL}\text{-}T_5[I_r] + q\mathrm{pA}$ ($n = 5r(q+1)$, oriented, source-free, sink-free, strongly connected, 6-colorable, $\delta^+ = r - 1 \ge 2$, $\Delta^+ = 2r + q$, $\Delta^- = 2r + (r-1)q$). Then, under **every** valid source-peeling order:
1. For **every** nonempty independent set $I \subseteq V(D_{r,q})$ (of arbitrary size $1 \le |I| \le 5rq$):
```math
\operatorname{margin}_{\mathrm{peel}}(I) \le -(r - 2)(q - 1) \le -1 < 0,
```
with equality $-(r - 2)(q - 1) \to -\infty$ achieved at any single partner $I = \{p\}$.
2. For **every** directed arc $(u \to v) \in A(D_{r,q})$:
```math
\operatorname{margin}_{2,\mathrm{arc,peel}}(u \to v) \le \max\bigl(-3(r-1)(q-1) + 2,\; 3r + 4q - 3rq - 2\bigr) \le -3 < 0.
```
Moreover, at $r = 2, q = 2$, $D_{2,2} = \mathrm{SL}\text{-}T_5[I_2] + 2\mathrm{pA}$ ($n = 30$, **even order**, $\Delta^+ = \Delta^- = 6$) already satisfies $\max_{u \to v} \operatorname{margin}_{2,\mathrm{arc,peel}}(u \to v) = -1$ (refuting both pure-deletion and source-peeling directed-arc $t = 2$).

**Proof.** Let $I \subseteq V(D_{r,q})$ be any nonempty independent set. Since $T_5$ is a tournament, $I$ meets at most one core layer $V_c$.
- **Case 1 ($I \cap V_{\mathrm{core}} = \emptyset$):** Each partner $p \in L_u$ ($u \in V_c$) has arcs only inside layer $c$, and every untouched layer $c'$ remains internally source-free in $H_0$. For each touched layer $c$, let $B_c := \{u \in V_c : I \cap L_u \neq \emptyset\}$ and $k_c := |I \cap L_{V_c}| \ge 1$.
  - If $|B_c| = 1$, say $B_c = \{u\}$: $N^+[I]$ covers $(I \cap L_u) \cup (V_c \setminus \{u\})$; $S(I)$ picks up all $(r-1)q$ partners of $V_c \setminus \{u\}$; $N^+(S(I))$ deletes $u$; and $L_u \setminus I$ ($q - k_c$ vertices) become isolated sources of $H_0$ peeled for free ($|Q_{\mathrm{peel}, c}| = 0$). Since $u \notin S(I) \cup Q_{\mathrm{peel}}$, $a_{\mathrm{peel}, c} = k_c \ge 1$, so layer $c$ contributes $r(q+1) - 2((r-1)q + k_c) \le -(r-2)(q-1) \le -1$.
  - If $|B_c| \ge 2$: $V_c \subseteq N^+[I]$, $S_c = L_{V_c} \setminus I$ ($rq - k_c$ vertices), $H_0$ has no vertices in layer $c$, and $a_{\mathrm{peel}, c} = k_c$, contributing $r(q+1) - 2rq = -r(q-1) < -(r-2)(q-1)$.
  Summing over all touched layers yields $\operatorname{margin}_{\mathrm{peel}}(I) \le -(r-2)(q-1) \le -1$.
- **Case 2 ($I \cap V_0 \neq \emptyset$, size $s \in \{1, \dots, r\}$):** Independence forces $I \cap L_{V_0} = \emptyset$. Both out-layers $c \in \{1, 2\}$ have $V_c \subseteq N^+[I]$, so each contributes $-r(q-1)$ (total $-2r(q-1)$), regardless of $I \cap L_{V_c}$. Each of layers $3, 4$ contributes $0$ if untouched and $\le -(r-2)(q-1)$ if touched. In layer $0$:
  - If $s = r$, layer $0$ contributes $r(q+1) - 2r = r(q-1)$; total $\le -r(q-1)$.
  - If $s \le r - 2$, the remaining $\ge 2$ core vertices of $V_0 \setminus I$ and their partners stay internally source-free in $H_0$, so layer $0$ contributes $s(q-1) \le (r-2)(q-1)$; total $\le -(r+2)(q-1)$.
  - If $s = r - 1$, let $V_0 \setminus I = \{w\}$. If either layer $3$ or layer $4$ is untouched, $w$ retains $r \ge 3$ in-neighbors in $H_0$, so layer $0$ contributes $(r-1)(q-1)$ and total $\le -(r+1)(q-1)$. If **both** layers $3$ and $4$ are touched, $w$ either enters $S(I)$ or peels $\{w\} \cup L_w$ in $H_0$ (net layer-0 contribution $\le r(q-1)$), while layers $3$ and $4$ together contribute $\le -2(r-2)(q-1)$, giving total $\le -(3r-4)(q-1) < -(r-2)(q-1)$.
  At most one positive-out-degree source ($w$) ever arises, so the bound is invariant over all peeling orders.
- **Directed arcs (3 orbits):**
  1. *Core-to-core* $u \in V_0 \to v \in V_1$: removes $u \cup L_u$ and all of layers $1,2,3$ ($H_0$ source-free), $|S| = (3r-1)q$, $a = 1$, margin $-3(r-1)(q-1) + 2$ ($-1$ at $r=2,q=2$; $-4$ at $r=3,q=2$). For $u \in V_0 \to v \in V_2$: removes 4 layers, margin $4r + 3q - 4rq - 1$ for $r \ge 3$ ($-7$ at $r=3,q=2$) and $6 - 4q$ for $r = 2$ ($-2$ at $q=2$).
  2. *Core-to-partner* $u \to p$ ($p \in L_u$): removes all of layers $0,1,2$ ($H_0$ source-free), $|S| = (3r-1)q$, $a = 1$, margin $3r + 2q - 3rq - 2$ ($-4$ at $r=2,q=2$; $-7$ at $r=3,q=2$).
  3. *Partner-to-core* $p \to w$ ($p \in L_u, u \neq w \in V_0$): for $r \ge 3$, $u \in N^+(S)$ and $L_u \setminus \{p\}$ peels as isolated sources, $|R| = 3r(q+1)$, $|S| = (3r-2)q$, $a = 1$, margin $3r + 4q - 3rq - 2$ ($-3$ at $r=3,q=2$; $-8$ at $r=3,q=3$); for $r = 2$, $u$ stays in $H_0$ (source-free), margin $4 - 3q$ ($-2$ at $q=2$). $\blacksquare$

### Theorem 2.2 (Sharp $\Delta^+ = 5$ & 4-Colorable Refutations via $\mathrm{SL}\text{-}C_3[I_3] + q\mathrm{pA}$)
- **`SL-C3[I3]+2pA`** ($n = 27$, oriented, SC, sink-free, **4-colorable**, **$2 \le d^+(v) \le 5$**, $\Delta^- = 7$): `t1_peel = -1`, `t2_is_peel = -1`, `arc_pure = -1`, `arc_peel = 0`. This proves Lane 110's $2 \le d^+(v) \le 4$ theorem is **sharp at $\Delta^+ = 5$** even under exact source-peeling for both $t = 1$ and $t \le 2$ independent sets.
- **`SL-C3[I3]+3pA`** ($n = 36$, **even order**, oriented, SC, sink-free, **4-colorable**, $\Delta^+ = 6, \Delta^- = 9$): `t1_peel = -2`, `t2_is_peel = -2`, `arc_pure = -4`, `arc_peel = -2`.

---

## 3. Master Refutations on Oriented Source-Free Digraphs with $d^-(z) = 1$ Sinks ($\Delta^- = 3$)

### Theorem 3.1 ($P_7 + q\text{-sinks}$ Refutes All Four Engines at $\Delta^- = 3$, $d^-(z) = 1$)
Let $P_7 + q\text{-sinks}$ ($n = 7(q+1)$, oriented, source-free, $\Delta^- = 3$, every sink has $d^-(z) = 1$) attach $q$ private sinks $Z_i$ to each vertex $i$ of the Paley tournament $P_7$ ($i \to i + \{1, 2, 4\} \pmod 7$).
1. For every $q \ge 2$ and **every** nonempty independent set $I$: if $I \subseteq Z$, then $H_0 = D - I$ is source-free and $\operatorname{margin}_{\mathrm{peel}}(I) = -|I| \le -1$; if $I = \{v\} \cup J$ ($v \in V(P_7), J \subseteq Z \setminus Z_v$), then $D[V(P_7) \setminus N_{P_7}^+[v]] \cong C_3$ keeps $H_0$ **source-free** (zero peeling!) and $\operatorname{margin}_{\mathrm{peel}}(I) = 2 - 2q - |J \setminus Z_{N^+(v)}| \le 2 - 2q \le -2$. At $q = 2$ ($n = 21$), all $45,055$ nonempty IS have `margin_pure = margin_peel <= -1`.
2. For every $q \ge 6$ and **every** directed arc $(u \to v)$: core-sink arcs $v \to z$ have $N^+[\{v, z\}] = N^+[v]$ and margin $2 - 2q \le -10$ ($H_0$ source-free); core-core arcs $0 \to 1$ have $N^+[\{0,1\}] = \{0,1,2,3,4,5\} \cup Z_0 \cup Z_1$, $S = \{6\} \cup Z_2 \cup Z_3 \cup Z_4 \cup Z_5$ (size $4q + 1$), $a_{\mathrm{arc}} = 0$ (since $6 \to 0, 1$), $H_0 = \emptyset$ (zero peeling!), and margin $7(q+1) - 2(4q+1) = 5 - q \le -1$. At $q = 6$ ($n = 49$), all four engines fail simultaneously (`t1 = t2IS = allIS = arc = -1`).

---

## 4. Summary Table of Exact Witnesses & Surviving Bounded Frontier

| Witness | $n$ (parity) | Class / Degrees | `t1` pure/peel | `t2IS` pure/peel | `allIS` peel | `arc` pure/peel |
|---|---:|---|---:|---:|---:|---:|
| $P_7 + 2\text{-sinks}$ | 21 (odd) | ori, sf, $d^-(z)=1$, $\Delta^-=3, \Delta^+=5$ | $-1/-1$ | $-1/-1$ | $-1$ (all 45,055) | $+3/+3$ |
| $P_7 + 6\text{-sinks}$ | 49 (odd) | ori, sf, $d^-(z)=1$, $\Delta^-=3, \Delta^+=9$ | $-1/-1$ | $-1/-1$ | $-1$ (proved) | $-1/-1$ |
| `SL-C3[I3]+2pA` | 27 (odd) | ori, SC, snkF, 4-col, $2 \le d^+ \le 5$, $\Delta^-=7$ | $-2/-1$ | $-1/-1$ | $0$ ($I=V_0$) | $-1/0$ |
| `T5[I2]+2pA` | 30 (even) | ori, SC, snkF, 6-col, $\Delta^+=\Delta^-=6$ | $-1/0$ | $-1/0$ | $0$ (all 2,031,615) | $-1/-1$ |
| `SL-C3[I3]+3pA` | 36 (even) | ori, SC, snkF, 4-col, $\Delta^+=6, \Delta^-=9$ | $-4/-2$ | $-2/-2$ | $0$ ($I=V_0$) | $-4/-2$ |
| `T5[I3]+2pA` | 45 (odd) | ori, SC, snkF, 6-col, $\delta^+=2, \Delta^+=8, \Delta^-=10$ | $-2/-1$ | $-2/-1$ | $-1$ (proved) | $-4/-3$ |
| `T5[I3]+(2,2,2,2,3)pA` | 48 (even) | ori, SC, snkF, 6-col, $\delta^+=2, \Delta^+=9, \Delta^-=12$ | $-2/-1$ | $-2/-1$ | $-1$ (proved) | $-3/-2$ |
| `T5[I3]+3pA` | 60 (even) | ori, SC, snkF, 6-col, $\delta^+=2, \Delta^+=9, \Delta^-=12$ | $-4/-2$ | $-4/-2$ | $-2$ (proved) | $-10/-8$ |

**Surviving Bounded-In-Degree Frontier (Finite SA Evidence, Not Proof):**
All same-layer oriented sink-free refutations have $\Delta^-(D) \ge 6$. At $\Delta^-(D) \le 4$, exact source-peeling rescues `SL-C3[I2]+2p1` ($n = 18$, $\Delta^- = 4$, `t1_pure = -1` $\to$ `t1_peel = 0`) and had **0 counterexamples** across 207,727 C++17 SA evaluations on oriented sink-free $\Delta^-(D) \le 4$ digraphs ($n = 12 \dots 24$, minimum `+2`). Similarly, unconstrained SA on oriented sink-free digraphs ($n = 10 \dots 24$, 378k `t1_peel` evals, 129k `arc_peel` evals) found minimum `+1` at $n = 10$ and `+2..+3` for $n \ge 12$, confirming that the counterexamples require the structured same-layer partner blowup geometry ($n \ge 27$).

---

## 5. Artifacts
- `verify_all.py`: Exact integer verification of the constructive lifts (Theorems 1.1–1.2) and all 7 explicit witnesses + boundary check (exit code 0).
- `probe_oriented_engines.cpp`: Initial structured family sweep (tournaments + sinks/partners, $C_k[I_r]$ + cross-layer partners).
- `sa_oriented_sinkfree.cpp`: Unconstrained C++17 SA on oriented sink-free digraphs ($n = 10 \dots 24$).
- `probe_oriented_sinkfree_attack.cpp`: Discovery of the same-layer partner blowup family `SL-C_k[I_r]+qpA`.
- `test_t5_ir_and_all_is.cpp`: Exact optimal-peeling & exhaustive ALL-IS check on `T5[I2]+2pA` ($n = 30$, 2,031,615 IS) and `T5[I3]+2pA` ($n = 45$).
- `minimize_counterexamples.cpp`: Asymmetric and even-order minimization checks.
- `sa_delta_in_4_peel.cpp`: Oriented sink-free $\Delta^-(D) \le 4$ SA check (207,727 evals, 0 CEs).
