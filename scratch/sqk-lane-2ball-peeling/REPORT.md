# Lane Report: Bounded-2-Ball Regime & Two-Phase $N^+$-Deletion Peeling for Large Quasi-Kernels

## Executive Summary

Lane 11 (`thr_e72c57d7260848f5bc7154aca90980bd`, findings `sc_af07a654e1d9bfb9015906376a18663b4dcefdaae7ee9f4553558c8bde694b8c` and `sc_6a5efba3d57787b4a1d88054efaec4496de53268d08b19478e1afca95d3f44a7`) narrowed the sole surviving dense-regime obstruction to breaking the $\alpha = 2/3$ Large Quasi-Kernel (LQK) exponent to bounded-degree digraphs with $\Delta = O(r)$, $\bar{d} = \Theta(r)$, and $\max_w |N^{--}_D[w]| \le \tilde{O}(\Delta)$.

In this lane we:
1. **Completely resolve the standalone Bounded-2-Ball regime** ($\max_w |N^{--}_D[w]| \le K$), proving not just $\alpha > 2/3$ but **$r_V(D) = \Omega(n / \ln n)$** whenever $\delta^+(D) = \Theta(\Delta)$ and $K = O(\Delta \ln n)$ (**Theorem 1 / Corollary 1B**), and the **degree-free universal bound $r_V(D) \ge n / (2\sqrt{K} + 3)$** (and identically on the eligible set $L(D)$) with zero regularity, degree, density, or source-free hypotheses (**Theorem 2**).
2. **Prove Iterated $N^+$-Deletion Monotonicity & Two-Phase Peeling Dichotomy** (**Theorem 3**): iteratively peeling vertices with $|N^{--}_{D_{i-1}}[w_i]| < 64 \Delta \ln(4n)$ by deleting $N^+_{D_{i-1}}[w_i]$ preserves $r_V(D) \ge r_V(D_t)$ and $t \le r_V(D)$, and immediately yields $r_V(D) \ge \frac{1}{24} \frac{\bar{d}}{\Delta} n$ whenever peeling leaves $\ge \frac{1}{2}|E(D)|$ arcs.
3. **Pinpoint the exact remaining obstruction** to unconditionally breaking $\alpha = 2/3$ (even for $d$-regular digraphs): **mixed** digraphs $V = B \sqcup S$ where $S = \{w : |N^{--}_D[w]| < K\}$ is non-empty, every QK $Q_0$ satisfies $|N^+_D(Q_0) \cap B| = \Omega(\delta^+)$ (forced by Theorem 1), and $N^+$-deletion peeling of $S$ cascades to collapse $B$'s 2-step in-neighborhoods in $t = \tilde{O}(n/d) \ll n^{2/3}$ steps. We construct and verify an explicit $d$-regular family $T_3^{\text{tour}}(m, d)$ realizing this exact mixed-regime cascade (while itself having $r_V = \Omega(n)$).

---

## 1. Theorem 1: 2-Step In-Expansion of $N^+(Q_0)$ and Bounded-2-Ball LQK

Let $D = (V, E)$ be any finite loopless digraph on $n = |V|$ vertices, $r_V(D) = \max_{Q \in \mathcal{Q}(D)} |N^+_D[Q]|$, $L = L(D)$ the eligible set, $\ell = |L|$, and $r_L(D) = \max_{Q \in \mathcal{Q}(D)} |N^+_D[Q] \cap L|$.

### Theorem 1 (Universal 2-Step In-Expansion of $N^+(Q_0)$)
For every finite loopless digraph $D$ and every quasi-kernel $Q_0 \in \mathcal{Q}(D)$,
```math
\sum_{w \in N^+_D(Q_0)} \lvert N^{--}_D[w] \rvert \ge \bigl(n - 2 r_V(D) + \lvert N^+_D[Q_0] \rvert\bigr)_+ \cdot \min_{q \in Q_0} d^+_D(q),
```
and on the eligible set $L = L(D)$,
```math
\sum_{w \in N^+_D(Q_0) \cap L} \lvert N^{--}_{D[L]}[w] \rvert \ge \bigl(\ell - 2 r_L(D) + \lvert N^+_D[Q_0] \cap L \rvert\bigr)_+ \cdot \min_{q \in Q_0} d^+_{D[L]}(q).
```

**Proof.** By Lane 11's Universal Non-Adjacent Remainder Theorem (proved via the HCIS lemma with no regularity or density assumptions), the non-adjacent remainder $W(Q_0) = V \setminus (N^+_D[Q_0] \cup N^-_D(Q_0))$ satisfies $|W(Q_0)| \le 2(r_V(D) - |N^+_D[Q_0]|)$, whence
```math
\lvert N^-_D(Q_0) \rvert \ge n - \lvert N^+_D[Q_0] \rvert - 2\bigl(r_V(D) - \lvert N^+_D[Q_0] \rvert\bigr) = n - 2 r_V(D) + \lvert N^+_D[Q_0] \rvert.
```
For each $u \in N^-_D(Q_0)$, choose an out-neighbor $q(u) \in Q_0$ with $u \to q(u)$. Then for every $w \in N^+_D(q(u)) \subseteq N^+_D(Q_0)$, the directed walk $u \to q(u) \to w$ of length $2$ certifies $u \in N^{--}_D[w]$. Double-counting pairs $(u, w) \in N^-_D(Q_0) \times N^+_D(Q_0)$ with $u \in N^{--}_D[w]$ yields
```math
\lvert N^-_D(Q_0) \rvert \cdot \min_{q \in Q_0} d^+_D(q) \le \sum_{u \in N^-_D(Q_0)} d^+_D(q(u)) \le \sum_{w \in N^+_D(Q_0)} \lvert N^{--}_D[w] \rvert.
```
The eligible-set inequality follows identically by restricting $u, w$ to $L$ (noting $Q_0 \subseteq L$). $\blacksquare$

### Corollary 1B (Minimum-Out-Degree Bounded-2-Ball LQK Theorem)
Let $D$ be a finite loopless digraph on $n$ vertices with minimum out-degree $\delta^+(D) \ge \delta$ and $K = \max_{w \in V} |N^{--}_D[w]|$. Then
```math
r_V(D) \ge \frac{n \delta}{K + 2 \delta}.
```
In particular, in the dense bounded-2-ball regime ($\delta^+ = \Theta(\Delta)$ and $K = O(\Delta \ln n)$, including all $d$-regular digraphs with $\max_w |N^{--}_D[w]| \le 128 d \ln(4n)$),
```math
r_V(D) = \Omega\!\left(\frac{n}{\ln n}\right).
```
**Proof.** Since $|N^+_D(Q_0)| \le |N^+_D[Q_0]| \le r_V(D)$, Theorem 1 gives $(n - 2 r_V(D)) \delta \le r_V(D) K$, i.e. $r_V(D)(K + 2\delta) \ge n\delta$. $\blacksquare$

---

## 2. Theorem 2: Degree-Free Bounded-2-Ball LQK Theorem

### Lemma (Iterated Single-Vertex $N^+$-Deletion Monotonicity)
Let $D = D_0 \supset D_1 \supset \dots \supset D_t$ be obtained by repeatedly choosing any vertex $z_i \in V(D_{i-1})$ and setting $D_i = D_{i-1} - N^+_{D_{i-1}}[z_i]$. Then every quasi-kernel $Q_t \in \mathcal{Q}(D_t)$ lifts via backward unstepping ($Q_{i-1} = Q_i$ if $z_i \in N^+_{D_{i-1}}(Q_i)$, else $Q_i \cup \{z_i\}$) to a quasi-kernel $Q_0 \in \mathcal{Q}(D)$ satisfying:
1. $Q_t \subseteq Q_0$, hence $r_V(D) \ge r_V(D_t)$ (and $Q_t \subseteq L(D)$);
2. $\{z_1, \dots, z_t\} \subseteq N^+_D[Q_0]$, hence $t \le r_V(D)$ (and $t \le r_L(D)$ whenever all $z_i \in L(D)$).

### Theorem 2 (Degree-Free Bounded-2-Ball LQK Theorem)
For **every** finite loopless digraph $D$ on $n$ vertices (no degree, regularity, density, or source-free hypotheses) with $K = \max_{w \in V} |N^{--}_D[w]|$,
```math
r_V(D) \ge \frac{n}{2\sqrt{K} + 3}.
```
Identically, on the eligible set $L = L(D)$ with $\ell = |L|$ and $K_L = \max_{w \in L} |N^{--}_{D[L]}[w]|$,
```math
r_L(D) \ge \frac{\ell}{2\sqrt{K_L} + 3}.
```
**Proof.** Fix any integer $\delta \ge 1$. Iteratively pick $z_i \in V(D_{i-1})$ with $d^+_{D_{i-1}}(z_i) < \delta$ (so $|N^+_{D_{i-1}}[z_i]| \le \delta$) and set $D_i = D_{i-1} - N^+_{D_{i-1}}[z_i]$ until $\delta^+(D_t) \ge \delta$ (or $D_t = \emptyset$). By the Lemma, $t \le r_V(D)$, so $|V(D_t)| \ge n - r_V(D) \delta$. Since $\max_{w \in V(D_t)} |N^{--}_{D_t}[w]| \le K$ and $r_V(D_t) \le r_V(D)$, Corollary 1B on $D_t$ gives
```math
(n - r_V(D)\delta - 2 r_V(D))\delta \le r_V(D) K \implies r_V(D) \ge \frac{n \delta}{\delta^2 + 2\delta + K}.
```
Setting $\delta = \lceil \sqrt{K} \rceil$ gives $\delta + 2 + K/\delta \le (\sqrt{K}+1) + 2 + \sqrt{K} = 2\sqrt{K} + 3$. The eligible-set proof is identical, picking $z_i \in V(D_{i-1}) \cap L$ with $d^+_{D_{i-1} \cap L}(z_i) < \delta$ and noting $Q_t \subseteq L$. $\blacksquare$

**Consequences:**
- Whenever $K \le n^\gamma$ with $\gamma < 2/3$, Theorem 2 unconditionally beats the $2/3$ exponent: $r_V(D) \ge \Omega(n^{1 - \gamma/2})$.
- Whenever $K = O(1)$, Theorem 2 gives $r_V(D) = \Omega(n)$.
- Even at $K = n$, Theorem 2 recovers $r_V(D) \ge \frac{n}{2\sqrt{n}+3} \approx \frac{1}{2}\sqrt{n}$ in 6 lines.

---

## 3. Theorem 3: Two-Phase $N^+$-Deletion Peeling Dichotomy & Exact Mixed-Regime Obstruction

### Theorem 3 (Two-Phase Peeling Dichotomy)
Let $D$ be an $n$-vertex digraph with max undirected degree $\Delta$ and average out-degree $\bar{d}$, and set $K = 64 \Delta \ln(4n)$. Iteratively choose $w_i \in V(D_{i-1})$ with $|N^{--}_{D_{i-1}}[w_i]| < K$ and set $D_i = D_{i-1} - N^+_{D_{i-1}}[w_i]$ until no such vertex remains.
- **Outcome 1 ($|E(D_t)| \ge \frac{1}{2}|E(D)|$):** Every $w \in V(D_t)$ has $|N^{--}_{D_t}[w]| \ge 64 \Delta \ln(4n)$, so by Iterated $N^+$-Deletion Monotonicity and Lane 11's Probabilistic Expansion-to-LQK Theorem,
  ```math
  r_V(D) \ge r_V(D_t) \ge \frac{1}{12} \frac{\lvert E(D_t) \rvert}{\Delta} \ge \frac{1}{24} \frac{\bar{d}}{\Delta} n.
  ```
- **Outcome 2 ($|E(D_t)| < \frac{1}{2}|E(D)|$):** The peeled sequence $w_1, \dots, w_t$ ($t \le r_V(D)$) destroys $> \frac{1}{2}|E(D)|$ arcs.

### Exact Surviving Obstruction: Mixed $d$-Regular Digraphs $V = B \sqcup S$
For $d$-regular digraphs with $d = \Theta(n^{2/3})$ and $K = 128 d \ln(4n)$:
- Purely expanding ($S = \emptyset$): $r_V(D) \ge n/24$ (Lane 11).
- Purely non-expanding ($B = \emptyset$): $r_V(D) \ge \frac{n}{128 \ln(4n) + 2} = \Omega(n / \ln n)$ (Corollary 1B).
- **Mixed regime ($B \neq \emptyset$ and $S \neq \emptyset$):** By Theorem 1, every QK $Q_0$ must satisfy $|N^+_D(Q_0) \cap B| \ge (1 - \frac{2r}{n})d - \frac{r K}{n} = (1 - o(1))d$. To also evade Two-Phase Peeling, deleting $N^+[w_i]$ for $w_i \in S$ must cascade to collapse $B$'s 2-step in-neighborhoods in $t = \tilde{O}(n/d) \ll n^{2/3}$ steps.

We explicitly construct and verify the 3-layer $d$-regular family $T_3^{\text{tour}}(m, d)$ ($n = 3 m d$, layers $S, Z, Y$ each partitioned into $m$ tournament blocks of size $d$, with random $d/2$-regular bipartite $S \to Z$ and block-local $d/2$-regular $Z_b \to Y_b \to S_b$):
- Every $w \in S$ has $|N^{--}[w]| \le 3d$ (non-expanding, blocking Probabilistic Expansion-to-LQK).
- Every $w \in Z \cup Y$ has $|N^{--}[w]| = \Theta(n)$ (expanding, blocking Corollary 1B).
- $N^+$-deletion peeling of small-$N^{--}$ vertices deletes $S$ and $Z$, collapsing $Y$'s 2-step in-neighborhoods and emptying the entire graph (`remaining = 0`) in $t = \tilde{O}(m) \ll n^{2/3}$ steps (e.g., at $m = 10, d = 20, n = 600$: $\max_{w \in S} |N^{--}[w]| = 59 \le 60$, $\min_{w \in Z} |N^{--}[w]| = 175$, $\min_{w \in Y} |N^{--}[w]| = 113$, and peeling empties the graph in $t = 43 < n^{2/3} = 71.1$ steps).

---

## 4. Verification Summary

All scripts in `scratch/sqk-lane-2ball-peeling/` passed with 0 failures:
- `verify_2ball_theorem.py`: verified Theorem 1 (global + per-QK inequalities on both $V$ and $L$) and Corollary 1B across 1,050 random digraphs ($n = 3 \dots 9$, 6,401 QKs).
- `verify_theorem2_and_mixed.py`: verified Theorem 2 (degree-free bounds on $V$ and $L$, plus exact integer-$\delta$ deletion step count $t \le r_V(D)$) across 1,050 random digraphs ($n = 3 \dots 9$), and tested $T_3(m, d)$.
- `verify_T3_tour.py`: verified the tournament-enhanced mixed $d$-regular family $T_3^{\text{tour}}(m, d)$ for $(m, d) \in \{(6,12), (8,16), (10,20)\}$ ($n = 216, 384, 600$), confirming $S$ non-expanding, $Z \cup Y$ expanding, and $N^+$-deletion peeling emptying the graph in $t < n^{2/3}$ steps.
- `probe_small_2ball.py` & `test_peeling_and_nmm.py`: probed circulants, block-core templates, local-band circulants, and cyclic tournament blowups (all with $r_V/n > 0.53$).
