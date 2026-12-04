# SQK Lane 161: Independent Audit of Lane 159, Weighted Small Quasi-Kernel (WSQK), and $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$

All work in this lane resides strictly under `scratch/sqk-lane-wsqk-and-heavy-is-audit/` with zero modifications to tracked repository or Lean files. Every proved theorem, identity, and sharp boundary witness is verified with exact integer and `fractions.Fraction` arithmetic in `verify_all.py` (3/3 suites, exit `0`).

---

## Target 1: Independent Mathematical Audit of Lane 159 (`sc_7386c636dce82f9f19c08490309bcc0663f9efdd59ad0f06de8503e51991d3b6`)

**Workspace disclosure:** Lane 159's scratch files (`scratch/sqk-lane-heavy-is-wlqk-and-alpha2/*`) reside in its isolated thread workspace and are not present in this checkout; therefore this audit independently re-proves and tests every stated theorem mechanism (Theorems 2.1, 2.2, 2.3, 2.4, 3.1, 3.2) across all edge cases (zero weights, digons, sinks, empty residuals, reducible target digraphs $H$, zero-weight fibers).

| Lane 159 Result | Verdict | Edge-Case Audit Summary | Exact Checks (`verify_all.py`) |
|---|---|---|---|
| **Thm 2.1** (Universal Heavy-IS Reduction) | **Airtight** | Empty residual $V(D')=\emptyset \implies Q=S$ covers all of $V$. Disjointness of $N^+_{D'}[Q']$ and $S$ holds with arbitrary digons, sinks, and zero weights ($w(S)=w(N^+(S))=0$ still strictly reduces $|V|$). Requires allowing non-minimal QKs on $D'$ if $D'$ has sources. | 85 exact checks |
| **Thm 2.2** (Safe-Out-Neighborhood Heavy-IS) | **Airtight** | For $s \in S_{\mathrm{safe}}$, $N^-(s) \subseteq N^+[S]$ forces $Q' \cap N^-(s) = \emptyset$, hence $S_{\mathrm{safe}} \subseteq Q$ and $U_{\mathrm{safe}} \subseteq N^+_D(Q)$. Disjointness of $N^+_{D'}[Q']$, $S$, and $U_{\mathrm{safe}}$ holds with arbitrary digons/sinks/zeros. Cor 2.2a ($N^-(z) \subseteq N^+(z)$, incl. sources) holds unconditionally. | 128 exact checks (43 strict wins over Thm 2.1) |
| **Thm 2.3** (Locked-2-Reach Reduction) | **Airtight** | $N^-(S) \cap B(S) = \emptyset$ plus $B(S) \cap N^+[S] = \emptyset$ guarantees $Q = Q_B \cup S$ is independent (no arcs either way, even with digons). Direct QK seal when $B(S) = \emptyset$; proper reduction when $B(S) \neq \emptyset$. | 68 exact checks |
| **Thm 2.4** ($\alpha \le 2$ Global $\Phi(v^*) \ge F_D(w) > W/2$ & $B(I^*) \subseteq N^-_{\mathrm{only}}(v^*)$) | **Airtight + zero-weight precision** | Exact digon identity $\sum_v w(v)\Phi(v) = \frac{1}{2}W^2 + \frac{1}{2}\sum_v w(v)^2 + \sum_{\text{digons}} w(u)w(v) = W F_D(w)$ requires $W > 0$ for strict $F_D(w) > W/2$. **Subtle zero-weight catch:** choosing $k(v^*) \in \arg\max_{u \in M(v^*)} w(N^+_M[u])$ without tie-breaking can select a non-king when $M(v^*)$ has zero-weight vertices (explicit 3-vertex catch: $M=\{0,1,2\}$, arcs $1\to 0, 2\to 0, 1\to 2$, $w=(1,0,0)$ has sink $0$ tied at weight $1$). Lexicographic maximization of $(w(N^+_M[u]), |N^+_M[u]|)$ guarantees $k(v^*)$ is a 2-king of $D[M(v^*)]$. | 100 exact checks + 3v catch |
| **Thm 3.1** (Farkas-Dual Fractional Heavy-IS) | **Airtight** | Exact Gordan/Farkas dual of $Mw > 0$ on $w \ge 0$ with $M_{S,u} = \mathbf{1}_{u \in N^+(S)} - \mathbf{1}_{u \in S}$. | Exact $C_3$ check |
| **Thm 3.2** (Homomorphic-to-($\rho \le 1$) Plain WLQK $\ge 1/2$) | **Airtight** | Audited specifically for **reducible $H$, sinks, digons, and zero-weight fibers**: let $P = \{i \in V(H) : w(F_i) > 0\}$. If $P = \emptyset$ ($w \equiv 0$), any QK achieves $0 \ge 0$. If $P \neq \emptyset$, for every $i \in P$, $F_i \neq \emptyset$ and $(A(H)x)_i = (A_P x_P)_i$ where $A_P = A(H)[P,P]$ satisfies $\rho(A_P) \le \rho(A(H)) \le 1$. If $A_P x_P > x_P$ componentwise, then $A_P x_P \ge (1+\varepsilon) x_P$ for some $\varepsilon > 0$ (since $x_P > 0$), so $A_P^k x_P \ge (1+\varepsilon)^k x_P$ and Gelfand's formula gives $\rho(A_P) \ge 1+\varepsilon > 1$, contradiction! No irreducibility of $H$ is needed. | 80 exact constructive checks on reducible $H$ ($C_2 \to C_3 \to \text{sink}$ + isolated vertex) |

---

## Target 2: Weighted Small Quasi-Kernel (WSQK)

**Definition.** For a finite loopless source-free digraph $D = (V, A)$, **$\mathrm{WSQK}(D)$** holds iff for every weight function $w: V \to \mathbb{R}_{\ge 0}$, there exists $Q \in \mathrm{QK}(D)$ with $w(Q) \le w(V)/2$. By LP duality / minimax:

```math
\gamma(D) := \min_{\mu \in \Delta(\mathrm{QK}(D))} \max_{v \in V} \Pr_{Q \sim \mu}[v \in Q] = \max_{w \in \Delta(V)} \min_{Q \in \mathrm{QK}(D)} w(Q), \qquad \mathrm{WSQK}(D) \iff \gamma(D) \le \frac{1}{2}.
```

### Lemma 2.0 (Universal Single-Vertex Avoidance)
*In every finite loopless source-free digraph $D = (V, A)$ and for every $c \in V$, there exists $Q \in \mathrm{QK}(D)$ with $c \notin Q$.*

**Proof.** Since $D$ is source-free, pick $u \in N^-(c)$. Let $D' = D - N^+[u]$ (which omits $c$ since $c \in N^+(u)$). By Chvátal–Lovász, $D'$ has a QK $Q'$ (empty if $V(D') = \emptyset$). Then $Q = Q' \cup (\{u\} \setminus N^+_D(Q'))$ is a QK of $D$ avoiding $c$. Consequently, whenever $\max_v w(v) \ge W/2$, any QK avoiding $v^* \in \arg\max w$ has $w(Q) \le W - w(v^*) \le W/2$. $\blacksquare$

### Theorem W1 (Exact Sink-Pendant Equivalence with StrongSim)
*Let $D_0 = (V_0, A_0)$ be any finite loopless source-free digraph, and let $D_0^+$ be obtained by attaching one pendant sink $v'$ with the single arc $v \to v'$ to each $v \in V_0$. Then $D_0^+$ is finite, loopless, and source-free (strictly oriented iff $D_0$ is), and:*

```math
\mathrm{WSQK}(D_0^+) \iff \mathrm{StrongSim}(D_0), \qquad \gamma(D_0^+) \ge 1 - \beta_{\mathrm{WLQK}}(D_0).
```

**Proof.**
- ($\Leftarrow$) Suppose $\mu \in \Delta(\mathrm{QK}(D_0))$ satisfies $\Pr[v \in Q_0] \le 1/2$ and $\Pr[v \in N^+_{D_0}[Q_0]] \ge 1/2$ for all $v \in V_0$. For each $Q_0 \in \mathrm{QK}(D_0)$, define $\tilde{Q}_0 = Q_0 \cup \{v' : v \in V_0 \setminus N^+_{D_0}[Q_0]\}$. Then $\tilde{Q}_0$ is independent (no $v \in Q_0$ has $v' \in \tilde{Q}_0$, and sinks have no out-arcs) and 2-reaches all of $D_0^+$ ($v' \notin \tilde{Q}_0 \implies v \in N^+_{D_0}[Q_0] \implies Q_0$ 2-reaches $v'$). Under the lifted distribution $\tilde{\mu}$, $\Pr[v \in \tilde{Q}] = \Pr[v \in Q_0] \le 1/2$ and $\Pr[v' \in \tilde{Q}] = 1 - \Pr[v \in N^+_{D_0}[Q_0]] \le 1/2$ for all $v \in V_0$. Thus $\mathrm{WSQK}(D_0^+)$ holds.
- ($\Rightarrow$) Suppose $\tilde{\mu} \in \Delta(\mathrm{QK}(D_0^+))$ satisfies $\Pr_{\tilde{Q} \sim \tilde{\mu}}[x \in \tilde{Q}] \le 1/2$ for all $x \in V(D_0^+)$. Push $\tilde{\mu}$ forward under $\tilde{Q} \mapsto Q_0 := \tilde{Q} \cap V_0$. Because $V_0'$ consists of sinks, $Q_0$ is independent and must 2-reach all of $V_0$ inside $D_0$, so $Q_0 \in \mathrm{QK}(D_0)$. For every $v \in V_0$:
  1. $\Pr[v \in Q_0] = \Pr[v \in \tilde{Q}] \le 1/2$.
  2. Whenever $v \notin N^+_{D_0}[Q_0]$, the sink $v'$ is not 2-reached by $Q_0$, so $v' \in \tilde{Q}$ is forced. Hence $1 - \Pr[v \in N^+_{D_0}[Q_0]] \le \Pr[v' \in \tilde{Q}] \le 1/2 \implies \Pr[v \in N^+_{D_0}[Q_0]] \ge 1/2$.
  Thus $\mathrm{StrongSim}(D_0)$ holds. Putting weight $w(v)=0$ on $V_0$ and $w(v')=c(v)$ on $V_0'$ immediately gives $\gamma(D_0^+) \ge 1 - \beta_{\mathrm{WLQK}}(D_0)$. $\blacksquare$

**Corollary W1a.** Universal WSQK over all finite loopless source-free digraphs is **equivalent** to Universal StrongSim, and implies Universal Plain WLQK $\ge 1/2$ and Universal Full Integral SQK.

**Corollary W1b (Exact Sink-Deletion Boundary for WSQK).**
- If $z$ is a sink with $w(z) = 0$, deleting $z$ reduces WSQK to $D - z$ unconditionally: any QK $Q'$ of $D - z$ with $w(Q') \le W/2$ extends to $Q = Q'$ (if $Q'$ 2-reaches $z$) or $Q = Q' \cup \{z\}$ (still independent since $z$ is a sink and $Q' \cap N^-(z) = \emptyset$, with $w(Q) = w(Q') + 0 \le W/2$).
- A sink $z$ with $w(z) > 0$ is **not** unconditionally deletable (deleting positive-weight sinks would collapse $\mathrm{WSQK}(D_0^+)$ to $\mathrm{WSQK}(D_0)$).

**Exact 2-OKP-Free Certificate ($P_7^+$, $n=14$):** Attaching 7 pendant sinks to Paley-7 produces $P_7^+$ ($n=14$, source-free, strictly oriented), which has exactly 7 QKs $Q_x = \{x\} \cup \{k+7 : k \in N^-_{P_7}(x)\}$, every pair intersecting in 1 vertex (2-OKP-free). Uniform $\mu(Q_x) = 1/7$ and dual weight $w = (0^7, (1/7)^7)$ certify **exact $\gamma(P_7^+) = 3/7 < 1/2$**.

### Theorem W2 (Universal 2-OKP and WSQK for $\alpha(D) \le 2$)
*Every finite loopless source-free digraph $D = (V, A)$ with $\alpha(D) \le 2$ (arbitrary digons, arbitrary sinks, any $n \ge 2$) has two vertex-disjoint quasi-kernels $Q_1, Q_2$ (2-OKP), and hence satisfies $\mathrm{WSQK}(D)$ with $\gamma(D) \le 1/2$.*

**Proof.**
1. If $D$ has a 1-vertex QK $Q_1 = \{c\}$, Lemma 2.0 yields $Q_2 \in \mathrm{QK}(D)$ with $c \notin Q_2$, so $Q_1 \cap Q_2 = \emptyset$.
2. Otherwise every QK of $D$ has size $2$ (since $\alpha(D) \le 2$). Form the undirected graph $H = (V, E_{\mathrm{QK}})$ whose edges are the 2-vertex QKs of $D$. Since $\alpha(D) \le 2$, $H$ is **triangle-free** (a triangle in $H$ is a 3-element independent set in $D$). By Chvátal–Lovász, $E_{\mathrm{QK}} \neq \emptyset$. Suppose for contradiction that every two edges of $H$ share a vertex. Pick $e_1 = \{a, b\} \in E_{\mathrm{QK}}$. By Lemma 2.0 on $a$, some $e_2 \in E_{\mathrm{QK}}$ avoids $a$; since $e_2 \cap e_1 \neq \emptyset$, $e_2 = \{b, c\}$ for some $c \notin \{a, b\}$. By Lemma 2.0 on $b$, some $e_3 \in E_{\mathrm{QK}}$ avoids $b$; since $e_3$ must intersect both $\{a, b\}$ and $\{b, c\}$ without containing $b$, we must have $e_3 = \{a, c\}$. Then $\{a, b, c\}$ is a triangle in $H$, contradiction!
3. Hence $D$ has two disjoint QKs $Q_1, Q_2$. Setting $\mu(Q_1) = \mu(Q_2) = 1/2$ gives $\Pr_{Q \sim \mu}[v \in Q] \le 1/2$ for all $v \in V$. $\blacksquare$

### Theorem W3 (Universal Light-IS & Safe-2-Reach Reduction for WSQK)
*Let $D = (V, A)$ be a source-free digraph with weight $w: V \to \mathbb{R}_{\ge 0}$, $W = w(V)$, and let $S \subseteq V$ be a nonempty independent set. Define $S_{\mathrm{safe}} = \{s \in S : N^-(s) \subseteq N^+[S]\}$, $U_{\mathrm{safe}} = N^+(S_{\mathrm{safe}})$, and let $C \subseteq N^+(U_{\mathrm{safe}}) \setminus N^+[S]$ be any subset of vertices 2-reached by $S_{\mathrm{safe}}$. If:*
1. *$D'' := D - (N^+[S] \cup C)$ is source-free (or empty), and*
2. *$w(S) \le w(N^+(S)) + w(C)$,*

*then $\mathrm{WSQK}(D'') \implies \mathrm{WSQK}(D)$ via $Q = Q'' \cup (S \setminus N^+_D(Q''))$.*

**Proof.** If $V(D'') = \emptyset$, $Q = S$ is a QK of $D$ with $w(S) \le W/2$ by (2). Otherwise take $Q'' \in \mathrm{QK}(D'')$ with $w(Q'') \le w(D'')/2$. Then $Q = Q'' \cup (S \setminus N^+_D(Q''))$ is independent, 2-reaches $V(D'') \cup N^+[S]$ as in Chvátal–Lovász, and satisfies $S_{\mathrm{safe}} \subseteq Q$ (since $Q'' \cap N^-(S_{\mathrm{safe}}) = \emptyset$), so $S_{\mathrm{safe}}$ 2-reaches $C$. Finally:

```math
w(Q) \le w(Q'') + w(S) \le \frac{1}{2}\bigl(W - w(S) - w(N^+(S)) - w(C)\bigr) + w(S) = \frac{W}{2} + \frac{w(S) - w(N^+(S)) - w(C)}{2} \le \frac{W}{2}. \quad \blacksquare
```

**Special cases:** Plain Light-IS ($C = \emptyset$: $D - N^+[S]$ source-free and $w(S) \le w(N^+(S))$) and Locked-2-Reach WSQK ($N^-(S) \cap B(S) = \emptyset$, $C = N^2_{\mathrm{only}}(S)$: $D[B(S)]$ source-free and $w(S) \le w(N^+(S)) + w(N^2_{\mathrm{only}}(S))$).

### Theorem W4 (Unconditional WSQK Class Closures)
WSQK ($\gamma(D) \le 1/2$) holds unconditionally on:
1. **All 2-OKP digraphs** ($\mu = \frac{1}{2}\delta_{Q_1} + \frac{1}{2}\delta_{Q_2}$).
2. **All source-free bipartite digraphs** (arbitrary digons & sinks): both parts $A, B$ are QKs (source-free $\implies$ $A$ 1-reaches $B$ and $B$ 1-reaches $A$), hence 2-OKP.
3. **All source-free semicomplete digraphs / tournaments** (arbitrary digons, $n \ge 2$): for any 2-king $k$, a 2-king $k_2$ of $D[N^-(k)]$ is a second distinct 2-king, giving two disjoint 1-QKs $\{k\}, \{k_2\}$.
4. **All source-free digraphs with $\alpha(D) \le 2$** (arbitrary digons & sinks): Theorem W2.
5. **All source-free digraphs on $n \le 8$ vertices** (follows from Lane 145's universal $n \le 8$ StrongSim closure).

### Empirical Adversarial Search for WSQK Violations (`sa_wsqk.cpp`, `sa_wsqk_deep.cpp`)
- Ran 15 SA campaigns (`sa_wsqk.cpp`: general $n=9..12$, oriented $n=9..14$, sink-rich $n=10..14$, $\Delta^- \le 3$ $n=10..14$) and 10 targeted 2-OKP-free SA campaigns (`sa_wsqk_deep.cpp`: $\alpha \le 2$ $n=8..12$, general/oriented $n=10..15$).
- **Result:** **0 violations of WSQK ($\gamma(D) > 1/2$)** found across all runs (max observed $\gamma_{\mathrm{lb}} = 0.50000$).

---

## Target 3: Pushing $\alpha(D) \le 2$ Plain WLQK $\ge 1/2$ Past $W_8^{\alpha 2}$

### Theorem 3.1 (Generalized $\Phi_{\mathrm{QK}}$-Closure & Global $\Phi_{\mathrm{QK}}$-Defect Identity)
*Let $D = (V, A)$ be any digraph with $\alpha(D) \le 2$ and $w: V \to \mathbb{R}_{\ge 0}$, $W = w(V) > 0$. For each $v \in V$, let $M_{\mathrm{QK}}(v) = \{u \in M(v) : \{v, u\} \in \mathrm{QK}(D)\}$ and define $\Phi_{\mathrm{QK}}(v) := w(N^+[v]) + \frac{1}{2} w(M_{\mathrm{QK}}(v))$. Then:*
1. *For every $v \in V$ with $M_{\mathrm{QK}}(v) \neq \emptyset$, letting $u^* \in M_{\mathrm{QK}}(v)$ be the lexicographic weighted king of the semicomplete subdigraph $D[M_{\mathrm{QK}}(v)]$, $Q = \{v, u^*\}$ is a valid QK of $D$ satisfying $w(N^+[Q]) \ge \Phi_{\mathrm{QK}}(v)$. This extends Lane 156 Thm 2.2 from $v \in S_{\mathrm{ok}}$ to all $v \in V_{\mathrm{QK}}$, including when $S_{\mathrm{ok}} = \emptyset$.*
2. *(Global $\Phi_{\mathrm{QK}}$-Defect Identity) Letting $E_{\mathrm{nonQK}}$ be the set of non-adjacent pairs $\{u, v\}$ that are not 2-QKs:*
   ```math
   \sum_{v \in V} w(v)\Phi_{\mathrm{QK}}(v) = \frac{1}{2}W^2 + \frac{1}{2}\sum_{v \in V} w(v)^2 + \sum_{\{u,v\}\text{ digon}} w(u)w(v) - \sum_{\{u,v\} \in E_{\mathrm{nonQK}}} w(u)w(v).
   ```
   *In particular, whenever $\sum_{E_{\mathrm{nonQK}}} w(u)w(v) \le \frac{1}{2}\sum_v w(v)^2 + \sum_{\text{digons}} w(u)w(v)$ and every positive-weight vertex lies in $V_{\mathrm{QK}}$, Plain WLQK $\ge 1/2$ holds unconditionally (strictly generalizing Lane 149's $E_{\mathrm{nonQK}} = \emptyset$ closure).*

**Proof.** $D[M_{\mathrm{QK}}(v)]$ is an induced subdigraph of semicomplete $D[M(v)]$, hence semicomplete, so its lexicographic weighted king $u^*$ satisfies $w(N^+_{M_{\mathrm{QK}}(v)}[u^*]) \ge \frac{1}{2} w(M_{\mathrm{QK}}(v))$, disjoint from $N^+[v]$. The identity follows from Lane 159 Thm 2.4's digon identity by subtracting $w(u)w(v)$ for each non-QK non-edge $\{u,v\}$. $\blacksquare$

### Theorem 3.2 (Structural In-Domination of $B(I^*)$)
*In any $\alpha(D) \le 2$ digraph with $I^* = \{v^*, k(v^*)\}$ from Lane 159 Thm 2.4, if $B(I^*) \neq \emptyset$, then every $b \in B(I^*)$ satisfies:*
1. $N^-(b) \cap N^+[I^*] = \emptyset$, hence $N^-_{\mathrm{only}}(b) \subseteq V \setminus N^+[I^*]$ and $w(N^-_{\mathrm{only}}(b)) \le W - \Phi(v^*) < W/2$;
2. $N^+[I^*] \subseteq N^+(b) \cup M(b)$, hence $w(N^+[b]) + w(M(b)) \ge \Phi(v^*) > W/2$;
3. $b \to v^*$, so $b$ 1-reaches $v^*$ and 2-reaches all of $N^+[v^*]$.

### Sharp Boundary Witnesses (Without Heavy-IS Reduction) & Open Frontier
Adversarial SA (`probe_a2_bstar_sa.cpp`, `probe_phi_qk_sa.cpp`, `probe_a2_target3.cpp`) established exact boundaries:
- **Refutation of unreduced $\max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v) \ge W/2$ ($W_7^{\Phi_{\mathrm{QK}}}$):** $n=7$ strongly connected strictly oriented $\alpha(D)=2$ digraph with $w = (0, 267, 241, 96, 193, 203, 0)$, $W=1000$, has $\max_{v \in V_{\mathrm{QK}}} \Phi_{\mathrm{QK}}(v)/W = \frac{123}{250} = 0.492 < \frac{1}{2}$ (while $\max_Q w(N^+[Q])/W = \frac{807}{1000}$).
- **Refutation of unreduced $B(I^*)$-heavy-QK ($W_7^B$):** $n=7$ strongly connected strictly oriented $\alpha(D)=2$ digraph with $w = (9, 0, 9, 75, 5, 0, 1)$, $W=99$, has $v^*=6$, $I^*=\{6\}$, $B(I^*)=\{1\}$, and $\max_{Q \cap B(I^*) \neq \emptyset} w(N^+[Q])/W = \frac{15}{99} = \frac{5}{33} < \frac{1}{2}$ (while $\max_Q w(N^+[Q])/W = 1$).
- **Empirical frontier under Heavy-IS survival:** When Heavy-IS survival ($w(N^+(S)) > w(S)$ for all nonempty independent sets $S$) is enforced, **neither** property failed in adversarial SA (`probe_a2_target3.cpp`):
  - `max_phi_qk < 0.5` under Heavy-IS: **0 / 26,396** evaluations (min observed `0.53947`).
  - `best_B_cov < 0.5` under Heavy-IS: **0 / 3,646** evaluations (min observed `0.66234`).
  - Minimum $\beta_{\mathrm{WLQK}}(D)$ on SC $\alpha(D) \le 2$ with $S_{\mathrm{ok}} = \emptyset$ (`probe_wsqk_and_a2.cpp`, $n=8..12$): `0.62501` ($5/8$).
- **Status:** Unconditional proof of Plain WLQK $\ge 1/2$ for all strongly connected $\alpha(D) \le 2$ digraphs with $S_{\mathrm{ok}} = \emptyset$ remains **OPEN**; coupling Heavy-IS survival with $\Phi_{\mathrm{QK}}(v)$ or $B(I^*)$ is the sharpest remaining target.
