# Universal 3-Regular Oriented Circulant Closure ($n \ge 7$), Independent Audit of Lane 147 ($n \le 8$), and $n = 9$ Oriented SC $\Delta^- \le 3$ Frontier

All artifacts live strictly under `scratch/sqk-lane-audit-n8-and-all-circulants/` with zero tracked repository file modifications (`git status -s` shows only `?? scratch/`).

---

## Part A — PROVED Theorems & Independent Audits

### Theorem 1 (Unconditional Closure of ALL 3-Regular Oriented Circulants for Every $n \ge 7$, Prime & Composite)

**Statement.** Let $n \ge 7$ be any integer (prime or composite) and let $C = \mathrm{Circ}(n, \{a, b, c\})$ be any 3-regular oriented circulant ($a, b, c \in \mathbb{Z}_n \setminus \{0\}$ distinct, $2a, 2b, 2c, a+b, a+c, b+c \not\equiv 0 \pmod n$). Then:
1. If $\gcd(a, b, c, n) = 1$, then $C$ admits an unrestricted Half-Circle Multiplier $u \in \{1, \dots, n-1\}$ with $ua, ub, uc \bmod n \in \{1, \dots, \lfloor n/2 \rfloor\}$ (hence is 2-acyclic, admits a 2-Disjoint-QK $N^+$-Cover, and satisfies `StrongSim(C)` and Full Integral SQK) **except** for exactly five $\mathbb{Z}_n^*$-orbits:
   - $n = 7$, $\{1, 2, 4\}$ ($P_7$: non-2-acyclic, no 2-Cover, exact `StrongSim` $\beta = 4/7$),
   - $n = 9$, $\{1, 4, 6\}$ (non-2-acyclic, 9-vertex-critical, has 2-Cover, exact `StrongSim` $\beta = 7/9$),
   - $n = 12$, $\{1, 4, 9\}$ (2-acyclic, has 2-Cover, satisfies `StrongSim`),
   - $n = 15$, $\{1, 6, 10\}$ (2-acyclic, has 2-Cover, satisfies `StrongSim`),
   - $n = 15$, $\{1, 10, 12\}$ (2-acyclic, has 2-Cover, satisfies `StrongSim`).
2. In particular, **every connected 3-regular oriented circulant on $n \ge 10$ vertices is 2-acyclic**, and **every 3-regular oriented circulant on $n \ge 7$ vertices (prime or composite, connected or disconnected) satisfies `StrongSim(C)` and Full Integral SQK ($|Q| \le \lfloor n/2 \rfloor$)**.

**Proof.**

*Step 0 (Half-Circle Multiplier $\implies$ 2-Acyclic $\implies$ `StrongSim`).* For any $u \in \{1, \dots, n-1\}$ with $ua, ub, uc \bmod n \in \{1, \dots, \lfloor n/2 \rfloor\}$ (no $\gcd(u, n) = 1$ required), set $A = \{x \in \mathbb{Z}_n : (ux \bmod n) < \lceil n/2 \rceil\}$ and $B = \mathbb{Z}_n \setminus A$. Every arc $x \to x + s$ with $us \bmod n = n/2$ (even $n$) crosses between $A$ and $B$; every arc with $1 \le us \bmod n < n/2$ staying inside $A$ or inside $B$ strictly increases $(ux \bmod n)$ without wrap-around. Thus $C[A]$ and $C[B]$ are DAGs. By the audited 2-OKP theorem (`sc_fd2e2b303907ef18120ed1dc464d711ffe4911258d28e7a24a84b342b84ecda4` / `sc_4a59177f987147d87abfc5dc86ff3b55a572ae8e75801de874aa1938792b6fae`), every source-free 2-acyclic digraph admits a 2-Disjoint-QK $N^+$-Cover, hence `StrongSim(C)` ($\beta \ge 1/2$) and Full Integral SQK.

*Step 1 (Connectedness Reduction).* If $d = \gcd(a, b, c, n) > 1$, $C$ is a disjoint union of $d$ copies of $C' = \mathrm{Circ}(n/d, \{a/d, b/d, c/d\})$ with $n/d \ge 7$. Both Half-Circle Multipliers ($u = u'$) and `StrongSim` (componentwise identical QK distribution) lift directly from $C'$ to $C$. Thus WLOG $\gcd(a, b, c, n) = 1$.

*Step 2 (2-Regular Half-Circle Lemma & Pairwise-Coprime Reduction).* First, every 2-regular oriented circulant $\mathrm{Circ}(m, \{a', b'\})$ ($m \ge 5$, $\gcd(a', b', m) = 1$, $2a', 2b', a'+b' \not\equiv 0 \pmod m$) has a Half-Circle Multiplier $u_0 \in \{1, \dots, m-1\}$:
- If $\gcd(a', m) = \gcd(b', m) = 1$, WLOG $a' = 1$. If $b' \le \lfloor m/2 \rfloor$, take $u_0 = 1$; otherwise let $t = m - b' \in \{2, \dots, \lfloor (m-1)/2 \rfloor\}$ and $u_0 = \lceil \lceil m/2 \rceil / t \rceil \le \lfloor m/2 \rfloor$. Then $\lceil m/2 \rceil \le u_0 t \le \lceil m/2 \rceil + t - 1 \le m - 2$, so $u_0 b' \bmod m = m - u_0 t \in \{2, \dots, \lfloor m/2 \rfloor\}$.
- If $g = \gcd(a', m) > 1$, then $\gcd(g, b') = 1$ and $q = m/g \ge 3$. Pick $u_1$ with $u_1(a'/g) \equiv 1 \pmod q$ so $u_1 a' \equiv g \le \lfloor m/2 \rfloor$. As $k$ runs over $\{0, \dots, g-1\}$, $(u_1 + kq)b' \bmod m$ hits $\{r + k' q\}$ where $r = u_1 b' \bmod q$; take $k'$ giving $r$ (if $r \ge 1$) or $q$ (if $r = 0$), both in $\{1, \dots, \lfloor m/2 \rfloor\}$.

Now if $d = \gcd(a, b, n) > 1$, then $\gcd(c, d) = 1$ and $m = n/d \ge 5$. Pick $u_0$ for $\mathrm{Circ}(m, \{a/d, b/d\})$; then $(u_0 + km)a \equiv u_0 a$ and $(u_0 + km)b \equiv u_0 b$ lie in $\{1, \dots, \lfloor n/2 \rfloor\}$, while $(u_0 + km)c \bmod n$ hits $\{r + k'm\}$ with $r = u_0 c \bmod m$, so $r$ (if $r \ge 1$) or $m \le \lfloor n/2 \rfloor$ (if $r = 0$) lands in $\{1, \dots, \lfloor n/2 \rfloor\}$.
Hence WLOG $g_a = \gcd(a, n)$, $g_b = \gcd(b, n)$, $g_c = \gcd(c, n)$ are **pairwise coprime**, with $g_a \ge g_b \ge g_c \ge 1$ and $g_a \le n/3$.

*Step 3 (Even-$n$ Half-Shift Reduction).* If $n = 2k$ is even and $b \equiv a + k \pmod{2k}$, then $4a \not\equiv 0 \pmod{2k}$ (else $a+b \equiv 0$) and $a+c \not\equiv 0 \pmod k$ (else $b+c \equiv 0$). Setting $u = 2v$ collapses $ua \equiv ub \pmod{2k}$ and reduces to the 2-regular lemma on $(a, c) \bmod k$ (or $v \in \{1, k-1\}$ odd if $4c \equiv 0 \pmod{2k}$). Thus WLOG no pair differs by $n/2$.

*Step 4 (Square-Wave Sign Function & Composite Thue/Fourier Bounds).* Define $g(t) = +1$ for $\{t\} \in (0, 1/2)$, $-1$ for $\{t\} \in (1/2, 1)$, $0$ for $\{t\} \in \{0, 1/2\}$, and $D_m(x, y) = \sum_{u=0}^{m-1} g(ux/m) g(uy/m)$.
- **Trivial Divisor Bound:** For any $\gcd(x, y, m) = 1$, writing $u = j + (m/g_x)v$ fixes $ux/m \bmod 1$ while $uy/m$ traverses a regular grid of $g_x$ points (since $\gcd(y, g_x) = 1$), so $|\sum_v g(\cdot)| \le 1$ per $j$, yielding $|D_m(x, y)| \le m / \max(g_x, g_y)$ with **zero** error term.
- **Composite Thue/Fourier Bound (Shifted & Unshifted):** For $r \in \mathbb{Z}_m^* \setminus \{1, m-1\}$, Thue's lemma gives $1 \le q, |a| \le \sqrt{m}$ with $qr \equiv a \pmod m$. Letting $\delta = \gcd(q, m) = \gcd(a, m)$, $m' = m/\delta$, $q' = q/\delta$, $a' = a/\delta$, $d' = \gcd(q', |a'|)$, $q_0 = q'/d'$, $a_0 = a'/d'$, and splitting $u = j + \delta v$ ($v \equiv q' t \pmod{m'}$), each coset $j$ has Riemann sum error at most $2(q' + |a'|)$ (count of jump discontinuities on $[0,1)$), so the total error summed over $\delta$ cosets is at most $2\delta(q' + |a'|) = 2(q + |a|) \le 4\sqrt{m}$. By the Fourier series of $g$ and orthogonality of $\sum_{j=0}^{\delta-1} \cos(2\pi k c_0 j / \delta)$ (where $a_0 - q_0 r = c_0 m'$, $h = \delta/\gcd(\delta, c_0)$):
  - For arbitrary shifts $(\alpha, \beta)$: $S(\alpha, \beta; m, r) = \sum_{w=0}^{m-1} g(\alpha + w/m)g(\beta + rw/m)$ has main integral bounded in magnitude by $m / (h^2 q_0 |a_0|) \le m/3$ (since $r \not\equiv \pm 1 \pmod m$ forbids $h = q_0 = |a_0| = 1$), giving $S(\alpha, \beta; m, r) \ge -m/3 - 4\sqrt{m}$.
  - For unshifted $D_m(1, r)$ on a non-$(-3)$-pair ($3 + r, 1 + 3r \not\equiv 0 \pmod m$): the exact main integral is $0$ (if $2 \mid q_0 a_0 h$) or $\mathrm{sgn}(a_0) m / (h^2 q_0 |a_0|) \ge -m/5$, giving $D_m(1, r) \ge -m/5 - 4\sqrt{m}$.
  - For $g_x = 2, g_y = 1$ on a non-$(-3)$-pair: the same decomposition with $M_0 = 2\delta_1$ cosets yields $D_m(x, y) \ge -m/5 - 8\sqrt{m}$.
- **Exact $(-3)$-Pair & Two-$(-3)$-Pair Bounds:** $D_m(1, -3) \ge -(m-1)/3$; $D_m(1, 9) \ge m/9 - 18$ (10 positive vs 8 negative intervals of length $1/18$, each integer count within $m/18 \pm 1$); $D_{3q}(1, 1 \pm q) \ge 3q/9 - 12$ (3 cosets $r \in \{0,1,2\}$ with shifts $0, 1/3, 2/3$, integrals $+1, -1/3, -1/3$, at most 4 jumps per coset).

*Step 5 (Case A: $m = g_a > \sqrt{n}$, so $m > q = n/m \ge 3$).* Fix $u_1$ with $u_1(a/m) \equiv 1 \pmod q$ and vary $u = u_1 + vq$ ($v \in \{0, \dots, m-1\}$), keeping $ua \equiv g_a \in \{1, \dots, \lfloor n/2 \rfloor\}$. Let $r = c b^{-1} \bmod m \in \mathbb{Z}_m^*$.
- If $r \equiv -1 \pmod m$: $b + c = mt$ with $t \not\equiv 0 \pmod q$, so the valid interval for $(\alpha + w/m)$ has length $\|u_1 t / q\| \ge 1/q > 1/m$, guaranteeing a grid hit for all $m > \sqrt{n}$.
- If $r \equiv 1 \pmod m$: $c - b = mt$ with $2t \not\equiv q \pmod{2q}$; for $m > 2q$ the forbidden interval $(q/2 - q/m, q/2 + q/m)$ has width $< 1$ (zero valid integer hits), and for $q < m \le 2q$ with $q \ge 7$, $\lfloor q/2 \rfloor \ge 3$ choices of $u_1$ avoid $\le 2$ forbidden residues; $q \le 6, m \le 12 \implies n \le 72$ (covered by Cert 3a).
- If $r \notin \{1, m-1\}$: $4 N_{++} \ge m + S(\alpha, \beta; m, r) - 10 \ge \frac{2}{3}m - 4\sqrt{m} - 10 > 0$ for all **$m \ge 63$** (exact integer check: $(2m - 30)^2 > 144m$). For $16 \le m \le 62$, **Cert 2** (exact integer bitsets on denominator $4m$) verifies $N_{++} \ge 2$ on $[16, 24]$ and $N_{++} \ge 4$ on $[25, 62]$. For $m \le 15$, $n < m^2 \le 225$, covered by **Cert 3a**.

*Step 6 (Case B: $g_a \le \sqrt{n}$).* Pairing $u \leftrightarrow -u$ on the zero-hit set $Z = \{u : g(ua/n)g(ub/n)g(uc/n) = 0\}$ gives $\sum_{u \in Z} (1+x_u)(1+y_u)(1+z_u) \le 2|Z| \le 4(g_a + g_b + g_c)$, so:
$$8 N_{+++} \ge n + D_n(a, b) + D_n(a, c) + D_n(b, c) - 4(g_a + g_b + g_c).$$
- **Two $(-3)$-pairs:** $n(1 - 2/3 + 1/9) - 32 = \frac{4}{9}n - 32 > 0$ for all $n \ge 73$ (and three $(-3)$-pairs force $n \le 28$).
- **At most one $(-3)$-pair, analytic ($n \ge 3952$):**
  - $g_a \ge 5, g_b \ge 3$: $g_a + g_b + g_c \le 2\sqrt{n} + 3$, $\frac{4}{15}n - 8\sqrt{n} - 12 > 0$ for $n \ge 988$.
  - $g_a \ge 5, g_b \le 2$: $\frac{2}{5}n - 16\sqrt{n} - 12 > 0$ for $n \ge 1660$.
  - $g_a = 4$: $(g_b, g_c) \in \{(3,1), (1,1)\}$, $\frac{1}{6}n - 32 > 0$ for $n \ge 193$ (or $\frac{3}{10}n - 4\sqrt{n} - 24 > 0$ for $n \ge 250$).
  - $g_a = 3$: $(b, c)$ cannot be a $(-3)$-pair, $\frac{2}{15}n - 8\sqrt{n} - 24 > 0$ for **$n \ge 3952$**.
  - $g_a = 2$: $\frac{4}{15}n - 16\sqrt{n} - 16 > 0$ for $n \ge 3720$.
  - $g_a = 1$: $\frac{4}{15}n - 8\sqrt{n} - 12 > 0$ for $n \ge 988$.
- **Bounded range $n \le 3951$:** **Cert 1** verifies $4 D_m(x, y) \ge -m$ for ALL $3 \le m \le 3951$ and ALL non-$(-3)$ pairs with $g_x \in \{1, 2\}, g_y = 1$ (6,318,691 pairs, 0 violations). Plugging $D_n \ge -n/4$ drops the thresholds to $n \ge 289$ ($g_a=3$), $n \ge 97$ ($g_a=2$), $n \ge 73$ ($g_a=1$), $n \ge 193$ ($g_a=4$), and $n \ge 312$ ($g_a \ge 5, g_b \le 2$). **Cert 3a** exhaustively certifies all $7 \le n \le 650$ (finding only the 5 orbits above), and **Cert 3b** exhaustively certifies the remaining $g_a \ge 5, g_b \ge 3$ slice for $651 \le n \le 990$ (0 failures). $\square$

---

### Audit 2 (Independent Audit of Lane 147 Theorem 3.1 & Corollary 3.2 — Universal $n \le 8$ `StrongSim` Closure)

- **Verdict: 100% AIRTIGHT.**
- Every non-2-acyclic oriented digraph on $n = 8$ vertices is a spanning subdigraph of at least one 8-vertex tournament (orienting all non-edges arbitrarily preserves non-2-acyclicity), so arc-deletion BFS from all non-2-acyclic 8-vertex tournaments (pruning 2-acyclic states) is mathematically complete.
- Independent C++17 re-implementation (`audit_n8.cpp`) with **zero-hash exact tuple WL-refinement + full color-class permutation canonicalization** reproduces:
  - OEIS A000568 tournament counts: `1, 1, 2, 4, 12, 56, 456, 6880`.
  - `258` non-2-acyclic 8-vertex tournaments and `11,420` non-2-acyclic oriented isomorphism classes on $n = 8$: `11,052` with 2-Disjoint-QK $N^+$-Cover, `348` without 2-Cover and with a source, and `20` source-free without 2-Cover.
- Exact `fractions.Fraction` two-phase simplex (`verify_all.py` Suite 2) independently certifies all 20/20 source-free non-2-Cover classes are oriented, source-free, non-2-acyclic, lack a 2-Cover, and satisfy `StrongSim` with optimal **`min_beta = 4/7`** ($> 1/2$).
- Confirms Corollary 3.2: every Full Integral SQK minimum counterexample (arbitrary digons & sinks, zero degree bound) has maximal sink-free core $|V(D_0)| \ge 9$.

---

### Theorem 3 ($n = 9$ Oriented SC $\Delta^- \le 3$ Frontier — Reduction to 9-Vertex-Critical Digraphs)

- Exhaustive enumeration (`certify_n9_h8_extensions.cpp`) of all `139` non-2-acyclic oriented $\Delta^- \le 3$ digraphs on $n = 8$ and all `2,772` strongly connected oriented $\Delta^- \le 3$ extensions to $n = 9$ confirms **0/2,772** fail 2-Disjoint-QK $N^+$-Cover (hence all satisfy `StrongSim` and Full Integral SQK).
- **Consequence:** Any $n = 9$ oriented strongly connected $\Delta^- \le 3$ digraph failing 2-Disjoint-QK $N^+$-Cover (and hence any possible $n = 9$ oriented SC $\Delta^- \le 3$ counterexample to `StrongSim`) must be **9-vertex-critical for 2-acyclicity** ($C$ non-2-acyclic, while $C - v$ is 2-acyclic for every $v \in V(C)$).
- `verify_all.py` Suite 3 certifies in exact `Fraction` arithmetic that $\mathrm{Circ}(9, \{1, 4, 6\})$ is 9-vertex-critical for 2-acyclicity, has a 2-Disjoint-QK $N^+$-Cover, and achieves optimal `StrongSim` $\beta = 7/9$.

---

## Part B — Exact Finite Certificates Summary

| Certificate | Program | Exact Scope & Result |
|---|---|---|
| `verify_all.py` Suite 1 | `verify_all.py` | Exact integer bounds ($D_m(1,-3)$, $D_m(1,9)$, $D_{3q}(1,1+q)$), exact squared-integer thresholds ($m \ge 63$, $n \ge 3952$), Cert 2 ($16 \le m \le 62$: min 2 on $[16,24]$, min 4 on $[25,62]$), exhaustive $7 \le n \le 30$ (1,760 SC orbits, exact 5 HC exceptions verified in exact `Fraction`). |
| `verify_all.py` Suite 2 | `verify_all.py` | All 20/20 source-free non-2-Cover $n = 8$ classes verified in exact `Fraction` simplex (`min_beta = 4/7`). |
| `verify_all.py` Suite 3 | `verify_all.py` | `Circ(9, {1, 4, 6})` certified 9-vertex-critical, 2-Cover, exact `Fraction` `beta = 7/9`. |
| Cert 1 | `certify_all_circulants.cpp` | $3 \le m \le 3951$, $g_x \in \{1, 2\}, g_y = 1$, non-$(-3)$: **6,318,691** pairs checked, **0** violations of $4 D_m(x, y) \ge -m$ (worst $-1/4$ at $(24, 1, 19)$). |
| Cert 2 | `certify_all_circulants.cpp` | $16 \le m \le 62$ shifted 2-var $(+1, +1)$: min 2 on $[16, 24]$, min 4 on $[25, 62]$. |
| Cert 3a / 3b | `certify_all_circulants.cpp` | $7 \le n \le 650$ pairwise-coprime (**90,828,542** triples, exact **5** $\mathbb{Z}_n^*$-orbits); $651 \le n \le 990$ Case B1 $g_a \ge 5, g_b \ge 3$ (**16,878,504** triples, **0** fails). |
| $n \le 8$ Audit | `audit_n8.cpp` | Zero-hash exact canonicalization: `6,880` tourns $\to$ `11,420` non-2-acyc (`11,052` 2-Cover, `348` source, `20` source-free). |
| $n = 9$ Non-Critical | `certify_n9_h8_extensions.cpp` | All `139` $n = 8$ $\Delta^- \le 3$ non-2-acyc cores $\to$ `2,772` SC $\Delta^- \le 3$ $n = 9$ extensions, **0** fail 2-Cover. |

---

## Part C — Empirical Evidence & Open Frontier

- **Open:** Full exhaustive enumeration of all **9-vertex-critical** oriented SC $\Delta^- \le 3$ digraphs on $n = 9$ (the complement of the 2,772 non-critical extensions closed by Theorem 3) remains open.
- **Empirical probes (`probe_n9_frontier.cpp`):** Randomized / simulated-annealing search over oriented SC $\Delta^- \le 3$ digraphs on $n = 9$ found 0 failures of 2-Disjoint-QK $N^+$-Cover. This is empirical search evidence only, not an exhaustive $n = 9$ proof.
