#include <bits/stdc++.h>
using namespace std;

// 1. Check if a closed blocker SCC inside T can exist on Z_8, Z_9, Z_10!
// Necessary condition for a closed blocker set C subseteq T:
// In C, every u has B(u) cap C of size >= 2, no 2-cycles or 3-cycles in B.
// For a circulant on Z_k with B(i) = {i+a, i+b}:
// - i+a -> i and i+b -> i (steps -a, -b are arcs)
// - For any step s that is an arc (i -> i+s): we CANNOT have (i+s) -> (i+a) or (i+s) -> (i+b),
//   meaning (a - s) and (b - s) CANNOT be arc steps!
// - And the non-edge steps NE (symmetric: s in NE iff -s in NE) must have |NE| <= 3, and NO triangle in NE!
// - AND for B-covered-irreducibility + u in T, we need M(u) to have size 3 (C3) and |M_QK(u)| <= 1!
void check_circulant_closed_T() {
    for (int k = 7; k <= 13; k++) {
        int found = 0;
        for (int a = 1; a < k; a++) {
            for (int b = a + 1; b < k; b++) {
                // Check no 2-cycle or 3-cycle in steps {a, b}
                bool bad = false;
                for (int x : {a, b}) for (int y : {a, b}) if ((x + y) % k == 0) bad = true;
                for (int x : {a, b}) for (int y : {a, b}) for (int z : {a, b}) if ((x + y + z) % k == 0) bad = true;
                if (bad) continue;
                // Choose subset of remaining steps for arcs vs non-edges (oriented: for each pair {s, k-s}, either s, k-s, or NE)
                vector<int> pairs;
                for (int s = 1; s <= k / 2; s++) {
                    if (s == a || s == b || (k - s) == a || (k - s) == b) continue;
                    pairs.push_back(s);
                }
                int P = (int)pairs.size();
                int total = 1;
                for (int i = 0; i < P; i++) total *= 3;
                for (int mask = 0; mask < total; mask++) {
                    int tmp = mask;
                    uint32_t arcs = (1u << (k - a)) | (1u << (k - b));
                    uint32_t nes = 0;
                    int ne_deg = 0;
                    for (int i = 0; i < P; i++) {
                        int ch = tmp % 3; tmp /= 3;
                        int s = pairs[i];
                        if (ch == 0) arcs |= (1u << s);
                        else if (ch == 1) arcs |= (1u << (k - s));
                        else {
                            nes |= (1u << s) | (1u << (k - s));
                            ne_deg += (2 * s == k) ? 1 : 2;
                        }
                    }
                    if (ne_deg > 3) continue;
                    // Check no triangle in NE: no s1, s2 in NE with (s1+s2)%k in NE
                    bool ne_tri = false;
                    for (int s1 = 1; s1 < k; s1++) if ((nes >> s1) & 1)
                        for (int s2 = 1; s2 < k; s2++) if ((nes >> s2) & 1)
                            if ((nes >> ((s1 + s2) % k)) & 1) ne_tri = true;
                    if (ne_tri) continue;
                    // Check a, b are NOT in N^{++}[0]: i.e., no s1, s2 in arcs with (s1+s2)%k in {a, b}
                    bool reach_ab = false;
                    for (int s1 = 1; s1 < k; s1++) if ((arcs >> s1) & 1)
                        for (int s2 = 1; s2 < k; s2++) if ((arcs >> s2) & 1) {
                            int sum = (s1 + s2) % k;
                            if (sum == a || sum == b) reach_ab = true;
                        }
                    if (reach_ab) continue;
                    // Check how many vertices in M_C(0) reach BOTH a and b in <= 2 steps in C!
                    int mqk_in_C = 0;
                    int cov_a = 0, cov_b = 0;
                    for (int m = 1; m < k; m++) {
                        if (!((nes >> m) & 1)) continue;
                        // Check if m -> a or m -> b
                        if ((arcs >> ((a - m + k) % k)) & 1) cov_a++;
                        if ((arcs >> ((b - m + k) % k)) & 1) cov_b++;
                        // 2-step reach from m in C
                        bool ra = ((arcs >> ((a - m + k) % k)) & 1);
                        bool rb = ((arcs >> ((b - m + k) % k)) & 1);
                        for (int s1 = 1; s1 < k; s1++) if ((arcs >> s1) & 1) {
                            int y = (m + s1) % k;
                            if ((arcs >> ((a - y + k) % k)) & 1) ra = true;
                            if ((arcs >> ((b - y + k) % k)) & 1) rb = true;
                        }
                        if (ra && rb) mqk_in_C++;
                    }
                    if (mqk_in_C <= 1) {
                        found++;
                        if (found <= 2) {
                            cout << "[Z_" << k << " candidate!] a=" << a << " b=" << b << " ne_deg=" << ne_deg
                                 << " mqk_in_C=" << mqk_in_C << " cov_a=" << cov_a << " cov_b=" << cov_b << " NE={";
                            for (int s = 1; s < k; s++) if ((nes >> s) & 1) cout << s << " ";
                            cout << "}\n";
                        }
                    }
                }
            }
        }
        cout << "k=" << k << ": valid circulant closed-T-SCC candidates (mqk_in_C <= 1) = " << found << "\n";
    }
}

// 2. Analyze the EXACT structure of H_{i, j} < 0 in alpha<=2, Delta<=3!
// Let's check: when can H_{i, j} < 0 for i != j?
// Case 1: i, j in S_ok: H_{i, j} = F(i, j) + F(j, i) >= 0 ALWAYS!
// Case 2: i in S_ok, j in T: H_{i, j} = F(i, j) + sum_s beta(j -> s) F(i, s)?
//   NO! Q_{i, j} = sum_s beta(j -> s) F(i, s), Q_{j, i} = F(j, i)!
//   So H_{i, j} = F(j, i) + sum_s beta(j -> s) F(i, s)!
//   Check when H_{i, j} < 0 (with one-step beta(j -> b) on B(j) subseteq S_ok):
//   - If i -> j (not j -> i): F(j, i) = +1/2, so H_{i, j} >= +1/2 - 1/2 = 0 ALWAYS!
//   - If i in M(j): F(j, i) = 0, and if i -> b for some b in B(j), F(i, b) = -1/2, so H_{i, j} can be negative!
//     (In fact, for i in M(j), by B-cov-irred, i beats some b in B(j)!)
//   - If j -> i (not i -> j): F(j, i) = -1/2!
//     AND since j -> i, for EVERY b in B(j), i CANNOT beat b (else j -> i -> b)!
//     So for EVERY b in B(j), either b -> i (F(i, b) = +1/2, giving H = 0!) OR i in M(b) (F(i, b) = 0, giving H = -1/2!!)!
//   AHA!! THAT'S THE EXACT MECHANISM OF SBS(d): j -> i and i in M(b) for ALL b in B(j) gives H_{i, j} = -1/2!!
// Case 3: i, j in T: H_{i, j} = sum_s beta(j->s) F(i, s) + sum_s beta(i->s) F(j, s).
//   Can we construct a 4-vertex T-set {u0, u1, u2, u3} (plus blockers) where H_{u_a, u_b} = -1/2 for all a != b?
//   WAIT: for u_a -> u_b, we need u_a -> B(u_b) (F(u_a, b) = -1/2) AND B(u_a) subseteq M(u_b) (F(u_b, a) = 0)!
//   Let's check if a 3-vertex or 4-vertex T-set can make H[T, T] NON-COPOSITIVE!!
//   Suppose T = {u0, u1, u2, u3} is a 4-vertex tournament (no non-edges in T):
//   Every vertex u_b has |M(u_b)| = 3!
//   If u_a -> u_b wants H_{u_a, u_b} = -1/2, ALL blockers of u_a must lie in M(u_b)!
//   In a 4-vertex tournament, the sum of in-degrees is 6!
//   Each arc u_a -> u_b with H_{u_a, u_b} < 0 requires |B(u_a) cap M(u_b)| >= 1!
//   If B(u_a) has size k_a >= 2, then each vertex m in M(u_b) that belongs to B(u_a) reduces Q_{u_b, u_a} from +1/2 to +1/2 - 1/(2 k_a)!
//   Wait: even if B(u_a) cap B(u_a') != empty, sharing a blocker adds +1 to H_{u_a, u_a'}!
//   Let's write a small check for ALL possible (T, B) configurations on |T| = 3, 4, 5!
int main() {
    check_circulant_closed_T();
    return 0;
}
