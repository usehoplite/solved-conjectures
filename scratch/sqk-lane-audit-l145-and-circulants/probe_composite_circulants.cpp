#include <bits/stdc++.h>
using namespace std;

int gcd_int(int a, int b) { return b == 0 ? a : gcd_int(b, a % b); }

// Check if Circ(n, {a,b,c}) has a half-circle multiplier u in Z_n^*
bool has_half_circle(int n, int a, int b, int c) {
    int half = (n - 1) / 2;
    for (int u = 1; u < n; ++u) {
        if (gcd_int(u, n) != 1) continue;
        int ua = (u * a) % n;
        int ub = (u * b) % n;
        int uc = (u * c) % n;
        if (ua >= 1 && ua <= half && ub >= 1 && ub <= half && uc >= 1 && uc <= half)
            return true;
    }
    return false;
}

// Check if there exists a divisor q | n (q >= 2) and u in Z_q^* such that
// u * {a,b,c} mod q is contained in {1, ..., floor(q/2)}?
// CAREFUL: if q is even, can d = q/2 be in the set?
// If d = q/2, then A = {0, ..., q/2 - 1} has max sum (q/2-1)+(q/2) = q-1 < q (acyclic!),
// and B = {q/2, ..., q-1} has (q/2) + (q/2) = q = 0 in A, so NO wrap-around inside B either!
// WAIT: what if d = q/2 AND another d' <= q/2 - 1?
// Inside A = {0, ..., q/2 - 1}: max value is q/2 - 1, adding q/2 gives >= q/2 (leaves A!).
// Inside B = {q/2, ..., q-1}: min value is q/2, adding q/2 gives >= q (mod q is in {0, ..., q/2 - 1} = A, leaves B!).
// SO FOR EVEN q, d IN {1, ..., q/2} STILL GIVES A 2-ACYCLIC COLORING (A = {0..q/2-1}, B = {q/2..q-1})!!
bool has_quotient_half_circle(int n, int a, int b, int c, int& out_q, int& out_u) {
    for (int q = 2; q <= n; ++q) {
        if (n % q != 0) continue;
        int half = q / 2; // works for BOTH odd (q-1)/2 and even q/2!
        for (int u = 1; u < q; ++u) {
            if (gcd_int(u, q) != 1) continue;
            int ua = (u * a) % q;
            int ub = (u * b) % q;
            int uc = (u * c) % q;
            if (ua >= 1 && ua <= half && ub >= 1 && ub <= half && uc >= 1 && uc <= half) {
                out_q = q;
                out_u = u;
                return true;
            }
        }
    }
    return false;
}

bool is_dag_mask(int n, const vector<uint32_t>& out, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t next = rem;
        for (int v = 0; v < n; ++v) {
            if ((rem >> v) & 1u) {
                if ((out[v] & rem) == 0) next &= ~(1u << v);
            }
        }
        if (next == rem) return false;
        rem = next;
    }
    return true;
}

bool is_2_acyclic(int n, const vector<uint32_t>& out) {
    if (n > 22) return false;
    uint32_t maskA = 1u, maskB = 0u;
    function<bool(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t mA, uint32_t mB) -> bool {
        if (idx == n) return true;
        uint32_t nA = mA | (1u << idx);
        if (is_dag_mask(n, out, nA)) {
            if (dfs(idx + 1, nA, mB)) return true;
        }
        uint32_t nB = mB | (1u << idx);
        if (is_dag_mask(n, out, nB)) {
            if (dfs(idx + 1, mA, nB)) return true;
        }
        return false;
    };
    return dfs(1, maskA, maskB);
}

// Fixed: do NOT return early when cov2 == all! Keep extending Q to find max |N^+[Q]|.
bool has_large_cover_qk(int n, const vector<uint32_t>& out, int& best_cov, int& best_qsz, uint32_t& best_Q) {
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
    vector<uint32_t> nplus(n), nminus(n);
    for (int u = 0; u < n; ++u) {
        nplus[u] = out[u] | (1u << u);
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1u) nminus[v] |= (1u << u);
    }
    best_cov = 0;
    best_qsz = 0;
    best_Q = 0;
    bool found = false;
    int target = (n + 1) / 2;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int start, uint32_t Q, uint32_t forbidden, uint32_t cov1) {
        if (found) return;
        uint32_t cov2 = cov1;
        uint32_t tmp = cov1 & ~Q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            cov2 |= out[u];
        }
        if (cov2 == all) {
            int c = __builtin_popcount(cov1);
            if (c > best_cov) {
                best_cov = c;
                best_qsz = __builtin_popcount(Q);
                best_Q = Q;
            }
            if (c >= target) {
                found = true;
                return;
            }
        }
        for (int v = start; v < n; ++v) {
            if ((forbidden >> v) & 1u) continue;
            dfs(v + 1, Q | (1u << v), forbidden | nplus[v] | nminus[v], cov1 | nplus[v]);
            if (found) return;
        }
    };
    dfs(1, 1u, nplus[0] | nminus[0], nplus[0]);
    return found;
}

int main() {
    cout << "=== Testing ALL 3-regular oriented SC circulants Circ(n, {a,b,c}) for 7 <= n <= 60 ===\n";
    int total_sc = 0;
    int total_no_hc = 0;
    int total_no_qhc = 0;
    for (int n = 7; n <= 60; ++n) {
        set<array<int,3>> seen;
        int n_sc = 0, n_no_hc = 0, n_no_qhc = 0;
        vector<array<int,3>> no_qhc_list;
        for (int a = 1; a < n; ++a) {
            if (2 * a == n) continue;
            for (int b = a + 1; b < n; ++b) {
                if (2 * b == n || a + b == n) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (2 * c == n || a + c == n || b + c == n) continue;
                    if (gcd_int(gcd_int(a, b), gcd_int(c, n)) != 1) continue;
                    array<int,3> canon = {n, n, n};
                    for (int u = 1; u < n; ++u) {
                        if (gcd_int(u, n) != 1) continue;
                        array<int,3> cur = {(u * a) % n, (u * b) % n, (u * c) % n};
                        sort(cur.begin(), cur.end());
                        if (cur < canon) canon = cur;
                    }
                    if (!seen.insert(canon).second) continue;
                    n_sc++;
                    total_sc++;
                    if (!has_half_circle(n, canon[0], canon[1], canon[2])) {
                        n_no_hc++;
                        total_no_hc++;
                    }
                    int qq = 0, uu = 0;
                    if (!has_quotient_half_circle(n, canon[0], canon[1], canon[2], qq, uu)) {
                        n_no_qhc++;
                        total_no_qhc++;
                        no_qhc_list.push_back(canon);
                    }
                }
            }
        }
        if (n_no_qhc > 0) {
            cout << "n=" << n << ": " << n_sc << " orbits, " << n_no_hc << " no-HC, " << n_no_qhc << " NO-QUOTIENT-HC:\n";
            for (auto& s : no_qhc_list) {
                cout << "   S={" << s[0] << "," << s[1] << "," << s[2] << "}";
                if (n <= 24) {
                    vector<uint32_t> out(n, 0);
                    for (int x = 0; x < n; ++x)
                        for (int d : s) out[x] |= (1u << ((x + d) % n));
                    int bc = 0, bq = 0;
                    uint32_t best_Q = 0;
                    bool strong = has_large_cover_qk(n, out, bc, bq, best_Q);
                    string two_str = "?";
                    if (n <= 21) two_str = is_2_acyclic(n, out) ? "1" : "0";
                    cout << " 2-acyc=" << two_str << " StrongSim=" << strong << " (cov=" << bc << "/" << n << ", |Q|=" << bq << ")";
                }
                cout << "\n";
            }
        }
    }
    cout << "TOTAL SC orbits (7<=n<=60): " << total_sc << ", no-HC: " << total_no_hc << ", NO-QUOTIENT-HC: " << total_no_qhc << "\n";
    return 0;
}
