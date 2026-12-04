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

bool is_dag_mask(int n, const vector<uint32_t>& out, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t next = rem;
        for (int v = 0; v < n; ++v) {
            if ((rem >> v) & 1u) {
                if ((out[v] & rem) == 0) {
                    next &= ~(1u << v);
                }
            }
        }
        if (next == rem) return false;
        rem = next;
    }
    return true;
}

bool is_2_acyclic(int n, const vector<uint32_t>& out) {
    if (n > 24) return false;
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

bool has_large_cover_qk(int n, const vector<uint32_t>& out, int& best_cov, int& best_qsz) {
    uint32_t all = (n == 32) ? ~0u : ((1u << n) - 1u);
    vector<uint32_t> nplus(n), nminus(n);
    for (int u = 0; u < n; ++u) {
        nplus[u] = out[u] | (1u << u);
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1u) nminus[v] |= (1u << u);
    }
    best_cov = 0;
    best_qsz = 0;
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
            }
            if (c >= target) {
                found = true;
                return;
            }
            return;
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
    for (int n = 7; n <= 60; ++n) {
        set<array<int,3>> seen;
        int n_sc = 0, n_no_hc = 0;
        vector<array<int,3>> no_hc_list;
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
                        no_hc_list.push_back(canon);
                    }
                }
            }
        }
        if (n_no_hc > 0) {
            cout << "n=" << n << ": " << n_sc << " iso-orbits, " << n_no_hc << " WITHOUT half-circle multiplier:\n";
            for (auto& s : no_hc_list) {
                cout << "   S={" << s[0] << "," << s[1] << "," << s[2] << "}";
                int tmp = n;
                cout << " [mods:";
                for (int p = 2; p * p <= tmp; ++p) {
                    if (tmp % p == 0) {
                        while (tmp % p == 0) tmp /= p;
                        cout << " mod" << p << "={" << s[0]%p << "," << s[1]%p << "," << s[2]%p << "}";
                    }
                }
                if (tmp > 1) {
                    int p = tmp;
                    cout << " mod" << p << "={" << s[0]%p << "," << s[1]%p << "," << s[2]%p << "}";
                }
                cout << "]";
                if (n <= 20) {
                    vector<uint32_t> out(n, 0);
                    for (int x = 0; x < n; ++x)
                        for (int d : s) out[x] |= (1u << ((x + d) % n));
                    bool two_acyc = is_2_acyclic(n, out);
                    int bc = 0, bq = 0;
                    bool strong = has_large_cover_qk(n, out, bc, bq);
                    cout << " 2-acyc=" << two_acyc << " StrongSim=" << strong << " (best_cov=" << bc << "/" << n << ")";
                }
                cout << "\n";
            }
        }
    }
    cout << "TOTAL SC orbits (7<=n<=60): " << total_sc << ", WITHOUT half-circle: " << total_no_hc << "\n";
    return 0;
}
