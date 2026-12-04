#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_ = 0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

bool is_strongly_connected(const Digraph& D) {
    if (D.n <= 1) return true;
    auto reach = [&](bool rev) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << D.n) - 1);
    };
    return reach(false) && reach(true);
}

uint32_t closed_out(const Digraph& D, uint32_t mask) {
    uint32_t res = mask, m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}

bool is_independent(const Digraph& D, uint32_t mask) {
    uint32_t m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; if (D.out[u] & mask) return false; }
    return true;
}

bool is_qk(const Digraph& D, uint32_t mask) {
    if (!is_independent(D, mask)) return false;
    uint32_t r1 = closed_out(D, mask);
    return closed_out(D, r1) == ((1u << D.n) - 1);
}

vector<uint32_t> all_out_kernels(const Digraph& D, uint32_t sub) {
    vector<uint32_t> res;
    function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t cov, uint32_t avail) {
        uint32_t uncov = sub & ~cov;
        if (!uncov) { res.push_back(cur); return; }
        int best_u = -1, best_cnt = 100;
        uint32_t m = uncov;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            uint32_t cands = ((1u << u) | D.in[u]) & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; }
        }
        uint32_t cands = ((1u << best_u) | D.in[best_u]) & avail;
        while (cands) {
            int w = __builtin_ctz(cands); cands &= cands - 1;
            uint32_t ban = (1u << w) | D.out[w] | D.in[w];
            dfs(cur | (1u << w), cov | (1u << w) | (D.out[w] & sub), avail & ~ban);
            avail &= ~(1u << w);
        }
    };
    dfs(0, 0, sub);
    return res;
}

vector<uint32_t> all_qks_exact(const Digraph& D) {
    vector<uint32_t> res;
    uint32_t full = (1u << D.n) - 1;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        if (idx == D.n) {
            if (is_qk(D, cur)) res.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, avail);
        if ((avail >> idx) & 1u) {
            uint32_t ban = (1u << idx) | D.out[idx] | D.in[idx];
            dfs(idx + 1, cur | (1u << idx), avail & ~ban);
        }
    };
    dfs(0, 0, full);
    return res;
}

bool can_extend_K2_to_QK(const Digraph& D, uint32_t K2, uint32_t L1, uint32_t& out_Q2) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t ban = 0, m = K2;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; ban |= (1u << u) | D.out[u] | D.in[u]; }
    uint32_t R1 = L1 & ~ban;
    function<bool(uint32_t, uint32_t)> dfs = [&](uint32_t cur, uint32_t avail) -> bool {
        uint32_t r1 = closed_out(D, cur);
        uint32_t r2 = closed_out(D, r1);
        if (r2 == full) { out_Q2 = cur; return true; }
        uint32_t uncov = full & ~r2;
        int best_u = -1, best_cnt = 100;
        uint32_t mm = uncov;
        while (mm) {
            int u = __builtin_ctz(mm); mm &= mm - 1;
            uint32_t r_in2 = (1u << u) | D.in[u];
            uint32_t m2 = D.in[u];
            while (m2) { int x = __builtin_ctz(m2); m2 &= m2 - 1; r_in2 |= D.in[x]; }
            uint32_t cands = r_in2 & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_u = u; }
        }
        uint32_t r_in2 = (1u << best_u) | D.in[best_u];
        uint32_t m2 = D.in[best_u];
        while (m2) { int x = __builtin_ctz(m2); m2 &= m2 - 1; r_in2 |= D.in[x]; }
        uint32_t cands = r_in2 & avail;
        while (cands) {
            int w = __builtin_ctz(cands); cands &= cands - 1;
            uint32_t wban = (1u << w) | D.out[w] | D.in[w];
            if (dfs(cur | (1u << w), avail & ~wban)) return true;
            avail &= ~(1u << w);
        }
        return false;
    };
    return dfs(K2, R1);
}

// Count how many QKs Q1 succeed pure K2-extension
int count_pure_K2ext_Q1s(const Digraph& D, int& total_qks, int& num_2covers) {
    auto qks = all_qks_exact(D);
    total_qks = qks.size();
    uint32_t full = (1u << D.n) - 1;
    int good = 0;
    for (uint32_t Q1 : qks) {
        uint32_t r1 = closed_out(D, Q1);
        uint32_t L1 = r1 & ~Q1;
        uint32_t L2 = full & ~r1;
        auto K2s = all_out_kernels(D, L2);
        bool ok = false;
        for (uint32_t K2 : K2s) {
            uint32_t Q2 = 0;
            if (can_extend_K2_to_QK(D, K2, L1, Q2)) { ok = true; break; }
        }
        if (ok) good++;
    }
    num_2covers = 0;
    if (good == 0) {
        for (size_t i = 0; i < qks.size(); ++i)
            for (size_t j = i + 1; j < qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0 && (closed_out(D, qks[i]) | closed_out(D, qks[j])) == full)
                    num_2covers++;
    }
    return good;
}

Digraph gen_random_3inreg_sc(int n, mt19937& rng) {
    for (int tries = 0; tries < 500; ++tries) {
        Digraph D(n);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        bool ok = true;
        for (int v = 0; v < n; ++v) {
            shuffle(perm.begin(), perm.end(), rng);
            int added = 0;
            for (int u : perm) {
                if (u == v) continue;
                if (D.has_arc(v, u) || D.has_arc(u, v)) continue;
                D.add_arc(u, v);
                added++;
                if (added == 3) break;
            }
            if (added < 3) { ok = false; break; }
        }
        if (ok && is_strongly_connected(D)) return D;
    }
    return Digraph(0);
}

Digraph mutate_oriented_din3(const Digraph& D, mt19937& rng) {
    Digraph E = D;
    int n = D.n;
    for (int tries = 0; tries < 30; ++tries) {
        int v = rng() % n;
        vector<int> ins, cands;
        for (int u = 0; u < n; ++u) {
            if (u == v) continue;
            if (E.has_arc(u, v)) ins.push_back(u);
            else if (!E.has_arc(v, u)) cands.push_back(u);
        }
        if (ins.empty() || cands.empty()) continue;
        int u = ins[rng() % ins.size()];
        int w = cands[rng() % cands.size()];
        E.out[u] ^= (1u << v);
        E.in[v] ^= (1u << u);
        E.add_arc(w, v);
        if (is_strongly_connected(E)) return E;
        E = D;
    }
    return D;
}

int main() {
    cout << "=== ADVERSARIAL SA: Minimizing #pure-K2-ext-succeeding Q1s on Oriented SC 3-in-reg ===" << endl;
    mt19937 rng(139009);
    for (int n : {9, 10, 11, 12}) {
        int best_good = 1e9;
        Digraph best_D(0);
        int best_tot = 0, best_2cov = -1;
        int total_evals = 0;
        int restarts = (n <= 10) ? 20 : 12;
        int steps = (n <= 10) ? 400 : 200;
        for (int r = 0; r < restarts; ++r) {
            Digraph cur = gen_random_3inreg_sc(n, rng);
            if (cur.n == 0) continue;
            int c_tot = 0, c_2cov = -1;
            int c_good = count_pure_K2ext_Q1s(cur, c_tot, c_2cov);
            total_evals++;
            if (c_good < best_good) {
                best_good = c_good; best_D = cur; best_tot = c_tot; best_2cov = c_2cov;
            }
            for (int st = 0; st < steps; ++st) {
                Digraph nxt = mutate_oriented_din3(cur, rng);
                int n_tot = 0, n_2cov = -1;
                int n_good = count_pure_K2ext_Q1s(nxt, n_tot, n_2cov);
                total_evals++;
                if (n_good <= c_good || (rng() % 100) < 5) {
                    cur = nxt; c_good = n_good; c_tot = n_tot; c_2cov = n_2cov;
                }
                if (n_good < best_good) {
                    best_good = n_good; best_D = nxt; best_tot = n_tot; best_2cov = n_2cov;
                    if (best_good == 0) break;
                }
            }
            if (best_good == 0) break;
        }
        cout << "n=" << n << " evals=" << total_evals
             << " | min_pure_K2ext_Q1s=" << best_good
             << " (out of " << best_tot << " QKs)";
        if (best_good == 0) cout << " | #2-covers=" << best_2cov;
        cout << endl;
        if (best_good == 0) {
            cout << "  FOUND ZERO-PURE-K2EXT GRAPH ON n=" << n << "! Arcs: ";
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
            cout << endl;
        }
    }
    return 0;
}
