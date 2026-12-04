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

void print_mask(uint32_t m) {
    cout << "{";
    bool first = true;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if (!first) cout << ",";
        cout << u;
        first = false;
    }
    cout << "}";
}

int main() {
    mt19937 rng(139001);
    int n = 9;
    int found = 0;
    for (int it = 0; it < 5000; ++it) {
        Digraph D = gen_random_3inreg_sc(n, rng);
        if (D.n == 0) continue;
        auto qks = all_qks_exact(D);
        uint32_t full = (1u << n) - 1;
        bool has_pure_K2ext = false;
        for (uint32_t Q1 : qks) {
            uint32_t r1 = closed_out(D, Q1);
            uint32_t L1 = r1 & ~Q1;
            uint32_t L2 = full & ~r1;
            auto K2s = all_out_kernels(D, L2);
            for (uint32_t K2 : K2s) {
                uint32_t Q2 = 0;
                if (can_extend_K2_to_QK(D, K2, L1, Q2)) {
                    has_pure_K2ext = true;
                    break;
                }
            }
            if (has_pure_K2ext) break;
        }
        if (!has_pure_K2ext) {
            found++;
            int num_2covers = 0;
            pair<uint32_t, uint32_t> ex_cov = {0, 0};
            for (size_t i = 0; i < qks.size(); ++i) {
                for (size_t j = i + 1; j < qks.size(); ++j) {
                    if ((qks[i] & qks[j]) == 0) {
                        if ((closed_out(D, qks[i]) | closed_out(D, qks[j])) == full) {
                            num_2covers++;
                            ex_cov = {qks[i], qks[j]};
                        }
                    }
                }
            }
            if (found <= 3) {
                cout << "\n=== FOUND pure-K2-ext-FAIL graph #" << found << " (it=" << it << ") ===" << endl;
                cout << "Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\nTotal QKs: " << qks.size() << ", Total 2-Disjoint-QK N+-Covers: " << num_2covers << endl;
                if (num_2covers > 0) {
                    cout << "Example 2-cover: Q1="; print_mask(ex_cov.first);
                    cout << " Q2="; print_mask(ex_cov.second); cout << endl;
                }
                for (uint32_t Q1 : qks) {
                    uint32_t r1 = closed_out(D, Q1);
                    uint32_t L1 = r1 & ~Q1;
                    uint32_t L2 = full & ~r1;
                    auto K2s = all_out_kernels(D, L2);
                    cout << "  Q1="; print_mask(Q1);
                    cout << " L1="; print_mask(L1);
                    cout << " L2="; print_mask(L2);
                    cout << " #K2=" << K2s.size() << endl;
                }
            }
        }
    }
    cout << "\nTotal pure-K2-ext-FAIL out of 5000 random 3-in-reg SC n=9: " << found << endl;

    cout << "\n=== PROBE Target 2: Searching for digraphs with |S_v| >= d^+(v) + 2 for all non-sinks v ===" << endl;
    for (int n2 : {8, 10, 12}) {
        int hits = 0;
        for (int it = 0; it < 50000; ++it) {
            Digraph D(n2);
            int p_pct = 15 + (rng() % 35);
            for (int i = 0; i < n2; ++i)
                for (int j = 0; j < n2; ++j)
                    if (i != j && (int)(rng() % 100) < p_pct) D.add_arc(i, j);
            bool sf = true;
            for (int i = 0; i < n2; ++i) if (D.in[i] == 0) { sf = false; break; }
            if (!sf) continue;
            uint32_t full2 = (1u << n2) - 1;
            bool ok = true;
            for (int v = 0; v < n2; ++v) {
                if (D.out[v] == 0) continue;
                uint32_t Npv = D.out[v];
                uint32_t J = full2 & ~(Npv | (1u << v));
                int sv_cnt = 0;
                uint32_t m = J;
                while (m) {
                    int s = __builtin_ctz(m); m &= m - 1;
                    if ((D.in[s] & ~Npv) == 0) sv_cnt++;
                }
                if (sv_cnt < D.d_out(v) + 2) { ok = false; break; }
            }
            if (ok) hits++;
        }
        cout << "n=" << n2 << " random sf hits with |S_v|>=d^+(v)+2: " << hits << endl;
    }
    return 0;
}
