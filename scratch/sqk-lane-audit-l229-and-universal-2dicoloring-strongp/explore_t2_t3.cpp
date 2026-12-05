#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        if (vis != ((1u << n) - 1u)) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == ((1u << n) - 1u);
    }
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sources = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) sources |= (1u << v);
        }
        if (!sources) return false;
        rem &= ~sources;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    uint32_t K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        uint32_t covered = srcs;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            covered |= (D.out[v] & rem);
        }
        rem &= ~covered;
    }
    return K;
}

uint32_t n_plus_closed(const Digraph& D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t m = S; m; m &= m - 1) res |= D.out[__builtin_ctz(m)];
    return res;
}
uint32_t n_minus_open(const Digraph& D, uint32_t S) {
    uint32_t res = 0;
    for (uint32_t m = S; m; m &= m - 1) res |= D.in[__builtin_ctz(m)];
    return res;
}
uint32_t n_plus2_closed(const Digraph& D, uint32_t S) {
    return n_plus_closed(D, n_plus_closed(D, S));
}
bool is_indep(const Digraph& D, uint32_t S) {
    for (uint32_t m = S; m; m &= m - 1) {
        if (D.out[__builtin_ctz(m)] & S) return false;
    }
    return true;
}
bool is_strong_p(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t all = (1u << D.n) - 1u;
    if (Q1 & Q2) return false;
    if (!is_indep(D, Q1) || !is_indep(D, Q2)) return false;
    if ((n_plus_closed(D, Q1) | n_plus_closed(D, Q2)) != all) return false;
    if (n_plus2_closed(D, Q1) != all || n_plus2_closed(D, Q2) != all) return false;
    return true;
}

bool is_min_fvs(const Digraph& D, uint32_t V1) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    if (!is_acyclic(D, V2)) return false;
    for (uint32_t m = V1; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (is_acyclic(D, V2 | (1u << v))) return false;
    }
    return true;
}

bool test_thm33(const Digraph& D, uint32_t V1, uint32_t& K1star, uint32_t& K2, uint32_t& U) {
    uint32_t all = (1u << D.n) - 1u;
    uint32_t V2 = all ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    K2 = dag_kernel(D, V2);
    uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
    uint32_t KW = dag_kernel(D, W);
    K1star = K1 | KW;
    U = all & ~n_plus2_closed(D, K1star);
    return is_strong_p(D, K1star, K2);
}

uint64_t canon6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < 6; i++) {
            uint32_t o = D.out[p[i]];
            for (int j = 0; j < 6; j++) {
                if ((o >> p[j]) & 1u) code |= (1ULL << (i*6 + j));
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p+6));
    return best;
}

void print_graph(const Digraph& D, const string& label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    for (int i = 0; i < D.n; i++) {
        cout << "  " << i << " -> {";
        bool first = true;
        for (int j = 0; j < D.n; j++) if (D.has_arc(i, j)) {
            if (!first) cout << ",";
            cout << j; first = false;
        }
        cout << "} (d-=" << __builtin_popcount(D.in[i]) << ", d+=" << __builtin_popcount(D.out[i]) << ")\n";
    }
}

int main() {
    {
        Digraph T5(5);
        for (int i = 0; i < 5; i++) {
            T5.add_arc(i, (i+1)%5);
            T5.add_arc(i, (i+2)%5);
        }
        int total_2dicol_mfvs = 0, pass_t33 = 0;
        for (uint32_t V1 = 1; V1 < 31; V1++) {
            if (is_min_fvs(T5, V1) && is_acyclic(T5, V1)) {
                total_2dicol_mfvs++;
                uint32_t K1s, K2, U;
                if (test_thm33(T5, V1, K1s, K2, U)) pass_t33++;
            }
        }
        cout << "[n=5 T5^reg] 2-dicol min-FVS count=" << total_2dicol_mfvs
             << ", Thm 3.3 passes=" << pass_t33 << "\n";
    }

    vector<pair<int,int>> pairs6;
    for (int i = 0; i < 6; i++)
        for (int j = i+1; j < 6; j++)
            pairs6.push_back({i, j});

    unordered_set<uint64_t> seen;
    vector<Digraph> graphs6;
    int out_deg[6] = {0};
    Digraph cur(6);

    function<void(int)> dfs6 = [&](int idx) {
        if (idx == 15) {
            if (!cur.is_sf() || !cur.is_sc()) return;
            uint64_t c = canon6(cur);
            if (seen.insert(c).second) {
                graphs6.push_back(cur);
            }
            return;
        }
        int u = pairs6[idx].first, v = pairs6[idx].second;
        dfs6(idx + 1);
        if (out_deg[u] < 2) {
            out_deg[u]++;
            cur.out[u] |= (1u << v); cur.in[v] |= (1u << u);
            dfs6(idx + 1);
            cur.out[u] &= ~(1u << v); cur.in[v] &= ~(1u << u);
            out_deg[u]--;
        }
        if (out_deg[v] < 2) {
            out_deg[v]++;
            cur.out[v] |= (1u << u); cur.in[u] |= (1u << v);
            dfs6(idx + 1);
            cur.out[v] &= ~(1u << u); cur.in[u] &= ~(1u << v);
            out_deg[v]--;
        }
    };
    dfs6(0);
    cout << "Enumerated n=6 OriSC Delta^+<=2: " << graphs6.size() << " non-isomorphic classes.\n";

    int any_t33_pass = 0, all_t33_pass = 0;
    int max_v1_pass = 0, min_v1_pass = 0, has_no_2dicol = 0;

    for (size_t gi = 0; gi < graphs6.size(); gi++) {
        const auto& D = graphs6[gi];
        vector<uint32_t> mfvs_list;
        for (uint32_t V1 = 1; V1 < 63; V1++) {
            if (is_min_fvs(D, V1) && is_acyclic(D, V1)) {
                mfvs_list.push_back(V1);
            }
        }
        if (mfvs_list.empty()) {
            has_no_2dicol++;
            continue;
        }
        int pcnt = 0;
        int best_sz = -1, min_sz = 100;
        for (uint32_t V1 : mfvs_list) {
            int sz = __builtin_popcount(V1);
            best_sz = max(best_sz, sz);
            min_sz = min(min_sz, sz);
            uint32_t K1s, K2, U;
            if (test_thm33(D, V1, K1s, K2, U)) pcnt++;
        }
        if (pcnt > 0) any_t33_pass++;
        else {
            print_graph(D, "n=6 Thm 3.3 ESCAPER #" + to_string(gi) + " (0/" + to_string(mfvs_list.size()) + " min-FVS pass)");
            for (uint32_t V1 : mfvs_list) {
                uint32_t K1s, K2, U;
                test_thm33(D, V1, K1s, K2, U);
                uint32_t K1 = dag_kernel(D, V1);
                uint32_t V2 = 63u ^ V1;
                uint32_t W = V2 & ~(K2 | n_plus_closed(D, K1) | n_minus_open(D, K1));
                cout << "  V1=" << bitset<6>(V1) << " K1=" << bitset<6>(K1)
                     << " K2=" << bitset<6>(K2) << " W=" << bitset<6>(W)
                     << " K1*=" << bitset<6>(K1s) << " U=" << bitset<6>(U) << "\n";
            }
        }
        if (pcnt == (int)mfvs_list.size()) all_t33_pass++;

        bool ok_max = false, ok_min = false;
        for (uint32_t V1 : mfvs_list) {
            uint32_t K1s, K2, U;
            if ((int)__builtin_popcount(V1) == best_sz && test_thm33(D, V1, K1s, K2, U)) ok_max = true;
            if ((int)__builtin_popcount(V1) == min_sz && test_thm33(D, V1, K1s, K2, U)) ok_min = true;
        }
        if (ok_max) max_v1_pass++;
        if (ok_min) min_v1_pass++;
    }
    cout << "[n=6 OriSC Delta^+<=2] no_2dicol=" << has_no_2dicol
         << ", exists_minFVS_Thm33=" << any_t33_pass << "/" << graphs6.size()
         << ", ALL_minFVS_Thm33=" << all_t33_pass << "/" << graphs6.size()
         << ", max|V1|_pass=" << max_v1_pass << ", min|V1|_pass=" << min_v1_pass << "\n";

    {
        vector<pair<int,int>> p5;
        for (int i = 0; i < 5; i++) for (int j = i+1; j < 5; j++) p5.push_back({i, j});
        int total_2dc = 0, pass_any = 0, fail_any = 0;
        Digraph d5(5);
        function<void(int)> dfs5 = [&](int idx) {
            if (idx == 10) {
                if (!d5.is_sf()) return;
                bool has_2dc = false, ok = false;
                for (uint32_t V1 = 0; V1 < 32; V1++) {
                    if (is_min_fvs(d5, V1) && is_acyclic(d5, V1)) {
                        has_2dc = true;
                        uint32_t K1s, K2, U;
                        if (test_thm33(d5, V1, K1s, K2, U)) { ok = true; break; }
                    }
                }
                if (!has_2dc) return;
                total_2dc++;
                if (ok) pass_any++;
                else {
                    if (fail_any < 3) print_graph(d5, "n=5 2-dicol SF Thm 3.3 ESCAPER");
                    fail_any++;
                }
                return;
            }
            int u = p5[idx].first, v = p5[idx].second;
            dfs5(idx + 1);
            d5.out[u] |= (1u << v); d5.in[v] |= (1u << u);
            dfs5(idx + 1);
            d5.out[u] &= ~(1u << v); d5.in[v] &= ~(1u << u);
            d5.out[v] |= (1u << u); d5.in[u] |= (1u << v);
            dfs5(idx + 1);
            d5.out[v] &= ~(1u << u); d5.in[u] &= ~(1u << v);
        };
        dfs5(0);
        cout << "[n=5 ALL oriented SF 2-dicol] total=" << total_2dc
             << ", exists_minFVS_Thm33=" << pass_any << ", fail=" << fail_any << "\n";
    }

    mt19937 rng(42);
    for (int n : {7, 8, 9, 10, 12, 14}) {
        int tested = 0, pass_t33_rand = 0, pass_t33_20 = 0;
        while (tested < 200) {
            Digraph D(n);
            for (int u = 0; u < n; u++) {
                int d = (rng() % 2) + 1;
                vector<int> cands;
                for (int v = 0; v < n; v++) if (v != u && !D.has_arc(v, u)) cands.push_back(v);
                shuffle(cands.begin(), cands.end(), rng);
                for (int i = 0; i < min(d, (int)cands.size()); i++) D.add_arc(u, cands[i]);
            }
            if (!D.is_sf()) continue;
            bool ok1 = false, ok20 = false;
            int found_2dc = 0;
            for (int tr = 0; tr < 40 && found_2dc < 20; tr++) {
                vector<int> ord(n);
                iota(ord.begin(), ord.end(), 0);
                shuffle(ord.begin(), ord.end(), rng);
                uint32_t V2 = 0;
                for (int v : ord) {
                    if (is_acyclic(D, V2 | (1u << v))) V2 |= (1u << v);
                }
                uint32_t V1 = ((1u << n) - 1u) ^ V2;
                if (!is_acyclic(D, V1)) continue;
                found_2dc++;
                uint32_t K1s, K2, U;
                bool p = test_thm33(D, V1, K1s, K2, U);
                if (found_2dc == 1 && p) ok1 = true;
                if (p) ok20 = true;
            }
            if (found_2dc == 0) continue;
            tested++;
            if (ok1) pass_t33_rand++;
            if (ok20) pass_t33_20++;
        }
        cout << "[Rand Ori SF Delta^+<=2 n=" << n << "] 1-minFVS=" << pass_t33_rand
             << "/200, 20-minFVS=" << pass_t33_20 << "/200\n";
    }
    return 0;
}
