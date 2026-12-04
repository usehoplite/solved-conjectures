#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using namespace std;

struct GraphCanon {
    int n;
    uint16_t adj[9];

    uint64_t canonical_code() const {
        int deg[9];
        for (int i = 0; i < n; ++i) deg[i] = __builtin_popcount(adj[i]);
        vector<int> order(n);
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) {
            return deg[a] < deg[b];
        });
        vector<pair<int,int>> blocks;
        for (int i = 0; i < n; ) {
            int j = i;
            while (j < n && deg[order[j]] == deg[order[i]]) ++j;
            blocks.push_back({i, j});
            i = j;
        }
        uint64_t best = UINT64_MAX;
        auto rec = [&](auto&& self, int bidx) -> void {
            if (bidx == (int)blocks.size()) {
                uint64_t code = 0;
                int bit = 0;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if ((adj[order[i]] >> order[j]) & 1) {
                            code |= (1ULL << bit);
                        }
                        ++bit;
                    }
                }
                if (code < best) best = code;
                return;
            }
            int l = blocks[bidx].first, r = blocks[bidx].second;
            sort(order.begin() + l, order.begin() + r);
            do {
                self(self, bidx + 1);
            } while (next_permutation(order.begin() + l, order.begin() + r));
        };
        rec(rec, 0);
        return best;
    }
};

vector<array<uint16_t, 9>> enum_undirected(int n, int E, int max_deg) {
    vector<vector<int>> deg_seqs;
    vector<int> cur(n);
    auto gen_deg = [&](auto&& self, int idx, int prev, int rem) -> void {
        if (idx == n) {
            if (rem == 0) deg_seqs.push_back(cur);
            return;
        }
        int left = n - idx;
        for (int d = prev; d <= max_deg; ++d) {
            if (d * left > rem) break;
            if (rem - d > (left - 1) * max_deg) continue;
            cur[idx] = d;
            self(self, idx + 1, d, rem - d);
        }
    };
    gen_deg(gen_deg, 0, 0, 2 * E);

    set<uint64_t> seen;
    vector<array<uint16_t, 9>> graphs;

    for (const auto& ds : deg_seqs) {
        array<uint16_t, 9> adj{};
        int rem_deg[9];
        for (int i = 0; i < n; ++i) rem_deg[i] = ds[i];

        auto build = [&](auto&& self, int v, int start_u) -> void {
            if (v == n) {
                GraphCanon gc;
                gc.n = n;
                for (int i = 0; i < n; ++i) gc.adj[i] = adj[i];
                uint64_t code = gc.canonical_code();
                if (seen.insert(code).second) {
                    graphs.push_back(adj);
                }
                return;
            }
            if (rem_deg[v] == 0) {
                self(self, v + 1, v + 2);
                return;
            }
            int avail = 0;
            for (int u = start_u; u < n; ++u) if (rem_deg[u] > 0) ++avail;
            if (avail < rem_deg[v]) return;

            for (int u = start_u; u < n; ++u) {
                if (rem_deg[u] == 0) continue;
                adj[v] |= (1U << u);
                adj[u] |= (1U << v);
                rem_deg[v]--;
                rem_deg[u]--;
                self(self, v, u + 1);
                rem_deg[v]++;
                rem_deg[u]++;
                adj[v] &= ~(1U << u);
                adj[u] &= ~(1U << v);
            }
        };
        build(build, 0, 1);
    }
    return graphs;
}

inline bool is_acyclic(const uint16_t out[9], uint16_t S) {
    uint16_t rem = S;
    while (rem) {
        uint16_t sinks = 0;
        uint16_t tmp = rem;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if ((out[v] & rem) == 0) sinks |= (1U << v);
        }
        if (!sinks) return false;
        rem &= ~sinks;
    }
    return true;
}

bool is_2_acyclic(const uint16_t out[9], uint16_t Vmask) {
    int verts[9], k = 0;
    uint16_t tmp = Vmask;
    while (tmp) {
        verts[k++] = __builtin_ctz(tmp);
        tmp &= tmp - 1;
    }
    if (k <= 2) return true;
    int limit = 1 << (k - 1);
    uint16_t base = (1U << verts[0]);
    for (int sub = 0; sub < limit; ++sub) {
        uint16_t c0 = base;
        for (int i = 0; i < k - 1; ++i) {
            if ((sub >> i) & 1) c0 |= (1U << verts[i + 1]);
        }
        uint16_t c1 = Vmask ^ c0;
        if (is_acyclic(out, c0) && is_acyclic(out, c1)) return true;
    }
    return false;
}

bool is_9_vertex_critical(const uint16_t out[9]) {
    if (is_2_acyclic(out, (1U << 9) - 1)) return false;
    for (int v = 0; v < 9; ++v) {
        if (!is_2_acyclic(out, ((1U << 9) - 1) ^ (1U << v))) return false;
    }
    return true;
}

int count_arc_critical(const uint16_t out[9]) {
    int crit = 0;
    uint16_t copy[9];
    memcpy(copy, out, sizeof(copy));
    for (int u = 0; u < 9; ++u) {
        uint16_t m = out[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            copy[u] ^= (1U << v);
            if (is_2_acyclic(copy, (1U << 9) - 1)) ++crit;
            copy[u] ^= (1U << v);
        }
    }
    return crit;
}

pair<uint64_t, uint64_t> digraph_canon(const uint16_t out[9]) {
    int sig[9];
    for (int i = 0; i < 9; ++i) {
        int dout = __builtin_popcount(out[i]);
        int din = 0;
        for (int j = 0; j < 9; ++j) if ((out[j] >> i) & 1) ++din;
        sig[i] = din * 16 + dout;
    }
    vector<int> order(9);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) { return sig[a] < sig[b]; });
    vector<pair<int,int>> blocks;
    for (int i = 0; i < 9; ) {
        int j = i;
        while (j < 9 && sig[order[j]] == sig[order[i]]) ++j;
        blocks.push_back({i, j});
        i = j;
    }
    pair<uint64_t, uint64_t> best = {UINT64_MAX, UINT64_MAX};
    auto rec = [&](auto&& self, int bidx) -> void {
        if (bidx == (int)blocks.size()) {
            uint64_t lo = 0, hi = 0;
            int bit = 0;
            for (int i = 0; i < 9; ++i) {
                uint16_t oi = out[order[i]];
                for (int j = 0; j < 9; ++j) {
                    if (i == j) continue;
                    if ((oi >> order[j]) & 1) {
                        if (bit < 64) lo |= (1ULL << bit);
                        else hi |= (1ULL << (bit - 64));
                    }
                    ++bit;
                }
            }
            pair<uint64_t, uint64_t> cur = {hi, lo};
            if (cur < best) best = cur;
            return;
        }
        int l = blocks[bidx].first, r = blocks[bidx].second;
        sort(order.begin() + l, order.begin() + r);
        do {
            self(self, bidx + 1);
        } while (next_permutation(order.begin() + l, order.begin() + r));
    };
    rec(rec, 0);
    return best;
}

int main() {
    auto c1_comps = enum_undirected(9, 9, 3);
    cout << "Case 1 complements (n=9, E=9, Delta<=3): " << c1_comps.size() << "\n";

    auto c2_comps = enum_undirected(8, 10, 3);
    cout << "Case 2 complements (n=8, E=10, Delta<=3): " << c2_comps.size() << "\n";

    auto solve_case = [&](const vector<array<uint16_t, 9>>& comps, bool is_case2) {
        long long total_orient = 0;
        long long non_2acyc = 0;
        long long vcrit = 0;
        map<pair<uint64_t, uint64_t>, array<uint16_t, 9>> classes;

        int target_din[9];
        for (int i = 0; i < 9; ++i) target_din[i] = 3;
        if (is_case2) target_din[0] = 2;

        for (const auto& comp : comps) {
            uint16_t g_adj[9]{};
            for (int u = 0; u < 9; ++u) {
                for (int v = u + 1; v < 9; ++v) {
                    bool in_comp = false;
                    if (!is_case2) {
                        in_comp = ((comp[u] >> v) & 1) != 0;
                    } else {
                        if (u > 0 && v > 0) in_comp = ((comp[u - 1] >> (v - 1)) & 1) != 0;
                    }
                    if (!in_comp) {
                        g_adj[u] |= (1U << v);
                        g_adj[v] |= (1U << u);
                    }
                }
            }
            int rem_in[9], rem_deg[9];
            for (int i = 0; i < 9; ++i) {
                rem_in[i] = target_din[i];
                rem_deg[i] = __builtin_popcount(g_adj[i]);
            }
            uint16_t out[9]{};
            uint16_t und[9];
            memcpy(und, g_adj, sizeof(und));

            auto bt = [&](auto&& self, int v) -> void {
                if (v == 9) {
                    ++total_orient;
                    if (!is_2_acyclic(out, (1U << 9) - 1)) {
                        ++non_2acyc;
                        if (is_9_vertex_critical(out)) ++vcrit;
                        auto key = digraph_canon(out);
                        if (classes.find(key) == classes.end()) {
                            array<uint16_t, 9> arr;
                            for (int i = 0; i < 9; ++i) arr[i] = out[i];
                            classes[key] = arr;
                        }
                    }
                    return;
                }
                int nbrs[9], cnt = 0;
                uint16_t m = und[v];
                while (m) {
                    nbrs[cnt++] = __builtin_ctz(m);
                    m &= m - 1;
                }
                int need = rem_in[v];
                if (need < 0 || need > cnt) return;

                uint16_t must_in = 0, must_out = 0;
                for (int i = 0; i < cnt; ++i) {
                    int u = nbrs[i];
                    bool can_u_to_v = (rem_in[u] <= rem_deg[u] - 1);
                    bool can_v_to_u = (rem_in[u] >= 1);
                    if (!can_u_to_v && !can_v_to_u) return;
                    if (!can_v_to_u) must_in |= (1U << i);
                    if (!can_u_to_v) must_out |= (1U << i);
                }
                int forced_in = __builtin_popcount(must_in);
                int forced_out = __builtin_popcount(must_out);
                if (forced_in > need || cnt - forced_out < need) return;

                int free_idx[9], fcnt = 0;
                for (int i = 0; i < cnt; ++i) {
                    if (!((must_in | must_out) & (1U << i))) free_idx[fcnt++] = i;
                }
                int pick = need - forced_in;

                uint16_t saved_und_v = und[v];
                und[v] = 0;
                for (int i = 0; i < cnt; ++i) {
                    und[nbrs[i]] &= ~(1U << v);
                    rem_deg[nbrs[i]]--;
                }

                vector<int> comb(fcnt, 0);
                fill(comb.end() - pick, comb.end(), 1);
                do {
                    uint16_t in_mask = must_in;
                    for (int i = 0; i < fcnt; ++i) {
                        if (comb[i]) in_mask |= (1U << free_idx[i]);
                    }
                    for (int i = 0; i < cnt; ++i) {
                        int u = nbrs[i];
                        if ((in_mask >> i) & 1) {
                            out[u] |= (1U << v);
                        } else {
                            out[v] |= (1U << u);
                            rem_in[u]--;
                        }
                    }
                    self(self, v + 1);
                    for (int i = 0; i < cnt; ++i) {
                        int u = nbrs[i];
                        if ((in_mask >> i) & 1) {
                            out[u] &= ~(1U << v);
                        } else {
                            out[v] &= ~(1U << u);
                            rem_in[u]++;
                        }
                    }
                } while (next_permutation(comb.begin(), comb.end()));

                und[v] = saved_und_v;
                for (int i = 0; i < cnt; ++i) {
                    und[nbrs[i]] |= (1U << v);
                    rem_deg[nbrs[i]]++;
                }
            };

            bt(bt, 0);
        }

        cout << (is_case2 ? "Case 2 (k=1, m=26)" : "Case 1 (k=0, m=27)")
             << ": total_orient=" << total_orient
             << " non_2acyc=" << non_2acyc
             << " vcrit=" << vcrit
             << " iso_classes=" << classes.size() << "\n";

        int idx = 0;
        for (const auto& kv : classes) {
            const auto& arr = kv.second;
            int m_arcs = 0;
            for (int i = 0; i < 9; ++i) m_arcs += __builtin_popcount(arr[i]);
            int ac = count_arc_critical(arr.data());
            bool vc = is_9_vertex_critical(arr.data());
            vector<int> ins(9), outs(9);
            for (int i = 0; i < 9; ++i) {
                outs[i] = __builtin_popcount(arr[i]);
                for (int j = 0; j < 9; ++j) if ((arr[j] >> i) & 1) ins[i]++;
            }
            sort(ins.begin(), ins.end());
            sort(outs.begin(), outs.end());
            cout << "  Class " << (is_case2 ? "C2_" : "C1_") << idx++
                 << " m=" << m_arcs << " vcrit=" << vc
                 << " arc_crit=" << ac << "/" << m_arcs
                 << " in=";
            for (int x : ins) cout << x;
            cout << " out=";
            for (int x : outs) cout << x;
            cout << " masks=[";
            for (int i = 0; i < 9; ++i) cout << (i ? "," : "") << arr[i];
            cout << "]\n";
        }
    };

    solve_case(c1_comps, false);
    solve_case(c2_comps, true);
    return 0;
}
