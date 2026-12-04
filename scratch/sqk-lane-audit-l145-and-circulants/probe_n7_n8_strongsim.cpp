#include <bits/stdc++.h>
using namespace std;

uint64_t canonical_code(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    int deg[8];
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    }
    for (int u = 0; u < n; ++u) {
        deg[u] = (__builtin_popcount(out[u]) << 4) | __builtin_popcount(in_m[u]);
    }
    int sig[8];
    for (int u = 0; u < n; ++u) {
        int s1 = 0, s2 = 0;
        for (int v = 0; v < n; ++v) {
            if ((out[u] >> v) & 1) s1 += deg[v];
            if ((in_m[u] >> v) & 1) s2 += deg[v];
        }
        sig[u] = (deg[u] << 16) | ((s1 & 0xFF) << 8) | (s2 & 0xFF);
    }
    int order[8];
    iota(order, order + n, 0);
    sort(order, order + n, [&](int a, int b) { return sig[a] < sig[b]; });

    vector<pair<int,int>> classes;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && sig[order[j]] == sig[order[i]]) ++j;
        classes.push_back({i, j});
        i = j;
    }

    uint64_t best = UINT64_MAX;
    int perm[8];

    function<void(int)> gen = [&](int cidx) {
        if (cidx == (int)classes.size()) {
            uint64_t code = 0;
            for (int i = 0; i < n; ++i) {
                uint8_t m = out[perm[i]];
                uint8_t nm = 0;
                for (int j = 0; j < n; ++j)
                    if ((m >> perm[j]) & 1) nm |= (1u << j);
                code = (code << 8) | nm;
            }
            if (code < best) best = code;
            return;
        }
        int l = classes[cidx].first, r = classes[cidx].second;
        int len = r - l;
        vector<int> sub(order + l, order + r);
        sort(sub.begin(), sub.end());
        do {
            for (int k = 0; k < len; ++k) perm[l + k] = sub[k];
            gen(cidx + 1);
        } while (next_permutation(sub.begin(), sub.end()));
    };
    gen(0);
    return best;
}

bool is_dag_mask8(int n, const uint8_t out[8], uint8_t mask) {
    uint8_t rem = mask;
    while (rem) {
        uint8_t next = rem;
        for (int v = 0; v < n; ++v) {
            if ((rem >> v) & 1) {
                if ((out[v] & rem) == 0) next &= ~(1u << v);
            }
        }
        if (next == rem) return false;
        rem = next;
    }
    return true;
}

bool is_2_acyclic8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    int half = 1 << (n - 1);
    for (int sub = 0; sub < half; ++sub) {
        uint8_t mA = (sub << 1) | 1u;
        if (!is_dag_mask8(n, out, mA)) continue;
        uint8_t mB = all ^ mA;
        if (is_dag_mask8(n, out, mB)) return true;
    }
    return false;
}

bool is_strongly_connected8(int n, const uint8_t out[8]) {
    uint8_t all = (1u << n) - 1u;
    for (int s = 0; s < n; ++s) {
        uint8_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint8_t nxt = out[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != all) return false;
    }
    return true;
}

bool is_2_vertex_connected8(int n, const uint8_t out[8]) {
    if (!is_strongly_connected8(n, out)) return false;
    uint8_t all = (1u << n) - 1u;
    uint8_t und[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) { und[u] |= (1u << v); und[v] |= (1u << u); }
    for (int rm = 0; rm < n; ++rm) {
        uint8_t rem = all & ~(1u << rm);
        int s = (rm == 0) ? 1 : 0;
        uint8_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint8_t nxt = (und[u] & rem) & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != rem) return false;
    }
    return true;
}

bool has_transitive_out_arc8(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (((out[u] >> v) & 1) && __builtin_popcount(in_m[v]) >= 2) {
                uint8_t npu = out[u] | (1u << u);
                if ((out[v] & ~npu) == 0) return true;
            }
        }
    }
    return false;
}

bool is_semicomplete8(int n, const uint8_t out[8]) {
    int arcs = 0;
    for (int u = 0; u < n; ++u) arcs += __builtin_popcount(out[u]);
    return arcs == n * (n - 1) / 2;
}

int max_in_deg8(int n, const uint8_t out[8]) {
    uint8_t in_m[8] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((out[u] >> v) & 1) in_m[v] |= (1u << u);
    int mx = 0;
    for (int v = 0; v < n; ++v) mx = max(mx, __builtin_popcount(in_m[v]));
    return mx;
}

bool has_2_disjoint_qk_cover8(int n, const uint8_t out[8], vector<uint8_t>& qks, vector<uint8_t>& covs) {
    uint8_t all = (1u << n) - 1u;
    qks.clear();
    covs.clear();
    for (int mask = 1; mask < (1 << n); ++mask) {
        bool indep = true;
        uint8_t cov1 = mask;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                if (out[u] & mask) { indep = false; break; }
                cov1 |= out[u];
            }
        }
        if (!indep) continue;
        uint8_t cov2 = cov1;
        for (int u = 0; u < n; ++u) {
            if ((cov1 >> u) & 1) cov2 |= out[u];
        }
        if (cov2 == all) {
            qks.push_back((uint8_t)mask);
            covs.push_back(cov1);
        }
    }
    int m = qks.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (covs[i] | covs[j]) == all)
                return true;
    return false;
}

int main() {
    vector<vector<array<uint8_t,8>>> tourns(9);
    tourns[1].push_back({0,0,0,0,0,0,0,0});
    for (int n = 2; n <= 8; ++n) {
        unordered_set<uint64_t> seen;
        for (auto& base : tourns[n - 1]) {
            for (int mask = 0; mask < (1 << (n - 1)); ++mask) {
                array<uint8_t,8> cur = base;
                cur[n - 1] = 0;
                for (int u = 0; u < n - 1; ++u) {
                    if ((mask >> u) & 1) cur[n - 1] |= (1u << u);
                    else cur[u] |= (1u << (n - 1));
                }
                uint64_t code = canonical_code(n, cur.data());
                if (seen.insert(code).second) {
                    tourns[n].push_back(cur);
                }
            }
        }
        cout << "n=" << n << ": " << tourns[n].size() << " non-iso tournaments";
        int non2 = 0;
        for (auto& t : tourns[n]) if (!is_2_acyclic8(n, t.data())) non2++;
        cout << ", " << non2 << " non-2-acyclic tournaments\n";
    }

    for (int n : {7, 8}) {
        cout << "\n=== Exhaustive non-2-acyclic oriented digraphs on n=" << n << " ===\n";
        unordered_set<uint64_t> visited;
        vector<array<uint8_t,8>> queue_g;
        for (auto& t : tourns[n]) {
            if (!is_2_acyclic8(n, t.data())) {
                uint64_t code = canonical_code(n, t.data());
                if (visited.insert(code).second) queue_g.push_back(t);
            }
        }
        size_t head = 0;
        while (head < queue_g.size()) {
            auto cur = queue_g[head++];
            for (int u = 0; u < n; ++u) {
                uint8_t m = cur[u];
                while (m) {
                    int v = __builtin_ctz(m);
                    m &= m - 1;
                    auto nxt = cur;
                    nxt[u] &= ~(1u << v);
                    if (!is_2_acyclic8(n, nxt.data())) {
                        uint64_t code = canonical_code(n, nxt.data());
                        if (visited.insert(code).second) {
                            queue_g.push_back(nxt);
                        }
                    }
                }
            }
        }
        cout << "Total non-2-acyclic oriented iso classes on n=" << n << ": " << queue_g.size() << "\n";

        int cnt_sc = 0, cnt_2conn = 0, cnt_notrans = 0, cnt_nonsemi = 0, cnt_din4 = 0;
        int cnt_fail_2cover_all = 0;
        int cnt_fail_2cover_reduced = 0;
        vector<array<uint8_t,8>> fail_2cover_list;

        for (auto& g : queue_g) {
            vector<uint8_t> qks, covs;
            bool has2 = has_2_disjoint_qk_cover8(n, g.data(), qks, covs);
            if (!has2) {
                cnt_fail_2cover_all++;
                fail_2cover_list.push_back(g);
            }
            if (!is_strongly_connected8(n, g.data())) continue;
            cnt_sc++;
            if (!is_2_vertex_connected8(n, g.data())) continue;
            cnt_2conn++;
            if (has_transitive_out_arc8(n, g.data())) continue;
            cnt_notrans++;
            if (is_semicomplete8(n, g.data())) continue;
            cnt_nonsemi++;
            if (max_in_deg8(n, g.data()) < 4) continue;
            cnt_din4++;
            if (!has2) cnt_fail_2cover_reduced++;
        }
        cout << "  SC: " << cnt_sc << ", 2-conn: " << cnt_2conn
             << ", no-trans-out: " << cnt_notrans
             << ", non-semi: " << cnt_nonsemi
             << ", Delta^- >= 4: " << cnt_din4 << "\n";
        cout << "  Fail 2-Disjoint-QK N^+-Cover (ALL non-2-acyc): " << cnt_fail_2cover_all << "\n";
        cout << "  Fail 2-Disjoint-QK N^+-Cover (reduced Delta^- >= 4): " << cnt_fail_2cover_reduced << "\n";
        for (size_t i = 0; i < fail_2cover_list.size() && i < 20; ++i) {
            auto& g = fail_2cover_list[i];
            int arcs = 0;
            for (int u = 0; u < n; ++u) arcs += __builtin_popcount(g[u]);
            cout << "    2-cover-fail #" << i << " (arcs=" << arcs
                 << ", SC=" << is_strongly_connected8(n, g.data())
                 << ", semi=" << is_semicomplete8(n, g.data())
                 << ", Delta^-=" << max_in_deg8(n, g.data())
                 << ", trans=" << has_transitive_out_arc8(n, g.data())
                 << "): out=[";
            for (int u = 0; u < n; ++u) cout << (int)g[u] << (u+1<n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
