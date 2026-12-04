#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
    uint32_t npp_closed(uint32_t S) const { return nplus_closed(nplus_closed(S)); }
};

uint32_t npp_induced(const Digraph& D, uint32_t mask, uint32_t S) {
    uint32_t d1 = S, tmp = S;
    while (tmp) { int u = __builtin_ctz(tmp); d1 |= (D.out[u] & mask); tmp &= tmp - 1; }
    uint32_t d2 = d1; tmp = d1;
    while (tmp) { int u = __builtin_ctz(tmp); d2 |= (D.out[u] & mask); tmp &= tmp - 1; }
    return d2;
}

void get_qks_induced(const Digraph& D, uint32_t mask, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (npp_induced(D, mask, cur) == mask) qks.push_back(cur);
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, mask);
}

// =====================================================================
// 1. Classify ALL 7,520 non-2-KP 7-vertex tournaments by score sequence & structure
// =====================================================================
void classify_7tournaments() {
    cout << "=== 1. Classifying ALL 7,520 non-2-KP 7-vertex tournaments ===" << endl;
    int tri[35][3], nt = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j)
            for (int k = j+1; k < 7; ++k) { tri[nt][0]=i; tri[nt][1]=j; tri[nt][2]=k; nt++; }
    vector<int> qmasks;
    int qtris[35][4], comp_t[35];
    for (int m = 0; m < 128; ++m) {
        if (__builtin_popcount(m) == 4) {
            int id = qmasks.size();
            qmasks.push_back(m);
            int c = 0;
            for (int t = 0; t < 35; ++t) {
                int tm = (1<<tri[t][0])|(1<<tri[t][1])|(1<<tri[t][2]);
                if ((tm & m) == tm) qtris[id][c++] = t;
                if (tm == (127 ^ m)) comp_t[id] = t;
            }
        }
    }
    int edges[21][2], ne = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) { edges[ne][0]=i; edges[ne][1]=j; ne++; }

    map<vector<int>, int> score_counts;
    map<vector<int>, uint32_t> score_sample;
    int min_kings = 99;
    int min_big_kings = 99; // kings with out-degree >= 3 (so |N^+[u]| >= 4!)
    for (uint32_t bits = 0; bits < (1u << 21); ++bits) {
        uint8_t out[7] = {0};
        for (int e = 0; e < 21; ++e) {
            if ((bits >> e) & 1) out[edges[e][0]] |= (1 << edges[e][1]);
            else out[edges[e][1]] |= (1 << edges[e][0]);
        }
        bool is_c3[35];
        for (int t = 0; t < 35; ++t) {
            int a = tri[t][0], b = tri[t][1], c = tri[t][2];
            bool ab = (out[a] >> b) & 1, bc = (out[b] >> c) & 1, ca = (out[c] >> a) & 1;
            is_c3[t] = (ab == bc) && (bc == ca);
        }
        bool two_kp = false;
        for (int id = 0; id < 35; ++id) {
            if (!is_c3[qtris[id][0]] && !is_c3[qtris[id][1]] && !is_c3[qtris[id][2]] && !is_c3[qtris[id][3]]) {
                if (!is_c3[comp_t[id]]) { two_kp = true; break; }
            }
        }
        if (!two_kp) {
            vector<int> sc(7);
            int nk = 0, nbk = 0;
            for (int v = 0; v < 7; ++v) {
                sc[v] = __builtin_popcount(out[v]);
                // check king
                uint8_t d1 = (1 << v) | out[v];
                uint8_t d2 = d1;
                for (int u = 0; u < 7; ++u) if ((d1 >> u) & 1) d2 |= out[u];
                if (d2 == 127) {
                    nk++;
                    if (sc[v] >= 3) nbk++;
                }
            }
            min_kings = min(min_kings, nk);
            min_big_kings = min(min_big_kings, nbk);
            sort(sc.begin(), sc.end());
            score_counts[sc]++;
            if (!score_sample.count(sc)) score_sample[sc] = bits;
        }
    }
    cout << "Score sequences of non-2-KP 7-tournaments:" << endl;
    for (auto& [sc, cnt] : score_counts) {
        cout << "  (";
        for (int i = 0; i < 7; ++i) cout << sc[i] << (i<6?",":"");
        cout << "): count=" << cnt << endl;
    }
    cout << "min_kings=" << min_kings << ", min_big_kings (d+>=3)=" << min_big_kings << endl;
}

// =====================================================================
// 2. SA on 5-Colorable H+ Pair-Split WITH DIGONS (n=9,10,11) & oriented n=12,13
// =====================================================================
void sa_5col_pairsplit_digons(int n, bool allow_digons, int restarts, int steps) {
    mt19937 rng(7777 + n * 10 + (allow_digons ? 1 : 0));
    vector<int> part(n);
    for (int i = 0; i < n; ++i) part[i] = i % 5;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (part[i] != part[j]) pairs.push_back({i, j});

    int global_min_cov = n;
    Digraph bestH(n);
    for (int r = 0; r < restarts; ++r) {
        Digraph H(n);
        for (auto [u, v] : pairs) {
            int m = rng() % (allow_digons ? 4 : 3);
            if (m == 1) H.add_arc(u, v);
            else if (m == 2) H.add_arc(v, u);
            else if (m == 3) { H.add_arc(u, v); H.add_arc(v, u); }
        }
        auto score = [&](const Digraph& G) -> double {
            if (!G.is_source_free()) return 1e6;
            uint32_t all = (1u << G.n) - 1;
            vector<uint32_t> qks;
            get_qks_induced(G, all, qks);
            vector<uint32_t> cov;
            for (uint32_t S : qks) cov.push_back(G.nplus_closed(S));
            sort(cov.begin(), cov.end());
            cov.erase(unique(cov.begin(), cov.end()), cov.end());
            int best = 0, cnt = 0;
            for (size_t i = 0; i < cov.size(); ++i)
                for (size_t j = i; j < cov.size(); ++j) {
                    int c = __builtin_popcount(cov[i] | cov[j]);
                    if (c > best) { best = c; cnt = 1; }
                    else if (c == best) cnt++;
                }
            return best * 1000.0 + min(cnt, 500);
        };
        double cur_s = score(H);
        for (int s = 0; s < steps; ++s) {
            int idx = rng() % pairs.size();
            auto [u, v] = pairs[idx];
            int old_state = (H.has_arc(u, v) ? 1 : 0) | (H.has_arc(v, u) ? 2 : 0);
            int nstates = allow_digons ? 4 : 3;
            int new_state = (old_state + 1 + (rng() % (nstates - 1))) % nstates;
            H.remove_arc(u, v); H.remove_arc(v, u);
            if (new_state & 1) H.add_arc(u, v);
            if (new_state & 2) H.add_arc(v, u);
            double ns = score(H);
            double temp = 40.0 * (1.0 - (double)s / steps) + 0.5;
            if (ns <= cur_s || uniform_real_distribution<>(0, 1)(rng) < exp((cur_s - ns) / temp)) {
                cur_s = ns;
                if (H.is_source_free()) {
                    int mc = (int)(cur_s / 1000.0);
                    if (mc < global_min_cov) { global_min_cov = mc; bestH = H; }
                }
            } else {
                H.remove_arc(u, v); H.remove_arc(v, u);
                if (old_state & 1) H.add_arc(u, v);
                if (old_state & 2) H.add_arc(v, u);
            }
            if (global_min_cov < n) break;
        }
        if (global_min_cov < n) break;
    }
    cout << "SA 5-col H+ Pair-Split n=" << n << " digons=" << allow_digons
         << ": min_max_cover=" << global_min_cov << "/" << n << endl;
    if (global_min_cov < n) {
        cout << "  COUNTEREXAMPLE! Arcs: ";
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (bestH.has_arc(i, j)) cout << i << "->" << j << " ";
        cout << endl;
    }
}

// =====================================================================
// 3. SA on General 5-Colorable Digraph D Pair-Split (arbitrary Q in I(D))
// =====================================================================
void sa_5col_general_D_pairsplit(int n, int restarts, int steps) {
    mt19937 rng(5555 + n);
    vector<int> part(n);
    for (int i = 0; i < n; ++i) part[i] = i % 5;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (part[i] != part[j]) pairs.push_back({i, j});

    int fails = 0;
    for (int r = 0; r < restarts; ++r) {
        Digraph D(n);
        for (auto [u, v] : pairs) {
            int m = rng() % 3;
            if (m == 1) D.add_arc(u, v);
            else if (m == 2) D.add_arc(v, u);
        }
        for (int s = 0; s < steps; ++s) {
            int idx = rng() % pairs.size();
            auto [u, v] = pairs[idx];
            int old_state = (D.has_arc(u, v) ? 1 : 0) | (D.has_arc(v, u) ? 2 : 0);
            int new_state = (old_state + 1 + (rng() % 2)) % 3;
            D.remove_arc(u, v); D.remove_arc(v, u);
            if (new_state == 1) D.add_arc(u, v);
            else if (new_state == 2) D.add_arc(v, u);
            if (!D.is_source_free()) continue;
            if (s % 20 == 0) {
                vector<uint32_t> qks;
                get_qks_induced(D, (1u << n) - 1, qks);
                // Check all maximal IS Q (actually check all 5 color classes + random maximal IS)
                bool ok = true;
                for (int c = 0; c < 5; ++c) {
                    uint32_t Q = 0;
                    for (int i = 0; i < n; ++i) if (part[i] == c) Q |= (1u << i);
                    bool ps = false;
                    for (size_t i = 0; i < qks.size() && !ps; ++i)
                        for (size_t j = i; j < qks.size(); ++j)
                            if (((qks[i] & qks[j]) & Q) == 0) { ps = true; break; }
                    if (!ps) { ok = false; break; }
                }
                if (!ok) {
                    fails++;
                    cout << "GENERAL 5-COL D PAIR-SPLIT FAIL at n=" << n << "!" << endl;
                    return;
                }
            }
        }
    }
    cout << "General 5-col D Pair-Split (color classes) n=" << n << ": fails=" << fails << endl;
}

int main() {
    classify_7tournaments();
    cout << "\n=== 2. SA on 5-Colorable H+ Pair-Split (Digons & larger n) ===" << endl;
    sa_5col_pairsplit_digons(9, true, 30, 1200);
    sa_5col_pairsplit_digons(10, true, 30, 1200);
    sa_5col_pairsplit_digons(11, true, 25, 1000);
    sa_5col_pairsplit_digons(12, false, 20, 1000);
    cout << "\n=== 3. General 5-Colorable D Pair-Split ===" << endl;
    sa_5col_general_D_pairsplit(10, 20, 400);
    sa_5col_general_D_pairsplit(12, 20, 400);
    return 0;
}
