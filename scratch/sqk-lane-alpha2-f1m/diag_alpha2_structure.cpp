#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t nonadj(int v) const {
        return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v));
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++)
            for (int v = 0; v < n; v++) if (out[w] & (1u << v))
                if ((in[w] & ~in[v]) == 0) return true;
        return false;
    }
    bool is_qk(uint32_t mask) const {
        for (int u = 0; u < n; u++) if (mask & (1u << u)) if (out[u] & mask) return false;
        uint32_t d1 = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1;
        for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        for (int v = 0; v < n; v++) if (is_qk(1u << v)) qks.push_back(1u << v);
        for (int u = 0; u < n; u++) {
            uint32_t mu = nonadj(u);
            for (int v = u + 1; v < n; v++) if (mu & (1u << v)) {
                uint32_t m = (1u << u) | (1u << v);
                if (is_qk(m)) qks.push_back(m);
            }
        }
        return qks;
    }
};

bool has_handshaking_assignment(int n, const vector<uint32_t>& covs) {
    vector<vector<uint32_t>> cand(n);
    for (uint32_t c : covs)
        for (int v = 0; v < n; v++) if (c & (1u << v)) cand[v].push_back(c);
    for (int v = 0; v < n; v++) {
        sort(cand[v].begin(), cand[v].end());
        cand[v].erase(unique(cand[v].begin(), cand[v].end()), cand[v].end());
        vector<uint32_t> maxc;
        for (uint32_t c : cand[v]) {
            bool sub = false;
            for (uint32_t d : cand[v]) if (d != c && (d & c) == c) { sub = true; break; }
            if (!sub) maxc.push_back(c);
        }
        cand[v] = maxc;
        if (cand[v].empty()) return false;
    }
    vector<uint32_t> chosen(n, 0);
    function<bool(int)> dfs = [&](int v) -> bool {
        if (v == n) return true;
        for (uint32_t c : cand[v]) {
            bool ok = true;
            for (int u = 0; u < v; u++) {
                if (!(c & (1u << u)) && !(chosen[u] & (1u << v))) { ok = false; break; }
            }
            if (ok) {
                chosen[v] = c;
                if (dfs(v + 1)) return true;
            }
        }
        return false;
    };
    return dfs(0);
}

Digraph random_alpha2(int n, mt19937& rng) {
    Digraph D(n);
    vector<vector<int>> nonedge(n, vector<int>(n, 0));
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    double p_non = uniform_real_distribution<double>(0.3, 0.95)(rng);
    for (auto [u, v] : pairs) {
        bool makes_tri = false;
        for (int w = 0; w < n; w++) if (nonedge[u][w] && nonedge[v][w]) { makes_tri = true; break; }
        if (!makes_tri && uniform_real_distribution<double>(0, 1)(rng) < p_non) nonedge[u][v] = nonedge[v][u] = 1;
    }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!nonedge[i][j]) {
        if (rng() % 2) D.add_arc(i, j); else D.add_arc(j, i);
    }
    return D;
}

int main() {
    mt19937 rng(999);
    int total = 0, indom_free = 0, hs_ok = 0, hs_fail = 0;
    int has_no_king = 0;
    for (int n : {6, 7, 8, 9, 10}) {
        for (int t = 0; t < 500; t++) {
            Digraph D = random_alpha2(n, rng);
            total++;
            if (D.has_indom()) continue;
            indom_free++;
            auto qks = D.all_qks();
            bool has_k = false;
            vector<uint32_t> covs;
            for (uint32_t q : qks) {
                if (__builtin_popcount(q) == 1) has_k = true;
                covs.push_back(D.nplus_closed(q));
            }
            if (!has_k) has_no_king++;
            if (has_handshaking_assignment(n, covs)) hs_ok++;
            else {
                hs_fail++;
                if (hs_fail <= 2) {
                    cout << "ALPHA2 HANDSHAKING FAILED on n=" << n << " (has_king=" << has_k << "):\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " ->";
                        for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
        }
    }
    cout << "alpha(D)<=2 total=" << total << " indom_free=" << indom_free << " has_no_king=" << has_no_king << "\n";
    cout << "  handshaking_ok=" << hs_ok << " handshaking_fail=" << hs_fail << "\n";
    return 0;
}
