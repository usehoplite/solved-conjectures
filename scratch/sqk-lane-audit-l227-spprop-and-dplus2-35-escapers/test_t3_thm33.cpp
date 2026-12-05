#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[32] = {};
    uint32_t in[32] = {};
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
};

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    auto bfs = [&](bool rev) {
        uint32_t vis = 1u; queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); nxt &= nxt - 1; vis |= (1u << v); q.push(v); }
        }
        return vis == ((1u << D.n) - 1u);
    };
    return bfs(false) && bfs(true);
}

uint64_t canonical_n6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < D.n; i++)
            for (int j = 0; j < D.n; j++)
                code = (code << 1) | ((D.out[p[i]] >> p[j]) & 1u);
        if (code < best) best = code;
    } while (next_permutation(p, p + D.n));
    return best;
}

vector<Digraph> gen_all_n6_orisc_dplus2() {
    vector<Digraph> res; unordered_set<uint64_t> seen; Digraph D; D.n = 6;
    vector<uint32_t> choices[6];
    for (int u = 0; u < 6; u++) {
        for (int v = 0; v < 6; v++) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < 6; v++) if (v != u)
            for (int w = v + 1; w < 6; w++) if (w != u) choices[u].push_back((1u << v) | (1u << w));
    }
    function<void(int)> dfs = [&](int u) {
        if (u == 6) {
            if (!D.is_sf() || !is_sc(D)) return;
            if (seen.insert(canonical_n6(D)).second) res.push_back(D);
            return;
        }
        for (uint32_t m : choices[u]) {
            bool ok = true; uint32_t t = m;
            while (t) { int v = __builtin_ctz(t); t &= t - 1; if (v < u && ((D.out[v] >> u) & 1u)) { ok = false; break; } }
            if (!ok) continue;
            D.out[u] = m;
            t = m; while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] |= (1u << u); }
            dfs(u + 1);
            t = m; while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] &= ~(1u << u); }
            D.out[u] = 0;
        }
    };
    dfs(0);
    return res;
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        bool found = false; uint32_t t = rem;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.out[u] & rem) == 0) { rem &= ~(1u << u); found = true; } }
        if (!found) return false;
    }
    return true;
}

uint32_t dag_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0, t = rem;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1u << u); }
        K |= srcs;
        uint32_t cov = srcs; t = srcs;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; cov |= (D.out[u] & rem); }
        rem &= ~cov;
    }
    return K;
}

bool is_sp(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t allv = (1u << D.n) - 1u;
    if (Q1 & Q2) return false;
    uint32_t n1 = Q1, n2 = Q2;
    for (int i = 0; i < D.n; i++) {
        if ((Q1 >> i) & 1u) { if (D.out[i] & Q1) return false; n1 |= D.out[i]; }
        if ((Q2 >> i) & 1u) { if (D.out[i] & Q2) return false; n2 |= D.out[i]; }
    }
    if ((n1 | n2) != allv) return false;
    uint32_t nn1 = n1, nn2 = n2;
    for (int i = 0; i < D.n; i++) {
        if ((n1 >> i) & 1u) nn1 |= D.out[i];
        if ((n2 >> i) & 1u) nn2 |= D.out[i];
    }
    return nn1 == allv && nn2 == allv;
}

// Theorem 3.3 construction: K1* = K1 U ker(D[W]), K2 = ker(D[V2])
pair<uint32_t, uint32_t> thm33_pair(const Digraph& D, uint32_t V1) {
    uint32_t allv = (1u << D.n) - 1u, V2 = allv ^ V1;
    uint32_t K1 = dag_kernel(D, V1);
    uint32_t K2 = dag_kernel(D, V2);
    uint32_t adjK1 = K1;
    for (int i = 0; i < D.n; i++) if ((K1 >> i) & 1u) adjK1 |= (D.out[i] | D.in[i]);
    uint32_t W = V2 & ~K2 & ~adjK1;
    uint32_t KW = dag_kernel(D, W);
    return {K1 | KW, K2};
}

uint32_t find_min_fvs(const Digraph& D, mt19937& rng) {
    vector<int> ord(D.n); iota(ord.begin(), ord.end(), 0);
    for (int trial = 0; trial < 200; trial++) {
        shuffle(ord.begin(), ord.end(), rng);
        uint32_t V1 = 0, V2 = 0; bool ok = true;
        for (int u : ord) {
            if (is_acyclic(D, V2 | (1u << u))) V2 |= (1u << u);
            else if (is_acyclic(D, V1 | (1u << u))) V1 |= (1u << u);
            else { ok = false; break; }
        }
        if (ok) {
            bool moved = true;
            while (moved) {
                moved = false;
                for (int u : ord) if (((V1 >> u) & 1u) && is_acyclic(D, V2 | (1u << u))) { V1 &= ~(1u << u); V2 |= (1u << u); moved = true; }
            }
            return V1;
        }
    }
    return 0;
}

Digraph gen_random_orisf_dplus2(int n, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n;
        for (int u = 0; u < n; u++) {
            int deg = (rng() % 3 == 0) ? 1 : 2;
            vector<int> cands;
            for (int v = 0; v < n; v++) if (v != u && !D.has_arc(v, u)) cands.push_back(v);
            if ((int)cands.size() < deg) { D.n = 0; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int k = 0; k < deg; k++) D.add_arc(u, cands[k]);
        }
        if (D.n == n && D.is_sf()) return D;
    }
}

int main() {
    auto all6 = gen_all_n6_orisc_dplus2();
    int n6_any_cross = 0, n6_any_thm33 = 0, n6_any_raw = 0;
    for (const auto& D : all6) {
        uint32_t allv = (1u << 6) - 1u;
        bool has_cross = false, has_t33 = false, has_raw = false;
        for (uint32_t V1 = 1; V1 < allv; V1++) {
            uint32_t V2 = allv ^ V1;
            if (!is_acyclic(D, V1) || !is_acyclic(D, V2)) continue;
            // check cross-in-covered
            bool cr = true;
            for (int i = 0; i < 6; i++) {
                if ((V1 >> i) & 1u) { if ((D.in[i] & V2) == 0) { cr = false; break; } }
                else { if ((D.in[i] & V1) == 0) { cr = false; break; } }
            }
            if (cr) has_cross = true;
            // check minimal FVS
            bool is_min = true;
            for (int i = 0; i < 6; i++) if (((V1 >> i) & 1u) && is_acyclic(D, V2 | (1u << i))) { is_min = false; break; }
            if (is_min) {
                if (is_sp(D, dag_kernel(D, V1), dag_kernel(D, V2))) has_raw = true;
                auto [Q1, Q2] = thm33_pair(D, V1);
                if (is_sp(D, Q1, Q2)) has_t33 = true;
            }
        }
        if (has_cross) n6_any_cross++;
        if (has_raw) n6_any_raw++;
        if (has_t33) n6_any_thm33++;
    }
    cout << "Exhaustive n=6 OriSC Delta^+<=2 (638 classes):\n";
    cout << "  Exists Cross-In-Covered 2-Dicoloring (Thm 3.2): " << n6_any_cross << "/638 (" << fixed << setprecision(2) << 100.0*n6_any_cross/638 << "%)\n";
    cout << "  Exists Min-FVS (ker(V1), ker(V2)) SP (Thm 3.1): " << n6_any_raw << "/638 (" << 100.0*n6_any_raw/638 << "%)\n";
    cout << "  Exists Min-FVS Thm 3.3 (K1 U ker(W), K2) SP:    " << n6_any_thm33 << "/638 (" << 100.0*n6_any_thm33/638 << "%)\n";

    mt19937 rng(20261205);
    int total = 0, one_t33 = 0, best20_t33 = 0;
    for (int n = 6; n <= 12; n++) {
        for (int t = 0; t < 300; t++) {
            Digraph D = gen_random_orisf_dplus2(n, rng);
            total++;
            uint32_t V1 = find_min_fvs(D, rng);
            auto [Q1, Q2] = thm33_pair(D, V1);
            bool ok = is_sp(D, Q1, Q2);
            if (ok) one_t33++;
            for (int k = 0; k < 19 && !ok; k++) {
                uint32_t V1k = find_min_fvs(D, rng);
                auto [A1, A2] = thm33_pair(D, V1k);
                if (is_sp(D, A1, A2)) ok = true;
            }
            if (ok) best20_t33++;
        }
    }
    cout << "\nRandom OriSF Delta^+<=2 (n=6..12, N=" << total << "):\n";
    cout << "  Thm 3.3 (1 random Min-FVS):     " << one_t33 << "/" << total << " (" << 100.0*one_t33/total << "%)\n";
    cout << "  Thm 3.3 (best of 20 Min-FVSes): " << best20_t33 << "/" << total << " (" << 100.0*best20_t33/total << "%)\n";
    return 0;
}
