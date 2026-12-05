#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[32] = {};
    uint32_t in[32] = {};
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
};

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        bool found = false;
        uint32_t t = rem;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            if ((D.out[u] & rem) == 0) { rem &= ~(1u << u); found = true; }
        }
        if (!found) return false;
    }
    return true;
}

uint32_t dag_outward_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0, t = rem;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            if ((D.in[u] & rem) == 0) srcs |= (1u << u);
        }
        assert(srcs != 0);
        K |= srcs;
        uint32_t cov = srcs;
        t = srcs;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; cov |= (D.out[u] & rem); }
        rem &= ~cov;
    }
    return K;
}

struct SPCheck {
    bool disj, is1, is2, cov1, reach1, reach2;
    bool all() const { return disj && is1 && is2 && cov1 && reach1 && reach2; }
};

SPCheck check_sp(const Digraph& D, uint32_t Q1, uint32_t Q2) {
    uint32_t allv = (1u << D.n) - 1u;
    SPCheck r;
    r.disj = ((Q1 & Q2) == 0);
    r.is1 = true; r.is2 = true;
    uint32_t n1 = Q1, n2 = Q2;
    for (int i = 0; i < D.n; i++) {
        if ((Q1 >> i) & 1u) { if (D.out[i] & Q1) r.is1 = false; n1 |= D.out[i]; }
        if ((Q2 >> i) & 1u) { if (D.out[i] & Q2) r.is2 = false; n2 |= D.out[i]; }
    }
    r.cov1 = ((n1 | n2) == allv);
    uint32_t nn1 = n1, nn2 = n2;
    for (int i = 0; i < D.n; i++) {
        if ((n1 >> i) & 1u) nn1 |= D.out[i];
        if ((n2 >> i) & 1u) nn2 |= D.out[i];
    }
    r.reach1 = (nn1 == allv);
    r.reach2 = (nn2 == allv);
    return r;
}

uint32_t find_minimal_acyclic_fvs(const Digraph& D, mt19937& rng) {
    vector<int> ord(D.n);
    iota(ord.begin(), ord.end(), 0);
    for (int trial = 0; trial < 200; trial++) {
        shuffle(ord.begin(), ord.end(), rng);
        uint32_t V1 = 0, V2 = 0;
        bool ok = true;
        for (int u : ord) {
            if (is_acyclic(D, V2 | (1u << u))) V2 |= (1u << u);
            else if (is_acyclic(D, V1 | (1u << u))) V1 |= (1u << u);
            else { ok = false; break; }
        }
        if (ok) {
            bool moved = true;
            while (moved) {
                moved = false;
                for (int u : ord) {
                    if (((V1 >> u) & 1u) && is_acyclic(D, V2 | (1u << u))) {
                        V1 &= ~(1u << u); V2 |= (1u << u); moved = true;
                    }
                }
            }
            return V1;
        }
    }
    return 0;
}

pair<uint32_t, uint32_t> repair_kp(const Digraph& D, uint32_t V1) {
    uint32_t allv = (1u << D.n) - 1u;
    uint32_t V2 = allv ^ V1;
    uint32_t K1 = dag_outward_kernel(D, V1);
    uint32_t N1 = K1;
    for (int i = 0; i < D.n; i++) if ((K1 >> i) & 1u) N1 |= D.out[i];
    uint32_t K2 = dag_outward_kernel(D, V2 & ~N1);
    return {K1, K2};
}

pair<uint32_t, uint32_t> repair_augment_K1(const Digraph& D, uint32_t V1) {
    uint32_t allv = (1u << D.n) - 1u;
    uint32_t V2 = allv ^ V1;
    uint32_t K1 = dag_outward_kernel(D, V1);
    while (true) {
        uint32_t n1 = K1;
        for (int i = 0; i < D.n; i++) if ((K1 >> i) & 1u) n1 |= D.out[i];
        uint32_t nn1 = n1;
        for (int i = 0; i < D.n; i++) if ((n1 >> i) & 1u) nn1 |= D.out[i];
        uint32_t unreached = allv & ~nn1;
        if (unreached == 0) break;
        uint32_t adjK1 = K1;
        for (int i = 0; i < D.n; i++) if ((K1 >> i) & 1u) adjK1 |= (D.out[i] | D.in[i]);
        uint32_t cand = unreached & V2 & ~adjK1;
        if (cand == 0) break;
        int pick = -1;
        uint32_t t = cand;
        while (t) {
            int u = __builtin_ctz(t); t &= t - 1;
            if ((D.in[u] & cand) == 0) { pick = u; break; }
        }
        K1 |= (1u << pick);
    }
    uint32_t N1 = K1;
    for (int i = 0; i < D.n; i++) if ((K1 >> i) & 1u) N1 |= D.out[i];
    uint32_t K2 = dag_outward_kernel(D, V2 & ~N1);
    return {K1, K2};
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
    mt19937 rng(20261205);
    int total = 0, raw_sp = 0, fail_r1 = 0, fail_r2 = 0, fail_both = 0;
    int aug_sp = 0, aug_fail_r1 = 0, aug_fail_r2 = 0, aug_fail_both = 0;
    int best_of_20_aug = 0;
    for (int n = 6; n <= 12; n++) {
        for (int t = 0; t < 300; t++) {
            Digraph D = gen_random_orisf_dplus2(n, rng);
            total++;
            uint32_t V1 = find_minimal_acyclic_fvs(D, rng);
            auto [K1, K2] = repair_kp(D, V1);
            auto c = check_sp(D, K1, K2);
            assert(c.disj && c.is1 && c.is2 && c.cov1);
            if (c.all()) raw_sp++;
            else {
                if (!c.reach1 && !c.reach2) fail_both++;
                else if (!c.reach1) fail_r1++;
                else if (!c.reach2) fail_r2++;
            }
            auto [A1, A2] = repair_augment_K1(D, V1);
            auto ca = check_sp(D, A1, A2);
            assert(ca.disj && ca.is1 && ca.is2 && ca.cov1);
            if (ca.all()) aug_sp++;
            else {
                if (!ca.reach1 && !ca.reach2) aug_fail_both++;
                else if (!ca.reach1) aug_fail_r1++;
                else if (!ca.reach2) aug_fail_r2++;
            }
            bool got = ca.all();
            for (int k = 0; k < 19 && !got; k++) {
                uint32_t V1k = find_minimal_acyclic_fvs(D, rng);
                auto [B1, B2] = repair_augment_K1(D, V1k);
                if (check_sp(D, B1, B2).all()) got = true;
            }
            if (got) best_of_20_aug++;
        }
    }
    cout << "Total random OriSF Delta^+<=2 (n=6..12): " << total << "\n";
    cout << "Raw KP (K1, K2): SP=" << raw_sp << " (" << fixed << setprecision(2) << 100.0*raw_sp/total << "%)"
         << " | fail_r1=" << fail_r1 << " fail_r2=" << fail_r2 << " fail_both=" << fail_both << "\n";
    cout << "Aug-K1 (single FVS): SP=" << aug_sp << " (" << 100.0*aug_sp/total << "%)"
         << " | fail_r1=" << aug_fail_r1 << " fail_r2=" << aug_fail_r2 << " fail_both=" << aug_fail_both << "\n";
    cout << "Aug-K1 (best of 20 FVS): SP=" << best_of_20_aug << " (" << 100.0*best_of_20_aug/total << "%)\n";
    return 0;
}
