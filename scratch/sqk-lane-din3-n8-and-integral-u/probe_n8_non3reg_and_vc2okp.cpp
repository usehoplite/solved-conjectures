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
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

bool is_sc(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt; q |= nxt;
        }
        return vis == full;
    };
    return reach(D.out) && reach(D.in);
}

bool is_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

bool find_2acyclic(const Digraph& D, uint32_t mask, uint32_t& a1, uint32_t& a2) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts.push_back(i);
    int k = verts.size();
    if (k == 0) { a1 = a2 = 0; return true; }
    uint32_t half = 1u << (k - 1);
    for (uint32_t s = 0; s < half; ++s) {
        uint32_t p1 = (1u << verts[0]);
        for (int i = 1; i < k; ++i) if ((s >> (i - 1)) & 1u) p1 |= (1u << verts[i]);
        uint32_t p2 = mask & ~p1;
        if (is_acyclic(D, p1) && is_acyclic(D, p2)) { a1 = p1; a2 = p2; return true; }
    }
    return false;
}

uint32_t ok_acyclic(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.in[v] & rem) == 0) {
                K |= (1u << v);
                rem &= ~((1u << v) | D.out[v]);
                break;
            }
        }
    }
    return K;
}

uint32_t Nplus_open(const Digraph& D, uint32_t S) {
    uint32_t res = 0, m = S;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= D.out[u]; }
    return res;
}
uint32_t Nplus_closed(const Digraph& D, uint32_t S) { return S | Nplus_open(D, S); }

pair<uint32_t, uint32_t> lane129_thm2(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t A3) {
    uint32_t X = A2 & ~Nplus_open(D, A1);
    uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
    uint32_t U = tA1 & ~Nplus_open(D, tA2);
    uint32_t W1 = 0;
    for (int r = 0; r < D.n; ++r)
        if (((A3 >> r) & 1u) && (D.in[r] & (U | tA2)) == 0) W1 |= (1u << r);
    uint32_t R1 = ok_acyclic(D, W1);
    uint32_t KUstar = ok_acyclic(D, U & ~Nplus_open(D, R1));
    uint32_t K2star = ok_acyclic(D, tA2 & ~(Nplus_open(D, R1) | Nplus_open(D, KUstar)));
    uint32_t Q1star = R1 | KUstar | K2star;

    uint32_t B1 = tA1 & ~KUstar;
    uint32_t Y0 = tA2 & ~Nplus_open(D, B1);
    uint32_t W2 = 0;
    for (int r = 0; r < D.n; ++r)
        if ((((A3 & ~R1) >> r) & 1u) && (D.in[r] & (Y0 | B1)) == 0) W2 |= (1u << r);
    uint32_t R2 = ok_acyclic(D, W2);
    uint32_t KY0 = ok_acyclic(D, Y0 & ~Nplus_open(D, R2));
    uint32_t KB1 = ok_acyclic(D, B1 & ~(Nplus_open(D, R2) | Nplus_open(D, KY0)));
    uint32_t Q2star = R2 | KY0 | KB1;
    return {Q1star, Q2star};
}

// Check uniform average mu_bar = (1/n) sum_r (1/2 Q1^(r) + 1/2 Q2^(r)) on vertex-critical 2-acyclic digraph D
bool test_mu_bar(const Digraph& D, int& min_cov_num, int& denom) {
    int n = D.n;
    uint32_t full = (1u << n) - 1;
    vector<int> cov_cnt(n, 0);
    for (int r = 0; r < n; ++r) {
        uint32_t a1, a2;
        if (!find_2acyclic(D, full & ~(1u << r), a1, a2)) return false;
        auto [q1, q2] = lane129_thm2(D, a1, a2, 1u << r);
        uint32_t c1 = Nplus_closed(D, q1), c2 = Nplus_closed(D, q2);
        for (int v = 0; v < n; ++v) {
            if ((c1 >> v) & 1u) cov_cnt[v]++;
            if ((c2 >> v) & 1u) cov_cnt[v]++;
        }
    }
    min_cov_num = *min_element(cov_cnt.begin(), cov_cnt.end());
    denom = 2 * n;
    return min_cov_num >= n; // >= 1/2
}

int main() {
    mt19937 rng(12345);
    // 1. Search specifically for non-2-acyclic oriented SC Delta^-<=3 on n=8 with delta^-,delta^+>=2 and NOT 3-regular!
    int found_non3reg = 0, found_3reg = 0, mubar_fail = 0, total_checked = 0;
    for (int iter = 0; iter < 300000; ++iter) {
        Digraph D(8);
        // Generate random oriented with indeg in {2,3} (some 2s, or all 3s with varying outdeg)
        bool ok = true;
        int target_arcs = (iter % 3 == 0 ? 24 : (iter % 3 == 1 ? 23 : 22));
        vector<int> indeg(8, 3);
        for (int k = 0; k < 24 - target_arcs; ++k) indeg[k] = 2;
        for (int v = 0; v < 8 && ok; ++v) {
            vector<int> cands;
            for (int u = 0; u < 8; ++u)
                if (u != v && !D.has_arc(v, u)) cands.push_back(u);
            if ((int)cands.size() < indeg[v]) { ok = false; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int i = 0; i < indeg[v]; ++i) D.add_arc(cands[i], v);
        }
        if (!ok) continue;
        bool deg_ok = true;
        int min_dp = 10, max_dp = 0, min_dm = 10;
        for (int v = 0; v < 8; ++v) {
            int dp = __builtin_popcount(D.out[v]);
            int dm = __builtin_popcount(D.in[v]);
            min_dp = min(min_dp, dp); max_dp = max(max_dp, dp); min_dm = min(min_dm, dm);
        }
        if (min_dp < 2 || min_dm < 2) continue;
        if (!is_sc(D)) continue;
        total_checked++;
        uint32_t a1, a2;
        if (find_2acyclic(D, (1u << 8) - 1, a1, a2)) continue;
        bool is3reg = (min_dp == 3 && max_dp == 3 && min_dm == 3);
        if (is3reg) found_3reg++;
        else {
            found_non3reg++;
            if (found_non3reg <= 3) {
                cout << "FOUND non-3-reg non-2-acyclic n=8 (min_d-=" << min_dm
                     << " min_d+=" << min_dp << " max_d+=" << max_dp << " |A|=" << target_arcs << ")\n";
            }
        }
        int mc, den;
        if (!test_mu_bar(D, mc, den)) {
            mubar_fail++;
            cout << "  mu_bar FAIL: " << mc << "/" << den << "\n";
        }
    }
    cout << "n=8 delta^-,delta^+>=2 scanned=" << total_checked
         << " non2ac_3reg=" << found_3reg
         << " non2ac_non3reg=" << found_non3reg
         << " mu_bar_fail=" << mubar_fail << "\n";

    // 2. Also test mu_bar on P7, Circ(9,{1,4,6}), and random oriented tournaments on n=7,8,9!
    auto make_circ = [](int n, vector<int> steps) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) for (int s : steps) D.add_arc(i, (i + s) % n);
        return D;
    };
    int mc, den;
    bool ok_p7 = test_mu_bar(make_circ(7, {1, 2, 4}), mc, den);
    cout << "P7 mu_bar: ok=" << ok_p7 << " min=" << mc << "/" << den << "\n";
    bool ok_c9 = test_mu_bar(make_circ(9, {1, 4, 6}), mc, den);
    cout << "Circ(9,{1,4,6}) mu_bar: ok=" << ok_c9 << " min=" << mc << "/" << den << "\n";

    // 3. Test mu_bar on 2000 random vertex-critical 2-acyclic digraphs (with arbitrary degrees & digons, n=7,8)!
    int vc_cnt = 0, vc_mubar_fail = 0;
    for (int iter = 0; iter < 10000 && vc_cnt < 500; ++iter) {
        int n = (iter % 2 == 0 ? 7 : 8);
        Digraph D(n);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                int r = rng() % 10;
                if (r < 4) D.add_arc(u, v);
                else if (r < 8) D.add_arc(v, u);
                else if (r == 8) { D.add_arc(u, v); D.add_arc(v, u); } // digon!
            }
        bool ok = true;
        for (int v = 0; v < n; ++v) if (__builtin_popcount(D.in[v]) < 2) { ok = false; break; }
        if (!ok) continue;
        uint32_t full = (1u << n) - 1, a1, a2;
        if (find_2acyclic(D, full, a1, a2)) continue;
        bool all_minus1 = true;
        for (int r = 0; r < n; ++r)
            if (!find_2acyclic(D, full & ~(1u << r), a1, a2)) { all_minus1 = false; break; }
        if (!all_minus1) continue;
        vc_cnt++;
        if (!test_mu_bar(D, mc, den)) {
            vc_mubar_fail++;
            if (vc_mubar_fail <= 3) cout << "  VC-2acyc (digons) mu_bar FAIL at n=" << n << ": " << mc << "/" << den << "\n";
        }
    }
    cout << "Random VC-2acyc (with digons, n=7,8): tested=" << vc_cnt << " mu_bar_fail=" << vc_mubar_fail << "\n";
    return 0;
}
