#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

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
    bool strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, front = 1u;
            while (front) {
                uint32_t nxt = 0, m = front;
                while (m) { int u = __builtin_ctz(m); m &= m - 1; nxt |= adj[u]; }
                front = nxt & ~vis; vis |= front;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
    bool alpha_le_2() const {
        uint32_t full = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) {
            uint32_t non_i = full & ~((1u << i) | out[i] | in[i]);
            non_i &= ~((1u << (i + 1)) - 1u);
            uint32_t mj = non_i;
            while (mj) {
                int j = __builtin_ctz(mj); mj &= mj - 1;
                uint32_t non_ij = non_i & ~((1u << j) | out[j] | in[j]);
                non_ij &= ~((1u << (j + 1)) - 1u);
                if (non_ij) return false;
            }
        }
        return true;
    }
};

struct A2Info {
    vector<uint32_t> cov2, qks;
    int n1 = 0;
};

A2Info analyze_a2(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    A2Info info;
    info.cov2.assign(n, 0);
    for (int u = 0; u < n; ++u) {
        uint32_t c = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; c |= D.out[v]; }
        info.cov2[u] = c;
    }
    for (int u = 0; u < n; ++u) {
        if (info.cov2[u] == full) { info.qks.push_back(1u << u); info.n1++; }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                if ((info.cov2[u] | info.cov2[v]) == full)
                    info.qks.push_back((1u << u) | (1u << v));
            }
        }
    }
    return info;
}

int main() {
    mt19937 rng(20261204);
    uniform_real_distribution<double> U(0.0, 1.0);

    int total_sok0 = 0;
    int total_B_nonempty = 0;
    int c1_fail = 0; // B(I*) has NO vertex b belonging to a QK with cov >= W/2
    int c2_fail = 0; // v* does NOT belong to ANY QK with cov >= W/2
    int c12_both_fail = 0; // NEITHER v* NOR any b in B(I*) belongs to a QK with cov >= W/2
    int c_vstar_no_qk = 0; // v* belongs to NO QK at all!
    int c_B_no_qk = 0; // NO b in B(I*) belongs to ANY QK!
    int c_kingB_fail = 0; // max-Phi vertex b* in B(I*) fails to be in a QK >= W/2

    Digraph ex_c12;
    vector<int> ex_w;
    int ex_vstar = -1;
    uint32_t ex_B = 0;

    for (int n : {8, 9, 10, 12}) {
        for (int r = 0; r < 60; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.78) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            if (!D.strongly_connected() || !D.alpha_le_2()) continue;
            auto info = analyze_a2(D);
            // Walk toward S_ok = empty
            for (int s = 0; s < 300; ++s) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) v = (v + 1) % n;
                if (cand.has_arc(u, v)) { cand.del_arc(u, v); if (U(rng) < 0.5) cand.add_arc(v, u); }
                else { if (cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                if (!cand.strongly_connected() || !cand.alpha_le_2()) continue;
                auto cinfo = analyze_a2(cand);
                if (cinfo.n1 <= info.n1) { D = cand; info = cinfo; }
                if (info.n1 == 0) break;
            }
            if (info.n1 != 0) continue;
            total_sok0++;

            uint32_t full = (1u << n) - 1u;
            // Test 40 random weight vectors (including sparse/adversarial)
            for (int wt = 0; wt < 40; ++wt) {
                vector<int> w(n, 0);
                int W = 0;
                for (int i = 0; i < n; ++i) {
                    w[i] = (wt < 20) ? (1 + rng() % 20) : ((rng() % 3 == 0) ? 0 : (1 + rng() % 50));
                    W += w[i];
                }
                if (W == 0) { w[0] = 1; W = 1; }

                // Compute Phi(v) = 2*w(N^+[v]) + w(M(v)) (scaled by 2)
                int vstar = 0;
                int best_phi2 = -1;
                for (int v = 0; v < n; ++v) {
                    uint32_t np = (1u << v) | D.out[v];
                    uint32_t Mv = full & ~(np | D.in[v]);
                    int wnp = 0, wM = 0;
                    for (int i = 0; i < n; ++i) {
                        if ((np >> i) & 1u) wnp += w[i];
                        if ((Mv >> i) & 1u) wM += w[i];
                    }
                    int phi2 = 2 * wnp + wM;
                    if (phi2 > best_phi2) { best_phi2 = phi2; vstar = v; }
                }
                uint32_t np_v = (1u << vstar) | D.out[vstar];
                uint32_t Mv = full & ~(np_v | D.in[vstar]);
                // Lex weighted king of Mv
                int k = -1;
                pair<int,int> best_k = {-1, -1};
                uint32_t m = Mv;
                while (m) {
                    int u = __builtin_ctz(m); m &= m - 1;
                    uint32_t np_u = ((1u << u) | D.out[u]) & Mv;
                    int wu = 0;
                    uint32_t t = np_u;
                    while (t) { int x = __builtin_ctz(t); t &= t - 1; wu += w[x]; }
                    pair<int,int> sc = {wu, __builtin_popcount(np_u)};
                    if (sc > best_k) { best_k = sc; k = u; }
                }
                uint32_t cov_I = info.cov2[vstar] | (k >= 0 ? info.cov2[k] : 0u);
                uint32_t B = full & ~cov_I;
                if (B == 0) continue;
                total_B_nonempty++;

                // Check C1, C2, C12
                bool v_ok = false, v_any = false;
                bool B_ok = false, B_any = false;
                // Also check best-Phi vertex b* in B
                int bstar = -1, bstar_phi2 = -1;
                uint32_t mb = B;
                while (mb) {
                    int b = __builtin_ctz(mb); mb &= mb - 1;
                    uint32_t np = (1u << b) | D.out[b];
                    uint32_t Mb = full & ~(np | D.in[b]);
                    int wnp = 0, wM = 0;
                    for (int i = 0; i < n; ++i) {
                        if ((np >> i) & 1u) wnp += w[i];
                        if ((Mb >> i) & 1u) wM += w[i];
                    }
                    if (2 * wnp + wM > bstar_phi2) { bstar_phi2 = 2 * wnp + wM; bstar = b; }
                }
                bool bstar_ok = false;

                for (uint32_t q : info.qks) {
                    uint32_t cov1 = q;
                    uint32_t mq = q;
                    while (mq) { int u = __builtin_ctz(mq); mq &= mq - 1; cov1 |= D.out[u]; }
                    int wcov = 0;
                    uint32_t mc = cov1;
                    while (mc) { int x = __builtin_ctz(mc); mc &= mc - 1; wcov += w[x]; }
                    bool heavy = (2 * wcov >= W);
                    if ((q >> vstar) & 1u) { v_any = true; if (heavy) v_ok = true; }
                    if (q & B) { B_any = true; if (heavy) B_ok = true; }
                    if (bstar >= 0 && ((q >> bstar) & 1u) && heavy) bstar_ok = true;
                }
                if (!v_any) c_vstar_no_qk++;
                if (!B_any) c_B_no_qk++;
                if (!B_ok) c1_fail++;
                if (!v_ok) c2_fail++;
                if (!bstar_ok) c_kingB_fail++;
                if (!v_ok && !B_ok) {
                    c12_both_fail++;
                    if (c12_both_fail == 1) { ex_c12 = D; ex_w = w; ex_vstar = vstar; ex_B = B; }
                }
            }
        }
    }
    cout << "total_sok0_graphs=" << total_sok0
         << " total_B_nonempty_instances=" << total_B_nonempty << "\n"
         << "  C2 fail (v* not in heavy QK): " << c2_fail << " (v* in NO QK: " << c_vstar_no_qk << ")\n"
         << "  C1 fail (no b in B in heavy QK): " << c1_fail << " (no b in B in ANY QK: " << c_B_no_qk << ")\n"
         << "  bstar (max-Phi in B) fail: " << c_kingB_fail << "\n"
         << "  BOTH C1 & C2 fail: " << c12_both_fail << "\n";
    if (c12_both_fail > 0) {
        cout << "Example where BOTH C1 & C2 fail: n=" << ex_c12.n << " vstar=" << ex_vstar << " B_mask=" << ex_B << "\n  w=[";
        for (int i = 0; i < ex_c12.n; ++i) cout << (i ? "," : "") << ex_w[i];
        cout << "]\n  arcs=[";
        bool first = true;
        for (int u = 0; u < ex_c12.n; ++u)
            for (int v = 0; v < ex_c12.n; ++v)
                if (ex_c12.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n";
    }
    return 0;
}
