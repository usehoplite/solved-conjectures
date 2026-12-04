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

struct EvalB {
    bool B_nonempty = false;
    int vstar = -1, k = -1, bstar = -1;
    uint32_t B = 0;
    double best_B_cov = 1.0; // max over QK intersecting B of w(N^+[Q])/W
    double best_bstar_cov = 1.0;
    double best_all_cov = 1.0;
    double bstar_phi_ratio = 1.0;
    bool Ibstar_is_qk = false;
};

EvalB eval_instance(const Digraph& D, const A2Info& info, const vector<int>& w) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    int W = 0;
    for (int x : w) W += x;
    EvalB res;
    if (W == 0) return res;

    auto phi2 = [&](int v) {
        uint32_t np = (1u << v) | D.out[v];
        uint32_t Mv = full & ~(np | D.in[v]);
        int wnp = 0, wM = 0;
        for (int i = 0; i < n; ++i) {
            if ((np >> i) & 1u) wnp += w[i];
            if ((Mv >> i) & 1u) wM += w[i];
        }
        return 2 * wnp + wM;
    };
    auto king_of_M = [&](int v) {
        uint32_t np = (1u << v) | D.out[v];
        uint32_t Mv = full & ~(np | D.in[v]);
        int best_u = -1;
        pair<int,int> best_sc = {-1, -1};
        uint32_t m = Mv;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            uint32_t np_u = ((1u << u) | D.out[u]) & Mv;
            int wu = 0;
            uint32_t t = np_u;
            while (t) { int x = __builtin_ctz(t); t &= t - 1; wu += w[x]; }
            pair<int,int> sc = {wu, __builtin_popcount(np_u)};
            if (sc > best_sc) { best_sc = sc; best_u = u; }
        }
        return best_u;
    };

    int vstar = 0, best_p = -1;
    for (int v = 0; v < n; ++v) {
        int p = phi2(v);
        if (p > best_p) { best_p = p; vstar = v; }
    }
    int k = king_of_M(vstar);
    uint32_t cov_I = info.cov2[vstar] | (k >= 0 ? info.cov2[k] : 0u);
    uint32_t B = full & ~cov_I;
    res.vstar = vstar; res.k = k; res.B = B;
    if (B == 0) return res;
    res.B_nonempty = true;

    int bstar = -1, best_bp = -1;
    uint32_t mb = B;
    while (mb) {
        int b = __builtin_ctz(mb); mb &= mb - 1;
        int p = phi2(b);
        if (p > best_bp) { best_bp = p; bstar = b; }
    }
    res.bstar = bstar;
    res.bstar_phi_ratio = (double)best_bp / (2.0 * W);
    int kb = king_of_M(bstar);
    uint32_t cov_Ib = info.cov2[bstar] | (kb >= 0 ? info.cov2[kb] : 0u);
    res.Ibstar_is_qk = (cov_Ib == full);

    res.best_B_cov = 0.0;
    res.best_bstar_cov = 0.0;
    res.best_all_cov = 0.0;
    for (uint32_t q : info.qks) {
        uint32_t cov1 = q, mq = q;
        while (mq) { int u = __builtin_ctz(mq); mq &= mq - 1; cov1 |= D.out[u]; }
        int wc = 0;
        uint32_t mc = cov1;
        while (mc) { int x = __builtin_ctz(mc); mc &= mc - 1; wc += w[x]; }
        double r = (double)wc / W;
        res.best_all_cov = max(res.best_all_cov, r);
        if (q & B) res.best_B_cov = max(res.best_B_cov, r);
        if ((q >> bstar) & 1u) res.best_bstar_cov = max(res.best_bstar_cov, r);
    }
    return res;
}

int main() {
    mt19937 rng(987654);
    uniform_real_distribution<double> U(0.0, 1.0);

    int B_cnt = 0, C1_fail = 0, bstar_fail = 0, bstar_phi_lt_half = 0, Ibstar_nonqk = 0;
    double min_B_cov = 1.0, min_bstar_cov = 1.0, min_bstar_phi = 1.0;
    Digraph ex_D; vector<int> ex_w; EvalB ex_E;

    for (int n : {7, 8, 9, 10, 12}) {
        for (int oriented : {1, 0}) {
            for (int r = 0; r < 60; ++r) {
                Digraph D(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (U(rng) < 0.78) {
                            if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                            if (!oriented && U(rng) < 0.15) { D.add_arc(u, v); D.add_arc(v, u); }
                        }
                if (!D.strongly_connected() || !D.alpha_le_2()) continue;
                auto info = analyze_a2(D);
                // SA jointly on graph + weights to minimize best_B_cov while keeping B != empty!
                vector<int> w(n);
                for (int i = 0; i < n; ++i) w[i] = 1 + rng() % 20;
                auto cur = eval_instance(D, info, w);
                auto score_fn = [](const EvalB& e, int n1) {
                    if (!e.B_nonempty) return 2.0 + 0.1 * n1;
                    return e.best_B_cov + 0.02 * n1;
                };
                double cur_sc = score_fn(cur, info.n1);

                for (int s = 0; s < 500; ++s) {
                    double temp = 0.08 * pow(0.02, (double)s / 500.0);
                    if (U(rng) < 0.5) {
                        // Mutate weight
                        vector<int> nw = w;
                        int idx = rng() % n;
                        int delta = (int)(rng() % 21) - 10;
                        nw[idx] = max(0, nw[idx] + delta);
                        int sumw = 0; for (int x : nw) sumw += x;
                        if (sumw == 0) continue;
                        auto ce = eval_instance(D, info, nw);
                        double csc = score_fn(ce, info.n1);
                        if (csc <= cur_sc || U(rng) < exp((cur_sc - csc) / temp)) {
                            w = nw; cur = ce; cur_sc = csc;
                        }
                    } else {
                        // Mutate graph
                        Digraph cand = D;
                        int u = rng() % n, v = rng() % n;
                        if (u == v) v = (v + 1) % n;
                        if (cand.has_arc(u, v)) { cand.del_arc(u, v); if (oriented && U(rng) < 0.5) cand.add_arc(v, u); }
                        else { if (oriented && cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                        if (!cand.strongly_connected() || !cand.alpha_le_2()) continue;
                        auto cinfo = analyze_a2(cand);
                        auto ce = eval_instance(cand, cinfo, w);
                        double csc = score_fn(ce, cinfo.n1);
                        if (csc <= cur_sc || U(rng) < exp((cur_sc - csc) / temp)) {
                            D = cand; info = cinfo; cur = ce; cur_sc = csc;
                        }
                    }
                    if (cur.B_nonempty) {
                        B_cnt++;
                        if (cur.best_B_cov < 0.5 - 1e-9) {
                            C1_fail++;
                            if (cur.best_B_cov < min_B_cov) {
                                min_B_cov = cur.best_B_cov; ex_D = D; ex_w = w; ex_E = cur;
                            }
                        } else if (cur.best_B_cov < min_B_cov) {
                            min_B_cov = cur.best_B_cov; ex_D = D; ex_w = w; ex_E = cur;
                        }
                        if (cur.best_bstar_cov < 0.5 - 1e-9) bstar_fail++;
                        if (cur.best_bstar_cov < min_bstar_cov) min_bstar_cov = cur.best_bstar_cov;
                        if (cur.bstar_phi_ratio < 0.5 - 1e-9) bstar_phi_lt_half++;
                        if (cur.bstar_phi_ratio < min_bstar_phi) min_bstar_phi = cur.bstar_phi_ratio;
                        if (!cur.Ibstar_is_qk) Ibstar_nonqk++;
                    }
                }
            }
        }
    }
    cout << "B_nonempty_evals=" << B_cnt << "\n"
         << "  C1_fail (best_B_cov < 0.5): " << C1_fail << "  min_B_cov=" << fixed << setprecision(5) << min_B_cov << "\n"
         << "  bstar_fail (best_bstar_cov < 0.5): " << bstar_fail << "  min_bstar_cov=" << min_bstar_cov << "\n"
         << "  bstar_phi < 0.5: " << bstar_phi_lt_half << "  min_bstar_phi=" << min_bstar_phi << "\n"
         << "  Ibstar_nonqk: " << Ibstar_nonqk << "\n";
    if (ex_D.n > 0) {
        cout << "Worst B_cov example: n=" << ex_D.n << " vstar=" << ex_E.vstar << " k=" << ex_E.k
             << " bstar=" << ex_E.bstar << " B_mask=" << ex_E.B
             << " best_B_cov=" << ex_E.best_B_cov << " best_all_cov=" << ex_E.best_all_cov << "\n  w=[";
        for (int i = 0; i < ex_D.n; ++i) cout << (i ? "," : "") << ex_w[i];
        cout << "]\n  arcs=[";
        bool first = true;
        for (int u = 0; u < ex_D.n; ++u)
            for (int v = 0; v < ex_D.n; ++v)
                if (ex_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n";
    }
    return 0;
}
