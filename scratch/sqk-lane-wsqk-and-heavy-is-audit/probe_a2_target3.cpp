#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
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

bool heavy_is_survives(const Digraph& D, const vector<int>& w) {
    int n = D.n;
    for (int u = 0; u < n; ++u) {
        int wn = 0; uint32_t m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; wn += w[v]; }
        if (wn <= w[u]) return false;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u)) {
                uint32_t out_uv = D.out[u] | D.out[v];
                int wn = 0; uint32_t m = out_uv;
                while (m) { int x = __builtin_ctz(m); m &= m - 1; wn += w[x]; }
                if (wn <= w[u] + w[v]) return false;
            }
        }
    }
    return true;
}

struct T3Eval {
    bool his = false;
    bool sok0 = false;
    bool B_nonempty = false;
    double max_phi_qk = 1.0; // max over v (with M_QK(v)!=empty or v in S_ok) of Phi_QK(v)/W
    double best_B_cov = 1.0; // max over QK intersecting B(I*) of w(N^+[Q])/W
    double best_all_cov = 1.0;
};

T3Eval eval_t3(const Digraph& D, const vector<int>& w) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    int W = 0; for (int x : w) W += x;
    T3Eval res;
    if (W == 0) return res;
    res.his = heavy_is_survives(D, w);

    vector<uint32_t> cov2(n, 0);
    for (int u = 0; u < n; ++u) {
        uint32_t c = (1u << u) | D.out[u], m = D.out[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; c |= D.out[v]; }
        cov2[u] = c;
    }
    vector<uint32_t> qks;
    vector<uint32_t> mqk(n, 0);
    int n1 = 0;
    for (int u = 0; u < n; ++u) {
        if (cov2[u] == full) { qks.push_back(1u << u); n1++; }
    }
    res.sok0 = (n1 == 0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (!D.has_arc(u, v) && !D.has_arc(v, u) && (cov2[u] | cov2[v]) == full) {
                qks.push_back((1u << u) | (1u << v));
                mqk[u] |= (1u << v);
                mqk[v] |= (1u << u);
            }
        }
    }

    // Compute max_phi_qk
    res.max_phi_qk = 0.0;
    for (int v = 0; v < n; ++v) {
        if (cov2[v] != full && mqk[v] == 0) continue;
        uint32_t np = (1u << v) | D.out[v];
        int wnp = 0, wmqk = 0;
        for (int i = 0; i < n; ++i) {
            if ((np >> i) & 1u) wnp += w[i];
            if ((mqk[v] >> i) & 1u) wmqk += w[i];
        }
        double r = (2.0 * wnp + wmqk) / (2.0 * W);
        res.max_phi_qk = max(res.max_phi_qk, r);
    }

    // Compute v*, k(v*), B(I*)
    int vstar = 0, best_p = -1;
    for (int v = 0; v < n; ++v) {
        uint32_t np = (1u << v) | D.out[v];
        uint32_t Mv = full & ~(np | D.in[v]);
        int wnp = 0, wM = 0;
        for (int i = 0; i < n; ++i) {
            if ((np >> i) & 1u) wnp += w[i];
            if ((Mv >> i) & 1u) wM += w[i];
        }
        if (2 * wnp + wM > best_p) { best_p = 2 * wnp + wM; vstar = v; }
    }
    uint32_t np_v = (1u << vstar) | D.out[vstar];
    uint32_t Mv = full & ~(np_v | D.in[vstar]);
    int k = -1; pair<int,int> best_k = {-1, -1};
    uint32_t m = Mv;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        uint32_t np_u = ((1u << u) | D.out[u]) & Mv;
        int wu = 0; uint32_t t = np_u;
        while (t) { int x = __builtin_ctz(t); t &= t - 1; wu += w[x]; }
        pair<int,int> sc = {wu, __builtin_popcount(np_u)};
        if (sc > best_k) { best_k = sc; k = u; }
    }
    uint32_t B = full & ~(cov2[vstar] | (k >= 0 ? cov2[k] : 0u));
    res.B_nonempty = (B != 0);

    res.best_B_cov = 0.0;
    res.best_all_cov = 0.0;
    for (uint32_t q : qks) {
        uint32_t cov1 = q, mq = q;
        while (mq) { int u = __builtin_ctz(mq); mq &= mq - 1; cov1 |= D.out[u]; }
        int wc = 0; uint32_t mc = cov1;
        while (mc) { int x = __builtin_ctz(mc); mc &= mc - 1; wc += w[x]; }
        double ratio = (double)wc / W;
        res.best_all_cov = max(res.best_all_cov, ratio);
        if (q & B) res.best_B_cov = max(res.best_B_cov, ratio);
    }
    return res;
}

int main() {
    mt19937 rng(2026);
    uniform_real_distribution<double> U(0.0, 1.0);

    double min_phi_qk_all = 1.0, min_phi_qk_his = 1.0;
    double min_B_cov_his = 1.0;
    int phi_qk_fail_all = 0, phi_qk_fail_his = 0, B_cov_fail_his = 0;
    int his_evals = 0, his_B_evals = 0;
    Digraph ex_phi_D, ex_B_D;
    vector<int> ex_phi_w, ex_B_w;

    for (int n : {7, 8, 9, 10, 12}) {
        for (int r = 0; r < 50; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.78) {
                        if (U(rng) < 0.5) D.add_arc(u, v); else D.add_arc(v, u);
                    }
            if (!D.strongly_connected() || !D.alpha_le_2()) continue;
            vector<int> w(n);
            for (int i = 0; i < n; ++i) w[i] = 5 + rng() % 20;
            auto cur = eval_t3(D, w);
            auto score_fn = [](const T3Eval& e) {
                double s = e.max_phi_qk;
                if (!e.his) s += 0.5;
                if (!e.sok0) s += 0.1;
                return s;
            };
            double cur_sc = score_fn(cur);

            for (int s = 0; s < 400; ++s) {
                double temp = 0.05 * pow(0.02, (double)s / 400.0);
                if (U(rng) < 0.5) {
                    vector<int> nw = w;
                    int idx = rng() % n;
                    nw[idx] = max(0, nw[idx] + (int)(rng() % 11) - 5);
                    int sw = 0; for (int x : nw) sw += x;
                    if (sw == 0) continue;
                    auto ce = eval_t3(D, nw);
                    double csc = score_fn(ce);
                    if (csc <= cur_sc || U(rng) < exp((cur_sc - csc) / temp)) { w = nw; cur = ce; cur_sc = csc; }
                } else {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) v = (v + 1) % n;
                    if (cand.has_arc(u, v)) { cand.del_arc(u, v); if (U(rng) < 0.5) cand.add_arc(v, u); }
                    else { if (cand.has_arc(v, u)) cand.del_arc(v, u); cand.add_arc(u, v); }
                    if (!cand.strongly_connected() || !cand.alpha_le_2()) continue;
                    auto ce = eval_t3(cand, w);
                    double csc = score_fn(ce);
                    if (csc <= cur_sc || U(rng) < exp((cur_sc - csc) / temp)) { D = cand; cur = ce; cur_sc = csc; }
                }
                if (cur.max_phi_qk < min_phi_qk_all) min_phi_qk_all = cur.max_phi_qk;
                if (cur.max_phi_qk < 0.5 - 1e-9) phi_qk_fail_all++;
                if (cur.his) {
                    his_evals++;
                    if (cur.max_phi_qk < min_phi_qk_his) { min_phi_qk_his = cur.max_phi_qk; ex_phi_D = D; ex_phi_w = w; }
                    if (cur.max_phi_qk < 0.5 - 1e-9) phi_qk_fail_his++;
                    if (cur.B_nonempty) {
                        his_B_evals++;
                        if (cur.best_B_cov < min_B_cov_his) { min_B_cov_his = cur.best_B_cov; ex_B_D = D; ex_B_w = w; }
                        if (cur.best_B_cov < 0.5 - 1e-9) B_cov_fail_his++;
                    }
                }
            }
        }
    }
    cout << "his_evals=" << his_evals << " his_B_evals=" << his_B_evals << "\n"
         << "  max_phi_qk < 0.5 (all): " << phi_qk_fail_all << "  min=" << fixed << setprecision(5) << min_phi_qk_all << "\n"
         << "  max_phi_qk < 0.5 (HIS): " << phi_qk_fail_his << "  min=" << min_phi_qk_his << "\n"
         << "  best_B_cov < 0.5 (HIS): " << B_cov_fail_his << "  min=" << min_B_cov_his << "\n";
    if (phi_qk_fail_his > 0) {
        cout << "HIS max_phi_qk<0.5 witness: n=" << ex_phi_D.n << "\n  w=[";
        for (int i = 0; i < ex_phi_D.n; ++i) cout << (i ? "," : "") << ex_phi_w[i];
        cout << "]\n  arcs=[";
        bool first = true;
        for (int u = 0; u < ex_phi_D.n; ++u)
            for (int v = 0; v < ex_phi_D.n; ++v)
                if (ex_phi_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n";
    }
    if (B_cov_fail_his > 0) {
        cout << "HIS best_B_cov<0.5 witness: n=" << ex_B_D.n << "\n  w=[";
        for (int i = 0; i < ex_B_D.n; ++i) cout << (i ? "," : "") << ex_B_w[i];
        cout << "]\n  arcs=[";
        bool first = true;
        for (int u = 0; u < ex_B_D.n; ++u)
            for (int v = 0; v < ex_B_D.n; ++v)
                if (ex_B_D.has_arc(u, v)) { if (!first) cout << ","; first = false; cout << "(" << u << "," << v << ")"; }
        cout << "]\n";
    }
    return 0;
}
