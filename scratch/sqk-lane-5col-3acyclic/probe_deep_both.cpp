#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[24], in[24];
    int col[24];
    uint32_t full;
    Digraph(int n_ = 0) : n(n_), full((1u << n_) - 1u) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(col, 0, sizeof(col));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
};

void enum_out_kernels(const Digraph& D, uint32_t mask, vector<uint32_t>& out_ks, int cap = 2000) {
    out_ks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)out_ks.size() >= cap) return;
        if (idx == k) {
            if ((D.closed_out(cur) & mask) == mask) out_ks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

void enum_sub_qks(const Digraph& D, uint32_t mask, vector<uint32_t>& qks, int cap = 5000) {
    qks.clear();
    vector<int> verts;
    for (int i = 0; i < D.n; i++) if ((mask >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
        if ((int)qks.size() >= cap) return;
        if (idx == k) {
            uint32_t n1 = D.closed_out(cur) & mask;
            uint32_t n2 = D.closed_out(n1) & mask;
            if (n2 == mask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        self(self, idx + 1, cur, forbid);
        if (!((forbid >> v) & 1u))
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
    };
    dfs(dfs, 0, 0, 0);
}

void build_opt_thm23_5col(const Digraph& D, vector<uint32_t>& fam) {
    fam.clear();
    uint32_t C[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < D.n; i++) C[D.col[i]] |= (1u << i);
    for (int i = 0; i < 5; i++) {
        for (int j = i + 1; j < 5; j++) {
            uint32_t A = C[i] | C[j];
            uint32_t W = D.full & ~D.closed_out(A);
            vector<uint32_t> qws;
            enum_sub_qks(D, W, qws, 2000);
            for (uint32_t qw : qws) {
                uint32_t remA = A & ~D.closed_out(qw);
                vector<uint32_t> ks;
                enum_out_kernels(D, remA, ks, 500);
                for (uint32_t k : ks) fam.push_back(qw | k);
            }
        }
    }
    sort(fam.begin(), fam.end());
    fam.erase(unique(fam.begin(), fam.end()), fam.end());
}

pair<double, vector<double>> maxmin_fsqk(int n, uint32_t supp, const vector<uint32_t>& fam, int iters = 300) {
    vector<int> vs;
    for (int i = 0; i < n; i++) if ((supp >> i) & 1u) vs.push_back(i);
    int k = (int)vs.size();
    if (k == 0) return {0.0, {}};
    vector<double> w(n, 0.0);
    for (int v : vs) w[v] = 1.0 / k;
    vector<double> best_w = w;
    double best_val = 0.0;
    for (int t = 1; t <= iters; t++) {
        double mn = 2.0;
        int best_j = 0;
        for (int j = 0; j < (int)fam.size(); j++) {
            double s = 0.0;
            uint32_t m = fam[j] & supp;
            while (m) { int v = __builtin_ctz(m); s += w[v]; m &= m - 1; }
            if (s < mn) { mn = s; best_j = j; }
        }
        if (mn > best_val) { best_val = mn; best_w = w; }
        double eta = 2.0 / sqrt((double)t);
        uint32_t m = fam[best_j] & supp;
        double sum_w = 0.0;
        for (int v : vs) {
            if ((m >> v) & 1u) w[v] *= exp(eta);
            sum_w += w[v];
        }
        for (int v : vs) w[v] /= sum_w;
    }
    return {best_val, best_w};
}

double minimax_wlqk(const Digraph& D, const vector<uint32_t>& fam, int iters = 300) {
    vector<uint32_t> covs;
    for (uint32_t q : fam) covs.push_back(D.closed_out(q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());
    int n = D.n;
    vector<double> w(n, 1.0 / n);
    double best_val = 1.0;
    for (int t = 1; t <= iters; t++) {
        double mx = -1.0;
        int best_j = 0;
        for (int j = 0; j < (int)covs.size(); j++) {
            double s = 0.0;
            uint32_t m = covs[j];
            while (m) { int v = __builtin_ctz(m); s += w[v]; m &= m - 1; }
            if (s > mx) { mx = s; best_j = j; }
        }
        if (mx < best_val) best_val = mx;
        double eta = 2.0 / sqrt((double)t);
        uint32_t m = covs[best_j];
        double sum_w = 0.0;
        for (int i = 0; i < n; i++) {
            if ((m >> i) & 1u) w[i] *= exp(-eta);
            sum_w += w[i];
        }
        for (int i = 0; i < n; i++) w[i] /= sum_w;
    }
    return best_val;
}

int main() {
    mt19937 rng(777);

    // 1. SA attacking Optimal-Thm-2.3 Family on 5-colorable sf digraphs for:
    //    (a) gen_FSQK > 1/2
    //    (b) WLQK < 1/2
    //    (c) no disjoint pair in fam
    cout << "=== SA attacking 5-col Optimal-Thm-2.3 Family ===\n";
    for (int obj : {0, 1, 2}) { // 0=max gen_FSQK, 1=min WLQK, 2=min disj pairs
        for (int n : {10, 12}) {
            double best_metric = (obj == 0 ? 0.0 : (obj == 1 ? 1.0 : 1e9));
            Digraph best_D(n);
            for (int trial = 0; trial < 25; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = i % 5;
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                    }
                for (int v = 0; v < n; v++) if (D.in[v] == 0) {
                    int u = rng() % n; while (D.col[u] == D.col[v]) u = rng() % n;
                    D.add_arc(u, v);
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.source_free()) return (obj == 0 ? -1.0 : 1e9);
                    vector<uint32_t> fam;
                    build_opt_thm23_5col(G, fam);
                    if (fam.empty()) return (obj == 0 ? 1.0 : 0.0);
                    if (obj == 0) return maxmin_fsqk(n, G.full, fam, 200).first;
                    if (obj == 1) return minimax_wlqk(G, fam, 200);
                    int disj = 0;
                    for (int i = 0; i < (int)fam.size(); i++)
                        for (int j = i + 1; j < (int)fam.size(); j++)
                            if ((fam[i] & fam[j]) == 0) disj++;
                    return (double)disj + 0.001 * fam.size();
                };
                double cur = eval(D);
                for (int s = 0; s < 400; s++) {
                    Digraph cand = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || cand.col[u] == cand.col[v]) continue;
                    int op = rng() % 3;
                    cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                    cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                    if (op == 0) cand.add_arc(u, v);
                    else if (op == 1) cand.add_arc(v, u);
                    double nv = eval(cand);
                    if (obj == 0 && nv < 0) continue;
                    if (obj != 0 && nv > 1e8) continue;
                    bool accept = false;
                    if (obj == 0) {
                        double temp = 0.05 * (1.0 - (double)s / 400.0) + 0.002;
                        if (nv >= cur || exp((nv - cur) / temp) > (double)rng() / rng.max()) accept = true;
                    } else if (obj == 1) {
                        double temp = 0.05 * (1.0 - (double)s / 400.0) + 0.002;
                        if (nv <= cur || exp((cur - nv) / temp) > (double)rng() / rng.max()) accept = true;
                    } else {
                        double temp = 2.0 * (1.0 - (double)s / 400.0) + 0.05;
                        if (nv <= cur || exp((cur - nv) / temp) > (double)rng() / rng.max()) accept = true;
                    }
                    if (accept) {
                        D = cand; cur = nv;
                        if ((obj == 0 && cur > best_metric) || (obj != 0 && cur < best_metric)) {
                            best_metric = cur;
                            best_D = D;
                        }
                    }
                }
            }
            const char* names[3] = {"max_gen_FSQK", "min_WLQK", "min_disj_pairs"};
            cout << "obj=" << names[obj] << " n=" << n << " best=" << fixed << setprecision(4) << best_metric << "\n" << flush;
            if ((obj == 0 && best_metric > 0.505) || (obj == 1 && best_metric < 0.495) || (obj == 2 && best_metric < 1.0)) {
                cout << "  WITNESS arcs:";
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if ((best_D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                cout << "\n";
            }
        }
    }
    return 0;
}
