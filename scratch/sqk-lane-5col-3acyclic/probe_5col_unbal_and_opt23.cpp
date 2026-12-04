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
    inline void add_arc(int u, int v) {
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t r = S, m = S;
        while (m) { int v = __builtin_ctz(m); r |= out[v]; m &= m - 1; }
        return r;
    }
    void enum_qks(vector<uint32_t>& qks, int cap = 50000) const {
        qks.clear();
        auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbid) -> void {
            if ((int)qks.size() >= cap) return;
            if (idx == n) {
                uint32_t n1 = closed_out(cur);
                uint32_t n2 = closed_out(n1);
                if (n2 == full) qks.push_back(cur);
                return;
            }
            self(self, idx + 1, cur, forbid);
            if (!((forbid >> idx) & 1u)) {
                self(self, idx + 1, cur | (1u << idx), forbid | out[idx] | in[idx] | (1u << idx));
            }
        };
        dfs(dfs, 0, 0, 0);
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
        if (!((forbid >> v) & 1u)) {
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
        }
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
        if (!((forbid >> v) & 1u)) {
            self(self, idx + 1, cur | (1u << v), forbid | D.out[v] | D.in[v] | (1u << v));
        }
    };
    dfs(dfs, 0, 0, 0);
}

// Build Optimal-Thm-2.3 family for 5-colorable D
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

// Compute max_{w in Delta(supp)} min_{Q in fam} w(Q) via MWU (lower bound on val_FSQK)
// Returns (best_val, best_w)
pair<double, vector<double>> maxmin_fsqk(int n, uint32_t supp, const vector<uint32_t>& fam, int iters = 400) {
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
        // Reward vertices in fam[best_j] & supp (since we want to MAXIMIZE min w(Q))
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

// Compute min_{w in Delta(V)} max_{Q in fam} w(N^+[Q]) via MWU
double minimax_wlqk(const Digraph& D, const vector<uint32_t>& fam, int iters = 400) {
    vector<uint32_t> covs;
    covs.reserve(fam.size());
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
    mt19937 rng(999);

    // Part 1: Test Optimal-Thm-2.3 Family on random 5-colorable sf digraphs (oriented & digons)
    cout << "=== Part 1: Optimal-Thm-2.3 Family on 5-Colorable Digraphs ===\n";
    for (int allow_digons : {0, 1}) {
        for (int n : {8, 10, 12}) {
            int fsqk_gen_fail = 0, fsqk_is_fail = 0, wlqk_fail = 0, disj_fail = 0;
            double max_fsqk_gen = 0.0, max_fsqk_is = 0.0, min_wlqk = 1.0;
            int trials = (n <= 10 ? 300 : 120);
            for (int t = 0; t < trials; t++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = (i < 5 ? i : rng() % 5);
                double p = 0.3 + 0.5 * ((double)(rng() % 100) / 100.0);
                for (int u = 0; u < n; u++) {
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        if ((double)(rng() % 1000) / 1000.0 < p) {
                            int dir = rng() % (allow_digons ? 3 : 2);
                            if (dir == 0) D.add_arc(u, v);
                            else if (dir == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        }
                    }
                }
                for (int v = 0; v < n; v++) {
                    if (D.in[v] == 0) {
                        int u = rng() % n;
                        while (D.col[u] == D.col[v]) u = rng() % n;
                        D.add_arc(u, v);
                    }
                }
                vector<uint32_t> fam;
                build_opt_thm23_5col(D, fam);

                // Check disjoint pair in fam
                bool has_disj = false;
                for (int i = 0; i < (int)fam.size() && !has_disj; i++)
                    for (int j = i + 1; j < (int)fam.size(); j++)
                        if ((fam[i] & fam[j]) == 0) { has_disj = true; break; }
                if (!has_disj) disj_fail++;

                // Check general FSQK on fam
                auto [vg, wg] = maxmin_fsqk(n, D.full, fam, 300);
                if (vg > max_fsqk_gen) max_fsqk_gen = vg;
                if (vg > 0.501) fsqk_gen_fail++;

                // Check WLQK on fam
                double vw = minimax_wlqk(D, fam, 300);
                if (vw < min_wlqk) min_wlqk = vw;
                if (vw < 0.499) wlqk_fail++;

                // If general FSQK failed, also check IS-supported FSQK on fam (using a few QKs as Q_0)
                if (vg > 0.501) {
                    bool is_bad = false;
                    for (int qidx = 0; qidx < min((int)fam.size(), 15); qidx++) {
                        auto [vi, wi] = maxmin_fsqk(n, fam[qidx], fam, 250);
                        if (vi > max_fsqk_is) max_fsqk_is = vi;
                        if (vi > 0.501) is_bad = true;
                    }
                    if (is_bad) fsqk_is_fail++;
                }
            }
            cout << "5-col n=" << n << " digons=" << allow_digons << " trials=" << trials
                 << " disj_fail=" << disj_fail
                 << " gen_FSQK_fail=" << fsqk_gen_fail << "(max=" << fixed << setprecision(4) << max_fsqk_gen << ")"
                 << " is_FSQK_fail=" << fsqk_is_fail << "(max=" << max_fsqk_is << ")"
                 << " WLQK_fail=" << wlqk_fail << "(min=" << min_wlqk << ")\n" << flush;
        }
    }

    // Part 2: SA for UNBALANCED 5-colorable & unrestricted Two Disjoint QKs (searching for Heard-Huang!)
    cout << "\n=== Part 2: SA for Unbalanced 5-col & Unrestricted Two Disjoint QKs ===\n";
    for (int k : {5, 24}) {
        for (int n : {7, 8, 9, 10, 12}) {
            int ce = 0;
            for (int trial = 0; trial < 40 && !ce; trial++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) D.col[i] = (k == 24 ? i : rng() % k);
                for (int u = 0; u < n; u++)
                    for (int v = u + 1; v < n; v++) {
                        if (D.col[u] == D.col[v]) continue;
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(u, v);
                        else if (r == 1) D.add_arc(v, u);
                    }
                for (int v = 0; v < n; v++) if (D.in[v] == 0) {
                    int u = rng() % n;
                    while (D.col[u] == D.col[v]) u = rng() % n;
                    D.add_arc(u, v);
                }
                auto eval = [&](const Digraph& G) -> double {
                    if (!G.source_free()) return 1e9;
                    vector<uint32_t> qks;
                    G.enum_qks(qks, 3000);
                    if (qks.empty()) return 1e9;
                    int m = (int)qks.size(), disj = 0, min_ov = 99;
                    for (int i = 0; i < m; i++)
                        for (int j = i + 1; j < m; j++) {
                            int ov = __builtin_popcount(qks[i] & qks[j]);
                            if (ov < min_ov) min_ov = ov;
                            if (ov == 0) disj++;
                        }
                    if (min_ov > 0) return -1000.0 * min_ov;
                    return (double)disj + 0.005 * m;
                };
                double cur = eval(D);
                for (int s = 0; s < 1000; s++) {
                    if (cur < 0) {
                        ce = 1;
                        cout << "!!! NO TWO DISJOINT QKs FOUND !!! k_cap=" << k << " n=" << n
                             << " score=" << cur << "\nColors:";
                        for (int i = 0; i < n; i++) cout << " " << D.col[i];
                        cout << "\nArcs:";
                        for (int u = 0; u < n; u++)
                            for (int v = 0; v < n; v++)
                                if ((D.out[u] >> v) & 1u) cout << " (" << u << "," << v << ")";
                        cout << "\n" << flush;
                        break;
                    }
                    Digraph cand = D;
                    if (k < 24 && rng() % 8 == 0) {
                        // Recolor a vertex if no conflicts
                        int u = rng() % n;
                        int nc = rng() % k;
                        bool ok = true;
                        uint32_t adj = cand.out[u] | cand.in[u];
                        for (int v = 0; v < n; v++) if (((adj >> v) & 1u) && cand.col[v] == nc) ok = false;
                        if (ok) cand.col[u] = nc;
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v || cand.col[u] == cand.col[v]) continue;
                        int op = rng() % 3;
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                        cand.out[v] &= ~(1u << u); cand.in[u] &= ~(1u << v);
                        if (op == 0) cand.add_arc(u, v);
                        else if (op == 1) cand.add_arc(v, u);
                    }
                    double ns = eval(cand);
                    if (ns < 1e8) {
                        double temp = 1.5 * (1.0 - (double)s / 1000.0) + 0.03;
                        if (ns <= cur || exp((cur - ns) / temp) > (double)rng() / rng.max()) {
                            D = cand; cur = ns;
                        }
                    }
                }
            }
            cout << "Unbal SA k_cap=" << k << " n=" << n << " ce=" << ce << "\n" << flush;
        }
    }
    return 0;
}
