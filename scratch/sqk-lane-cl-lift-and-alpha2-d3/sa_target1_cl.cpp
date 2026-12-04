#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u<<v); in[v] |= (1u<<u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_alpha2() const {
        uint32_t full = (1u<<n)-1, na[16];
        for (int i = 0; i < n; ++i) na[i] = full & ~(out[i] | in[i] | (1u<<i));
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j)
                if (((na[i]>>j)&1) && (na[i] & na[j])) return false;
        return true;
    }
};

vector<uint32_t> get_qks(const Digraph& D, uint32_t submask) {
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((submask >> i) & 1) verts[k++] = i;
    vector<uint32_t> qks;
    if (k == 0) { qks.push_back(0); return qks; }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (cur == 0) return;
            uint32_t n1 = cur;
            for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) n1 |= (D.out[verts[i]] & submask);
            uint32_t n2 = n1;
            for (int i = 0; i < k; ++i) if ((n1 >> verts[i]) & 1) n2 |= (D.out[verts[i]] & submask);
            if ((n2 & submask) == submask) qks.push_back(cur);
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) dfs(idx + 1, cur | (1u<<v), forb | D.out[v] | D.in[v] | (1u<<v));
    };
    dfs(0, 0, 0);
    return qks;
}

uint32_t closed_out(const Digraph& D, uint32_t S, uint32_t submask) {
    uint32_t res = S;
    for (int i = 0; i < D.n; ++i) if ((S >> i) & 1) res |= D.out[i];
    return res & submask;
}

double sum_w(const vector<double>& w, uint32_t mask) {
    double s = 0;
    for (int i = 0; i < (int)w.size(); ++i) if ((mask >> i) & 1) s += w[i];
    return s;
}

// Evaluate both univ and exist CL gap for (D, w)
pair<double, double> eval_cl(const Digraph& D, const vector<double>& w) {
    uint32_t full = (1u << D.n) - 1;
    double W = sum_w(w, full);
    double best_univ = -1e9, best_exist = -1e9;
    for (int v = 0; v < D.n; ++v) {
        uint32_t nv = (1u << v) | D.out[v];
        uint32_t H = full & ~nv;
        double WH = sum_w(w, H);
        auto qksH = get_qks(D, H);
        double worst_v = 1e9, best_v = -1e9;
        int cnt = 0;
        for (uint32_t qp : qksH) {
            uint32_t covH = closed_out(D, qp, H);
            if (sum_w(w, covH) + 1e-12 >= 0.5 * WH) {
                cnt++;
                uint32_t covD_qp = closed_out(D, qp, full);
                uint32_t Q = ((covD_qp >> v) & 1) ? qp : (qp | (1u<<v));
                uint32_t covD = closed_out(D, Q, full);
                double gap = sum_w(w, covD) - 0.5 * W;
                worst_v = min(worst_v, gap);
                best_v = max(best_v, gap);
            }
        }
        if (cnt > 0) {
            best_univ = max(best_univ, worst_v);
            best_exist = max(best_exist, best_v);
        }
    }
    return {best_univ, best_exist};
}

// Optimize weights w on fixed D to minimize either univ (mode=0) or exist (mode=1) CL gap
pair<double, vector<double>> opt_weights(const Digraph& D, int mode, mt19937& rng, int steps=400) {
    uniform_real_distribution<double> U(0, 1);
    int n = D.n;
    vector<double> w(n, 1.0 / n);
    auto get_val = [&](const vector<double>& ww) {
        auto [gu, ge] = eval_cl(D, ww);
        return mode == 0 ? gu : ge;
    };
    double cur = get_val(w);
    double best = cur; vector<double> best_w = w;
    for (int st = 0; st < steps; ++st) {
        double T = 0.03 * pow(0.005, (double)st / steps);
        vector<double> nw = w;
        int i = rng() % n;
        if (rng() % 5 == 0) nw[i] = 0.0;
        else nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.4 * (1.0 - 0.7 * st / steps));
        double s = 0; for (double x : nw) s += x;
        if (s < 1e-9) continue;
        for (double& x : nw) x /= s;
        double nv = get_val(nw);
        if (nv < cur || U(rng) < exp((cur - nv) / T)) {
            w = nw; cur = nv;
            if (cur < best) { best = cur; best_w = w; }
            if (best < -1e-4) break;
        }
    }
    return {best, best_w};
}

void print_witness(const string& tag, const Digraph& D, const vector<double>& w, double gap) {
    cout << "!!! " << tag << " n=" << D.n << " gap=" << fixed << setprecision(6) << gap
         << " alpha2=" << D.is_alpha2() << "\n  w=[";
    for (int i = 0; i < D.n; ++i) cout << (i?",":"") << setprecision(4) << w[i];
    cout << "]\n  arcs:";
    for (int i = 0; i < D.n; ++i) for (int j = 0; j < D.n; ++j) if (D.has_arc(i,j)) cout << " " << i << "->" << j;
    cout << endl;
}

int main() {
    mt19937 rng(777);
    uniform_real_distribution<double> U(0, 1);

    for (int mode = 0; mode <= 1; ++mode) {
        cout << "\n=== SA Attack on Plain WLQK Best-Pivot CL (" << (mode==0?"UNIVERSAL-over-Q'":"EXISTENTIAL-over-Q'") << ") ===" << endl;
        for (int n : {5, 6, 7, 8}) {
            double best_gap = 1e9;
            Digraph best_D; vector<double> best_w;
            bool found = false;
            int graphs = (n <= 6 ? 120 : 60);
            for (int g = 0; g < graphs && !found; ++g) {
                bool alpha2_only = (g % 2 == 1);
                bool dig = (g % 4 >= 2);
                Digraph D(n);
                if (alpha2_only) {
                    bool na[16][16] = {};
                    vector<pair<int,int>> ps;
                    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) ps.push_back({i,j});
                    shuffle(ps.begin(), ps.end(), rng);
                    for (auto [i,j] : ps) if (U(rng) < 0.35) {
                        bool tri = false;
                        for (int k = 0; k < n; ++k) if (na[i][k] && na[j][k]) tri = true;
                        if (!tri) na[i][j] = na[j][i] = true;
                    }
                    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) if (!na[i][j]) {
                        if (dig && U(rng) < 0.2) { D.add_arc(i,j); D.add_arc(j,i); }
                        else if (U(rng) < 0.5) D.add_arc(i,j); else D.add_arc(j,i);
                    }
                } else {
                    double p = 0.5 + 0.4 * U(rng);
                    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                        if (dig) { if (U(rng)<p) D.add_arc(i,j); if (U(rng)<p) D.add_arc(j,i); }
                        else if (U(rng)<p) { if (U(rng)<0.5) D.add_arc(i,j); else D.add_arc(j,i); }
                    }
                }
                auto [gap, w] = opt_weights(D, mode, rng, 350);
                if (gap < best_gap) { best_gap = gap; best_D = D; best_w = w; }
                if (gap < -1e-4) {
                    print_witness(mode==0 ? "UNIV-CL-FAIL" : "EXIST-CL-FAIL", D, w, gap);
                    found = true;
                }
            }
            if (!found) {
                cout << "n=" << n << " min_gap=" << fixed << setprecision(6) << best_gap << endl;
            }
        }
    }
    return 0;
}
