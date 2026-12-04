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
    bool is_sf() const { for (int i = 0; i < n; ++i) if (in[i] == 0) return false; return true; }
    bool is_sinkfree() const { for (int i = 0; i < n; ++i) if (out[i] == 0) return false; return true; }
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

// Joint SA over (D, w)
void run_joint_sa(int n, int mode, bool alpha2_only, mt19937& rng) {
    uniform_real_distribution<double> U(0, 1);
    double global_best = 1e9;
    Digraph best_D; vector<double> best_w;
    bool found = false;
    int restarts = 35, steps = 600;
    for (int r = 0; r < restarts && !found; ++r) {
        Digraph D(n);
        bool dig = (r % 3 == 2);
        if (alpha2_only) {
            // Start from tournament
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if (U(rng) < 0.5) D.add_arc(i, j); else D.add_arc(j, i);
        } else {
            double p = 0.4 + 0.4 * U(rng);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                if (dig) { if (U(rng)<p) D.add_arc(i,j); if (U(rng)<p) D.add_arc(j,i); }
                else if (U(rng)<p) { if (U(rng)<0.5) D.add_arc(i,j); else D.add_arc(j,i); }
            }
        }
        vector<double> w(n, 1.0 / n);
        auto get_val = [&](const Digraph& G, const vector<double>& ww) {
            auto [gu, ge] = eval_cl(G, ww);
            return mode == 0 ? gu : ge;
        };
        double cur = get_val(D, w);
        for (int st = 0; st < steps; ++st) {
            double T = 0.04 * pow(0.005, (double)st / steps);
            Digraph nD = D; vector<double> nw = w;
            if (rng() % 3 == 0) {
                // Mutate graph
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (dig) {
                    if (nD.has_arc(u, v)) nD.del_arc(u, v); else nD.add_arc(u, v);
                } else {
                    int s = (nD.has_arc(u,v)?1:0) + (nD.has_arc(v,u)?2:0);
                    int ns = (s + 1 + rng()%2) % 3;
                    nD.del_arc(u,v); nD.del_arc(v,u);
                    if (ns == 1) nD.add_arc(u,v); else if (ns == 2) nD.add_arc(v,u);
                }
                if (alpha2_only && !nD.is_alpha2()) continue;
            } else {
                // Mutate weights
                int i = rng() % n;
                if (rng() % 6 == 0) nw[i] = 0.0;
                else nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.35);
                double s = 0; for (double x : nw) s += x;
                if (s < 1e-9) continue;
                for (double& x : nw) x /= s;
            }
            double nv = get_val(nD, nw);
            if (nv < cur || U(rng) < exp((cur - nv) / T)) {
                D = nD; w = nw; cur = nv;
                if (cur < global_best) { global_best = cur; best_D = D; best_w = w; }
                if (global_best < -1e-4) { found = true; break; }
            }
        }
    }
    cout << (alpha2_only ? "alpha<=2 " : "general  ")
         << (mode==0 ? "UNIV " : "EXIST") << " n=" << n
         << " min_gap=" << fixed << setprecision(6) << global_best << endl;
    if (found) {
        cout << "  !!! WITNESS n=" << n << " alpha2=" << best_D.is_alpha2() << " w=[";
        for (int i = 0; i < n; ++i) cout << (i?",":"") << setprecision(4) << best_w[i];
        cout << "]\n  arcs:";
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (best_D.has_arc(i,j)) cout << " " << i << "->" << j;
        cout << endl;
    }
}

// Also test (w,c)-dual EXISTENTIAL CL lift on source-free sink-free digraphs
// Does there exist v such that SOME Q' in Q(D-N+[v]) with w(N+_H[Q'])-c(Q') >= 0.5*(w(H)-c(H))
// lifts to Q in Q(D) with w(N+_D[Q])-c(Q) >= 0.5*(w(V)-c(V))?
pair<double, double> eval_cl_wc(const Digraph& D, const vector<double>& w, const vector<double>& c) {
    uint32_t full = (1u << D.n) - 1;
    double rhsD = 0.5 * (sum_w(w, full) - sum_w(c, full));
    double best_univ = -1e9, best_exist = -1e9;
    for (int v = 0; v < D.n; ++v) {
        uint32_t nv = (1u << v) | D.out[v];
        uint32_t H = full & ~nv;
        double rhsH = 0.5 * (sum_w(w, H) - sum_w(c, H));
        auto qksH = get_qks(D, H);
        double worst_v = 1e9, best_v = -1e9;
        int cnt = 0;
        for (uint32_t qp : qksH) {
            double valH = sum_w(w, closed_out(D, qp, H)) - sum_w(c, qp);
            if (valH + 1e-12 >= rhsH) {
                cnt++;
                uint32_t covD_qp = closed_out(D, qp, full);
                uint32_t Q = ((covD_qp >> v) & 1) ? qp : (qp | (1u<<v));
                double valD = sum_w(w, closed_out(D, Q, full)) - sum_w(c, Q);
                double gap = valD - rhsD;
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

int main() {
    mt19937 rng(2026);
    cout << "=== Joint (D, w) SA for Plain WLQK Best-Pivot CL Safe Lift ===" << endl;
    for (int n : {5, 6, 7, 8}) {
        run_joint_sa(n, 0, false, rng);
        run_joint_sa(n, 0, true, rng);
    }
    for (int n : {6, 7, 8}) {
        run_joint_sa(n, 1, false, rng);
        run_joint_sa(n, 1, true, rng);
    }

    cout << "\n=== Random + SA Test of (w,c)-Dual CL Safe Lift (source-free, sink-free) ===" << endl;
    uniform_real_distribution<double> U(0, 1);
    for (int n : {4, 5, 6, 7}) {
        int uf = 0, ef = 0, tested = 0;
        double mu = 1e9, me = 1e9;
        Digraph wD; vector<double> ww, wc;
        for (int t = 0; t < 2000; ++t) {
            Digraph D(n);
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
                if (U(rng) < 0.7) { if (U(rng) < 0.5) D.add_arc(i,j); else D.add_arc(j,i); }
            if (!D.is_sf() || !D.is_sinkfree()) continue;
            tested++;
            vector<double> w(n), c(n);
            double s = 0;
            for (int i = 0; i < n; ++i) {
                w[i] = (U(rng) < 0.4 ? 0.0 : U(rng));
                c[i] = (U(rng) < 0.4 ? 0.0 : U(rng));
                s += w[i] + c[i];
            }
            if (s < 1e-9) { c[0] = 1.0; s = 1.0; }
            for (int i = 0; i < n; ++i) { w[i] /= s; c[i] /= s; }
            auto [gu, ge] = eval_cl_wc(D, w, c);
            if (gu < -1e-6) { uf++; if (gu < mu) { mu = gu; wD = D; ww = w; wc = c; } }
            else mu = min(mu, gu);
            if (ge < -1e-6) ef++;
            me = min(me, ge);
        }
        cout << "n=" << n << " tested=" << tested << " wc_univ_fail=" << uf << " (min=" << mu << ")"
             << " wc_exist_fail=" << ef << " (min=" << me << ")" << endl;
        if (uf > 0 && n <= 5) {
            cout << "  WC-UNIV FAIL n=" << n << " w=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << setprecision(3) << ww[i];
            cout << "] c=[";
            for (int i = 0; i < n; ++i) cout << (i?",":"") << setprecision(3) << wc[i];
            cout << "] arcs:";
            for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) if (wD.has_arc(i,j)) cout << " " << i << "->" << j;
            cout << endl;
        }
    }
    return 0;
}
