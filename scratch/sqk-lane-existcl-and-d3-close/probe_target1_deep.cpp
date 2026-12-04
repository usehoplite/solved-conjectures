#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n_ = 0) : n(n_) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

uint32_t get_kings(const Digraph& D, uint32_t H) {
    uint32_t kings = 0, tmp = H;
    while (tmp) {
        int u = __builtin_ctz(tmp); tmp &= tmp - 1;
        uint32_t o = D.out[u] & H;
        uint32_t r2 = o | (1u << u);
        uint32_t t2 = o;
        while (t2) { int v = __builtin_ctz(t2); t2 &= t2 - 1; r2 |= (D.out[v] & H); }
        if (r2 == H) kings |= (1u << u);
    }
    return kings;
}

vector<uint32_t> get_qks(const Digraph& D, uint32_t mask) {
    vector<uint32_t> res;
    if (mask == 0) return res;
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((mask >> i) & 1u) verts[k++] = i;
    uint32_t n1[16], n2[16], adj[16];
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        uint32_t o = D.out[u] & mask;
        n1[i] = o | (1u << u);
        uint32_t o2 = n1[i];
        uint32_t tmp = o;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; o2 |= (D.out[v] & mask); }
        n2[i] = o2;
        adj[i] = (D.out[u] | D.in[u]) & mask;
    }
    auto dfs = [&](auto&& self, int idx, uint32_t curQ, uint32_t forbidden, uint32_t cov2) -> void {
        if (cov2 == mask) res.push_back(curQ);
        for (int i = idx; i < k; ++i) {
            int u = verts[i];
            if ((forbidden >> u) & 1u) continue;
            self(self, i + 1, curQ | (1u << u), forbidden | adj[i] | (1u << u), cov2 | n2[i]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
    return res;
}

inline int cov_w_int(const Digraph& D, uint32_t mask, uint32_t Q, const vector<int>& w) {
    uint32_t cov = Q, tmp = Q;
    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= (D.out[u] & mask); }
    int s = 0;
    while (cov) { int u = __builtin_ctz(cov); cov &= cov - 1; s += w[u]; }
    return s;
}

// Returns {num_good_pivots, best_lift_ratio}
pair<int, double> eval_tourn(const Digraph& D, const vector<int>& w) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return {n, 1.0};
    uint32_t full = (1u << n) - 1u;
    int good = 0;
    double best_overall = -1.0;
    for (int v = 0; v < n; ++v) {
        uint32_t H = full & ~(D.out[v] | (1u << v));
        if (H == 0) { good++; best_overall = max(best_overall, 1.0); continue; }
        int WH = 0;
        for (int i = 0; i < n; ++i) if ((H >> i) & 1u) WH += w[i];
        uint32_t kings = get_kings(D, H);
        double best_v = -1.0;
        bool ok = false;
        while (kings) {
            int q = __builtin_ctz(kings); kings &= kings - 1;
            if (cov_w_int(D, H, 1u << q, w) * 2 >= WH) {
                int cD = cov_w_int(D, full, 1u << q, w);
                double r = (double)cD / W;
                best_v = max(best_v, r);
                if (cD * 2 >= W) ok = true;
            }
        }
        if (ok) good++;
        best_overall = max(best_overall, best_v);
    }
    return {good, best_overall};
}

pair<int, double> eval_general(const Digraph& D, const vector<int>& w) {
    int n = D.n, W = 0;
    for (int x : w) W += x;
    if (W == 0) return {n, 1.0};
    uint32_t full = (1u << n) - 1u;
    int good = 0;
    double best_overall = -1.0;
    for (int v = 0; v < n; ++v) {
        uint32_t H = full & ~(D.out[v] | (1u << v));
        if (H == 0) { good++; best_overall = max(best_overall, 1.0); continue; }
        int WH = 0;
        for (int i = 0; i < n; ++i) if ((H >> i) & 1u) WH += w[i];
        auto qks = get_qks(D, H);
        double best_v = -1.0;
        bool ok = false;
        for (uint32_t Qp : qks) {
            if (cov_w_int(D, H, Qp, w) * 2 >= WH) {
                bool hits_v = (Qp & D.in[v]) != 0;
                uint32_t Q = hits_v ? Qp : (Qp | (1u << v));
                int cD = cov_w_int(D, full, Q, w);
                double r = (double)cD / W;
                best_v = max(best_v, r);
                if (cD * 2 >= W) ok = true;
            }
        }
        if (ok) good++;
        best_overall = max(best_overall, best_v);
    }
    return {good, best_overall};
}

int main() {
    mt19937_64 rng(2026120455ULL);

    cout << "=== PART 1: Minimize #good_pivots on Tournaments (n=5..10) ===\n";
    for (int n : {5, 6, 7, 8, 9, 10}) {
        int min_good = n;
        double min_best = 1.0;
        Digraph bestD; vector<int> bestW;
        int restarts = (n <= 8 ? 150 : 80);
        for (int r = 0; r < restarts; ++r) {
            Digraph D(n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.set_arc(i, j, true); else D.set_arc(j, i, true);
            vector<int> w(n);
            for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 10 + 1) : 0);
            int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;
            auto [g, b] = eval_tourn(D, w);
            double cur = g + 2.0 * b;
            if (g < min_good || (g == min_good && b < min_best)) { min_good = g; min_best = b; bestD = D; bestW = w; }
            double temp = 0.8;
            for (int s = 0; s < 500; ++s) {
                Digraph nD = D; vector<int> nw = w;
                if (rng() & 1) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) { bool h = nD.has_arc(u, v); nD.set_arc(u, v, !h); nD.set_arc(v, u, h); }
                } else {
                    int u = rng() % n;
                    nw[u] = max(0, min(30, nw[u] + (int)(rng() % 7) - 3));
                    int sw2 = 0; for (int x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                }
                auto [ng, nb] = eval_tourn(nD, nw);
                double nxt = ng + 2.0 * nb;
                if (nxt < cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) {
                    D = nD; w = nw; cur = nxt;
                    if (ng < min_good || (ng == min_good && nb < min_best)) {
                        min_good = ng; min_best = nb; bestD = D; bestW = w;
                    }
                }
                temp *= 0.994;
            }
        }
        cout << "  Tourn n=" << n << ": min_good=" << min_good << "/" << n << ", best_lift=" << fixed << setprecision(5) << min_best;
        cout << " w=["; for (int i=0;i<n;++i) cout<<bestW[i]<<(i+1<n?",":""); cout << "]\n";
        if (min_good == 0) {
            cout << "  !!! TOURNAMENT CE FOUND !!!\n";
            for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (bestD.has_arc(i,j)) cout<<"("<<i<<","<<j<<") ";
            cout << "\n";
        }
    }

    cout << "\n=== PART 2: Minimize #good_pivots on General Digraphs (n=6..9) ===\n";
    for (int digons = 0; digons <= 1; ++digons) {
        for (int n : {6, 7, 8, 9}) {
            int min_good = n;
            double min_best = 1.0;
            Digraph bestD; vector<int> bestW;
            int restarts = (n <= 7 ? 80 : 40);
            for (int r = 0; r < restarts; ++r) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        if (digons) {
                            if (rng() % 3 == 0) D.set_arc(i, j, true);
                            if (rng() % 3 == 0) D.set_arc(j, i, true);
                        } else {
                            int x = rng() % 3;
                            if (x == 1) D.set_arc(i, j, true);
                            else if (x == 2) D.set_arc(j, i, true);
                        }
                    }
                vector<int> w(n);
                for (int i = 0; i < n; ++i) w[i] = (r % 2 == 0) ? (rng() % 10) : ((rng() % 3 == 0) ? (rng() % 10 + 1) : 0);
                int sw = 0; for (int x : w) sw += x; if (sw == 0) w[0] = 1;
                auto [g, b] = eval_general(D, w);
                double cur = g + 2.0 * b;
                if (g < min_good || (g == min_good && b < min_best)) { min_good = g; min_best = b; bestD = D; bestW = w; }
                double temp = 0.8;
                for (int s = 0; s < 350; ++s) {
                    Digraph nD = D; vector<int> nw = w;
                    if (rng() & 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (digons) nD.set_arc(u, v, !nD.has_arc(u, v));
                            else {
                                int st = (nD.has_arc(u,v)?1:(nD.has_arc(v,u)?2:0));
                                int nst = (st + 1 + (rng() % 2)) % 3;
                                nD.set_arc(u, v, nst == 1); nD.set_arc(v, u, nst == 2);
                            }
                        }
                    } else {
                        int u = rng() % n;
                        nw[u] = max(0, min(30, nw[u] + (int)(rng() % 7) - 3));
                        int sw2 = 0; for (int x : nw) sw2 += x; if (sw2 == 0) nw[u] = 1;
                    }
                    auto [ng, nb] = eval_general(nD, nw);
                    double nxt = ng + 2.0 * nb;
                    if (nxt < cur || uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt)/temp)) {
                        D = nD; w = nw; cur = nxt;
                        if (ng < min_good || (ng == min_good && nb < min_best)) {
                            min_good = ng; min_best = nb; bestD = D; bestW = w;
                        }
                    }
                    temp *= 0.992;
                }
            }
            cout << "  Gen(dig=" << digons << ") n=" << n << ": min_good=" << min_good << "/" << n
                 << ", best_lift=" << fixed << setprecision(5) << min_best << "\n";
            if (min_good == 0) {
                cout << "  !!! GENERAL CE FOUND !!! w=[";
                for (int i=0;i<n;++i) cout<<bestW[i]<<(i+1<n?",":""); cout << "]\n  arcs: ";
                for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (bestD.has_arc(i,j)) cout<<"("<<i<<","<<j<<") ";
                cout << "\n";
            }
        }
    }
    return 0;
}
