#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all_mask;
    void init(int N) {
        n = N;
        all_mask = (N == 32) ? ~0u : ((1u << N) - 1u);
        for (int i = 0; i < N; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
};

inline uint32_t npp_vertex(const Digraph &D, int u) {
    uint32_t r = (1u << u) | D.out[u], o = D.out[u];
    while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= D.out[v]; }
    return r;
}

inline uint32_t nmm_vertex(const Digraph &D, int b) {
    uint32_t r = (1u << b) | D.in[b], i = D.in[b];
    while (i) { int v = __builtin_ctz(i); i &= i - 1; r |= D.in[v]; }
    return r;
}

inline bool is_qk_induced(const Digraph &D, uint32_t sub, uint32_t S) {
    uint32_t cov = S, x = S;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t o1 = D.out[v] & sub;
        cov |= o1;
        uint32_t y = o1;
        while (y) { int w = __builtin_ctz(y); y &= y - 1; cov |= (D.out[w] & sub); }
    }
    return (cov & sub) == sub;
}

struct QKList { uint32_t qks[2048]; int cnt; bool capped; };

void enum_qks_rec(const Digraph &D, uint32_t sub, uint32_t cur, uint32_t avail, QKList &res) {
    if (res.cnt >= 2048) { res.capped = true; return; }
    if (avail == 0) { if (is_qk_induced(D, sub, cur)) res.qks[res.cnt++] = cur; return; }
    int v = __builtin_ctz(avail);
    uint32_t rest = avail & ~(1u << v);
    enum_qks_rec(D, sub, cur, rest, res);
    if (res.capped) return;
    uint32_t adj_v = (D.out[v] | D.in[v]) & sub;
    enum_qks_rec(D, sub, cur | (1u << v), rest & ~adj_v, res);
}

void enum_qks_fast(const Digraph &D, uint32_t sub, QKList &res) {
    res.cnt = 0; res.capped = false;
    if (sub == 0) { res.qks[res.cnt++] = 0; return; }
    bool semi = true;
    uint32_t tmp = sub;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (((D.out[v] | D.in[v] | (1u << v)) & sub) != sub) { semi = false; break; }
    }
    if (semi) {
        uint32_t t = sub;
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
            if (is_qk_induced(D, sub, 1u << v)) res.qks[res.cnt++] = (1u << v);
        }
        return;
    }
    enum_qks_rec(D, sub, 0, sub, res);
}

// Compute detailed score for vertex u: valid_qms / total_qms
pair<int, int> eval_vertex(const Digraph &D, int u, const uint32_t *nmm, int &bcnt_out, bool &capped) {
    uint32_t npp_u = npp_vertex(D, u);
    uint32_t B = D.in[u] & ~npp_u;
    bcnt_out = __builtin_popcount(B);
    if (B == 0) return {1, 1};
    uint32_t M = D.all_mask & ~((1u << u) | D.out[u] | D.in[u]);
    if (M == 0) return {0, 1};
    uint32_t bt = B;
    while (bt) {
        int b = __builtin_ctz(bt); bt &= bt - 1;
        if ((nmm[b] & M) == 0) return {0, 1};
    }
    QKList qlist;
    enum_qks_fast(D, M, qlist);
    if (qlist.capped) capped = true;
    int vcnt = 0;
    for (int i = 0; i < qlist.cnt; ++i) {
        uint32_t q = qlist.qks[i];
        bool ok = true;
        uint32_t btmp = B;
        while (btmp) {
            int b = __builtin_ctz(btmp); btmp &= btmp - 1;
            if ((q & nmm[b]) == 0) { ok = false; break; }
        }
        if (ok) vcnt++;
    }
    return {vcnt, max(1, qlist.cnt)};
}

void print_digraph(const Digraph &D, const string &label) {
    cout << "=== " << label << " (n=" << D.n << ") ===\n";
    cout << "adj = [";
    for (int i = 0; i < D.n; ++i) { if (i) cout << ", "; cout << D.out[i]; }
    cout << "]\n";
}

// Attack Target A: make vertex 0 have d-(0) == min d-(v) AND fail M-Completion!
void attack_single_mindeg(int n, int digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    for (int r = 0; r < 40; ++r) {
        Digraph D; D.init(n);
        double p = 0.35 + 0.35 * (r % 4) / 3.0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rand_real() < p) {
                    if (digons && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }

        auto eval = [&](const Digraph &G, bool &hit) -> double {
            uint32_t nmm[32];
            for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
            int d0 = __builtin_popcount(G.in[0]);
            int min_d = d0, pen_deg = 0;
            for (int v = 1; v < G.n; ++v) {
                int dv = __builtin_popcount(G.in[v]);
                if (dv < d0) pen_deg += (d0 - dv);
                min_d = min(min_d, dv);
            }
            int bcnt = 0; bool cap = false;
            auto [vc, tc] = eval_vertex(G, 0, nmm, bcnt, cap);
            hit = (!cap && pen_deg == 0 && vc == 0);
            double E = 50.0 * pen_deg + 100.0 * (vc > 0 ? 1.0 : 0.0) + 20.0 * ((double)vc / tc) + (bcnt < 2 ? 30.0 * (2 - bcnt) : 0.0);
            return E;
        };

        bool hit = false;
        double curE = eval(D, hit);
        if (hit) { print_digraph(D, string(digons ? "[dig] " : "[ori] ") + "FAIL argmin d- (u=0)"); return; }
        for (int s = 0; s < 4000; ++s) {
            double T = 15.0 * pow(0.01, (double)s / 4000);
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            int mode = digons ? (rng() % 4) : (rng() % 3);
            D.del_arc(u, v); D.del_arc(v, u);
            if (mode == 1) D.add_arc(u, v);
            else if (mode == 2) D.add_arc(v, u);
            else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            bool h2 = false;
            double nxtE = eval(D, h2);
            if (h2) { print_digraph(D, string(digons ? "[dig] " : "[ori] ") + "FAIL argmin d- (u=0)"); return; }
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
            else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
        }
    }
    cout << (digons ? "[dig] " : "[ori] ") << "n=" << n << " NO FAIL for ALL argmin d-\n";
}

// Attack Target B: make ALL vertices with d-(u) == delta-(D) fail M-Completion!
void attack_all_mindeg(int n, int digons, mt19937_64 &rng) {
    auto rand_real = [&]() { return uniform_real_distribution<double>(0.0, 1.0)(rng); };
    for (int r = 0; r < 40; ++r) {
        Digraph D; D.init(n);
        double p = 0.35 + 0.35 * (r % 4) / 3.0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (rand_real() < p) {
                    if (digons && rand_real() < 0.2) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }

        auto eval = [&](const Digraph &G, bool &hit) -> double {
            uint32_t nmm[32];
            for (int b = 0; b < G.n; ++b) nmm[b] = nmm_vertex(G, b);
            int min_d = G.n;
            for (int v = 0; v < G.n; ++v) min_d = min(min_d, __builtin_popcount(G.in[v]));
            int valid_min = 0, total_min = 0;
            double ratio_sum = 0.0;
            bool cap = false;
            for (int v = 0; v < G.n; ++v) {
                if (__builtin_popcount(G.in[v]) == min_d) {
                    total_min++;
                    int bcnt = 0;
                    auto [vc, tc] = eval_vertex(G, v, nmm, bcnt, cap);
                    if (vc > 0) valid_min++;
                    ratio_sum += (double)vc / tc;
                }
            }
            hit = (!cap && valid_min == 0);
            return 100.0 * valid_min + 20.0 * ratio_sum + (min_d < 2 ? 200.0 : 0.0);
        };

        bool hit = false;
        double curE = eval(D, hit);
        if (hit) { print_digraph(D, string(digons ? "[dig] " : "[ori] ") + "FAIL ANY argmin d-"); return; }
        for (int s = 0; s < 4000; ++s) {
            double T = 15.0 * pow(0.01, (double)s / 4000);
            int u = rng() % n, v = rng() % (n - 1); if (v >= u) v++;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            int mode = digons ? (rng() % 4) : (rng() % 3);
            D.del_arc(u, v); D.del_arc(v, u);
            if (mode == 1) D.add_arc(u, v);
            else if (mode == 2) D.add_arc(v, u);
            else if (mode == 3) { D.add_arc(u, v); D.add_arc(v, u); }
            bool h2 = false;
            double nxtE = eval(D, h2);
            if (h2) { print_digraph(D, string(digons ? "[dig] " : "[ori] ") + "FAIL ANY argmin d-"); return; }
            if (nxtE <= curE || rand_real() < exp(-(nxtE - curE) / T)) curE = nxtE;
            else { D.del_arc(u, v); D.del_arc(v, u); if (uv) D.add_arc(u, v); if (vu) D.add_arc(v, u); }
        }
    }
    cout << (digons ? "[dig] " : "[ori] ") << "n=" << n << " NO FAIL for ANY argmin d-\n";
}

int main() {
    mt19937_64 rng(1234567);
    cout << "=== Attacking ALL argmin d-(u) ===\n";
    for (int digons = 0; digons <= 1; ++digons)
        for (int n : {7, 8, 9, 10, 11, 12})
            attack_single_mindeg(n, digons, rng);

    cout << "\n=== Attacking ANY argmin d-(u) ===\n";
    for (int digons = 0; digons <= 1; ++digons)
        for (int n : {7, 8, 9, 10, 11, 12})
            attack_all_mindeg(n, digons, rng);
    return 0;
}
