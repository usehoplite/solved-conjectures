#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out;
    vector<u64> in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        if ((out[u] >> v) & 1ULL) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_oriented() const {
        for (int u = 0; u < n; ++u)
            if (out[u] & in[u]) return false;
        return true;
    }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u)
            if (in[u] == 0) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int u = 0; u < n; ++u)
            if (out[u] == 0) return false;
        return true;
    }
    bool sinks_have_indeg1() const {
        for (int u = 0; u < n; ++u)
            if (out[u] == 0 && __builtin_popcountll(in[u]) != 1) return false;
        return true;
    }
    int max_out() const {
        int r = 0;
        for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(out[u]));
        return r;
    }
    int max_in() const {
        int r = 0;
        for (int u = 0; u < n; ++u) r = max(r, __builtin_popcountll(in[u]));
        return r;
    }
};

struct PeelResult {
    int pure_margin;
    int peel_margin;
    int removed_count;
    int S_count;
    int Qpeel_count;
    int a_pure;
    int a_peel;
    u64 H_final;
};

PeelResult eval_is_peel(const Digraph& D, u64 I_mask) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 NpI = I_mask;
    u64 tmp = I_mask;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        NpI |= D.out[u];
    }
    u64 rem0 = full & ~NpI;
    u64 S_mask = 0;
    tmp = rem0;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[v] & rem0) == 0) S_mask |= (1ULL << v);
    }
    u64 outS = 0;
    tmp = S_mask;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        outS |= D.out[s];
    }
    u64 U = NpI | S_mask | outS;
    int a_pure = __builtin_popcountll(I_mask & ~outS);
    int S_cnt = __builtin_popcountll(S_mask);
    int pure_margin = __builtin_popcountll(U) - 2 * (S_cnt + a_pure);

    u64 H = full & ~U;
    u64 Qpeel = 0;
    u64 outQpeel = 0;
    while (H) {
        u64 srcs = 0;
        u64 t = H;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in[v] & H) == 0) srcs |= (1ULL << v);
        }
        if (!srcs) break;
        u64 iso = 0;
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.out[v] & H) == 0) iso |= (1ULL << v);
        }
        if (iso) {
            H &= ~iso;
            continue;
        }
        int best_v = -1;
        int best_score = -1;
        u64 alive_I = I_mask & ~(outS | outQpeel);
        t = srcs;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int degH = __builtin_popcountll(D.out[v] & H);
            int hitI = __builtin_popcountll(D.out[v] & alive_I);
            int score = degH * 4 + hitI * 2;
            if (score > best_score) {
                best_score = score;
                best_v = v;
            }
        }
        Qpeel |= (1ULL << best_v);
        outQpeel |= D.out[best_v];
        H &= ~((1ULL << best_v) | (D.out[best_v] & H));
    }
    int a_peel = __builtin_popcountll(I_mask & ~(outS | outQpeel));
    int Qpeel_cnt = __builtin_popcountll(Qpeel);
    int removed = D.n - __builtin_popcountll(H);
    int peel_margin = removed - 2 * (S_cnt + Qpeel_cnt + a_peel);
    return {pure_margin, peel_margin, removed, S_cnt, Qpeel_cnt, a_pure, a_peel, H};
}

PeelResult eval_arc_peel(const Digraph& D, int u, int v) {
    u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
    u64 X = (1ULL << u) | (1ULL << v);
    u64 NpX = X | D.out[u] | D.out[v];
    u64 rem0 = full & ~NpX;
    u64 S_mask = 0;
    u64 tmp = rem0;
    while (tmp) {
        int w = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        if ((D.in[w] & rem0) == 0) S_mask |= (1ULL << w);
    }
    u64 outS = 0;
    tmp = S_mask;
    while (tmp) {
        int s = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        outS |= D.out[s];
    }
    u64 U = NpX | S_mask | outS;
    int a_pure = ((X & outS) == X) ? 0 : 1;
    int S_cnt = __builtin_popcountll(S_mask);
    int pure_margin = __builtin_popcountll(U) - 2 * (S_cnt + a_pure);

    u64 H = full & ~U;
    u64 Qpeel = 0;
    u64 outQpeel = 0;
    while (H) {
        u64 srcs = 0;
        u64 t = H;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in[w] & H) == 0) srcs |= (1ULL << w);
        }
        if (!srcs) break;
        u64 iso = 0;
        t = srcs;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.out[w] & H) == 0) iso |= (1ULL << w);
        }
        if (iso) {
            H &= ~iso;
            continue;
        }
        int best_w = -1, best_deg = -1;
        t = srcs;
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            int degH = __builtin_popcountll(D.out[w] & H);
            if (degH > best_deg) {
                best_deg = degH;
                best_w = w;
            }
        }
        Qpeel |= (1ULL << best_w);
        outQpeel |= D.out[best_w];
        H &= ~((1ULL << best_w) | (D.out[best_w] & H));
    }
    int a_peel = ((X & (outS | outQpeel)) == X) ? 0 : 1;
    int Qpeel_cnt = __builtin_popcountll(Qpeel);
    int removed = D.n - __builtin_popcountll(H);
    int peel_margin = removed - 2 * (S_cnt + Qpeel_cnt + a_peel);
    return {pure_margin, peel_margin, removed, S_cnt, Qpeel_cnt, a_pure, a_peel, H};
}

struct Summary {
    int t1_pure = -1e9, t1_peel = -1e9;
    int t2_is_pure = -1e9, t2_is_peel = -1e9;
    int t2_arc_pure = -1e9, t2_arc_peel = -1e9;
    int all_is_pure = -1e9, all_is_peel = -1e9;
    long long is_count = 0;
};

Summary evaluate_digraph(const Digraph& D, bool check_all_is = false, long long max_is = 500000) {
    Summary s;
    for (int u = 0; u < D.n; ++u) {
        auto r = eval_is_peel(D, 1ULL << u);
        s.t1_pure = max(s.t1_pure, r.pure_margin);
        s.t1_peel = max(s.t1_peel, r.peel_margin);
    }
    s.t2_is_pure = s.t1_pure;
    s.t2_is_peel = s.t1_peel;
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
            auto r = eval_is_peel(D, (1ULL << u) | (1ULL << v));
            s.t2_is_pure = max(s.t2_is_pure, r.pure_margin);
            s.t2_is_peel = max(s.t2_is_peel, r.peel_margin);
        }
    }
    for (int u = 0; u < D.n; ++u) {
        u64 t = D.out[u];
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            auto r = eval_arc_peel(D, u, v);
            s.t2_arc_pure = max(s.t2_arc_pure, r.pure_margin);
            s.t2_arc_peel = max(s.t2_arc_peel, r.peel_margin);
        }
    }
    if (check_all_is) {
        vector<u64> adj(D.n, 0);
        for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u] | (1ULL << u);
        function<void(int, u64, u64)> dfs = [&](int idx, u64 cur, u64 avail) {
            if (s.is_count >= max_is) return;
            if (cur) {
                s.is_count++;
                auto r = eval_is_peel(D, cur);
                s.all_is_pure = max(s.all_is_pure, r.pure_margin);
                s.all_is_peel = max(s.all_is_peel, r.peel_margin);
            }
            u64 rem = avail & (~((1ULL << idx) - 1ULL));
            while (rem) {
                int v = __builtin_ctzll(rem);
                rem &= rem - 1;
                dfs(v + 1, cur | (1ULL << v), avail & ~adj[v]);
                if (s.is_count >= max_is) return;
            }
        };
        u64 full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1ULL));
        dfs(0, 0, full);
    }
    return s;
}

Digraph make_reg_tourn(int m) {
    Digraph D(m);
    if (m == 7) {
        int qr[] = {1, 2, 4};
        for (int i = 0; i < 7; ++i)
            for (int d : qr) D.add_arc(i, (i + d) % 7);
    } else if (m == 11) {
        int qr[] = {1, 3, 4, 5, 9};
        for (int i = 0; i < 11; ++i)
            for (int d : qr) D.add_arc(i, (i + d) % 11);
    } else {
        for (int i = 0; i < m; ++i)
            for (int d = 1; d <= (m - 1) / 2; ++d) D.add_arc(i, (i + d) % m);
    }
    return D;
}

Digraph make_tourn_sinks(int m, int q) {
    Digraph T = make_reg_tourn(m);
    Digraph D(m * (q + 1));
    for (int u = 0; u < m; ++u)
        for (int v = 0; v < m; ++v)
            if (T.has_arc(u, v)) D.add_arc(u, v);
    for (int u = 0; u < m; ++u)
        for (int j = 0; j < q; ++j)
            D.add_arc(u, m + u * q + j);
    return D;
}

Digraph make_tourn_partners(int m, int q, int shift) {
    Digraph T = make_reg_tourn(m);
    Digraph D(m * (q + 1));
    for (int u = 0; u < m; ++u)
        for (int v = 0; v < m; ++v)
            if (T.has_arc(u, v)) D.add_arc(u, v);
    for (int u = 0; u < m; ++u) {
        int tgt = (u + shift) % m;
        for (int j = 0; j < q; ++j) {
            int p = m + u * q + j;
            D.add_arc(u, p);
            D.add_arc(p, tgt);
        }
    }
    return D;
}

Digraph make_ck_ir_partners(int k, int r, int q, int shift) {
    int base = k * r;
    Digraph D(base * (q + 1));
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                D.add_arc(c * r + a, nc * r + b);
    }
    for (int c = 0; c < k; ++c) {
        int tc = (c + shift) % k;
        for (int a = 0; a < r; ++a) {
            int u = c * r + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                D.add_arc(p, tc * r + a);
            }
        }
    }
    return D;
}

Digraph make_ck_ir_partners_all(int k, int r, int q, int shift) {
    int base = k * r;
    Digraph D(base * (q + 1));
    for (int c = 0; c < k; ++c) {
        int nc = (c + 1) % k;
        for (int a = 0; a < r; ++a)
            for (int b = 0; b < r; ++b)
                D.add_arc(c * r + a, nc * r + b);
    }
    for (int c = 0; c < k; ++c) {
        int tc = (c + shift) % k;
        for (int a = 0; a < r; ++a) {
            int u = c * r + a;
            for (int j = 0; j < q; ++j) {
                int p = base + u * q + j;
                D.add_arc(u, p);
                for (int b = 0; b < r; ++b)
                    D.add_arc(p, tc * r + b);
            }
        }
    }
    return D;
}

void print_row(const string& name, const Digraph& D, const Summary& s, bool has_all = false) {
    cout << left << setw(28) << name
         << " n=" << setw(2) << D.n
         << " ori=" << D.is_oriented()
         << " sf=" << D.is_source_free()
         << " snkF=" << D.is_sink_free()
         << " d1snk=" << D.sinks_have_indeg1()
         << " D+=" << setw(2) << D.max_out()
         << " D-=" << setw(2) << D.max_in()
         << " | t1:" << setw(3) << s.t1_pure << "/" << setw(3) << s.t1_peel
         << " t2IS:" << setw(3) << s.t2_is_pure << "/" << setw(3) << s.t2_is_peel
         << " arc:" << setw(3) << s.t2_arc_pure << "/" << setw(3) << s.t2_arc_peel;
    if (has_all) {
        cout << " allIS(" << s.is_count << "):" << setw(3) << s.all_is_pure << "/" << setw(3) << s.all_is_peel;
    }
    cout << "\n";
}

int main() {
    cout << "=== 1. SINK-BEARING (d^-(z)=1) TOURNAMENT + q-SINKS ===\n";
    for (int m : {3, 5, 7, 9}) {
        for (int q : {1, 2, 3, 4}) {
            if (m * (q + 1) > 60) continue;
            auto D = make_tourn_sinks(m, q);
            bool do_all = (D.n <= 28);
            auto s = evaluate_digraph(D, do_all);
            print_row("T" + to_string(m) + "+" + to_string(q) + "sinks", D, s, do_all);
        }
    }

    cout << "\n=== 2. SINK-FREE TOURNAMENT + q-PARTNERS ===\n";
    for (int m : {5, 7, 9}) {
        for (int q : {2, 3, 4}) {
            if (m * (q + 1) > 60) continue;
            for (int sh = 1; sh <= min(3, m - 1); ++sh) {
                auto D = make_tourn_partners(m, q, sh);
                bool do_all = (D.n <= 22);
                auto s = evaluate_digraph(D, do_all);
                if (s.t1_peel <= 3 || s.t2_arc_peel <= 3 || (m == 5 && q == 3 && sh == 1))
                    print_row("T" + to_string(m) + "+" + to_string(q) + "p(sh=" + to_string(sh) + ")", D, s, do_all);
            }
        }
    }

    cout << "\n=== 3. SINK-FREE C_k[I_r] + q-PARTNERS ===\n";
    for (int k : {3, 4, 5}) {
        for (int r : {2, 3}) {
            for (int q : {1, 2, 3}) {
                if (k * r * (q + 1) > 60) continue;
                for (int sh = 1; sh < k; ++sh) {
                    auto D1 = make_ck_ir_partners(k, r, q, sh);
                    auto s1 = evaluate_digraph(D1, false);
                    if (s1.t1_peel <= 1 || s1.t2_arc_pure <= 0 || s1.t2_arc_peel <= 1)
                        print_row("C" + to_string(k) + "[I" + to_string(r) + "]+" + to_string(q) + "p1(sh" + to_string(sh) + ")", D1, s1, false);
                    auto D2 = make_ck_ir_partners_all(k, r, q, sh);
                    auto s2 = evaluate_digraph(D2, false);
                    if (s2.t1_peel <= 1 || s2.t2_arc_pure <= 0 || s2.t2_arc_peel <= 1)
                        print_row("C" + to_string(k) + "[I" + to_string(r) + "]+" + to_string(q) + "pA(sh" + to_string(sh) + ")", D2, s2, false);
                }
            }
        }
    }
    return 0;
}
