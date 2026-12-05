#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[32] = {};
    uint32_t in[32] = {};
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf() const { for (int i = 0; i < n; i++) if (in[i] == 0) return false; return true; }
    int num_arcs() const { int c = 0; for (int i = 0; i < n; i++) c += __builtin_popcount(out[i]); return c; }
    Digraph induced_remove(uint32_t rem_mask) const {
        Digraph H; int map_v[32], k = 0;
        for (int i = 0; i < n; i++) map_v[i] = ((rem_mask >> i) & 1u) ? -1 : k++;
        H.n = k;
        for (int i = 0; i < n; i++) {
            if (map_v[i] < 0) continue;
            uint32_t m = out[i] & ~rem_mask;
            while (m) { int j = __builtin_ctz(m); m &= m - 1; H.add_arc(map_v[i], map_v[j]); }
        }
        return H;
    }
};

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    auto bfs = [&](bool rev) {
        uint32_t vis = 1u; queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); nxt &= nxt - 1; vis |= (1u << v); q.push(v); }
        }
        return vis == ((1u << D.n) - 1u);
    };
    return bfs(false) && bfs(true);
}

uint64_t canonical_n6(const Digraph& D) {
    int p[6] = {0,1,2,3,4,5};
    uint64_t best = UINT64_MAX;
    do {
        uint64_t code = 0;
        for (int i = 0; i < D.n; i++)
            for (int j = 0; j < D.n; j++)
                code = (code << 1) | ((D.out[p[i]] >> p[j]) & 1u);
        if (code < best) best = code;
    } while (next_permutation(p, p + D.n));
    return best;
}

vector<Digraph> gen_all_n6_orisc_dplus2() {
    vector<Digraph> res; unordered_set<uint64_t> seen; Digraph D; D.n = 6;
    vector<uint32_t> choices[6];
    for (int u = 0; u < 6; u++) {
        for (int v = 0; v < 6; v++) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < 6; v++) if (v != u)
            for (int w = v + 1; w < 6; w++) if (w != u) choices[u].push_back((1u << v) | (1u << w));
    }
    function<void(int)> dfs = [&](int u) {
        if (u == 6) {
            if (!D.is_sf() || !is_sc(D)) return;
            if (seen.insert(canonical_n6(D)).second) res.push_back(D);
            return;
        }
        for (uint32_t m : choices[u]) {
            bool ok = true; uint32_t t = m;
            while (t) { int v = __builtin_ctz(t); t &= t - 1; if (v < u && ((D.out[v] >> u) & 1u)) { ok = false; break; } }
            if (!ok) continue;
            D.out[u] = m;
            t = m; while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] |= (1u << u); }
            dfs(u + 1);
            t = m; while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] &= ~(1u << u); }
            D.out[u] = 0;
        }
    };
    dfs(0);
    return res;
}

struct SPState { uint8_t s[32]; };
struct SPContext {
    int n;
    uint32_t out[32], in[32], adj[32], in1[32], in2[32];
    SPContext(const Digraph& D) : n(D.n) {
        for (int i = 0; i < n; i++) {
            out[i] = D.out[i]; in[i] = D.in[i]; adj[i] = out[i] | in[i]; in1[i] = in[i] | (1u << i);
        }
        for (int i = 0; i < n; i++) {
            uint32_t m = in1[i], t = in[i];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= in[u]; }
            in2[i] = m;
        }
    }
    bool sp_prop(SPState& st, bool use_max) const {
        bool changed = true;
        while (changed) {
            changed = false;
            uint32_t can1 = 0, can2 = 0, can12 = 0, in12 = 0;
            for (int i = 0; i < n; i++) {
                if (st.s[i] == 0) return false;
                if (st.s[i] & 2) can1 |= (1u << i);
                if (st.s[i] & 4) can2 |= (1u << i);
                if (st.s[i] & 6) can12 |= (1u << i);
                if ((st.s[i] & 1) == 0) in12 |= (1u << i);
            }
            for (int i = 0; i < n; i++) {
                if (st.s[i] == 2) {
                    uint32_t m = adj[i] & can1;
                    while (m) { int j = __builtin_ctz(m); m &= m - 1; st.s[j] &= ~2; if (!st.s[j]) return false; changed = true; }
                } else if (st.s[i] == 4) {
                    uint32_t m = adj[i] & can2;
                    while (m) { int j = __builtin_ctz(m); m &= m - 1; st.s[j] &= ~4; if (!st.s[j]) return false; changed = true; }
                }
            }
            if (changed) continue;
            for (int i = 0; i < n; i++) {
                uint32_t c = in1[i] & can12;
                if (!c) return false;
                if ((c & (c - 1)) == 0) {
                    int w = __builtin_ctz(c);
                    if (st.s[w] & 1) { st.s[w] &= ~1; if (!st.s[w]) return false; changed = true; }
                }
            }
            if (changed) continue;
            for (int i = 0; i < n; i++) {
                uint32_t r1 = in2[i] & can1;
                if (!r1) return false;
                if ((r1 & (r1 - 1)) == 0) { int w = __builtin_ctz(r1); if (st.s[w] != 2) { st.s[w] = 2; changed = true; } }
                uint32_t r2 = in2[i] & can2;
                if (!r2) return false;
                if ((r2 & (r2 - 1)) == 0) { int w = __builtin_ctz(r2); if (st.s[w] != 4) { st.s[w] = 4; changed = true; } }
            }
            if (changed) continue;
            uint32_t m1 = in12;
            while (m1) {
                int u = __builtin_ctz(m1); m1 &= m1 - 1;
                uint32_t m2 = adj[u] & in12 & ~((1u << (u + 1)) - 1u);
                while (m2) {
                    int v = __builtin_ctz(m2); m2 &= m2 - 1;
                    uint32_t common = adj[u] & adj[v] & can12;
                    while (common) {
                        int z = __builtin_ctz(common); common &= common - 1;
                        if (st.s[z] & 6) { st.s[z] &= ~6; if (!st.s[z]) return false; changed = true; }
                    }
                }
            }
            if (changed) continue;
            if (use_max) {
                for (int i = 0; i < n; i++) {
                    uint32_t nb1 = adj[i] & can1, nb2 = adj[i] & can2;
                    if (nb1 == 0 || nb2 == 0) {
                        if (st.s[i] & 1) { st.s[i] &= ~1; if (!st.s[i]) return false; changed = true; }
                    }
                    if (st.s[i] == 1) {
                        if (nb1 == 0 || nb2 == 0) return false;
                        if ((nb1 & (nb1 - 1)) == 0) { int w = __builtin_ctz(nb1); if (st.s[w] != 2) { st.s[w] = 2; changed = true; } }
                        if ((nb2 & (nb2 - 1)) == 0) { int w = __builtin_ctz(nb2); if (st.s[w] != 4) { st.s[w] = 4; changed = true; } }
                    }
                }
            }
        }
        return true;
    }
};

SPState init_state(int n) { SPState st; for (int i = 0; i < n; i++) st.s[i] = 7; return st; }

bool check_nid_sp(const Digraph& D, int v) {
    Digraph H = D.induced_remove(1u << v);
    if (!H.is_sf()) return false;
    for (int u = 0; u < D.n; u++) {
        if (u == v || D.has_arc(u, v) || D.has_arc(v, u)) continue;
        if ((D.in[u] & ~D.in[v]) == 0 && (D.out[v] & ~D.out[u]) == 0) return true;
    }
    return false;
}

bool check_svd(const Digraph& D, int u, bool use_max) {
    Digraph H = D.induced_remove(1u << u);
    if (!H.is_sf()) return false;
    int map_v[32], k = 0;
    for (int i = 0; i < D.n; i++) map_v[i] = (i == u ? -1 : k++);
    uint32_t Au = 0, Bu = 0;
    for (int i = 0; i < D.n; i++) {
        if (i == u) continue;
        if (D.has_arc(i, u)) Au |= (1u << map_v[i]);
        if (D.has_arc(u, i)) Bu |= (1u << map_v[i]);
    }
    uint32_t Ru = Au, t = Au;
    while (t) { int a = __builtin_ctz(t); t &= t - 1; Ru |= H.in[a]; }
    SPContext ctx(H);
    {
        SPState st = init_state(H.n); uint32_t m = Ru;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; st.s[v] &= ~6; }
        if (ctx.sp_prop(st, use_max)) return false;
    }
    {
        uint32_t remB = Bu & ~Ru;
        while (remB) {
            int b = __builtin_ctz(remB); remB &= remB - 1;
            SPState st = init_state(H.n); uint32_t m = Ru;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; st.s[v] &= ~2; }
            st.s[b] &= 2;
            if (ctx.sp_prop(st, use_max)) return false;
        }
    }
    {
        SPState base = init_state(H.n); uint32_t m = Au;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; base.s[v] &= ~6; }
        if (ctx.sp_prop(base, use_max)) {
            uint32_t remB = Bu & ~Au; vector<int> bs;
            while (remB) { bs.push_back(__builtin_ctz(remB)); remB &= remB - 1; }
            for (size_t i = 0; i < bs.size(); i++)
                for (size_t j = i + 1; j < bs.size(); j++) {
                    SPState st = base; st.s[bs[i]] &= 2; st.s[bs[j]] &= 4;
                    if (ctx.sp_prop(st, use_max)) return false;
                }
        }
    }
    return true;
}

bool check_arcdel_repair(const Digraph& D, int a, int b, bool use_max, bool allow_repair) {
    if (!D.has_arc(a, b) || __builtin_popcount(D.in[b]) <= 1) return false;
    Digraph H = D; H.del_arc(a, b);
    SPContext ctx(H);
    SPState base = init_state(H.n);
    base.s[a] = 2; base.s[b] = 2;
    if (!ctx.sp_prop(base, use_max)) return true;
    if (!allow_repair) return false;

    SPContext ctxD(D);
    uint32_t npp_b = 0, m = D.out[b];
    while (m) { int c = __builtin_ctz(m); m &= m - 1; npp_b |= D.out[c]; }
    uint32_t r_a = (1u << a) | D.out[a];
    m = D.out[a];
    while (m) { int c = __builtin_ctz(m); m &= m - 1; r_a |= D.out[c]; }
    npp_b &= ~r_a;

    m = npp_b;
    while (m) {
        int d = __builtin_ctz(m); m &= m - 1;
        uint32_t reachers = ctxD.in2[d] & ~(1u << b);
        SPState st = base; uint32_t r = reachers;
        while (r) { int w = __builtin_ctz(r); r &= r - 1; st.s[w] &= ~2; }
        if (ctx.sp_prop(st, use_max)) return false;
    }
    uint32_t nb_D = (D.out[b] | D.in[b]) & ~(1u << a);
    m = D.out[b];
    while (m) {
        int c = __builtin_ctz(m); m &= m - 1;
        uint32_t covs = ctxD.in1[c] & ~(1u << b);
        SPState st_c = base; uint32_t r = covs;
        while (r) { int w = __builtin_ctz(r); r &= r - 1; st_c.s[w] &= ~6; }
        if (!ctx.sp_prop(st_c, use_max)) continue;
        uint32_t mz = nb_D;
        while (mz) {
            int z = __builtin_ctz(mz); mz &= mz - 1;
            SPState st_cz = st_c; st_cz.s[z] &= 4;
            if (ctx.sp_prop(st_cz, use_max)) return false;
        }
    }
    return true;
}

bool check_2vd(const Digraph& D, int u, int v, bool use_max, bool only_peel_dom) {
    if (only_peel_dom) {
        if (!D.has_arc(u, v)) return false;
        if ((D.out[u] & ~(D.out[v] | (1u << v))) != 0) return false;
    }
    uint32_t rem = (1u << u) | (1u << v);
    Digraph H = D.induced_remove(rem);
    if (!H.is_sf()) return false;
    int map_v[32], k = 0;
    for (int i = 0; i < D.n; i++) map_v[i] = ((rem >> i) & 1u) ? -1 : k++;
    uint32_t Au = 0, Bu = 0, Av = 0, Bv = 0;
    for (int i = 0; i < D.n; i++) {
        if ((rem >> i) & 1u) continue;
        int mi = map_v[i];
        if (D.has_arc(i, u)) Au |= (1u << mi);
        if (D.has_arc(u, i)) Bu |= (1u << mi);
        if (D.has_arc(i, v)) Av |= (1u << mi);
        if (D.has_arc(v, i)) Bv |= (1u << mi);
    }
    uint32_t Su = Au | Bu, Sv = Av | Bv;
    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
    auto two_in = [&](uint32_t A) {
        uint32_t R = A, t = A;
        while (t) { int a = __builtin_ctz(t); t &= t - 1; R |= H.in[a]; }
        return R;
    };
    uint32_t Ru = two_in(Au) | (vu ? Av : 0u);
    uint32_t Rv = two_in(Av) | (uv ? Au : 0u);
    SPContext ctx(H);
    int budget = 60;
    function<bool(SPState)> refute = [&](SPState st) -> bool {
        if (!ctx.sp_prop(st, use_max)) return true;
        if (budget <= 0) return false;
        uint32_t can1 = 0, can2 = 0, can12 = 0;
        for (int i = 0; i < H.n; i++) {
            if (st.s[i] & 2) can1 |= (1u << i);
            if (st.s[i] & 4) can2 |= (1u << i);
            if (st.s[i] & 6) can12 |= (1u << i);
        }
        auto must_hit1 = [&](uint32_t M) {
            if ((M & can1) == 0) return false;
            SPState t = st; uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~2; }
            return !ctx.sp_prop(t, use_max);
        };
        auto must_hit2 = [&](uint32_t M) {
            if ((M & can2) == 0) return false;
            SPState t = st; uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~4; }
            return !ctx.sp_prop(t, use_max);
        };
        auto must_hit12 = [&](uint32_t M) {
            if ((M & can12) == 0) return false;
            SPState t = st; uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~6; }
            return !ctx.sp_prop(t, use_max);
        };
        int best_cost = 999, best_cu = -1;
        struct Prereq { int type; uint32_t mask; };
        vector<Prereq> best_reqs;
        bool mh1_Ru = must_hit1(Ru), mh2_Ru = must_hit2(Ru);
        bool mh1_Rv = must_hit1(Rv), mh2_Rv = must_hit2(Rv);
        bool mh12_Au = must_hit12(Au), mh12_Av = must_hit12(Av);
        for (int cu = 0; cu < 3; cu++) {
            for (int cv = 0; cv < 3; cv++) {
                if (cu > 0 && cu == cv && (uv || vu)) continue;
                vector<Prereq> reqs; int cost = 0;
                if (cu == 1 && (can1 & Su)) { reqs.push_back({0, can1 & Su}); cost += __builtin_popcount(can1 & Su); }
                if (cu == 2 && (can2 & Su)) { reqs.push_back({1, can2 & Su}); cost += __builtin_popcount(can2 & Su); }
                if (cv == 1 && (can1 & Sv)) { reqs.push_back({0, can1 & Sv}); cost += __builtin_popcount(can1 & Sv); }
                if (cv == 2 && (can2 & Sv)) { reqs.push_back({1, can2 & Sv}); cost += __builtin_popcount(can2 & Sv); }
                if (cu == 0 && !(vu && cv > 0) && !mh12_Au) { reqs.push_back({4, Au}); cost += 1; }
                if (cv == 0 && !(uv && cu > 0) && !mh12_Av) { reqs.push_back({4, Av}); cost += 1; }
                if (cu != 1 && !(vu && cv == 1) && !mh1_Ru) { reqs.push_back({2, Ru}); cost += 1; }
                if (cu != 2 && !(vu && cv == 2) && !mh2_Ru) { reqs.push_back({3, Ru}); cost += 1; }
                if (cv != 1 && !(uv && cu == 1) && !mh1_Rv) { reqs.push_back({2, Rv}); cost += 1; }
                if (cv != 2 && !(uv && cu == 2) && !mh2_Rv) { reqs.push_back({3, Rv}); cost += 1; }
                if (reqs.empty()) return true;
                if (cost < best_cost) { best_cost = cost; best_cu = cu; best_reqs = reqs; }
            }
        }
        if (best_cu < 0) return false;
        for (auto& pr : best_reqs) {
            if (pr.type == 0) {
                uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; SPState nt = st; nt.s[w] &= 2; budget--; if (!refute(nt)) return false; }
            } else if (pr.type == 1) {
                uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; SPState nt = st; nt.s[w] &= 4; budget--; if (!refute(nt)) return false; }
            } else if (pr.type == 2) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~2; }
                budget--; if (!refute(nt)) return false;
            } else if (pr.type == 3) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~4; }
                budget--; if (!refute(nt)) return false;
            } else if (pr.type == 4) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~6; }
                budget--; if (!refute(nt)) return false;
            }
        }
        return true;
    };
    return refute(init_state(H.n));
}

bool find_subpath3(const Digraph& D, Digraph& outH) {
    for (int x = 0; x < D.n; x++) {
        if (__builtin_popcount(D.in[x]) != 1 || __builtin_popcount(D.out[x]) != 1) continue;
        int a = __builtin_ctz(D.in[x]), y = __builtin_ctz(D.out[x]);
        if (y == a || __builtin_popcount(D.in[y]) != 1 || __builtin_popcount(D.out[y]) != 1) continue;
        int z = __builtin_ctz(D.out[y]);
        if (z == a || z == x || __builtin_popcount(D.in[z]) != 1 || __builtin_popcount(D.out[z]) != 1) continue;
        int b = __builtin_ctz(D.out[z]);
        if (b == a || b == x || b == y) continue;
        uint32_t rem = (1u << x) | (1u << y) | (1u << z);
        int map_v[32], k = 0;
        for (int i = 0; i < D.n; i++) map_v[i] = ((rem >> i) & 1u) ? -1 : k++;
        outH = D.induced_remove(rem); outH.add_arc(map_v[a], map_v[b]);
        return true;
    }
    return false;
}

bool find_subpath2(const Digraph& D, bool use_max, Digraph& outH) {
    for (int x = 0; x < D.n; x++) {
        if (__builtin_popcount(D.in[x]) != 1 || __builtin_popcount(D.out[x]) != 1) continue;
        int a = __builtin_ctz(D.in[x]), y = __builtin_ctz(D.out[x]);
        if (y == a || __builtin_popcount(D.in[y]) != 1 || __builtin_popcount(D.out[y]) != 1) continue;
        int b = __builtin_ctz(D.out[y]);
        if (b == a || b == x) continue;
        uint32_t rem = (1u << x) | (1u << y);
        int map_v[32], k = 0;
        for (int i = 0; i < D.n; i++) map_v[i] = ((rem >> i) & 1u) ? -1 : k++;
        Digraph H = D.induced_remove(rem); H.add_arc(map_v[a], map_v[b]);
        SPContext ctx(H); SPState st = init_state(H.n);
        st.s[map_v[a]] = 1; st.s[map_v[b]] = 2;
        uint32_t ina = H.in[map_v[a]];
        while (ina) { int w = __builtin_ctz(ina); ina &= ina - 1; st.s[w] &= ~4; }
        if (!ctx.sp_prop(st, use_max)) { outH = H; return true; }
    }
    return false;
}

bool reduce_greedy(Digraph D, bool use_max, bool allow_repair, bool use_2vd) {
    while (D.n > 4) {
        bool reduced = false;
        Digraph H;
        if (find_subpath3(D, H)) { D = H; continue; }
        if (find_subpath2(D, use_max, H)) { D = H; continue; }
        for (int u = 0; u < D.n; u++) if (check_svd(D, u, use_max)) { D = D.induced_remove(1u << u); reduced = true; break; }
        if (reduced) continue;
        for (int v = 0; v < D.n; v++) if (check_nid_sp(D, v)) { D = D.induced_remove(1u << v); reduced = true; break; }
        if (reduced) continue;
        for (int u = 0; u < D.n && !reduced; u++)
            for (int v = 0; v < D.n && !reduced; v++)
                if (u != v && check_2vd(D, u, v, use_max, true)) { D = D.induced_remove((1u << u) | (1u << v)); reduced = true; }
        if (reduced) continue;
        for (int a = 0; a < D.n && !reduced; a++) {
            uint32_t m = D.out[a];
            while (m) {
                int b = __builtin_ctz(m); m &= m - 1;
                if (check_arcdel_repair(D, a, b, use_max, allow_repair)) { D.del_arc(a, b); reduced = true; break; }
            }
        }
        if (reduced) continue;
        if (use_2vd) {
            for (int u = 0; u < D.n && !reduced; u++)
                for (int v = u + 1; v < D.n && !reduced; v++)
                    if (check_2vd(D, u, v, use_max, false)) { D = D.induced_remove((1u << u) | (1u << v)); reduced = true; }
            if (reduced) continue;
        }
        break;
    }
    return D.n <= 4;
}

Digraph gen_random_orisc_dplus2(int n, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n;
        for (int u = 0; u < n; u++) {
            int deg = (rng() % 3 == 0) ? 1 : 2;
            vector<int> cands;
            for (int v = 0; v < n; v++) if (v != u && !D.has_arc(v, u)) cands.push_back(v);
            if ((int)cands.size() < deg) { D.n = 0; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int k = 0; k < deg; k++) D.add_arc(u, cands[k]);
        }
        if (D.n == n && D.is_sf() && is_sc(D)) return D;
    }
}

Digraph gen_random_dminus2(int n, bool oriented, mt19937& rng) {
    while (true) {
        Digraph D; D.n = n;
        for (int v = 0; v < n; v++) {
            int deg = (rng() % 3 == 0) ? 1 : 2;
            vector<int> cands;
            for (int u = 0; u < n; u++) if (u != v && (!oriented || !D.has_arc(v, u))) cands.push_back(u);
            if ((int)cands.size() < deg) { D.n = 0; break; }
            shuffle(cands.begin(), cands.end(), rng);
            for (int k = 0; k < deg; k++) D.add_arc(cands[k], v);
        }
        if (D.n == n && D.is_sf() && is_sc(D)) return D;
    }
}

int main() {
    auto all6 = gen_all_n6_orisc_dplus2();
    int p_l227 = 0, p_max = 0, p_rep = 0, p_2vd = 0;
    vector<int> esc;
    for (int i = 0; i < (int)all6.size(); i++) {
        if (reduce_greedy(all6[i], false, false, false)) p_l227++;
        if (reduce_greedy(all6[i], true, false, false)) p_max++;
        if (reduce_greedy(all6[i], true, true, false)) p_rep++;
        if (reduce_greedy(all6[i], true, true, true)) p_2vd++;
        else esc.push_back(i);
    }
    cout << "=== Exhaustive n=6 OriSC Delta^+ <= 2 (638 classes) ===\n";
    cout << "L227 SP-Prop:                      " << p_l227 << "/638 (" << fixed << setprecision(2) << 100.0*p_l227/638 << "%)\n";
    cout << "SP-MaxProp:                        " << p_max  << "/638 (" << 100.0*p_max/638  << "%)\n";
    cout << "SP-MaxProp + ArcDel-Repair:        " << p_rep  << "/638 (" << 100.0*p_rep/638  << "%)\n";
    cout << "SP-MaxProp + ArcDel-Repair + 2VD:  " << p_2vd  << "/638 (" << 100.0*p_2vd/638  << "%), esc=" << esc.size() << "\n";
    for (int idx : esc) {
        const auto& D = all6[idx];
        cout << "  Escaper #" << idx << " (m=" << D.num_arcs() << "):";
        for (int u = 0; u < D.n; u++) {
            cout << " " << u << "->";
            bool f = true;
            for (int v = 0; v < D.n; v++) if (D.has_arc(u, v)) { if (!f) cout << ","; cout << v; f = false; }
        }
        cout << "\n";
    }

    mt19937 rng(20261205);
    const int N = 1000;
    cout << "\n=== Random OriSC Delta^+ <= 2 (N=" << N << "/size) ===\n";
    for (int n = 7; n <= 12; n++) {
        int c0 = 0, c1 = 0, c2 = 0;
        for (int t = 0; t < N; t++) {
            Digraph D = gen_random_orisc_dplus2(n, rng);
            if (reduce_greedy(D, false, false, false)) c0++;
            if (reduce_greedy(D, true, false, false)) c1++;
            if (reduce_greedy(D, true, true, false)) c2++;
        }
        cout << "  n=" << setw(2) << n << ": SP-Prop=" << setw(4) << c0 << " (" << setw(6) << 100.0*c0/N << "%)"
             << " | SP-MaxProp=" << setw(4) << c1 << " (" << setw(6) << 100.0*c1/N << "%)"
             << " | +ArcDel-Repair=" << setw(4) << c2 << " (" << setw(6) << 100.0*c2/N << "%)\n";
    }

    cout << "\n=== Random OriSC Delta^- <= 2 (N=" << N << "/size) ===\n";
    for (int n = 6; n <= 12; n++) {
        int c0 = 0, c1 = 0, c2 = 0;
        for (int t = 0; t < N; t++) {
            Digraph D = gen_random_dminus2(n, true, rng);
            if (reduce_greedy(D, false, false, false)) c0++;
            if (reduce_greedy(D, true, false, false)) c1++;
            if (reduce_greedy(D, true, true, false)) c2++;
        }
        cout << "  n=" << setw(2) << n << ": SP-Prop=" << setw(4) << c0 << " (" << setw(6) << 100.0*c0/N << "%)"
             << " | SP-MaxProp=" << setw(4) << c1 << " (" << setw(6) << 100.0*c1/N << "%)"
             << " | +ArcDel-Repair=" << setw(4) << c2 << " (" << setw(6) << 100.0*c2/N << "%)\n";
    }

    cout << "\n=== Random GenSC Delta^- <= 2 (N=" << N << "/size) ===\n";
    for (int n = 6; n <= 12; n++) {
        int c0 = 0, c1 = 0, c2 = 0;
        for (int t = 0; t < N; t++) {
            Digraph D = gen_random_dminus2(n, false, rng);
            if (reduce_greedy(D, false, false, false)) c0++;
            if (reduce_greedy(D, true, false, false)) c1++;
            if (reduce_greedy(D, true, true, false)) c2++;
        }
        cout << "  n=" << setw(2) << n << ": SP-Prop=" << setw(4) << c0 << " (" << setw(6) << 100.0*c0/N << "%)"
             << " | SP-MaxProp=" << setw(4) << c1 << " (" << setw(6) << 100.0*c1/N << "%)"
             << " | +ArcDel-Repair=" << setw(4) << c2 << " (" << setw(6) << 100.0*c2/N << "%)\n";
    }
    return 0;
}
