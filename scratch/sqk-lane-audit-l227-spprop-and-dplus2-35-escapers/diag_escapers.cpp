#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n = 0;
    uint32_t out[32] = {};
    uint32_t in[32] = {};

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
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    int num_arcs() const {
        int c = 0;
        for (int i = 0; i < n; i++) c += __builtin_popcount(out[i]);
        return c;
    }
    Digraph induced_remove(uint32_t rem_mask) const {
        Digraph H;
        int map_v[32];
        int k = 0;
        for (int i = 0; i < n; i++) {
            if (!((rem_mask >> i) & 1u)) map_v[i] = k++;
            else map_v[i] = -1;
        }
        H.n = k;
        for (int i = 0; i < n; i++) {
            if (map_v[i] < 0) continue;
            uint32_t m = out[i] & ~rem_mask;
            while (m) {
                int j = __builtin_ctz(m);
                m &= m - 1;
                H.add_arc(map_v[i], map_v[j]);
            }
        }
        return H;
    }
};

bool is_sc(const Digraph& D) {
    if (D.n <= 1) return true;
    auto bfs = [&](bool rev) {
        uint32_t vis = 1u;
        queue<int> q;
        q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            uint32_t nxt = (rev ? D.in[u] : D.out[u]) & ~vis;
            while (nxt) {
                int v = __builtin_ctz(nxt);
                nxt &= nxt - 1;
                vis |= (1u << v);
                q.push(v);
            }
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
        for (int i = 0; i < D.n; i++) {
            for (int j = 0; j < D.n; j++) {
                code = (code << 1) | ((D.out[p[i]] >> p[j]) & 1u);
            }
        }
        if (code < best) best = code;
    } while (next_permutation(p, p + D.n));
    return best;
}

vector<Digraph> gen_all_n6_orisc_dplus2() {
    vector<Digraph> res;
    unordered_set<uint64_t> seen;
    Digraph D;
    D.n = 6;
    vector<uint32_t> choices[6];
    for (int u = 0; u < 6; u++) {
        for (int v = 0; v < 6; v++) if (v != u) choices[u].push_back(1u << v);
        for (int v = 0; v < 6; v++) if (v != u)
            for (int w = v + 1; w < 6; w++) if (w != u)
                choices[u].push_back((1u << v) | (1u << w));
    }
    function<void(int)> dfs = [&](int u) {
        if (u == 6) {
            if (!D.is_sf()) return;
            if (!is_sc(D)) return;
            uint64_t c = canonical_n6(D);
            if (seen.insert(c).second) res.push_back(D);
            return;
        }
        for (uint32_t m : choices[u]) {
            bool ok = true;
            uint32_t t = m;
            while (t) {
                int v = __builtin_ctz(t); t &= t - 1;
                if (v < u && ((D.out[v] >> u) & 1u)) { ok = false; break; }
            }
            if (!ok) continue;
            D.out[u] = m;
            t = m;
            while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] |= (1u << u); }
            dfs(u + 1);
            t = m;
            while (t) { int v = __builtin_ctz(t); t &= t - 1; D.in[v] &= ~(1u << u); }
            D.out[u] = 0;
        }
    };
    dfs(0);
    return res;
}

struct SPState {
    uint8_t s[32];
};

struct SPContext {
    int n;
    uint32_t out[32], in[32], adj[32], in1[32], in2[32];
    SPContext(const Digraph& D) : n(D.n) {
        for (int i = 0; i < n; i++) {
            out[i] = D.out[i];
            in[i] = D.in[i];
            adj[i] = out[i] | in[i];
            in1[i] = in[i] | (1u << i);
        }
        for (int i = 0; i < n; i++) {
            uint32_t m = in1[i];
            uint32_t t = in[i];
            while (t) {
                int u = __builtin_ctz(t); t &= t - 1;
                m |= in[u];
            }
            in2[i] = m;
        }
    }

    bool sp_prop(SPState& st) const {
        bool changed = true;
        while (changed) {
            changed = false;
            uint32_t can1 = 0, can2 = 0, can12 = 0, in12 = 0;
            for (int i = 0; i < n; i++) {
                if (st.s[i] == 0) return false;
                if (st.s[i] & 2) can1 |= (1u << i);
                if (st.s[i] & 4) can2 |= (1u << i);
                if (st.s[i] & 6) can12 |= (1u << i);
                if (st.s[i] == 2 || st.s[i] == 4 || st.s[i] == 6) in12 |= (1u << i);
            }
            // Rule 1: Independence
            for (int i = 0; i < n; i++) {
                if (st.s[i] == 2) {
                    uint32_t m = adj[i] & can1;
                    while (m) {
                        int j = __builtin_ctz(m); m &= m - 1;
                        st.s[j] &= ~2;
                        if (st.s[j] == 0) return false;
                        changed = true;
                    }
                } else if (st.s[i] == 4) {
                    uint32_t m = adj[i] & can2;
                    while (m) {
                        int j = __builtin_ctz(m); m &= m - 1;
                        st.s[j] &= ~4;
                        if (st.s[j] == 0) return false;
                        changed = true;
                    }
                }
            }
            if (changed) continue;
            // Rule 2: 1-coverage
            for (int i = 0; i < n; i++) {
                uint32_t c = in1[i] & can12;
                if (c == 0) return false;
                if ((c & (c - 1)) == 0) {
                    int w = __builtin_ctz(c);
                    if (st.s[w] & 1) {
                        st.s[w] &= ~1;
                        if (st.s[w] == 0) return false;
                        changed = true;
                    }
                }
            }
            if (changed) continue;
            // Rule 3: 2-reachability
            for (int i = 0; i < n; i++) {
                uint32_t r1 = in2[i] & can1;
                if (r1 == 0) return false;
                if ((r1 & (r1 - 1)) == 0) {
                    int w = __builtin_ctz(r1);
                    if (st.s[w] != 2) { st.s[w] = 2; changed = true; }
                }
                uint32_t r2 = in2[i] & can2;
                if (r2 == 0) return false;
                if ((r2 & (r2 - 1)) == 0) {
                    int w = __builtin_ctz(r2);
                    if (st.s[w] != 4) { st.s[w] = 4; changed = true; }
                }
            }
            if (changed) continue;
            // Rule 4: Adjacent forced-in-(Q1 U Q2) pair kills common neighbors
            uint32_t m1 = in12;
            while (m1) {
                int u = __builtin_ctz(m1); m1 &= m1 - 1;
                uint32_t m2 = adj[u] & in12;
                m2 &= ~((1u << (u + 1)) - 1u);
                while (m2) {
                    int v = __builtin_ctz(m2); m2 &= m2 - 1;
                    uint32_t common = adj[u] & adj[v] & can12;
                    while (common) {
                        int z = __builtin_ctz(common); common &= common - 1;
                        if (st.s[z] & 6) {
                            st.s[z] &= ~6;
                            if (st.s[z] == 0) return false;
                            changed = true;
                        }
                    }
                }
            }
        }
        return true;
    }

    bool sp_prop2(SPState& st) const {
        if (!sp_prop(st)) return false;
        bool changed = true;
        while (changed) {
            changed = false;
            for (int x = 0; x < n; x++) {
                if (__builtin_popcount(st.s[x]) <= 1) continue;
                uint8_t uni[32] = {};
                int sat_cnt = 0;
                for (int b = 0; b < 3; b++) {
                    if (!((st.s[x] >> b) & 1)) continue;
                    SPState br = st;
                    br.s[x] = (1u << b);
                    if (sp_prop(br)) {
                        sat_cnt++;
                        for (int i = 0; i < n; i++) uni[i] |= br.s[i];
                    }
                }
                if (sat_cnt == 0) return false;
                for (int i = 0; i < n; i++) {
                    uint8_t ns = st.s[i] & uni[i];
                    if (ns != st.s[i]) {
                        st.s[i] = ns;
                        if (ns == 0) return false;
                        changed = true;
                    }
                }
                if (changed) {
                    if (!sp_prop(st)) return false;
                    break;
                }
            }
        }
        return true;
    }
};

bool run_prop(const SPContext& ctx, SPState st, int level) {
    if (level == 1) return ctx.sp_prop(st);
    return ctx.sp_prop2(st);
}

SPState init_state(int n) {
    SPState st;
    for (int i = 0; i < n; i++) st.s[i] = 7;
    return st;
}

bool check_svd(const Digraph& D, int u, int level) {
    Digraph H = D.induced_remove(1u << u);
    if (!H.is_sf()) return false;
    int n = D.n, map_v[32], k = 0;
    for (int i = 0; i < n; i++) map_v[i] = (i == u ? -1 : k++);
    uint32_t Au = 0, Bu = 0;
    for (int i = 0; i < n; i++) {
        if (i == u) continue;
        if (D.has_arc(i, u)) Au |= (1u << map_v[i]);
        if (D.has_arc(u, i)) Bu |= (1u << map_v[i]);
    }
    uint32_t Ru = Au, t = Au;
    while (t) { int a = __builtin_ctz(t); t &= t - 1; Ru |= H.in[a]; }
    SPContext ctx(H);
    {
        SPState st = init_state(H.n);
        uint32_t m = Ru;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; st.s[v] &= ~6; }
        if (run_prop(ctx, st, level)) return false;
    }
    {
        uint32_t remB = Bu & ~Ru;
        while (remB) {
            int b = __builtin_ctz(remB); remB &= remB - 1;
            SPState st = init_state(H.n);
            uint32_t m = Ru;
            while (m) { int v = __builtin_ctz(m); m &= m - 1; st.s[v] &= ~2; }
            st.s[b] &= 2;
            if (run_prop(ctx, st, level)) return false;
        }
    }
    {
        SPState base = init_state(H.n);
        uint32_t m = Au;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; base.s[v] &= ~6; }
        if (run_prop(ctx, base, level)) {
            uint32_t remB = Bu & ~Au;
            vector<int> bs;
            while (remB) { bs.push_back(__builtin_ctz(remB)); remB &= remB - 1; }
            for (size_t i = 0; i < bs.size(); i++) {
                for (size_t j = i + 1; j < bs.size(); j++) {
                    SPState st = base;
                    st.s[bs[i]] &= 2;
                    st.s[bs[j]] &= 4;
                    if (run_prop(ctx, st, level)) return false;
                }
            }
        }
    }
    return true;
}

bool check_arcdel(const Digraph& D, int a, int b, int level) {
    if (!D.has_arc(a, b)) return false;
    if (__builtin_popcount(D.in[b]) <= 1) return false;
    Digraph H = D;
    H.del_arc(a, b);
    SPContext ctx(H);
    SPState st = init_state(H.n);
    st.s[a] = 2; st.s[b] = 2;
    return !run_prop(ctx, st, level);
}

bool check_pair_arcdel(const Digraph& D, int a1, int b1, int a2, int b2, int level) {
    Digraph H = D;
    H.del_arc(a1, b1);
    H.del_arc(a2, b2);
    if (!H.is_sf()) return false;
    SPContext ctx(H);
    SPState st1 = init_state(H.n);
    st1.s[a1] = 2; st1.s[b1] = 2;
    if (run_prop(ctx, st1, level)) return false;
    SPState st2 = init_state(H.n);
    st2.s[a2] = 2; st2.s[b2] = 2;
    if (run_prop(ctx, st2, level)) return false;
    return true;
}

bool find_subpath3(const Digraph& D, Digraph& outH) {
    for (int x = 0; x < D.n; x++) {
        if (__builtin_popcount(D.in[x]) != 1 || __builtin_popcount(D.out[x]) != 1) continue;
        int a = __builtin_ctz(D.in[x]);
        int y = __builtin_ctz(D.out[x]);
        if (y == a || __builtin_popcount(D.in[y]) != 1 || __builtin_popcount(D.out[y]) != 1) continue;
        int z = __builtin_ctz(D.out[y]);
        if (z == a || z == x || __builtin_popcount(D.in[z]) != 1 || __builtin_popcount(D.out[z]) != 1) continue;
        int b = __builtin_ctz(D.out[z]);
        if (b == a || b == x || b == y) continue;
        uint32_t rem = (1u << x) | (1u << y) | (1u << z);
        int map_v[32], k = 0;
        for (int i = 0; i < D.n; i++) map_v[i] = ((rem >> i) & 1u) ? -1 : k++;
        outH = D.induced_remove(rem);
        outH.add_arc(map_v[a], map_v[b]);
        return true;
    }
    return false;
}

bool find_subpath2(const Digraph& D, int level, Digraph& outH) {
    for (int x = 0; x < D.n; x++) {
        if (__builtin_popcount(D.in[x]) != 1 || __builtin_popcount(D.out[x]) != 1) continue;
        int a = __builtin_ctz(D.in[x]);
        int y = __builtin_ctz(D.out[x]);
        if (y == a || __builtin_popcount(D.in[y]) != 1 || __builtin_popcount(D.out[y]) != 1) continue;
        int b = __builtin_ctz(D.out[y]);
        if (b == a || b == x) continue;
        uint32_t rem = (1u << x) | (1u << y);
        int map_v[32], k = 0;
        for (int i = 0; i < D.n; i++) map_v[i] = ((rem >> i) & 1u) ? -1 : k++;
        Digraph H = D.induced_remove(rem);
        H.add_arc(map_v[a], map_v[b]);
        SPContext ctx(H);
        SPState st = init_state(H.n);
        st.s[map_v[a]] = 1;
        st.s[map_v[b]] = 2;
        uint32_t ina = H.in[map_v[a]];
        while (ina) { int w = __builtin_ctz(ina); ina &= ina - 1; st.s[w] &= ~4; }
        if (!run_prop(ctx, st, level)) { outH = H; return true; }
    }
    return false;
}

bool check_2vd_spprop(const Digraph& D, int u, int v, int level, bool only_peel_dom = false) {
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

    int budget = 50;
    function<bool(SPState)> refute = [&](SPState st) -> bool {
        if (!run_prop(ctx, st, level)) return true;
        if (budget <= 0) return false;
        uint32_t can1 = 0, can2 = 0, can12 = 0;
        for (int i = 0; i < H.n; i++) {
            if (st.s[i] & 2) can1 |= (1u << i);
            if (st.s[i] & 4) can2 |= (1u << i);
            if (st.s[i] & 6) can12 |= (1u << i);
        }
        auto must_hit1 = [&](uint32_t M) {
            if ((M & can1) == 0) return false;
            SPState t = st;
            uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~2; }
            return !run_prop(ctx, t, level);
        };
        auto must_hit2 = [&](uint32_t M) {
            if ((M & can2) == 0) return false;
            SPState t = st;
            uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~4; }
            return !run_prop(ctx, t, level);
        };
        auto must_hit12 = [&](uint32_t M) {
            if ((M & can12) == 0) return false;
            SPState t = st;
            uint32_t m = M;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; t.s[w] &= ~6; }
            return !run_prop(ctx, t, level);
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
                vector<Prereq> reqs;
                int cost = 0;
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
                while (m) {
                    int w = __builtin_ctz(m); m &= m - 1;
                    SPState nt = st; nt.s[w] &= 2; budget--;
                    if (!refute(nt)) return false;
                }
            } else if (pr.type == 1) {
                uint32_t m = pr.mask;
                while (m) {
                    int w = __builtin_ctz(m); m &= m - 1;
                    SPState nt = st; nt.s[w] &= 4; budget--;
                    if (!refute(nt)) return false;
                }
            } else if (pr.type == 2) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~2; }
                budget--;
                if (!refute(nt)) return false;
            } else if (pr.type == 3) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~4; }
                budget--;
                if (!refute(nt)) return false;
            } else if (pr.type == 4) {
                SPState nt = st; uint32_t m = pr.mask;
                while (m) { int w = __builtin_ctz(m); m &= m - 1; nt.s[w] &= ~6; }
                budget--;
                if (!refute(nt)) return false;
            }
        }
        return true;
    };
    return refute(init_state(H.n));
}

struct EngineConfig {
    int prop_level = 1;
    bool use_2vd = false;
    bool use_pair_arcdel = false;
    bool use_peel_dom = true;
};

bool reduce_to_base(Digraph D, const EngineConfig& cfg, string* trace = nullptr) {
    while (D.n > 4) {
        bool reduced = false;
        Digraph H;
        if (find_subpath3(D, H)) { if (trace) *trace += "SubPath3 "; D = H; reduced = true; continue; }
        if (find_subpath2(D, cfg.prop_level, H)) { if (trace) *trace += "SubPath2 "; D = H; reduced = true; continue; }
        for (int u = 0; u < D.n; u++) {
            if (check_svd(D, u, cfg.prop_level)) {
                if (trace) *trace += "SVD ";
                D = D.induced_remove(1u << u);
                reduced = true; break;
            }
        }
        if (reduced) continue;
        if (cfg.use_peel_dom) {
            for (int u = 0; u < D.n && !reduced; u++)
                for (int v = 0; v < D.n && !reduced; v++)
                    if (u != v && check_2vd_spprop(D, u, v, cfg.prop_level, true)) {
                        if (trace) *trace += "PeelDom ";
                        D = D.induced_remove((1u << u) | (1u << v));
                        reduced = true;
                    }
            if (reduced) continue;
        }
        for (int a = 0; a < D.n && !reduced; a++) {
            uint32_t m = D.out[a];
            while (m) {
                int b = __builtin_ctz(m); m &= m - 1;
                if (check_arcdel(D, a, b, cfg.prop_level)) {
                    if (trace) *trace += "ArcDel ";
                    D.del_arc(a, b);
                    reduced = true; break;
                }
            }
        }
        if (reduced) continue;
        if (cfg.use_2vd) {
            for (int u = 0; u < D.n && !reduced; u++)
                for (int v = u + 1; v < D.n && !reduced; v++)
                    if (check_2vd_spprop(D, u, v, cfg.prop_level, false)) {
                        if (trace) *trace += "2VD ";
                        D = D.induced_remove((1u << u) | (1u << v));
                        reduced = true;
                    }
            if (reduced) continue;
        }
        if (cfg.use_pair_arcdel) {
            vector<pair<int,int>> arcs;
            for (int a = 0; a < D.n; a++)
                for (int b = 0; b < D.n; b++)
                    if (D.has_arc(a, b)) arcs.push_back({a, b});
            for (size_t i = 0; i < arcs.size() && !reduced; i++)
                for (size_t j = i + 1; j < arcs.size() && !reduced; j++)
                    if (check_pair_arcdel(D, arcs[i].first, arcs[i].second, arcs[j].first, arcs[j].second, cfg.prop_level)) {
                        if (trace) *trace += "PairArcDel ";
                        D.del_arc(arcs[i].first, arcs[i].second);
                        D.del_arc(arcs[j].first, arcs[j].second);
                        reduced = true;
                    }
            if (reduced) continue;
        }
        break;
    }
    return D.n <= 4;
}

int main() {
    auto all6 = gen_all_n6_orisc_dplus2();
    cout << "Total n=6 OriSC Delta^+<=2 classes: " << all6.size() << "\n";
    vector<pair<string, EngineConfig>> configs = {
        {"L227 SP-Prop (lvl1)", {1, false, false, true}},
        {"SP-Prop2 (lvl2)", {2, false, false, true}},
        {"SP-Prop (lvl1) + 2VD", {1, true, false, true}},
        {"SP-Prop2 (lvl2) + 2VD", {2, true, false, true}},
        {"SP-Prop2 (lvl2) + 2VD + PairArcDel", {2, true, true, true}},
    };
    for (auto& [name, cfg] : configs) {
        int pass = 0;
        vector<int> esc;
        for (int i = 0; i < (int)all6.size(); i++) {
            if (reduce_to_base(all6[i], cfg)) pass++;
            else esc.push_back(i);
        }
        cout << name << ": " << pass << "/" << all6.size()
             << " (" << fixed << setprecision(2) << 100.0 * pass / all6.size()
             << "%), escapers = " << esc.size() << "\n";
        if (name == "SP-Prop2 (lvl2) + 2VD + PairArcDel" && !esc.empty()) {
            cout << "  Remaining escapers (" << esc.size() << "):\n";
            for (int idx : esc) {
                const auto& D = all6[idx];
                cout << "    #" << idx << " (m=" << D.num_arcs() << "):";
                for (int u = 0; u < D.n; u++) {
                    cout << " " << u << "->";
                    bool first = true;
                    for (int v = 0; v < D.n; v++) if (D.has_arc(u, v)) {
                        if (!first) cout << ",";
                        cout << v; first = false;
                    }
                }
                cout << "\n";
            }
        }
    }
    return 0;
}
