#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    vector<Mask> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        Mask vis = 1;
        queue<int> q; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            Mask nxt = out[u] & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); nxt &= nxt - 1; vis |= (1u << v); q.push(v); }
        }
        if (vis != (1u << n) - 1) return false;
        vis = 1; q.push(0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            Mask nxt = in[u] & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); nxt &= nxt - 1; vis |= (1u << v); q.push(v); }
        }
        return vis == (1u << n) - 1;
    }
    bool is_dag(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return false;
            rem &= ~srcs;
        }
        return true;
    }
    Mask dag_kernel(Mask S) const {
        Mask rem = S, K = 0;
        while (rem) {
            Mask srcs = 0, tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return 0;
            K |= srcs;
            Mask kill = srcs;
            tmp = srcs;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; kill |= (out[v] & rem); }
            rem &= ~kill;
        }
        return K;
    }
    Mask nplus_closed(Mask S) const {
        Mask res = S, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    Mask nplus_open(Mask S) const {
        Mask res = 0, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[v]; }
        return res;
    }
    Mask nminus_open(Mask S) const {
        Mask res = 0, tmp = S;
        while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; res |= in[v]; }
        return res;
    }
    Mask nplus2_closed(Mask S) const { return nplus_closed(nplus_closed(S)); }
    bool is_cross_in_covered(Mask V1) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        if (!is_dag(V1) || !is_dag(V2)) return false;
        return (V1 & ~nplus_open(V2)) == 0;
    }
    Mask thm33_U(Mask V1) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        Mask K1 = dag_kernel(V1);
        Mask K2 = dag_kernel(V2);
        Mask W = V2 & ~(K2 | nplus_closed(K1) | nminus_open(K1));
        Mask KW = dag_kernel(W);
        Mask K1s = K1 | KW;
        return all & ~nplus2_closed(K1s);
    }
    Mask make_cross_in_covered(Mask V1) const {
        Mask all = (1u << n) - 1;
        while (true) {
            Mask V2 = all ^ V1;
            Mask uncov = V1 & ~nplus_open(V2);
            if (!uncov) break;
            V1 &= ~uncov;
        }
        return V1;
    }
    Mask greedy_grow(Mask V1) const {
        Mask all = (1u << n) - 1;
        bool changed = true;
        while (changed) {
            changed = false;
            Mask V2 = all ^ V1;
            Mask tmp = V2;
            while (tmp) {
                int x = __builtin_ctz(tmp); tmp &= tmp - 1;
                Mask nV1 = V1 | (1u << x);
                if (is_cross_in_covered(nV1)) {
                    V1 = nV1; changed = true; break;
                }
            }
        }
        return V1;
    }
    int run_block_swap(Mask V1, int mode, int max_steps = 100, int* steps_out = nullptr, vector<Mask>* trace_out = nullptr) const {
        Mask all = (1u << n) - 1;
        V1 = make_cross_in_covered(V1);
        unordered_map<Mask, int> seen;
        vector<Mask> hist;
        for (int step = 0; step < max_steps; step++) {
            if (mode == 1 || mode == 3) V1 = greedy_grow(V1);
            Mask U = thm33_U(V1);
            if (U == 0) {
                if (steps_out) *steps_out = step;
                if (trace_out) { hist.push_back(V1); *trace_out = hist; }
                return 1;
            }
            if (seen.count(V1)) {
                if (steps_out) *steps_out = step;
                if (trace_out) trace_out->assign(hist.begin() + seen[V1], hist.end());
                return 0;
            }
            seen[V1] = step;
            hist.push_back(V1);
            Mask V2 = all ^ V1;
            int s = -1;
            if (mode == 2 || mode == 3) {
                Mask tmp = U;
                while (tmp) {
                    int x = __builtin_ctz(tmp); tmp &= tmp - 1;
                    if ((in[x] & U) == 0) { s = x; break; }
                }
            } else {
                s = __builtin_ctz(U);
            }
            Mask Sv = 0, tmp = V1;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if ((in[v] & V2) == (1u << s)) Sv |= (1u << v);
            }
            V1 = (V1 & ~Sv) | (1u << s);
        }
        return -1;
    }
    int count_strong_p_pairs() const {
        vector<Mask> qks;
        Mask all = (1u << n) - 1;
        function<void(int, Mask, Mask)> gen = [&](int idx, Mask cur, Mask avail) {
            if (nplus2_closed(cur) == all) qks.push_back(cur);
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                if (v < idx) continue;
                gen(v + 1, cur | (1u << v), avail & ~(out[v] | in[v]));
            }
        };
        gen(0, 0, all);
        int cnt = 0, m = qks.size();
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                if ((qks[i] & qks[j]) == 0) cnt++;
        return cnt;
    }
    uint64_t canon6() const {
        int p[6] = {0,1,2,3,4,5};
        uint64_t best = UINT64_MAX;
        do {
            uint64_t code = 0;
            for (int i = 0; i < 6; i++)
                for (int j = 0; j < 6; j++)
                    if (out[p[i]] & (1u << p[j])) code |= (1ULL << (i * 6 + j));
            if (code < best) best = code;
        } while (next_permutation(p, p + 6));
        return best;
    }
    void print(ostream& os) const {
        os << "n=" << n << " arcs:";
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++)
                if (out[u] & (1u << v)) os << " " << u << "->" << v;
        os << "\n";
    }
};

Digraph gen_random_2dicol(int n, mt19937_64& rng, double p_dag, double p_cross, bool oriented, Mask& init_V1,
                          vector<int>& p1, vector<int>& p2) {
    while (true) {
        int k = uniform_int_distribution<int>(1, n - 1)(rng);
        vector<int> perm(n);
        iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        Mask V1 = 0;
        for (int i = 0; i < k; i++) V1 |= (1u << perm[i]);
        Digraph D(n);
        bernoulli_distribution bd(p_dag), bc(p_cross), coin(0.5);
        for (int i = 0; i < k; i++)
            for (int j = i + 1; j < k; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = k; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (bd(rng)) D.add_arc(perm[i], perm[j]);
        for (int i = 0; i < k; i++)
            for (int j = k; j < n; j++) {
                if (oriented) {
                    if (bc(rng)) {
                        if (coin(rng)) D.add_arc(perm[i], perm[j]);
                        else D.add_arc(perm[j], perm[i]);
                    }
                } else {
                    if (bc(rng)) D.add_arc(perm[i], perm[j]);
                    if (bc(rng)) D.add_arc(perm[j], perm[i]);
                }
            }
        bool ok = true;
        for (int idx = 0; idx < n; idx++) {
            int v = perm[idx];
            if (D.in[v] == 0) {
                vector<int> cands;
                if (idx < k) {
                    for (int j = k; j < n; j++)
                        if (!oriented || !(D.out[v] & (1u << perm[j]))) cands.push_back(perm[j]);
                } else {
                    for (int i = 0; i < k; i++)
                        if (!oriented || !(D.out[v] & (1u << perm[i]))) cands.push_back(perm[i]);
                }
                if (cands.empty()) { ok = false; break; }
                int u = cands[uniform_int_distribution<int>(0, (int)cands.size() - 1)(rng)];
                D.add_arc(u, v);
            }
        }
        if (ok && D.is_source_free()) {
            init_V1 = V1;
            p1.assign(perm.begin(), perm.begin() + k);
            p2.assign(perm.begin() + k, perm.end());
            return D;
        }
    }
}

int main() {
    cout << "=== PART 1: Exhaustive n=6 OriSC Delta+<=2 ===\n";
    vector<vector<Mask>> out_choices(6);
    for (int u = 0; u < 6; u++) {
        for (int v = 0; v < 6; v++) if (v != u) out_choices[u].push_back(1u << v);
        for (int v = 0; v < 6; v++) if (v != u)
            for (int w = v + 1; w < 6; w++) if (w != u)
                out_choices[u].push_back((1u << v) | (1u << w));
    }
    unordered_set<uint64_t> seen_iso;
    vector<Digraph> classes6;
    Digraph cur(6);
    function<void(int)> bt = [&](int u) {
        if (u == 6) {
            if (!cur.is_source_free()) return;
            if (!cur.is_sc()) return;
            uint64_t c = cur.canon6();
            if (seen_iso.insert(c).second) classes6.push_back(cur);
            return;
        }
        for (Mask om : out_choices[u]) {
            bool digon = false;
            Mask tmp = om;
            while (tmp) {
                int v = __builtin_ctz(tmp); tmp &= tmp - 1;
                if (v < u && (cur.out[v] & (1u << u))) { digon = true; break; }
            }
            if (digon) continue;
            cur.out[u] = om;
            tmp = om;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; cur.in[v] |= (1u << u); }
            bt(u + 1);
            tmp = om;
            while (tmp) { int v = __builtin_ctz(tmp); tmp &= tmp - 1; cur.in[v] &= ~(1u << u); }
            cur.out[u] = 0;
        }
    };
    bt(0);
    cout << "Found " << classes6.size() << " n=6 OriSC Delta+<=2 classes\n";
    int total_cic_starts = 0;
    int mode_pass[4] = {0,0,0,0}, mode_cyc[4] = {0,0,0,0}, mode_maxst[4] = {0,0,0,0};
    for (const auto& D : classes6) {
        for (Mask V1 = 0; V1 < 64; V1++) {
            if (!D.is_cross_in_covered(V1)) continue;
            total_cic_starts++;
            for (int m = 0; m < 4; m++) {
                int st = 0;
                int r = D.run_block_swap(V1, m, 100, &st);
                if (r == 1) { mode_pass[m]++; mode_maxst[m] = max(mode_maxst[m], st); }
                else if (r == 0) mode_cyc[m]++;
            }
        }
    }
    cout << "Total (class, cross-in-covered V1) pairs: " << total_cic_starts << "\n";
    for (int m = 0; m < 4; m++) {
        cout << "  Mode " << m << ": pass=" << mode_pass[m] << " cyc=" << mode_cyc[m]
             << " max_steps=" << mode_maxst[m] << "\n";
    }

    cout << "\n=== PART 2: Heavy SA targeting Mode 1 & Mode 3 (Grow + Block-Swap) cycles ===\n";
    mt19937_64 rng(2329991);
    for (int mode : {1, 3}) {
        for (int n : {7, 8, 9, 10, 12}) {
            int best_st = -1, cycs = 0;
            Digraph cyc_D(n); vector<Mask> cyc_tr; Mask cyc_V1 = 0;
            for (int restart = 0; restart < 300; restart++) {
                Mask V1 = 0; vector<int> p1, p2;
                bool oriented = (restart % 2 == 1);
                Digraph D = gen_random_2dicol(n, rng, 0.35, 0.25, oriented, V1, p1, p2);
                int cur_st = 0; vector<Mask> tr;
                int cur_res = D.run_block_swap(V1, mode, 100, &cur_st, &tr);
                int cur_sc = (cur_res == 0) ? 1000 : cur_st;
                if (cur_res == 0) { cycs++; cyc_D = D; cyc_V1 = V1; cyc_tr = tr; break; }
                best_st = max(best_st, cur_st);
                for (int iter = 0; iter < 150; iter++) {
                    Digraph cand = D;
                    int typ = uniform_int_distribution<int>(0, 2)(rng);
                    int u = -1, v = -1;
                    if (typ == 0 && p1.size() >= 2) {
                        int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                        int b = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                        if (a == b) continue;
                        if (a > b) swap(a, b);
                        u = p1[a]; v = p1[b];
                    } else if (typ == 1 && p2.size() >= 2) {
                        int a = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                        int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                        if (a == b) continue;
                        if (a > b) swap(a, b);
                        u = p2[a]; v = p2[b];
                    } else {
                        int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                        int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                        if (rng() & 1) { u = p1[a]; v = p2[b]; }
                        else { u = p2[b]; v = p1[a]; }
                    }
                    if (cand.out[u] & (1u << v)) {
                        cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                    } else {
                        if (oriented && (cand.out[v] & (1u << u))) continue;
                        cand.add_arc(u, v);
                    }
                    if (!cand.is_source_free()) continue;
                    int st = 0; vector<Mask> ctr;
                    int res = cand.run_block_swap(V1, mode, 100, &st, &ctr);
                    if (res == 0) { cycs++; cyc_D = cand; cyc_V1 = V1; cyc_tr = ctr; break; }
                    if (st >= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                        D = cand; cur_sc = st; best_st = max(best_st, st);
                    }
                }
                if (cycs > 0) break;
            }
            cout << "  Mode " << mode << " n=" << n << ": max_steps=" << best_st << " cycles=" << cycs << "\n";
            if (cycs > 0) {
                cout << "    CYCLE (len=" << cyc_tr.size() << ", V1=" << cyc_V1 << "): "; cyc_D.print(cout);
                cout << "    cycle V1 masks:"; for (Mask m : cyc_tr) cout << " " << m; cout << "\n";
            }
        }
    }

    cout << "\n=== PART 3: SA minimizing Strong-P pair count on 2-dicolorable SF n=7..10 ===\n";
    for (int n : {7, 8, 9, 10}) {
        int min_sp = 1e9;
        Digraph best_D(n);
        for (int restart = 0; restart < 50; restart++) {
            Mask V1 = 0; vector<int> p1, p2;
            bool oriented = (restart % 2 == 1);
            Digraph D = gen_random_2dicol(n, rng, 0.4, 0.3, oriented, V1, p1, p2);
            int cur_sp = D.count_strong_p_pairs();
            if (cur_sp < min_sp) { min_sp = cur_sp; best_D = D; }
            for (int iter = 0; iter < 100; iter++) {
                Digraph cand = D;
                int typ = uniform_int_distribution<int>(0, 2)(rng);
                int u = -1, v = -1;
                if (typ == 0 && p1.size() >= 2) {
                    int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    if (a == b) continue;
                    if (a > b) swap(a, b);
                    u = p1[a]; v = p1[b];
                } else if (typ == 1 && p2.size() >= 2) {
                    int a = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    if (a == b) continue;
                    if (a > b) swap(a, b);
                    u = p2[a]; v = p2[b];
                } else {
                    int a = uniform_int_distribution<int>(0, (int)p1.size() - 1)(rng);
                    int b = uniform_int_distribution<int>(0, (int)p2.size() - 1)(rng);
                    if (rng() & 1) { u = p1[a]; v = p2[b]; }
                    else { u = p2[b]; v = p1[a]; }
                }
                if (cand.out[u] & (1u << v)) {
                    cand.out[u] &= ~(1u << v); cand.in[v] &= ~(1u << u);
                } else {
                    if (oriented && (cand.out[v] & (1u << u))) continue;
                    cand.add_arc(u, v);
                }
                if (!cand.is_source_free()) continue;
                int sp = cand.count_strong_p_pairs();
                if (sp < min_sp) { min_sp = sp; best_D = cand; }
                if (sp == 0) break;
                if (sp <= cur_sp || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                    D = cand; cur_sp = sp;
                }
            }
            if (min_sp == 0) break;
        }
        cout << "  n=" << n << ": min_strong_p_pairs=" << min_sp << "\n";
        if (min_sp <= 1) { cout << "    witness: "; best_D.print(cout); }
    }
    return 0;
}
