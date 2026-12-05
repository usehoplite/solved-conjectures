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
    bool is_dag(Mask S) const {
        Mask rem = S;
        while (rem) {
            Mask srcs = 0;
            Mask tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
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
            Mask srcs = 0;
            Mask tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & rem) == 0) srcs |= (1u << v);
            }
            if (!srcs) return 0;
            K |= srcs;
            Mask kill = srcs;
            tmp = srcs;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                kill |= (out[v] & rem);
            }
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
    Mask thm33_U(Mask V1, Mask* K1_out = nullptr, Mask* K2_out = nullptr, Mask* K1s_out = nullptr) const {
        Mask all = (1u << n) - 1;
        Mask V2 = all ^ V1;
        Mask K1 = dag_kernel(V1);
        Mask K2 = dag_kernel(V2);
        Mask W = V2 & ~(K2 | nplus_closed(K1) | nminus_open(K1));
        Mask KW = dag_kernel(W);
        Mask K1s = K1 | KW;
        if (K1_out) *K1_out = K1;
        if (K2_out) *K2_out = K2;
        if (K1s_out) *K1s_out = K1s;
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
                int x = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                Mask nV1 = V1 | (1u << x);
                if (is_cross_in_covered(nV1)) {
                    V1 = nV1;
                    changed = true;
                    break;
                }
            }
        }
        return V1;
    }
    // mode 0: pure block-swap (lowest s in U)
    // mode 1: grow + block-swap (lowest s in U)
    // mode 2: pure block-swap (source of D[U])
    // mode 3: grow + block-swap (source of D[U])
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
                if (trace_out) {
                    trace_out->assign(hist.begin() + seen[V1], hist.end());
                }
                return 0;
            }
            seen[V1] = step;
            hist.push_back(V1);
            Mask V2 = all ^ V1;
            int s = -1;
            if (mode == 2 || mode == 3) {
                Mask tmp = U;
                while (tmp) {
                    int x = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    if ((in[x] & U) == 0) { s = x; break; }
                }
            } else {
                s = __builtin_ctz(U);
            }
            Mask Sv = 0;
            Mask tmp = V1;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                if ((in[v] & V2) == (1u << s)) Sv |= (1u << v);
            }
            V1 = (V1 & ~Sv) | (1u << s);
        }
        return -1;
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
    mt19937_64 rng(999232);
    cout << "=== ADVERSARIAL SA MAXIMIZING BLOCK-SWAP STEPS / SEEKING CYCLES ===\n";
    for (int mode : {0, 2, 1, 3}) {
        cout << "\n--- Mode " << mode << " ---\n";
        for (int n : {6, 8, 10, 12}) {
            int best_steps = -1;
            int cycles_found = 0;
            Digraph best_D(n);
            Mask best_V1 = 0;
            vector<Mask> best_trace;
            for (int restart = 0; restart < 150; restart++) {
                Mask V1 = 0;
                vector<int> p1, p2;
                bool oriented = (restart % 2 == 1);
                double pd = (restart % 3 == 0) ? 0.2 : ((restart % 3 == 1) ? 0.5 : 0.8);
                double pc = (restart % 4 == 0) ? 0.15 : 0.3;
                Digraph D = gen_random_2dicol(n, rng, pd, pc, oriented, V1, p1, p2);
                int cur_st = 0;
                vector<Mask> tr;
                int cur_res = D.run_block_swap(V1, mode, 100, &cur_st, &tr);
                int cur_score = (cur_res == 0) ? 1000 : cur_st;
                if (cur_res == 0) {
                    cycles_found++;
                    if (best_steps < 1000) { best_steps = 1000; best_D = D; best_V1 = V1; best_trace = tr; }
                } else if (cur_st > best_steps) {
                    best_steps = cur_st; best_D = D; best_V1 = V1; best_trace = tr;
                }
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
                        cand.out[u] &= ~(1u << v);
                        cand.in[v] &= ~(1u << u);
                    } else {
                        if (oriented && (cand.out[v] & (1u << u))) continue;
                        cand.add_arc(u, v);
                    }
                    if (!cand.is_source_free()) continue;
                    int st = 0;
                    vector<Mask> ctr;
                    int res = cand.run_block_swap(V1, mode, 100, &st, &ctr);
                    int sc = (res == 0) ? 1000 : st;
                    if (res == 0) {
                        cycles_found++;
                        if (best_steps < 1000) { best_steps = 1000; best_D = cand; best_V1 = V1; best_trace = ctr; }
                        break;
                    }
                    if (sc >= cur_score || uniform_real_distribution<double>(0, 1)(rng) < 0.05) {
                        D = cand; cur_score = sc;
                        if (sc > best_steps) { best_steps = sc; best_D = cand; best_V1 = V1; best_trace = ctr; }
                    }
                }
                if (cycles_found > 0) break;
            }
            cout << "  n=" << n << ": max_steps=" << best_steps << " cycles=" << cycles_found << "\n";
            if (cycles_found > 0) {
                cout << "    CYCLE (len=" << best_trace.size() << "): "; best_D.print(cout);
                cout << "    cycle V1 masks:"; for (Mask m : best_trace) cout << " " << m; cout << "\n";
            } else if (best_steps >= 4) {
                cout << "    longest trace (len=" << best_trace.size() << "): "; best_D.print(cout);
            }
        }
    }
    return 0;
}
