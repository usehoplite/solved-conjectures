#include <bits/stdc++.h>
using namespace std;

int modinv(int a, int p) {
    int res = 1, e = p - 2;
    long long b = a % p;
    while (e) {
        if (e & 1) res = (int)((res * b) % p);
        b = (b * b) % p;
        e >>= 1;
    }
    return res;
}

void check_primes_up_to(int MAXP) {
    vector<bool> is_p(MAXP + 1, true);
    is_p[0] = is_p[1] = false;
    for (int i = 2; i * i <= MAXP; ++i)
        if (is_p[i])
            for (int j = i * i; j <= MAXP; j += i) is_p[j] = false;

    int primes_checked = 0;
    int violations_all = 0;
    int violations_strict = 0;
    double worst_non3_ratio = 0.0;
    int worst_p = 0, worst_r = 0;

    for (int p = 11; p <= MAXP; ++p) {
        if (!is_p[p]) continue;
        primes_checked++;
        int half = (p - 1) / 2;
        int neg3 = p - 3;
        int neg3inv = (p - modinv(3, p)) % p;
        for (int r = 2; r <= p - 2; ++r) {
            int s = 0;
            int cur = 0;
            for (int v = 1; v <= half; ++v) {
                cur += r;
                if (cur >= p) cur -= p;
                s += (cur <= half ? 1 : -1);
            }
            int D = 2 * s;
            if (-3 * D > p - 1) violations_all++;
            if (r != neg3 && r != neg3inv) {
                if (-3 * D >= p - 1) violations_strict++;
                double ratio = (double)(-D) / (double)(p - 1);
                if (ratio > worst_non3_ratio) {
                    worst_non3_ratio = ratio;
                    worst_p = p;
                    worst_r = r;
                }
            }
        }
    }
    cout << "=== 1. Exact Prime Check (11 <= p <= " << MAXP << ") ===\n";
    cout << "  Primes checked: " << primes_checked << "\n";
    cout << "  Violations of D(r) >= -(p-1)/3 (all r): " << violations_all << "\n";
    cout << "  Violations of D(r) > -(p-1)/3 (r != -3, -3^-1): " << violations_strict << "\n";
    cout << "  Worst -D(r)/(p-1) for r != -3, -3^-1: " << fixed << setprecision(6)
         << worst_non3_ratio << " at p=" << worst_p << ", r=" << worst_r << "\n";
    cout << flush;
}

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

bool is_2conn(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    for (int skip = 0; skip < n; ++skip) {
        int start = (skip == 0 ? 1 : 0);
        uint32_t vis = (1u << start), q = (1u << start), forbid = (1u << skip);
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = (D.out[u] | D.in[u]) & ~vis & ~forbid; vis |= nxt; q |= nxt; }
        if ((vis | forbid) != all) return false;
    }
    return true;
}

bool is_acyclic_mask(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t sinks = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.out[v] & rem) == 0) sinks |= (1u << v);
        }
        if (!sinks) return false;
        rem ^= sinks;
    }
    return true;
}

bool is_2acyclic(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    for (uint32_t A = 1; A < (1u << n); A += 2) {
        if (is_acyclic_mask(D, A) && is_acyclic_mask(D, all ^ A)) return true;
    }
    return false;
}

vector<uint32_t> get_all_qks(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    vector<uint32_t> res;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbidden, uint32_t n1) {
        if (idx == n) {
            uint32_t cov = Q | n1;
            uint32_t n2 = 0;
            for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
            if ((cov | n2) == all) res.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, forbidden, n1);
        if (!((forbidden >> idx) & 1u)) {
            dfs(idx + 1, Q | (1u << idx), forbidden | (1u << idx) | D.out[idx] | D.in[idx], n1 | D.out[idx]);
        }
    };
    dfs(0, 0, 0, 0);
    return res;
}

struct Non2Eval {
    int num_qks, good_gen, good_pure, min_l2, min_l2_bad, min_l2_tot;
    int max_l1_bad, max_l1_tot;
};

Non2Eval eval_non2(const Digraph& D) {
    int n = D.n; uint32_t all = (1u << n) - 1;
    auto qks = get_all_qks(D);
    int m = (int)qks.size();
    vector<uint32_t> np(m);
    vector<int> l1sz(m), l2sz(m);
    int min_l2 = n + 1, max_l1 = -1;
    for (int i = 0; i < m; ++i) {
        uint32_t c = qks[i];
        for (uint32_t x = qks[i]; x; x &= x - 1) c |= D.out[__builtin_ctz(x)];
        np[i] = c;
        l1sz[i] = __builtin_popcount(c ^ qks[i]);
        l2sz[i] = n - __builtin_popcount(c);
        min_l2 = min(min_l2, l2sz[i]);
        max_l1 = max(max_l1, l1sz[i]);
    }
    Non2Eval e = {m, 0, 0, min_l2, 0, 0, 0, 0};
    for (int i = 0; i < m; ++i) {
        uint32_t L2 = all ^ np[i];
        bool g1 = false, g2 = false;
        for (int j = 0; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) {
                g1 = true;
                uint32_t K2 = qks[j] & L2;
                uint32_t npK2 = K2;
                for (uint32_t x = K2; x; x &= x - 1) npK2 |= D.out[__builtin_ctz(x)];
                if ((L2 & ~npK2) == 0) { g2 = true; break; }
            }
        }
        if (g1) e.good_gen++;
        if (g2) e.good_pure++;
        if (l2sz[i] == min_l2) { e.min_l2_tot++; if (!g1) e.min_l2_bad++; }
        if (l1sz[i] == max_l1) { e.max_l1_tot++; if (!g1) e.max_l1_bad++; }
    }
    return e;
}

bool mutate_non2(Digraph& D, mt19937& rng) {
    int n = D.n;
    int op = rng() % 3;
    if (op == 0) {
        int v = rng() % n;
        if (!D.in[v]) return false;
        vector<int> ins;
        for (uint32_t m = D.in[v]; m; m &= m - 1) ins.push_back(__builtin_ctz(m));
        int u_old = ins[rng() % ins.size()];
        int u_new = rng() % n;
        if (u_new == v || u_new == u_old || ((D.in[v] >> u_new) & 1u) || ((D.out[v] >> u_new) & 1u)) return false;
        D.del_arc(u_old, v); D.add_arc(u_new, v);
        if (is_sc(D) && is_2conn(D) && !is_2acyclic(D)) return true;
        D.del_arc(u_new, v); D.add_arc(u_old, v);
        return false;
    } else if (op == 1) {
        int v = rng() % n;
        if (__builtin_popcount(D.in[v]) <= 1) return false;
        vector<int> ins;
        for (uint32_t m = D.in[v]; m; m &= m - 1) ins.push_back(__builtin_ctz(m));
        int u = ins[rng() % ins.size()];
        D.del_arc(u, v);
        if (is_sc(D) && is_2conn(D) && !is_2acyclic(D)) return true;
        D.add_arc(u, v);
        return false;
    } else {
        int v = rng() % n;
        if (__builtin_popcount(D.in[v]) >= 3) return false;
        int u = rng() % n;
        if (u == v || ((D.in[v] >> u) & 1u) || ((D.out[v] >> u) & 1u)) return false;
        D.add_arc(u, v);
        return true;
    }
}

int main() {
    check_primes_up_to(4000);

    cout << "\n=== 2. Targeted SA on NON-2-ACYCLIC (chi_vec=3) 2-conn SC Delta^- <= 3 (n=9, 10) ===\n";
    mt19937 rng(2026);
    for (int n : {9, 10}) {
        // Seed from Circ(9, {1,4,6}) (for n=9) or Circ(9,{1,4,6}) + 1 vertex (for n=10)
        Digraph seed(n);
        if (n == 9) {
            for (int i = 0; i < 9; ++i) {
                seed.add_arc(i, (i + 1) % 9);
                seed.add_arc(i, (i + 4) % 9);
                seed.add_arc(i, (i + 6) % 9);
            }
        } else {
            // Use Core_C7_20arcs on {0..6} (from probe_t1_n7_all: unique 20-arc non-2-acyc 7v)
            // Reconstruct Core_C7_20arcs: take P7 on {0..6}, wait: let's build directly from known out-masks
            // Actually, in probe_t1_n7_all #4 was 20 arcs with d-=[2,3]; let's find one or use Circ(9,{1,4,6}) + vertex 9
            // Wait: if we keep ALL arcs of Circ(9,{1,4,6}) intact except nothing, vertex 9 needs an out-arc into {0..8},
            // which would give d^-=4 unless we use Core_C7_20arcs!
            // Let's take P7 = Circ(7,{1,2,4}) and delete 6->0 (so d^-(0)=2), Wait: is P7 - (6->0) 2-acyclic?
            // No, Core_C7_20arcs is T7^(2) minus 1 arc! Let's just use the exact non-2-acyc n=9 digraph from our earlier run:
            // out=[208,8,321,293,140,2,312,102,147] and add vertex 9! Or find a non-2-acyc 7v tournament - 1 arc.
            // Simplest: take P7 on {0..6}, flip 0->1 to 1->0 (Wait: T7^(2) is flipping one arc of P7? No, let's check!)
            // Actually, in our earlier run, n=9 worst non-2-acyc was out=[208,8,321,293,140,2,312,102,147] (3-in-reg).
            // Let's just start from P7 on {0..6} with 6->0 deleted? No, let's find Core_C7_20arcs by checking the 4 non-2-acyc 7v tourns!
            // Even faster: we know P7 has adj=[14,100,88,50,67,21,41]. Let's use Circ(9,{1,4,6}) + 1 vertex by deleting 2->0? No, check!
            int base9[9] = {208,8,321,293,140,2,312,102,147};
            for (int i = 0; i < 9; ++i)
                for (int j = 0; j < 9; ++j)
                    if ((base9[i] >> j) & 1) seed.add_arc(i, j);
            // Find an arc u->v whose deletion keeps base9 non-2-acyclic, and replace it with u->9->v!
            bool found_sub = false;
            for (int u = 0; u < 9 && !found_sub; ++u) {
                for (int v = 0; v < 9 && !found_sub; ++v) {
                    if (!((seed.out[u] >> v) & 1u)) continue;
                    seed.del_arc(u, v);
                    if (!is_2acyclic(seed)) {
                        seed.add_arc(u, 9);
                        seed.add_arc(9, v);
                        // add 2 more in-arcs to 9 from vertices not equal to u, v
                        int add = 0;
                        for (int w = 0; w < 9 && add < 2; ++w) {
                            if (w != u && w != v) { seed.add_arc(w, 9); add++; }
                        }
                        found_sub = true;
                    } else {
                        seed.add_arc(u, v);
                    }
                }
            }
            assert(found_sub);
        }
        assert(is_sc(seed) && is_2conn(seed) && !is_2acyclic(seed));
        int best_gg = 1e9, best_gp = 1e9;
        int total_non2_evals = 0;
        int any_minl2_bad = 0, all_minl2_bad = 0, any_maxl1_bad = 0, all_maxl1_bad = 0;
        Digraph best_D = seed;

        for (int restart = 0; restart < 30; ++restart) {
            Digraph cur = seed;
            // Random walk first to diversify
            for (int w = 0; w < 80; ++w) mutate_non2(cur, rng);
            auto ce = eval_non2(cur);
            int cs = ce.good_gen * 100 + ce.good_pure;
            for (int step = 0; step < 500; ++step) {
                Digraph nxt = cur;
                if (!mutate_non2(nxt, rng)) continue;
                auto ne = eval_non2(nxt);
                total_non2_evals++;
                int ns = ne.good_gen * 100 + ne.good_pure;
                if (ne.good_gen < best_gg || (ne.good_gen == best_gg && ne.good_pure < best_gp)) {
                    best_gg = ne.good_gen; best_gp = ne.good_pure; best_D = nxt;
                }
                if (ne.min_l2_bad > 0) any_minl2_bad++;
                if (ne.min_l2_bad == ne.min_l2_tot) all_minl2_bad++;
                if (ne.max_l1_bad > 0) any_maxl1_bad++;
                if (ne.max_l1_bad == ne.max_l1_tot) all_maxl1_bad++;
                double T = 15.0 * pow(0.05, (double)step / 500.0);
                if (ns <= cs || uniform_real_distribution<double>(0,1)(rng) < exp((cs - ns) / T)) {
                    cur = nxt; ce = ne; cs = ns;
                }
            }
        }
        auto be = eval_non2(best_D);
        cout << "  n=" << n << " (non-2-acyc evals=" << total_non2_evals << "):"
             << " best_good_gen=" << best_gg << " best_good_pure=" << best_gp
             << " | min_l2_bad(any/all)=" << any_minl2_bad << "/" << all_minl2_bad
             << " | max_l1_bad(any/all)=" << any_maxl1_bad << "/" << all_maxl1_bad << "\n";
        cout << "    worst non-2-acyc (#QKs=" << be.num_qks << ", good_gen=" << be.good_gen
             << ", good_pure=" << be.good_pure << ", min_l2=" << be.min_l2 << ") out=[";
        for (int i = 0; i < n; ++i) cout << best_D.out[i] << (i+1<n?",":"");
        cout << "]\n" << flush;
    }
    return 0;
}
