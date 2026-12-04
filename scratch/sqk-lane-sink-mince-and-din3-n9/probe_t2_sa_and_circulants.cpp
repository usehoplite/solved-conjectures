#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t vis = 1, q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.out[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = D.in[u] & ~vis; vis |= nxt; q |= nxt; }
    return vis == all;
}

bool is_2conn(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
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
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (uint32_t A = 1; A < (1u << n); A += 2) {
        if (is_acyclic_mask(D, A) && is_acyclic_mask(D, all ^ A)) return true;
    }
    return false;
}

vector<uint32_t> get_all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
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

struct Eval {
    int num_qks = 0;
    int good_gen = 0;
    int good_pure = 0;
    int min_l2_bad = 0;      // how many min-|L2| QKs fail general 2-cover
    int min_l2_total = 0;
    int min_l2_val = 0;
    int max_l1_bad = 0;
    int max_l1_total = 0;
    int pure_min_l2_bad = 0; // how many min-|L2| QKs fail pure K2-ext
};

Eval eval_graph(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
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
    Eval e;
    e.num_qks = m;
    e.min_l2_val = min_l2;
    for (int i = 0; i < m; ++i) {
        uint32_t L2 = all ^ np[i];
        bool g_gen = false, g_pure = false;
        for (int j = 0; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0 && (np[i] | np[j]) == all) {
                g_gen = true;
                uint32_t K2 = qks[j] & L2;
                uint32_t npK2 = K2;
                for (uint32_t x = K2; x; x &= x - 1) npK2 |= D.out[__builtin_ctz(x)];
                if ((L2 & ~npK2) == 0) { g_pure = true; break; }
            }
        }
        if (g_gen) e.good_gen++;
        if (g_pure) e.good_pure++;
        if (l2sz[i] == min_l2) {
            e.min_l2_total++;
            if (!g_gen) e.min_l2_bad++;
            if (!g_pure) e.pure_min_l2_bad++;
        }
        if (l1sz[i] == max_l1) {
            e.max_l1_total++;
            if (!g_gen) e.max_l1_bad++;
        }
    }
    return e;
}

Digraph rand_din3(int n, mt19937& rng) {
    while (true) {
        Digraph D(n);
        bool ok = true;
        vector<int> cand(n);
        iota(cand.begin(), cand.end(), 0);
        for (int v = 0; v < n; ++v) {
            shuffle(cand.begin(), cand.end(), rng);
            int target = 3;
            int added = 0;
            for (int u : cand) {
                if (u == v || ((D.out[v] >> u) & 1u)) continue;
                D.add_arc(u, v);
                if (++added == target) break;
            }
            if (added < 2) { ok = false; break; }
        }
        if (ok && is_sc(D) && is_2conn(D)) return D;
    }
}

// Mutate oriented Delta^- <= 3 digraph while staying 2-conn SC
bool mutate(Digraph& D, mt19937& rng) {
    int n = D.n;
    int op = rng() % 3;
    if (op == 0) {
        // rewire an in-arc of v
        int v = rng() % n;
        if (D.in[v] == 0) return false;
        vector<int> ins;
        for (uint32_t m = D.in[v]; m; m &= m - 1) ins.push_back(__builtin_ctz(m));
        int u_old = ins[rng() % ins.size()];
        int u_new = rng() % n;
        if (u_new == v || u_new == u_old) return false;
        if (((D.in[v] >> u_new) & 1u) || ((D.out[v] >> u_new) & 1u)) return false;
        D.del_arc(u_old, v);
        D.add_arc(u_new, v);
        if (is_sc(D) && is_2conn(D)) return true;
        D.del_arc(u_new, v);
        D.add_arc(u_old, v);
        return false;
    } else if (op == 1) {
        // delete an arc if d^-(v) >= 2
        int v = rng() % n;
        if (__builtin_popcount(D.in[v]) <= 1) return false;
        vector<int> ins;
        for (uint32_t m = D.in[v]; m; m &= m - 1) ins.push_back(__builtin_ctz(m));
        int u = ins[rng() % ins.size()];
        D.del_arc(u, v);
        if (is_sc(D) && is_2conn(D)) return true;
        D.add_arc(u, v);
        return false;
    } else {
        // add an arc if d^-(v) < 3
        int v = rng() % n;
        if (__builtin_popcount(D.in[v]) >= 3) return false;
        int u = rng() % n;
        if (u == v || ((D.in[v] >> u) & 1u) || ((D.out[v] >> u) & 1u)) return false;
        D.add_arc(u, v);
        return true;
    }
}

int main() {
    mt19937 rng(12345);
    // 1. Adversarial SA minimizing good_gen (and separately maximizing min_l2_bad) for n=9, 10
    for (int n : {9, 10}) {
        int best_good_gen = 1e9, best_good_pure = 1e9;
        int max_min_l2_bad_ratio = 0; // count of graphs where ALL min_l2 QKs fail
        int any_min_l2_bad = 0;
        int any_pure_min_l2_bad = 0;
        Digraph best_D, bad_minl2_D;
        int total_evals = 0;

        for (int restart = 0; restart < 40; ++restart) {
            Digraph cur = rand_din3(n, rng);
            Eval ce = eval_graph(cur);
            auto score = [&](const Eval& e) {
                // First half of restarts: minimize good_gen; second half: try to break min_l2!
                if (restart < 20) return e.good_gen * 100 + e.good_pure;
                return (e.min_l2_total - e.min_l2_bad) * 100 + e.good_gen;
            };
            int cs = score(ce);
            for (int step = 0; step < 600; ++step) {
                Digraph nxt = cur;
                if (!mutate(nxt, rng)) continue;
                Eval ne = eval_graph(nxt);
                total_evals++;
                int ns = score(ne);
                if (ne.good_gen < best_good_gen) { best_good_gen = ne.good_gen; best_D = nxt; }
                if (ne.good_pure < best_good_pure) best_good_pure = ne.good_pure;
                if (ne.min_l2_bad > 0) {
                    any_min_l2_bad++;
                    bad_minl2_D = nxt;
                    if (ne.min_l2_bad == ne.min_l2_total) max_min_l2_bad_ratio++;
                }
                if (ne.pure_min_l2_bad > 0) any_pure_min_l2_bad++;
                double T = 10.0 * pow(0.05, (double)step / 600.0);
                if (ns <= cs || uniform_real_distribution<double>(0,1)(rng) < exp((cs - ns) / T)) {
                    cur = nxt; ce = ne; cs = ns;
                }
            }
        }
        cout << "SA n=" << n << " (evals=" << total_evals << "):"
             << " best_good_gen=" << best_good_gen
             << " best_good_pure=" << best_good_pure
             << " any_min_l2_bad=" << any_min_l2_bad
             << " all_min_l2_bad=" << max_min_l2_bad_ratio
             << " any_pure_min_l2_bad=" << any_pure_min_l2_bad << "\n";
        auto be = eval_graph(best_D);
        cout << "  best_D (2acyc=" << is_2acyclic(best_D)
             << ", #QKs=" << be.num_qks << ", good_gen=" << be.good_gen
             << ", good_pure=" << be.good_pure << ", min_l2=" << be.min_l2_val
             << ", min_l2_bad=" << be.min_l2_bad << "/" << be.min_l2_total << ") out=[";
        for (int i = 0; i < n; ++i) cout << best_D.out[i] << (i+1<n?",":"");
        cout << "]\n";
        if (any_min_l2_bad > 0) {
            auto e2 = eval_graph(bad_minl2_D);
            cout << "  bad_minl2_D (2acyc=" << is_2acyclic(bad_minl2_D)
                 << ", min_l2=" << e2.min_l2_val
                 << ", min_l2_bad=" << e2.min_l2_bad << "/" << e2.min_l2_total << ") out=[";
            for (int i = 0; i < n; ++i) cout << bad_minl2_D.out[i] << (i+1<n?",":"");
            cout << "]\n";
        }
    }

    // 2. Test ALL 3-regular oriented SC circulants on n=9..18!
    cout << "\n=== 3-Regular Oriented SC Circulants (n=9..18) ===\n";
    int total_circ = 0, fail_circ_2cov = 0, fail_circ_minl2 = 0;
    for (int n = 9; n <= 18; ++n) {
        int cnt = 0, non2 = 0, min_g = 1e9;
        for (int a = 1; a < n; ++a) {
            if (2*a == n) continue;
            for (int b = a + 1; b < n; ++b) {
                if (2*b == n || a + b == n) continue;
                for (int c = b + 1; c < n; ++c) {
                    if (2*c == n || a + c == n || b + c == n) continue;
                    if (__gcd(__gcd(a, b), __gcd(c, n)) != 1) continue; // SC iff gcd(a,b,c,n)=1
                    // Symmetry: canonicalize by checking just a,b,c
                    Digraph D(n);
                    for (int i = 0; i < n; ++i) {
                        D.add_arc(i, (i + a) % n);
                        D.add_arc(i, (i + b) % n);
                        D.add_arc(i, (i + c) % n);
                    }
                    cnt++; total_circ++;
                    // For circulants, we just check if there is a 2-cover (fast for n<=18)
                    // Wait: for n<=15 get_all_qks is instant; for n=16..18, check shifted QKs {0, x, ...}!
                    if (n <= 15) {
                        auto e = eval_graph(D);
                        min_g = min(min_g, e.good_gen);
                        if (e.good_gen == 0) fail_circ_2cov++;
                        if (e.min_l2_bad == e.min_l2_total) fail_circ_minl2++;
                    }
                }
            }
        }
        cout << "  n=" << n << ": " << cnt << " oriented SC 3-reg circulants";
        if (n <= 15) cout << ", min_good_gen=" << min_g;
        cout << "\n";
    }
    cout << "Total circulants checked (n<=15): fail_2cov=" << fail_circ_2cov
         << " fail_all_minl2=" << fail_circ_minl2 << "\n";
    return 0;
}
