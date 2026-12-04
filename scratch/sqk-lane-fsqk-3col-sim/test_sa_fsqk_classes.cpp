#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32], in[32];
    u32 all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1u << v); in[v] ^= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 res = 0;
        for (u32 m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
};

void enum_all_qks(const Digraph& H, vector<u32>& qks, int limit = 4096) {
    qks.clear();
    function<void(u32, u32)> extend_indep = [&](u32 Q, u32 avail) {
        if ((int)qks.size() >= limit) return;
        qks.push_back(Q);
        u32 cur = avail;
        while (cur) {
            int u = __builtin_ctz(cur);
            cur &= ~(1u << u);
            extend_indep(Q | (1u << u), cur & ~((1u << u) | H.out[u] | H.in[u]));
        }
    };
    function<void(u32, u32, u32)> dfs = [&](u32 Q, u32 dom1, u32 avail) {
        if ((int)qks.size() >= limit) return;
        u32 dom2 = dom1 | H.Nplus(dom1);
        if (dom2 == H.all_mask) {
            extend_indep(Q, avail);
            return;
        }
        u32 uncov = H.all_mask & ~dom2;
        u32 best_cands = 0;
        int best_cnt = 1e9;
        for (u32 m = uncov; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            u32 reach = (1u << v) | H.in[v];
            for (u32 w = H.in[v]; w; w &= w - 1) reach |= H.in[__builtin_ctz(w)];
            u32 cands = reach & avail;
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_cands = cands;
                if (cnt == 1) break;
            }
        }
        u32 cur_avail = avail;
        for (u32 c = best_cands; c; c &= c - 1) {
            int u = __builtin_ctz(c);
            dfs(Q | (1u << u), dom1 | (1u << u) | H.out[u],
                cur_avail & ~((1u << u) | H.out[u] | H.in[u]));
            cur_avail &= ~(1u << u);
        }
    };
    dfs(0, 0, H.all_mask);
}

// Returns {lb, ub, has_disj_pair} for val_FSQK(H+)
tuple<double, double, bool> eval_H_plus(const Digraph& H, const vector<u32>& qks, int iters = 300) {
    int n = H.n, m = (int)qks.size();
    if (m == 0) return {1.0, 1.0, false};
    vector<u32> dom(m), nd(m);
    for (int j = 0; j < m; ++j) {
        dom[j] = H.Nplus_closed(qks[j]);
        nd[j] = H.all_mask & ~dom[j];
    }
    bool disj = false;
    for (int i = 0; i < m && !disj; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((qks[i] & qks[j]) == 0 && (dom[i] | dom[j]) == H.all_mask) { disj = true; break; }

    int R = 2 * n;
    vector<double> w(R, 1.0 / R), avg(R, 0.0);
    double best_lb = 0.0;
    double eta = sqrt(2.0 * log((double)R) / iters);
    for (int t = 0; t < iters; ++t) {
        int best_j = 0;
        double best_cost = 1e18;
        for (int j = 0; j < m; ++j) {
            double cost = 0.0;
            for (u32 x = qks[j]; x; x &= x - 1) cost += w[__builtin_ctz(x)];
            for (u32 x = nd[j]; x; x &= x - 1) cost += w[n + __builtin_ctz(x)];
            if (cost < best_cost) { best_cost = cost; best_j = j; }
        }
        if (best_cost > best_lb) best_lb = best_cost;
        u32 s = qks[best_j], n_d = nd[best_j];
        for (u32 x = s; x; x &= x - 1) avg[__builtin_ctz(x)] += 1.0;
        for (u32 x = n_d; x; x &= x - 1) avg[n + __builtin_ctz(x)] += 1.0;
        double sw = 0.0;
        for (int r = 0; r < R; ++r) {
            int bit = (r < n) ? ((s >> r) & 1u) : ((n_d >> (r - n)) & 1u);
            if (bit) w[r] *= exp(eta);
            sw += w[r];
        }
        for (int r = 0; r < R; ++r) w[r] /= sw;
    }
    double ub = 0.0;
    for (int r = 0; r < R; ++r) ub = max(ub, avg[r] / iters);
    return {best_lb, ub, disj};
}

// SA on Generalized Break Digraph H = S (0..ns-1, acyclic) u T (ns..ns+nt-1, semicomplete, initialized to Paley_7 when nt=7)
void sa_gen_break(int ns, int nt, bool allow_2cycles_T, int restarts, int steps, mt19937& rng) {
    int n = ns + nt;
    double best_lb = 0.0, best_lb_nodisj = 0.0;
    int nodisj_hits = 0, viols = 0;
    Digraph best_H;
    bool have_best = false;

    for (int r = 0; r < restarts; ++r) {
        Digraph H; H.init(n);
        uniform_real_distribution<double> U(0.0, 1.0);
        // Initialize T
        if (nt == 7 && r % 2 == 0) {
            for (int i = 0; i < 7; ++i)
                for (int d : {1, 2, 4}) H.add_arc(ns + i, ns + (i + d) % 7);
        } else {
            for (int i = ns; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if (U(rng) < 0.5) H.add_arc(i, j); else H.add_arc(j, i);
                }
        }
        // S acyclic (i -> j only for i < j)
        for (int i = 0; i < ns; ++i)
            for (int j = i + 1; j < ns; ++j)
                if (U(rng) < 0.35) H.add_arc(i, j);
        // Cross arcs
        for (int i = 0; i < ns; ++i)
            for (int j = ns; j < n; ++j) {
                if (U(rng) < 0.35) H.add_arc(i, j);
                if (U(rng) < 0.35) H.add_arc(j, i);
            }
        while (!H.is_source_free()) {
            for (int v = 0; v < n; ++v) if (H.in[v] == 0) {
                int u = ns + (rng() % nt);
                if (u == v) u = ns + ((v - ns + 1) % nt);
                H.add_arc(u, v);
            }
        }

        vector<u32> qks;
        enum_all_qks(H, qks);
        auto [lb, ub, disj] = eval_H_plus(H, qks, 200);
        double cur = lb + (disj ? 0.0 : 0.08);

        for (int s = 0; s < steps; ++s) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            // Respect S acyclic (only u < v inside S)
            if (u < ns && v < ns && u > v) swap(u, v);
            bool inT = (u >= ns && v >= ns);
            bool rev_was = false;
            if (inT) {
                if (allow_2cycles_T) {
                    if (H.has_arc(u, v) && H.has_arc(v, u)) {
                        H.toggle_arc(u, v);
                        if (!H.is_source_free()) { H.toggle_arc(u, v); continue; }
                    } else if (H.has_arc(u, v)) {
                        H.add_arc(v, u);
                    } else {
                        H.toggle_arc(v, u); H.add_arc(u, v); rev_was = true;
                        if (!H.is_source_free()) { H.toggle_arc(u, v); H.add_arc(v, u); continue; }
                    }
                } else {
                    if (H.has_arc(u, v)) {
                        H.toggle_arc(u, v); H.add_arc(v, u); rev_was = true;
                        if (!H.is_source_free()) { H.toggle_arc(v, u); H.add_arc(u, v); continue; }
                    } else {
                        H.toggle_arc(v, u); H.add_arc(u, v); rev_was = true;
                        if (!H.is_source_free()) { H.toggle_arc(u, v); H.add_arc(v, u); continue; }
                    }
                }
            } else {
                H.toggle_arc(u, v);
                if (!H.is_source_free()) { H.toggle_arc(u, v); continue; }
            }

            enum_all_qks(H, qks);
            if ((int)qks.size() >= 4096) {
                // revert
                if (inT && !allow_2cycles_T) {
                    H.toggle_arc(u, v); H.toggle_arc(v, u);
                } else if (inT && allow_2cycles_T) {
                    if (rev_was) { H.toggle_arc(u, v); H.add_arc(v, u); }
                    else if (!H.has_arc(u, v)) H.add_arc(u, v);
                    else H.toggle_arc(v, u);
                } else H.toggle_arc(u, v);
                continue;
            }
            auto [nlb, nub, ndisj] = eval_H_plus(H, qks, 150);
            double nxt = nlb + (ndisj ? 0.0 : 0.08);
            double temp = 0.04 * (1.0 - (double)s / steps) + 0.002;
            if (nxt >= cur || U(rng) < exp((nxt - cur) / temp)) {
                cur = nxt; lb = nlb; ub = nub; disj = ndisj;
                if (!disj) {
                    nodisj_hits++;
                    if (lb > best_lb_nodisj) {
                        auto [rlb, rub, rdisj] = eval_H_plus(H, qks, 1000);
                        if (rlb > best_lb_nodisj) {
                            best_lb_nodisj = rlb;
                            best_H = H; have_best = true;
                        }
                        if (rlb > 0.502) viols++;
                    }
                }
                if (lb > best_lb) best_lb = lb;
            } else {
                if (inT && !allow_2cycles_T) {
                    H.toggle_arc(u, v); H.toggle_arc(v, u);
                } else if (inT && allow_2cycles_T) {
                    if (rev_was) { H.toggle_arc(u, v); H.add_arc(v, u); }
                    else if (!H.has_arc(u, v)) H.add_arc(u, v);
                    else H.toggle_arc(v, u);
                } else H.toggle_arc(u, v);
            }
        }
    }
    cout << "[GenBreak H+ ns=" << ns << " nt=" << nt << " 2cycT=" << allow_2cycles_T
         << "] max_lb=" << fixed << setprecision(4) << best_lb
         << " nodisj_hits=" << nodisj_hits << " max_lb_nodisj=" << best_lb_nodisj
         << " viols(>0.502)=" << viols << "\n";
    if (have_best && best_lb_nodisj > 0.45) {
        cout << "  Best no-disj GB H (val_lb=" << best_lb_nodisj << "):\n";
        for (int i = 0; i < best_H.n; ++i) {
            cout << "    " << i << (i < ns ? "(S):" : "(T):");
            for (int j = 0; j < best_H.n; ++j) if (best_H.has_arc(i, j)) cout << " " << j;
            cout << "\n";
        }
    }
}

int main() {
    mt19937 rng(314159);
    cout << "=== Adversarial SA on Generalized Break Digraphs H+ ===\n";
    sa_gen_break(2, 7, false, 20, 600, rng);
    sa_gen_break(3, 7, false, 20, 600, rng);
    sa_gen_break(4, 7, false, 15, 500, rng);
    sa_gen_break(3, 7, true,  15, 500, rng);
    sa_gen_break(4, 5, false, 20, 600, rng);
    return 0;
}
