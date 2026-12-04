#include <bits/stdc++.h>
using namespace std;

// Fast bitset-based evaluation of best_lift(v) for tournaments & semicomplete digraphs (n <= 64)
struct EvalRes {
    double r1;
    double exist_cl;
    double p0;
    double r0;
    int worst_kstar;
    int best_v_r1;
};

EvalRes eval_digraph(int n, const vector<uint64_t>& out, const vector<double>& w, bool is_semicomplete) {
    double W = 0;
    for (int i = 0; i < n; i++) W += w[i];
    vector<double> covD(n, 0.0);
    double max_cov = -1.0;
    for (int u = 0; u < n; u++) {
        uint64_t mask = out[u] | (1ULL << u);
        double c = 0.0;
        for (int x = 0; x < n; x++) if ((mask >> x) & 1) c += w[x];
        covD[u] = c / W;
        if (covD[u] > max_cov) max_cov = covD[u];
    }

    vector<double> best_lift(n, 0.0);
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    for (int v = 0; v < n; v++) {
        uint64_t Npv = out[v] | (1ULL << v);
        uint64_t Hmask = all_mask & ~Npv;
        if (Hmask == 0) {
            best_lift[v] = 1.0;
            continue;
        }
        double WH = 0.0;
        for (int u = 0; u < n; u++) if ((Hmask >> u) & 1) WH += w[u];

        double bl = 0.0;
        if (is_semicomplete) {
            // Every QK of H_v is a singleton king {q} of H_v
            for (int q = 0; q < n; q++) {
                if (!((Hmask >> q) & 1)) continue;
                uint64_t oq = out[q] & Hmask;
                uint64_t r2 = (1ULL << q) | oq;
                uint64_t tmp = oq;
                while (tmp) {
                    int z = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    r2 |= (out[z] & Hmask);
                }
                if (r2 == Hmask) {
                    double cH = w[q];
                    uint64_t t2 = oq;
                    while (t2) {
                        int z = __builtin_ctzll(t2);
                        t2 &= t2 - 1;
                        cH += w[z];
                    }
                    if (2.0 * cH + 1e-12 >= WH) {
                        // In semicomplete, q -> v always holds (since v not-> q)
                        double lift = covD[q];
                        if (lift > bl) bl = lift;
                    }
                }
            }
        } else {
            // General digraph: enumerate all independent sets Q' in H_v (for small n <= 16)
            vector<int> hverts;
            for (int u = 0; u < n; u++) if ((Hmask >> u) & 1) hverts.push_back(u);
            int m = (int)hverts.size();
            // Backtrack independent sets
            vector<int> cur;
            function<void(int, uint64_t)> dfs = [&](int idx, uint64_t forbidden) {
                if (idx == m) {
                    if (cur.empty()) return;
                    uint64_t qmask = 0, outq = 0;
                    for (int q : cur) {
                        qmask |= (1ULL << q);
                        outq |= (out[q] & Hmask);
                    }
                    uint64_t r2 = qmask | outq;
                    uint64_t tmp = outq;
                    while (tmp) {
                        int z = __builtin_ctzll(tmp);
                        tmp &= tmp - 1;
                        r2 |= (out[z] & Hmask);
                    }
                    if (r2 == Hmask) {
                        uint64_t covHmask = qmask | outq;
                        double cH = 0.0;
                        uint64_t t2 = covHmask;
                        while (t2) {
                            int z = __builtin_ctzll(t2);
                            t2 &= t2 - 1;
                            cH += w[z];
                        }
                        if (2.0 * cH + 1e-12 >= WH) {
                            // Check if any q in cur has arc q -> v
                            bool hits_v = false;
                            uint64_t lift_cov = qmask;
                            for (int q : cur) {
                                lift_cov |= out[q];
                                if ((out[q] >> v) & 1) hits_v = true;
                            }
                            if (!hits_v) {
                                lift_cov |= (1ULL << v) | out[v];
                            }
                            double cD = 0.0;
                            uint64_t t3 = lift_cov;
                            while (t3) {
                                int z = __builtin_ctzll(t3);
                                t3 &= t3 - 1;
                                cD += w[z];
                            }
                            if (cD / W > bl) bl = cD / W;
                        }
                    }
                    return;
                }
                // Option 1: skip hverts[idx]
                dfs(idx + 1, forbidden);
                // Option 2: take hverts[idx] if not forbidden
                int u = hverts[idx];
                if (!((forbidden >> u) & 1)) {
                    uint64_t new_forb = forbidden | out[u];
                    for (int x : hverts) if ((out[x] >> u) & 1) new_forb |= (1ULL << x);
                    cur.push_back(u);
                    dfs(idx + 1, new_forb);
                    cur.pop_back();
                }
            };
            dfs(0, 0);
        }
        best_lift[v] = bl;
    }

    double p0 = 0.0, r0 = 0.0, exist_cl = 0.0;
    for (int v = 0; v < n; v++) {
        p0 += (w[v] / W) * best_lift[v];
        if (w[v] > 1e-12) r0 = max(r0, best_lift[v]);
        exist_cl = max(exist_cl, best_lift[v]);
    }
    double r1 = 2.0;
    int worst_k = -1, best_v_for_wk = -1;
    for (int k = 0; k < n; k++) {
        if (covD[k] + 1e-12 >= max_cov) {
            uint64_t Npk = out[k] | (1ULL << k);
            double rk = 0.0;
            int bv = -1;
            for (int v = 0; v < n; v++) {
                if ((Npk >> v) & 1) {
                    if (best_lift[v] > rk) { rk = best_lift[v]; bv = v; }
                }
            }
            if (rk < r1) { r1 = rk; worst_k = k; best_v_for_wk = bv; }
        }
    }
    return {r1, exist_cl, p0, r0, worst_k, best_v_for_wk};
}

// Constructive 2-layer attack on R1 on Tournaments extending T(P_p)!
void test_two_layer_paley(int p) {
    // Paley tournament P_p on 0..p-1
    vector<int> qr(p, 0);
    for (int x = 1; x < p; x++) qr[(x * x) % p] = 1;
    vector<uint64_t> C_out(p, 0);
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++)
            if (i != j && qr[(j - i + p) % p]) C_out[i] |= (1ULL << j);

    // Let k* = 0 in C. Wait: we want ALL v in N^+[0] to fail!
    // What if we take a tournament on C (size p) + A (zero-weight, killing C-kings for v in C)
    // + B (zero-weight, ALL beating k*=0, killing C-kings for v in A cap N^+(0))!
    // Check if for p=7, A has 21 vertices (only 12 of which are in N^+(0)!).
    // Wait: for each x in A cap N^+(0), how many C-vertices are in H_x?
    // S_x has size 3 (not containing 0), so H_x cap C = C \ S_x has size 4 (including 0).
    // For each u in H_x cap C, what is |({u} U N^+_{C \ S_x}(u))|?
    int k0 = 0;
    vector<uint64_t> S_sets;
    for (int v = 0; v < p; v++) {
        vector<int> ms;
        for (int u = 0; u < p; u++) if (u != v && !((C_out[v] >> u) & 1)) ms.push_back(u);
        // For p=7, |ms| = 3, forms a 3-cycle!
        if (p == 7) {
            // order ms as 3-cycle
            if (!((C_out[ms[0]] >> ms[1]) & 1)) swap(ms[1], ms[2]);
            for (int r = 0; r < 3; r++) {
                uint64_t s = (1ULL << v) | (1ULL << ms[r]) | (1ULL << ms[(r + 1) % 3]);
                S_sets.push_back(s);
            }
        }
    }
    if (p == 7) {
        int max_need = 0;
        for (size_t idx = 0; idx < S_sets.size(); idx++) {
            if ((S_sets[idx] >> k0) & 1) continue; // x -> 0, so x not in N^+(0)
            uint64_t Hc = ((1ULL << p) - 1) & ~S_sets[idx];
            for (int u = 0; u < p; u++) {
                if (!((Hc >> u) & 1)) continue;
                uint64_t need = (1ULL << u) | (C_out[u] & Hc) | (1ULL << k0);
                int cnt = __builtin_popcountll(need);
                max_need = max(max_need, cnt);
            }
        }
        cout << "[Paley p=7] max |{u} U N^+_{Hc}(u) U {0}| for x in A cap N^+(0): " << max_need
             << " (need <= " << (p - 1) / 2 << " for covD < 1/2)\n";
    }
}

// Better constructive test: for ANY p = 3 mod 4 (p=7, 11, 19), check if a 2-layer tournament breaks R1!
void test_r1_constructive_tournament(int p) {
    // In P_p, each vertex has out-degree (p-1)/2.
    // Wait: to break R1 at k* = 0, we ONLY need v in N^+[0] to fail!
    // We don't even need C \ N^+[0] to fail!
    // Let C = P_p (weight 1 each, W = p). Then N^+[0] cap C has size (p+1)/2.
    // Every vertex in C has covD = (p+1)/(2p) > 1/2.
    // For EVERY zero-weight vertex z we add, we require |N^+(z) cap C| <= (p-1)/2 (so covD(z) <= (p-1)/(2p) < 1/2).
    // Step 1: For each v in N^+[0] cap C, we need zero-weight vertices in A that kill every u in N^-_C(v).
    // Wait: if we put ALL of A in N^-(0) (except we can't if v = 0, because a in H_0 must beat 0 anyway!!).
    // WHOA!! WAIT A SECOND!!
    // READ THAT AGAIN!!
    // For v = 0, every a in H_0 MUST BEAT 0, so a is ALREADY in N^-(0)!!
    // For v in N^+_C(0), can we put EVERY killer a for (v, u) ALSO in N^-(0) (i.e., a -> 0)?!
    // If EVERY zero-weight vertex z in Z beats 0 (z -> 0), then N^+[0] = {0} U N^+_C(0) (ZERO vertices of Z are in N^+[0]!!)!
    // WAIT A SECOND!! STOP EVERYTHING!!
    // IF EVERY z IN Z BEATS 0, THEN N^+[0] CONTAINS **ONLY** VERTICES OF C!!
    // Let's check: for v in N^+_C(0) and u in N^-_C(v):
    // We need a vertex z_{v,u} in Z such that z_{v,u} beats {0, v, u} U (N^+_C(u) cap N^-_C(v))!
    // How large is {0, v, u} U (N^+_C(u) cap N^-_C(v)) in P_p?!
    // |N^+_C(u) cap N^-_C(v)| is ALWAYS (p-3)/4 or (p+1)/4 in a Paley tournament!!
    // So |{0, v, u} U (N^+_C(u) cap N^-_C(v))| <= 3 + (p+1)/4 = (p + 13)/4!
    // For p >= 19: (p+13)/4 <= (p-1)/2 iff p + 13 <= 2p - 2 iff p >= 15!!
    // So for p = 19, (19+13)/4 = 8 <= 9 = (19-1)/2!!
    // EVEN FOR p = 11: let's check the EXACT max size!
    vector<int> qr(p, 0);
    for (int x = 1; x < p; x++) qr[(x * x) % p] = 1;
    vector<uint64_t> C_out(p, 0);
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++)
            if (i != j && qr[(j - i + p) % p]) C_out[i] |= (1ULL << j);

    uint64_t Np0 = C_out[0] | 1ULL;
    struct Killer { int v; int u; uint64_t S; };
    vector<Killer> ks;
    int maxS = 0;
    for (int v = 0; v < p; v++) {
        if (!((Np0 >> v) & 1)) continue;
        uint64_t Hc = ((1ULL << p) - 1) & ~(C_out[v] | (1ULL << v));
        for (int u = 0; u < p; u++) {
            if (!((Hc >> u) & 1)) continue;
            uint64_t S = (1ULL << 0) | (1ULL << v) | (1ULL << u) | (C_out[u] & Hc);
            int sz = __builtin_popcountll(S);
            maxS = max(maxS, sz);
            ks.push_back({v, u, S});
        }
    }
    // Check mutual conflicts among ks!
    // Killer i = (v_i, u_i, S_i) needs i -> j if v_i in S_j and u_i not in S_j
    int m = (int)ks.size();
    int conflicts = 0;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            bool ij = (((ks[j].S >> ks[i].v) & 1) && !((ks[j].S >> ks[i].u) & 1));
            bool ji = (((ks[i].S >> ks[j].v) & 1) && !((ks[i].S >> ks[j].u) & 1));
            if (ij && ji) conflicts++;
        }
    }
    cout << "[Constructive R1 Attack on P_" << p << "] |Z|=" << m
         << ", max |S_z|=" << maxS << " (limit " << (p - 1) / 2 << ")"
         << ", mutual conflicts=" << conflicts << "\n";
}

int main() {
    test_two_layer_paley(7);
    for (int p : {7, 11, 19, 23, 31}) {
        test_r1_constructive_tournament(p);
    }

    // Quick SA on tournaments (n=7..15), semicomplete w/ digons (n=6..12), and oriented general (n=6..11)
    mt19937_64 rng(20261204);
    for (int mode = 0; mode < 3; mode++) {
        string name = (mode == 0) ? "Tournament" : (mode == 1 ? "Semicomplete+Digons" : "Oriented-General");
        double gmin_r1 = 2.0, gmin_ex = 2.0;
        int evals = 0;
        vector<int> ns = (mode == 0) ? vector<int>{7, 9, 11, 13, 15}
                        : (mode == 1 ? vector<int>{6, 7, 8, 9, 10}
                                     : vector<int>{6, 7, 8, 9, 10});
        for (int n : ns) {
            for (int restart = 0; restart < 20; restart++) {
                vector<uint64_t> out(n, 0);
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (mode == 0) {
                            if (rng() & 1) out[i] |= (1ULL << j);
                            else out[j] |= (1ULL << i);
                        } else if (mode == 1) {
                            int r = rng() % 3;
                            if (r == 0 || r == 2) out[i] |= (1ULL << j);
                            if (r == 1 || r == 2) out[j] |= (1ULL << i);
                        } else {
                            int r = rng() % 3;
                            if (r == 0) out[i] |= (1ULL << j);
                            else if (r == 1) out[j] |= (1ULL << i);
                        }
                    }
                }
                vector<double> w(n);
                for (int i = 0; i < n; i++) w[i] = (rng() % 5 == 0) ? 0.0 : (double)(1 + rng() % 10);
                if (*max_element(w.begin(), w.end()) == 0) w[0] = 1.0;

                auto cur = eval_digraph(n, out, w, mode != 2);
                evals++;
                double cur_obj = cur.r1;
                if (cur.r1 < gmin_r1) gmin_r1 = cur.r1;
                if (cur.exist_cl < gmin_ex) gmin_ex = cur.exist_cl;

                for (int step = 0; step < 300; step++) {
                    auto old_out = out;
                    auto old_w = w;
                    if (rng() % 3 == 0) {
                        int idx = rng() % n;
                        w[idx] = (rng() % 4 == 0) ? 0.0 : (double)(1 + rng() % 15);
                        if (*max_element(w.begin(), w.end()) == 0) w[0] = 1.0;
                    } else {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (mode == 0) {
                            if ((out[u] >> v) & 1) { out[u] &= ~(1ULL << v); out[v] |= (1ULL << u); }
                            else { out[v] &= ~(1ULL << u); out[u] |= (1ULL << v); }
                        } else if (mode == 1) {
                            int r = rng() % 3;
                            out[u] &= ~(1ULL << v); out[v] &= ~(1ULL << u);
                            if (r == 0 || r == 2) out[u] |= (1ULL << v);
                            if (r == 1 || r == 2) out[v] |= (1ULL << u);
                        } else {
                            int r = rng() % 3;
                            out[u] &= ~(1ULL << v); out[v] &= ~(1ULL << u);
                            if (r == 0) out[u] |= (1ULL << v);
                            else if (r == 1) out[v] |= (1ULL << u);
                        }
                    }
                    auto nxt = eval_digraph(n, out, w, mode != 2);
                    evals++;
                    if (nxt.r1 < gmin_r1) {
                        gmin_r1 = nxt.r1;
                        if (gmin_r1 < 0.5 - 1e-9) {
                            cout << "!!! R1 BROKEN on " << name << " n=" << n << " R1=" << gmin_r1
                                 << " Exist-CL=" << nxt.exist_cl << "\n";
                            return 0;
                        }
                    }
                    if (nxt.exist_cl < gmin_ex) gmin_ex = nxt.exist_cl;
                    double T = 0.05 * pow(0.01, step / 300.0);
                    if (nxt.r1 <= cur_obj || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_obj - nxt.r1) / T)) {
                        cur_obj = nxt.r1;
                    } else {
                        out = old_out; w = old_w;
                    }
                }
            }
        }
        cout << "[SA " << name << "] evals=" << evals << " min_R1=" << gmin_r1 << " min_ExistCL=" << gmin_ex << "\n";
    }
    return 0;
}
