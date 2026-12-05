#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_edge(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_edge(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_sc() const {
        if (n <= 1) return true;
        uint32_t vis = 1u;
        int q[32], head = 0, tail = 0;
        q[tail++] = 0;
        while (head < tail) {
            int u = q[head++];
            uint32_t nb = out[u] & ~vis;
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                vis |= (1u << v);
                q[tail++] = v;
            }
        }
        if (vis != ((1u << n) - 1)) return false;
        vis = 1u; head = 0; tail = 0;
        q[tail++] = 0;
        while (head < tail) {
            int u = q[head++];
            uint32_t nb = in[u] & ~vis;
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                vis |= (1u << v);
                q[tail++] = v;
            }
        }
        return vis == ((1u << n) - 1);
    }
};

struct Branch {
    uint32_t A;
    uint32_t Dmask;
    uint32_t Smask;
    int8_t dp[20];
    int8_t dc[20];
    bool valid;
};

static inline uint32_t out_set(const Digraph& D, uint32_t S) {
    uint32_t res = 0;
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

Branch build_branch_2D(const Digraph& D, uint32_t A) {
    Branch b;
    b.A = A;
    b.valid = false;
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    if (A == 0) return b;
    if (out_set(D, A) & A) return b;

    uint32_t NpA = out_set(D, A) & ~A;
    uint32_t R = all & ~(A | NpA);

    uint32_t Dm = R;
    while (true) {
        uint32_t srcs = 0;
        uint32_t m = Dm;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if ((D.in[v] & Dm) == 0) srcs |= (1u << v);
        }
        if (srcs == 0) break;
        Dm &= ~srcs;
    }
    uint32_t S = R & ~Dm;
    b.Dmask = Dm;
    b.Smask = S;

    uint32_t Asafe = 0, A1 = 0;
    uint32_t m = A;
    while (m) {
        int a = __builtin_ctz(m);
        m &= m - 1;
        int ext = __builtin_popcount(D.in[a] & Dm);
        if (ext == 0) Asafe |= (1u << a);
        else if (ext == 1) A1 |= (1u << a);
    }

    if (S != 0) {
        uint32_t NpSafe = out_set(D, Asafe);
        uint32_t NppSafe = out_set(D, NpSafe);
        if ((S & ~NppSafe) != 0) return b;
    }

    b.valid = true;
    uint32_t NpSafe = out_set(D, Asafe);
    uint32_t NpA1 = out_set(D, A1);

    for (int v = 0; v < n; v++) {
        uint32_t bit = 1u << v;
        if (A & bit) {
            b.dp[v] = 1;
            b.dc[v] = 1;
        } else if (Dm & bit) {
            b.dp[v] = 0;
            b.dc[v] = 0;
        } else if (S & bit) {
            b.dp[v] = -1;
            b.dc[v] = -1;
        } else {
            b.dp[v] = -1;
            if (NpSafe & bit) b.dc[v] = 1;
            else if (NpA1 & bit) b.dc[v] = 0;
            else b.dc[v] = -1;
        }
    }
    return b;
}

vector<Branch> get_branches(const Digraph& D, int max_a) {
    int n = D.n;
    vector<Branch> res;
    vector<uint32_t> isets;
    function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forb, int sz) {
        if (sz > 0) isets.push_back(cur);
        if (sz == max_a) return;
        for (int v = idx; v < n; v++) {
            if (forb & (1u << v)) continue;
            uint32_t nforb = forb | (1u << v) | D.out[v] | D.in[v];
            dfs(v + 1, cur | (1u << v), nforb, sz + 1);
        }
    };
    dfs(0, 0, 0, 0);
    for (uint32_t A : isets) {
        Branch b = build_branch_2D(D, A);
        if (b.valid) res.push_back(b);
    }
    return res;
}

bool check_thm2D_mwu(const Digraph& D, const vector<Branch>& brs, int iters = 300) {
    int m = (int)brs.size();
    if (m == 0) return false;
    int n = D.n;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            bool ok = true;
            for (int v = 0; v < n; v++) {
                if (brs[i].dp[v] + brs[j].dp[v] > 0 || brs[i].dc[v] + brs[j].dc[v] < 0) {
                    ok = false; break;
                }
            }
            if (ok) return true;
        }
    }
    int C = 2 * n;
    vector<double> w(C, 1.0 / C);
    vector<double> lam(m, 0.0);
    double eta = 0.25;
    for (int t = 1; t <= iters; t++) {
        int best_b = -1;
        double best_val = -1e18;
        for (int i = 0; i < m; i++) {
            double val = 0.0;
            for (int v = 0; v < n; v++) {
                val += w[v] * (-brs[i].dp[v]) + w[n + v] * (brs[i].dc[v]);
            }
            if (val > best_val) { best_val = val; best_b = i; }
        }
        if (best_val < -1e-9) return false;
        lam[best_b] += 1.0;
        double wsum = 0.0;
        for (int v = 0; v < n; v++) {
            w[v] *= exp(-eta * (-brs[best_b].dp[v]));
            w[n + v] *= exp(-eta * (brs[best_b].dc[v]));
            wsum += w[v] + w[n + v];
        }
        for (int c = 0; c < C; c++) w[c] /= wsum;

        if (t % 25 == 0 || t == iters) {
            bool ok = true;
            for (int v = 0; v < n; v++) {
                double sp = 0, sc = 0;
                for (int i = 0; i < m; i++) {
                    if (lam[i] > 0) {
                        sp += lam[i] * brs[i].dp[v];
                        sc += lam[i] * brs[i].dc[v];
                    }
                }
                if (sp > 1e-9 || sc < -1e-9) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

bool check_chordless_cycle_2D(const Digraph& D) {
    int n = D.n;
    int best_len = n + 1;
    vector<int> best_cyc;
    for (int s = 0; s < n; s++) {
        vector<int> dist(n, -1), par(n, -1);
        queue<int> q;
        uint32_t nb = D.out[s];
        while (nb) {
            int v = __builtin_ctz(nb);
            nb &= nb - 1;
            dist[v] = 1; par[v] = s;
            q.push(v);
        }
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (u == s) {
                if (dist[s] < best_len) {
                    best_len = dist[s];
                    best_cyc.clear();
                    int cur = s;
                    do {
                        best_cyc.push_back(cur);
                        cur = par[cur];
                    } while (cur != s);
                }
                break;
            }
            if (dist[u] + 1 >= best_len) continue;
            uint32_t m = D.out[u];
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q.push(v);
                }
            }
        }
    }
    if (best_cyc.empty()) return false;
    vector<Branch> brs;
    for (int v : best_cyc) {
        Branch b = build_branch_2D(D, 1u << v);
        if (!b.valid) return false;
        brs.push_back(b);
    }
    for (int v = 0; v < n; v++) {
        int sp = 0, sc = 0;
        for (auto& b : brs) { sp += b.dp[v]; sc += b.dc[v]; }
        if (sp > 0 || sc < 0) return false;
    }
    return true;
}

bool check_pair5050(const Digraph& D) {
    int n = D.n;
    vector<Branch> brs;
    for (int i = 0; i < n; i++) {
        Branch b = build_branch_2D(D, 1u << i);
        if (b.valid && b.Smask == 0 && (D.in[i] & b.Dmask) == 0) brs.push_back(b);
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            uint32_t A = (1u << i) | (1u << j);
            if ((D.out[i] & (1u << j)) || (D.out[j] & (1u << i))) continue;
            Branch b = build_branch_2D(D, A);
            if (b.valid && b.Smask == 0 && ((D.in[i] | D.in[j]) & b.Dmask) == 0) brs.push_back(b);
        }
    }
    int m = brs.size();
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            bool ok = true;
            for (int v = 0; v < n; v++) {
                if (brs[i].dp[v] + brs[j].dp[v] > 0 || brs[i].dc[v] + brs[j].dc[v] < 0) { ok = false; break; }
            }
            if (ok) return true;
        }
    }
    return false;
}

bool check_hb_thm31(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int k = 0; k < n; k++) {
        uint32_t Dm = all & ~(1u << k);
        bool sf = true;
        for (int v = 0; v < n; v++) {
            if (v == k) continue;
            if ((D.in[v] & Dm) == 0) { sf = false; break; }
        }
        if (!sf) continue;
        uint32_t Ak = D.out[k] & ~D.in[k];
        uint32_t Bk = D.in[k] & ~D.out[k];
        if (Ak == 0) return true;
        if (__builtin_popcount(Ak) == 1) {
            int a = __builtin_ctz(Ak);
            if ((Bk & ~D.in[a]) == 0) return true;
        }
    }
    return false;
}

Digraph rand_din_sc(int n, int max_din, bool regular, bool oriented, mt19937& rng) {
    while (true) {
        Digraph D(n);
        for (int v = 0; v < n; v++) {
            int d = regular ? max_din : (1 + (rng() % max_din));
            vector<int> cand;
            for (int u = 0; u < n; u++) {
                if (u == v) continue;
                if (oriented && (D.out[v] & (1u << u))) continue;
                cand.push_back(u);
            }
            if ((int)cand.size() < d) goto retry;
            shuffle(cand.begin(), cand.end(), rng);
            for (int i = 0; i < d; i++) D.add_edge(cand[i], v);
        }
        if (D.is_sc()) return D;
        retry:;
    }
}

double thm2D_margin(const Digraph& D, int max_a, int iters = 150) {
    auto brs = get_branches(D, max_a);
    int m = (int)brs.size();
    if (m == 0) return -1.0;
    int n = D.n;
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            bool ok = true;
            for (int v = 0; v < n; v++) {
                if (brs[i].dp[v] + brs[j].dp[v] > 0 || brs[i].dc[v] + brs[j].dc[v] < 0) { ok = false; break; }
            }
            if (ok) return 0.5;
        }
    }
    int C = 2 * n;
    vector<double> w(C, 1.0 / C);
    vector<double> lam(m, 0.0);
    double eta = 0.25;
    for (int t = 1; t <= iters; t++) {
        int best_b = -1;
        double best_val = -1e18;
        for (int i = 0; i < m; i++) {
            double val = 0.0;
            for (int v = 0; v < n; v++) {
                val += w[v] * (-brs[i].dp[v]) + w[n + v] * (brs[i].dc[v]);
            }
            if (val > best_val) { best_val = val; best_b = i; }
        }
        if (best_val < -1e-6) return best_val;
        lam[best_b] += 1.0;
        double wsum = 0.0;
        for (int v = 0; v < n; v++) {
            w[v] *= exp(-eta * (-brs[best_b].dp[v]));
            w[n + v] *= exp(-eta * (brs[best_b].dc[v]));
            wsum += w[v] + w[n + v];
        }
        for (int c = 0; c < C; c++) w[c] /= wsum;
    }
    double worst = 1e18;
    for (int v = 0; v < n; v++) {
        double sp = 0, sc = 0;
        for (int i = 0; i < m; i++) {
            sp += lam[i] * brs[i].dp[v];
            sc += lam[i] * brs[i].dc[v];
        }
        worst = min(worst, min(-sp / iters, sc / iters));
    }
    return worst;
}

int main() {
    mt19937 rng(42);
    cout << "=== 1. Delta^- <= 2 SC: Chordless-Cycle vs Full Thm 2.D ===\n";
    for (int n = 7; n <= 12; n++) {
        int trials = (n <= 10) ? 300 : 150;
        int max_a = (n <= 10) ? n : 4;
        for (int mode = 0; mode < 3; mode++) {
            bool regular = (mode != 2);
            bool oriented = (mode == 0);
            int esc_2D = 0, hit_cyc = 0, hit_p5050 = 0;
            for (int t = 0; t < trials; t++) {
                Digraph D = rand_din_sc(n, 2, regular, oriented, rng);
                if (check_chordless_cycle_2D(D)) hit_cyc++;
                if (check_pair5050(D)) hit_p5050++;
                auto brs = get_branches(D, max_a);
                if (!check_thm2D_mwu(D, brs, 400)) esc_2D++;
            }
            string mname = (mode == 0) ? "2in-reg-ori" : (mode == 1 ? "2in-reg-dig" : "din<=2-mix ");
            cout << "n=" << n << " " << mname << " (" << trials << "): Thm2D_esc=" << esc_2D
                 << " cyc_hit=" << hit_cyc << "/" << trials
                 << " pair5050=" << hit_p5050 << "/" << trials << "\n";
        }
    }

    cout << "\n=== 2. Targeted SA Search for ANY Delta^- <= 2 SC Escaper of Thm 2.D (n=7..14) ===\n";
    int sa_found = 0;
    for (int n = 7; n <= 14; n++) {
        int max_a = (n <= 10) ? n : (n <= 12 ? 4 : 3);
        int restarts = (n <= 10) ? 35 : (n <= 12 ? 15 : 8);
        int steps = (n <= 10) ? 60 : 30;
        double global_min = 1e9;
        int esc_cnt = 0;
        for (int r = 0; r < restarts; r++) {
            bool reg = (r % 2 == 0);
            bool ori = (r % 4 < 2);
            Digraph D = rand_din_sc(n, 2, reg, ori, rng);
            double cur = thm2D_margin(D, max_a, 100);
            if (cur < global_min) global_min = cur;
            if (cur < -1e-6) {
                auto brs = get_branches(D, n);
                if (!check_thm2D_mwu(D, brs, 1000)) {
                    esc_cnt++;
                    if (sa_found < 3) {
                        sa_found++;
                        cout << "  [ESCAPER!] n=" << n << " reg=" << reg << " ori=" << ori << " margin=" << cur << " adj:";
                        for (int u = 0; u < n; u++) {
                            cout << " " << u << "->[";
                            bool first = true;
                            for (int v = 0; v < n; v++) if (D.out[u] & (1u << v)) { if (!first) cout << ","; cout << v; first = false; }
                            cout << "]";
                        }
                        cout << "\n";
                    }
                    break;
                }
            }
            for (int s = 0; s < steps; s++) {
                int v = rng() % n;
                vector<int> cur_in;
                for (int u = 0; u < n; u++) if (D.in[v] & (1u << u)) cur_in.push_back(u);
                int old_u = cur_in[rng() % cur_in.size()];
                int new_u = rng() % n;
                if (new_u == v || (D.in[v] & (1u << new_u))) continue;
                if (ori && (D.out[v] & (1u << new_u))) continue;
                Digraph D2 = D;
                D2.del_edge(old_u, v);
                D2.add_edge(new_u, v);
                if (!D2.is_sc()) continue;
                double nxt = thm2D_margin(D2, max_a, 100);
                if (nxt <= cur + 0.02) {
                    D = D2; cur = nxt;
                    if (cur < global_min) global_min = cur;
                    if (cur < -1e-6) {
                        auto brs = get_branches(D, n);
                        if (!check_thm2D_mwu(D, brs, 1000)) {
                            esc_cnt++;
                            if (sa_found < 3) {
                                sa_found++;
                                cout << "  [ESCAPER!] n=" << n << " reg=" << reg << " ori=" << ori << " margin=" << cur << " adj:";
                                for (int u = 0; u < n; u++) {
                                    cout << " " << u << "->[";
                                    bool first = true;
                                    for (int w = 0; w < n; w++) if (D.out[u] & (1u << w)) { if (!first) cout << ","; cout << w; first = false; }
                                    cout << "]";
                                }
                                cout << "\n";
                            }
                            break;
                        }
                    }
                }
            }
        }
        cout << "SA n=" << n << " (max_a=" << max_a << "): verified_escapers=" << esc_cnt << " min_margin=" << fixed << setprecision(4) << global_min << "\n";
    }

    cout << "\n=== 3. 2-Regular Circulants C_n(a, b) (n=5..14) ===\n";
    int circ_tot = 0, circ_esc = 0, circ_cyc = 0;
    for (int n = 5; n <= 14; n++) {
        for (int a = 1; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                Digraph D(n);
                for (int i = 0; i < n; i++) {
                    D.add_edge(i, (i + a) % n);
                    D.add_edge(i, (i + b) % n);
                }
                if (!D.is_sc()) continue;
                circ_tot++;
                if (check_chordless_cycle_2D(D)) circ_cyc++;
                auto brs = get_branches(D, min(n, 4));
                if (!check_thm2D_mwu(D, brs, 400)) {
                    auto brs_full = get_branches(D, n);
                    if (!check_thm2D_mwu(D, brs_full, 1000)) {
                        circ_esc++;
                        cout << "  Circulant escaper: C_" << n << "(" << a << "," << b << ")\n";
                    }
                }
            }
        }
    }
    cout << "Circulants n=5..14 total=" << circ_tot << " Thm2D_esc=" << circ_esc << " cyc_hit=" << circ_cyc << "\n";

    cout << "\n=== 4. Benchmark Theorem 2.D on Delta^- <= 3 SC (n=7..11, incl. P_7) ===\n";
    {
        Digraph P7(7);
        for (int i = 0; i < 7; i++) {
            P7.add_edge(i, (i + 1) % 7);
            P7.add_edge(i, (i + 2) % 7);
            P7.add_edge(i, (i + 4) % 7);
        }
        auto brs = get_branches(P7, 7);
        bool ok2D = check_thm2D_mwu(P7, brs, 1000);
        bool okP = check_pair5050(P7);
        bool okHB = check_hb_thm31(P7);
        cout << "P_7 (3-reg ori tournament): valid_branches=" << brs.size() << " Thm2D=" << ok2D << " Pair5050=" << okP << " HB31=" << okHB << "\n";
    }
    for (int n = 7; n <= 11; n++) {
        int trials = (n <= 9) ? 300 : 150;
        int max_a = (n <= 9) ? n : 4;
        for (int mode = 0; mode < 2; mode++) {
            bool oriented = (mode == 0);
            int hit_2D = 0, hit_p5050 = 0, hit_hb = 0, hit_comb = 0;
            for (int t = 0; t < trials; t++) {
                Digraph D = rand_din_sc(n, 3, true, oriented, rng);
                auto brs = get_branches(D, max_a);
                bool h2 = check_thm2D_mwu(D, brs, 400);
                bool hp = check_pair5050(D);
                bool hb = check_hb_thm31(D);
                if (h2) hit_2D++;
                if (hp) hit_p5050++;
                if (hb) hit_hb++;
                if (h2 || hp || hb) hit_comb++;
            }
            string mname = oriented ? "3in-reg-ori" : "3in-reg-dig";
            cout << "n=" << n << " " << mname << " (" << trials << "): Thm2D=" << hit_2D << "/" << trials
                 << " (" << fixed << setprecision(1) << (100.0 * hit_2D / trials) << "%)"
                 << " Pair5050=" << hit_p5050 << "/" << trials
                 << " HB31=" << hit_hb << "/" << trials
                 << " Comb=" << hit_comb << "/" << trials << " (" << (100.0 * hit_comb / trials) << "%)\n";
        }
    }
    return 0;
}
