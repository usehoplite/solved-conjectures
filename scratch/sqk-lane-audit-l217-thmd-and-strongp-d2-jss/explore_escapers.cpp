#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
};

bool is_sc(const Digraph& D) {
    int n = D.n;
    auto reach = [&](const vector<uint32_t>& adj) {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        return vis == ((1u << n) - 1);
    };
    return reach(D.out) && reach(D.in);
}

bool is_half_blocked(const Digraph& D, uint32_t hmask, uint32_t A) {
    if (A == 0 || __builtin_popcount(A) <= 1) return true;
    uint32_t common_adj = hmask;
    for (uint32_t m = A; m; m &= m - 1) {
        int a = __builtin_ctz(m);
        common_adj &= ((D.out[a] | D.in[a]) & hmask);
    }
    for (uint32_t m = hmask; m; m &= m - 1) {
        int x = __builtin_ctz(m);
        uint32_t nmx = (D.in[x] & hmask) | (1u << x);
        if ((nmx & ~common_adj) == 0) return true;
    }
    return false;
}

bool is_sf(const Digraph& D, uint32_t hmask) {
    if (hmask == 0) return false;
    for (uint32_t m = hmask; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if ((D.in[v] & hmask) == 0) return false;
    }
    return true;
}

// Cycle Partial-Drop (L209 T2.D+): set of PD-good vertices contains a directed cycle
bool has_pd_cycle(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    uint32_t good = 0;
    for (int k = 0; k < n; ++k) {
        uint32_t Z = (1u << k) | D.out[k];
        uint32_t H = all & ~Z;
        if (!is_sf(D, H)) continue;
        uint32_t A = D.in[k] & H;
        if (is_half_blocked(D, H, A)) good |= (1u << k);
    }
    while (good) {
        uint32_t srcs = 0;
        for (uint32_t m = good; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & good) == 0) srcs |= (1u << v);
        }
        if (!srcs) return true;
        good &= ~srcs;
    }
    return false;
}

bool has_thm_aplus(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        for (uint32_t m = D.out[u1]; m; m &= m - 1) {
            int u2 = __builtin_ctz(m);
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            uint32_t S = 0;
            while (true) {
                uint32_t srcs = 0;
                for (uint32_t x = H; x; x &= x - 1) {
                    int v = __builtin_ctz(x);
                    if ((D.in[v] & H) == 0) srcs |= (1u << v);
                }
                if (!srcs) break;
                S |= srcs;
                H &= ~srcs;
            }
            if (H == 0) continue;
            if ((D.out[u1] & H) != 0) continue;
            if ((D.in[u2] & H) != 0) continue;
            uint32_t A1 = D.in[u1] & H;
            if (A1 == 0 || !is_half_blocked(D, H, A1)) continue;
            uint32_t u2_out = D.out[u2];
            bool ok = true;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.in[s] & u2_out) == 0) { ok = false; break; }
            }
            if (!ok) continue;
            uint32_t elig = 0;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.out[s] & H) == 0 && !(D.out[s] & (1u << u1)) && !(D.out[u1] & (1u << s))) {
                    elig |= (1u << s);
                }
            }
            bool found = false;
            for (uint32_t sub = elig; ; sub = (sub - 1) & elig) {
                bool ind = true;
                for (uint32_t x = sub; x; x &= x - 1) {
                    int s = __builtin_ctz(x);
                    if (D.out[s] & sub) { ind = false; break; }
                }
                if (ind) {
                    uint32_t scov = S & ~sub;
                    uint32_t covby = (1u << u1) | sub;
                    bool cov_ok = true;
                    for (uint32_t x = scov; x; x &= x - 1) {
                        int s = __builtin_ctz(x);
                        if ((D.in[s] & covby) == 0) { cov_ok = false; break; }
                    }
                    if (cov_ok) { found = true; break; }
                }
                if (sub == 0) break;
            }
            if (found) return true;
        }
    }
    return false;
}

// Theorem A++: Peeling with coupled out-arcs B = N^+(S_add) cap H'
bool has_thm_app(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        for (uint32_t m = D.out[u1]; m; m &= m - 1) {
            int u2 = __builtin_ctz(m);
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            uint32_t S = 0;
            while (true) {
                uint32_t srcs = 0;
                for (uint32_t x = H; x; x &= x - 1) {
                    int v = __builtin_ctz(x);
                    if ((D.in[v] & H) == 0) srcs |= (1u << v);
                }
                if (!srcs) break;
                S |= srcs;
                H &= ~srcs;
            }
            if (H == 0) continue;
            if ((D.out[u1] & H) != 0) continue;
            if ((D.in[u2] & H) != 0) continue;
            uint32_t A1 = D.in[u1] & H;
            if (A1 == 0) continue;
            uint32_t u2_out = D.out[u2];
            bool ok = true;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.in[s] & u2_out) == 0) { ok = false; break; }
            }
            if (!ok) continue;
            bool u2_to_u1 = (D.out[u2] & (1u << u1)) || ((W & D.in[u1]) != 0);
            uint32_t nm_A1 = A1;
            for (uint32_t x = A1; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                nm_A1 |= (D.in[a] & H);
            }
            uint32_t elig = 0;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.out[s] & (1u << u1)) || (D.out[u1] & (1u << s))) continue;
                uint32_t Bs = D.out[s] & H;
                if (!u2_to_u1 && (Bs & ~nm_A1) != 0) continue;
                elig |= (1u << s);
            }
            for (uint32_t sub = elig; ; sub = (sub - 1) & elig) {
                bool ind = true;
                uint32_t B = 0;
                for (uint32_t x = sub; x; x &= x - 1) {
                    int s = __builtin_ctz(x);
                    if (D.out[s] & sub) { ind = false; break; }
                    B |= (D.out[s] & H);
                }
                if (ind && is_half_blocked(D, H, A1 | B)) {
                    uint32_t scov = S & ~sub;
                    uint32_t covby = (1u << u1) | sub;
                    bool cov_ok = true;
                    for (uint32_t x = scov; x; x &= x - 1) {
                        int s = __builtin_ctz(x);
                        if ((D.in[s] & covby) == 0) { cov_ok = false; break; }
                    }
                    if (cov_ok) return true;
                }
                if (sub == 0) break;
            }
        }
    }
    return false;
}

bool has_thm_d(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        for (uint32_t m = D.out[u1]; m; m &= m - 1) {
            int u2 = __builtin_ctz(m);
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            if (!is_sf(D, H)) continue;
            if ((D.out[u1] & H) != 0) continue;
            uint32_t A1 = D.in[u1] & H;
            uint32_t A2 = D.in[u2] & H;
            if (A1 == 0 || !is_half_blocked(D, H, A1)) continue;
            if (A2 == 0) return true;
            bool u2_reaches_u1 = (D.out[u2] & (1u << u1)) || ((W & D.in[u1]) != 0);
            if (u2_reaches_u1 && is_half_blocked(D, H, A2)) return true;
            uint32_t common_adj = H;
            for (uint32_t x = A2; x; x &= x - 1) {
                int a = __builtin_ctz(x);
                common_adj &= ((D.out[a] | D.in[a]) & H);
            }
            for (uint32_t x = A1; x; x &= x - 1) {
                int v = __builtin_ctz(x);
                uint32_t nmv = (D.in[v] & H) | (1u << v);
                if ((nmv & ~common_adj) == 0) return true;
            }
        }
    }
    return false;
}

bool has_thm_b_or_c(const Digraph& D) {
    int n = D.n;
    vector<bool> is11(n, false);
    for (int v = 0; v < n; ++v)
        if (__builtin_popcount(D.in[v]) == 1 && __builtin_popcount(D.out[v]) == 1)
            is11[v] = true;
    for (int u1 = 0; u1 < n; ++u1) if (is11[u1]) {
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2]) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (!is11[u3]) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u3]);
        if (p != w && p != u2 && p != u3 && w != u1 && w != u2) return true;
    }
    for (int u1 = 0; u1 < n; ++u1) if (is11[u1]) {
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2]) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u2]);
        if (p == w || p == u2 || w == u1) continue;
        uint32_t dpmask = ((1u << n) - 1) & ~(1u << u1) & ~(1u << u2);
        auto in_dp = [&](int x) {
            uint32_t res = D.in[x] & dpmask;
            if (x == w) res |= (1u << p);
            return res;
        };
        uint32_t npm_w = ((D.out[w] | D.in[w]) & dpmask) | (1u << p);
        npm_w &= ~(1u << w);
        uint32_t target = (((D.in[p] | (1u << p)) & dpmask) & ~(1u << w)) & npm_w;
        for (uint32_t m = dpmask & ~(1u << w); m; m &= m - 1) {
            int v = __builtin_ctz(m);
            uint32_t nmv = in_dp(v) | (1u << v);
            if ((nmv & ~target) == 0) return true;
        }
    }
    return false;
}

// Theorem C+: Arc-reversal 2-vertex subdivision contraction when w -> p and d^-(p) >= 2
bool has_thm_cplus(const Digraph& D) {
    int n = D.n;
    vector<bool> is11(n, false);
    for (int v = 0; v < n; ++v)
        if (__builtin_popcount(D.in[v]) == 1 && __builtin_popcount(D.out[v]) == 1)
            is11[v] = true;
    for (int u1 = 0; u1 < n; ++u1) if (is11[u1]) {
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2]) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u2]);
        if (p == w || p == u2 || w == u1) continue;
        if (!(D.out[w] & (1u << p))) continue;
        uint32_t dpmask = ((1u << n) - 1) & ~(1u << u1) & ~(1u << u2);
        uint32_t in_p_dpp = (D.in[p] & dpmask) & ~(1u << w);
        if (in_p_dpp == 0) continue;
        auto in_dpp = [&](int x) {
            uint32_t res = D.in[x] & dpmask;
            if (x == w) res |= (1u << p);
            if (x == p) res &= ~(1u << w);
            return res;
        };
        uint32_t npm_w = (((D.out[w] | D.in[w]) & dpmask) | (1u << p)) & ~(1u << w);
        uint32_t target = (in_p_dpp | (1u << p)) & npm_w;
        for (uint32_t m = dpmask & ~(1u << w); m; m &= m - 1) {
            int v = __builtin_ctz(m);
            uint32_t nmv = in_dpp(v) | (1u << v);
            if ((nmv & ~target) == 0) return true;
        }
    }
    return false;
}

// Theorem D+: Non-isolated bridge with iterative peeling when A1 perp A2 (so E11 = empty)
bool has_thm_dplus(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int u1 = 0; u1 < n; ++u1) {
        for (uint32_t m = D.out[u1]; m; m &= m - 1) {
            int u2 = __builtin_ctz(m);
            uint32_t W = D.out[u2] & ~(1u << u1);
            uint32_t Z = (1u << u1) | (1u << u2) | W;
            uint32_t H = all & ~Z;
            uint32_t S = 0;
            while (true) {
                uint32_t srcs = 0;
                for (uint32_t x = H; x; x &= x - 1) {
                    int v = __builtin_ctz(x);
                    if ((D.in[v] & H) == 0) srcs |= (1u << v);
                }
                if (!srcs) break;
                S |= srcs;
                H &= ~srcs;
            }
            if (H == 0 || S == 0) continue; // S==0 is already Thm D
            if ((D.out[u1] & H) != 0) continue;
            uint32_t A1 = D.in[u1] & H;
            uint32_t A2 = D.in[u2] & H;
            if (A1 == 0 || A2 == 0) continue; // A2==0 is already Thm A+
            if (!is_half_blocked(D, H, A1)) continue;
            // Check E11 = empty: A1 cap A2 = 0 and every a1 in A1 adjacent to every a2 in A2
            if (A1 & A2) continue;
            bool perp = true;
            for (uint32_t x = A1; x; x &= x - 1) {
                int a1 = __builtin_ctz(x);
                if ((A2 & ~(D.out[a1] | D.in[a1])) != 0) { perp = false; break; }
            }
            if (!perp) continue;
            // Check D1 or D2 condition on H
            bool d_ok = false;
            bool u2_reaches_u1 = (D.out[u2] & (1u << u1)) || ((W & D.in[u1]) != 0);
            if (u2_reaches_u1 && is_half_blocked(D, H, A2)) d_ok = true;
            if (!d_ok) {
                uint32_t common_adj = H;
                for (uint32_t x = A2; x; x &= x - 1) {
                    int a = __builtin_ctz(x);
                    common_adj &= ((D.out[a] | D.in[a]) & H);
                }
                for (uint32_t x = A1; x; x &= x - 1) {
                    int v = __builtin_ctz(x);
                    uint32_t nmv = (D.in[v] & H) | (1u << v);
                    if ((nmv & ~common_adj) == 0) { d_ok = true; break; }
                }
            }
            if (!d_ok) continue;
            // Check peeling condition S = S_cov + S_add (same as Thm A+)
            uint32_t u2_out = D.out[u2];
            bool ok = true;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.in[s] & u2_out) == 0) { ok = false; break; }
            }
            if (!ok) continue;
            uint32_t elig = 0;
            for (uint32_t x = S; x; x &= x - 1) {
                int s = __builtin_ctz(x);
                if ((D.out[s] & H) == 0 && !(D.out[s] & (1u << u1)) && !(D.out[u1] & (1u << s))) {
                    elig |= (1u << s);
                }
            }
            for (uint32_t sub = elig; ; sub = (sub - 1) & elig) {
                bool ind = true;
                for (uint32_t x = sub; x; x &= x - 1) {
                    int s = __builtin_ctz(x);
                    if (D.out[s] & sub) { ind = false; break; }
                }
                if (ind) {
                    uint32_t scov = S & ~sub;
                    uint32_t covby = (1u << u1) | sub;
                    bool cov_ok = true;
                    for (uint32_t x = scov; x; x &= x - 1) {
                        int s = __builtin_ctz(x);
                        if ((D.in[s] & covby) == 0) { cov_ok = false; break; }
                    }
                    if (cov_ok) return true;
                }
                if (sub == 0) break;
            }
        }
    }
    return false;
}

// Theorem E: Unconditional 3-ear deletion w -> u1 -> u2 -> u3 -> w (d^-(w) >= 2)
bool has_thm_e(const Digraph& D) {
    int n = D.n;
    vector<bool> is11(n, false);
    for (int v = 0; v < n; ++v)
        if (__builtin_popcount(D.in[v]) == 1 && __builtin_popcount(D.out[v]) == 1)
            is11[v] = true;
    for (int u1 = 0; u1 < n; ++u1) if (is11[u1]) {
        int u2 = __builtin_ctz(D.out[u1]);
        if (!is11[u2]) continue;
        int u3 = __builtin_ctz(D.out[u2]);
        if (!is11[u3]) continue;
        int p = __builtin_ctz(D.in[u1]);
        int w = __builtin_ctz(D.out[u3]);
        if (p == w && p != u1 && p != u2 && p != u3 && __builtin_popcount(D.in[w]) >= 2)
            return true;
    }
    return false;
}

int main() {
    mt19937 rng(42);
    int N = 2000;
    cout << "=== OriSC Delta+ <= 2 ===\n";
    for (int n = 7; n <= 12; ++n) {
        int got = 0, hit_l217 = 0, hit_new = 0;
        int cnt_cplus = 0, cnt_app = 0, cnt_dplus = 0, cnt_e = 0;
        while (got < N) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                int deg = 1 + (rng() % 2);
                for (int t = 0; t < deg; ++t) {
                    int v = rng() % n;
                    if (v == u) continue;
                    if (D.out[v] & (1u << u)) continue;
                    D.add_arc(u, v);
                }
            }
            bool ok = true;
            for (int u = 0; u < n; ++u) if (__builtin_popcount(D.out[u]) > 2 || __builtin_popcount(D.out[u]) == 0) ok = false;
            if (!ok || !is_sc(D)) continue;
            got++;
            bool l217 = has_pd_cycle(D) || has_thm_aplus(D) || has_thm_d(D) || has_thm_b_or_c(D);
            bool cp = has_thm_cplus(D);
            bool app = has_thm_app(D);
            bool dp = has_thm_dplus(D);
            bool te = has_thm_e(D);
            if (cp) cnt_cplus++;
            if (app) cnt_app++;
            if (dp) cnt_dplus++;
            if (te) cnt_e++;
            if (l217) hit_l217++;
            if (l217 || cp || app || dp || te) hit_new++;
        }
        cout << "n=" << n << " OriSC Delta+<=2: L217=" << hit_l217 << "/" << N
             << " (" << fixed << setprecision(1) << (100.0 * hit_l217 / N) << "%)"
             << " -> +New=" << hit_new << "/" << N
             << " (" << (100.0 * hit_new / N) << "%)"
             << " [C+:" << cnt_cplus << ", A++:" << cnt_app << ", D+:" << cnt_dplus << ", E:" << cnt_e << "]\n";
    }
    cout << "=== OriSC Delta+- <= 3 ===\n";
    for (int n = 8; n <= 12; ++n) {
        int got = 0, hit_l217 = 0, hit_new = 0;
        int cnt_cplus = 0, cnt_app = 0, cnt_dplus = 0, cnt_e = 0;
        while (got < N) {
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                int deg = 1 + (rng() % 3);
                for (int t = 0; t < deg; ++t) {
                    int v = rng() % n;
                    if (v == u) continue;
                    if (D.out[v] & (1u << u)) continue;
                    if (__builtin_popcount(D.in[v]) >= 3) continue;
                    D.add_arc(u, v);
                }
            }
            bool ok = true;
            for (int u = 0; u < n; ++u)
                if (__builtin_popcount(D.out[u]) == 0 || __builtin_popcount(D.out[u]) > 3 || __builtin_popcount(D.in[u]) > 3)
                    ok = false;
            if (!ok || !is_sc(D)) continue;
            got++;
            bool l217 = has_pd_cycle(D) || has_thm_aplus(D) || has_thm_d(D) || has_thm_b_or_c(D);
            bool cp = has_thm_cplus(D);
            bool app = has_thm_app(D);
            bool dp = has_thm_dplus(D);
            bool te = has_thm_e(D);
            if (cp) cnt_cplus++;
            if (app) cnt_app++;
            if (dp) cnt_dplus++;
            if (te) cnt_e++;
            if (l217) hit_l217++;
            if (l217 || cp || app || dp || te) hit_new++;
        }
        cout << "n=" << n << " OriSC Delta+-<=3: L217=" << hit_l217 << "/" << N
             << " (" << fixed << setprecision(1) << (100.0 * hit_l217 / N) << "%)"
             << " -> +New=" << hit_new << "/" << N
             << " (" << (100.0 * hit_new / N) << "%)"
             << " [C+:" << cnt_cplus << ", A++:" << cnt_app << ", D+:" << cnt_dplus << ", E:" << cnt_e << "]\n";
    }
    return 0;
}
