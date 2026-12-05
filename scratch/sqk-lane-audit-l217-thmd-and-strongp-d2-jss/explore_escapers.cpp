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

bool has_t21(const Digraph& D) {
    int n = D.n;
    uint32_t all = (1u << n) - 1;
    for (int k = 0; k < n; ++k) {
        uint32_t Z = (1u << k) | D.out[k];
        uint32_t H = all & ~Z;
        if (!is_sf(D, H)) continue;
        uint32_t A = D.in[k] & H;
        if (A != 0 && is_half_blocked(D, H, A)) return true;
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

int main() {
    mt19937 rng(42);
    int n = 7;
    int N = 2000;
    int got = 0, hit = 0, esc = 0;
    vector<Digraph> escapers;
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
        if (has_t21(D) || has_thm_aplus(D) || has_thm_d(D) || has_thm_b_or_c(D)) {
            hit++;
        } else {
            esc++;
            if (escapers.size() < 10) escapers.push_back(D);
        }
    }
    cout << "n=7 OriSC Delta+<=2: hit=" << hit << "/" << N << " esc=" << esc << "\n";
    for (size_t i = 0; i < escapers.size(); ++i) {
        cout << "Escaper #" << i << ":\n";
        const auto& D = escapers[i];
        for (int u = 0; u < n; ++u) {
            cout << "  " << u << " (d-=" << __builtin_popcount(D.in[u]) << ", d+=" << __builtin_popcount(D.out[u]) << ") ->";
            for (int v = 0; v < n; ++v) if (D.out[u] & (1u << v)) cout << " " << v;
            cout << "\n";
        }
    }
    return 0;
}
