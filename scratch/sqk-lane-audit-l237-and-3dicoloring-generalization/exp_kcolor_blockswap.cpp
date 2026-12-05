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
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

bool is_dag(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) return false;
        rem &= ~srcs;
    }
    return true;
}

uint32_t out_kernel(const Digraph& D, uint32_t mask) {
    uint32_t rem = mask, K = 0;
    while (rem) {
        uint32_t srcs = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) srcs |= (1u << v);
        }
        K |= srcs;
        uint32_t del = srcs;
        for (uint32_t m = srcs; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            del |= (D.out[v] & rem);
        }
        rem &= ~del;
    }
    return K;
}

bool is_qk(const Digraph& D, uint32_t Q) {
    uint32_t full = (1u << D.n) - 1;
    for (uint32_t m = Q; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        if (D.out[v] & Q) return false;
    }
    uint32_t n1 = Q;
    for (uint32_t m = Q; m; m &= m - 1) n1 |= D.out[__builtin_ctz(m)];
    uint32_t n2 = n1;
    for (uint32_t m = n1; m; m &= m - 1) n2 |= D.out[__builtin_ctz(m)];
    return n2 == full;
}

uint32_t nplus_closed(const Digraph& D, uint32_t S) {
    uint32_t r = S;
    for (uint32_t m = S; m; m &= m - 1) r |= D.out[__builtin_ctz(m)];
    return r;
}

// Check if D[W] has a kernel (independent set K <= W with W <= N^+[K])
bool has_kernel_in_sub(const Digraph& D, uint32_t W, uint32_t& K_out) {
    vector<int> verts;
    for (uint32_t m = W; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs =
        [&](int idx, uint32_t cur, uint32_t forb, uint32_t cov) {
        if (found) return;
        if (idx == (int)verts.size()) {
            if ((cov & W) == W) { found = true; K_out = cur; }
            return;
        }
        int v = verts[idx];
        if (!(forb & (1u << v))) {
            dfs(idx + 1, cur | (1u << v), forb | D.out[v] | D.in[v], cov | (1u << v) | D.out[v]);
        }
        dfs(idx + 1, cur, forb, cov);
    };
    dfs(0, 0, 0, 0);
    return found;
}

int main() {
    mt19937 rng(20261205);

    // Test 1: Theorem 3.A for k=3 and k=4 on 20,000 random SF digraphs with arbitrary subset P
    int total_k3 = 0, total_k4 = 0;
    int viol_dag = 0, viol_cov = 0, viol_no_return = 0, viol_W_dom = 0, viol_W_col = 0;
    int k3_n11 = 0, k3_W_has_kernel = 0, k3_K3_small = 0, k3_both_fail = 0;
    int k3_both_fail_has_d2 = 0;
    int max_steps_k3 = 0, max_steps_k4 = 0;

    for (int k : {3, 4}) {
        for (int n = 6; n <= 13; ++n) {
            int trials = (k == 3) ? 1500 : 800;
            for (int tr = 0; tr < trials; ++tr) {
                vector<uint32_t> V(k, 0);
                vector<int> col(n);
                for (int i = 0; i < n; ++i) { col[i] = rng() % k; V[col[i]] |= (1u << i); }
                int p_same = rng() % 80;
                int p_cross = 15 + rng() % 80;
                Digraph D(n);
                for (int i = 0; i < n; ++i) {
                    for (int j = 0; j < n; ++j) {
                        if (i == j) continue;
                        if (col[i] == col[j]) {
                            if (i < j && (int)(rng() % 100) < p_same) D.add_edge(i, j);
                        } else {
                            if ((int)(rng() % 100) < p_cross) D.add_edge(i, j);
                        }
                    }
                }
                if (!D.is_sf()) continue;
                if (k == 3) total_k3++; else total_k4++;

                // Saturate V[k-1] so U <= N^+(V[k-1])
                bool changed = true;
                while (changed) {
                    changed = false;
                    for (int i = 0; i < k - 1; ++i) {
                        for (uint32_t m = V[i]; m; m &= m - 1) {
                            int v = __builtin_ctz(m);
                            if ((D.in[v] & V[k-1]) == 0) {
                                V[i] ^= (1u << v);
                                V[k-1] |= (1u << v);
                                changed = true;
                            }
                        }
                    }
                }

                uint32_t moved_U_to_Vk = 0;
                int steps = 0;
                int v_k0_sz = __builtin_popcount(V[k-1]);
                while (true) {
                    uint32_t U = 0;
                    for (int i = 0; i < k - 1; ++i) U |= V[i];
                    uint32_t Kk = out_kernel(D, V[k-1]);
                    uint32_t Xk = V[k-1] & ~nplus_closed(D, U);
                    uint32_t srcX = 0;
                    for (uint32_t m = Xk; m; m &= m - 1) {
                        int v = __builtin_ctz(m);
                        if ((D.in[v] & Xk) == 0) srcX |= (1u << v);
                    }
                    uint32_t avail = Kk & srcX;
                    if (!avail) {
                        // Check endpoint properties!
                        uint32_t W = U | (Xk & ~Kk);
                        uint32_t full = (1u << n) - 1;
                        if (nplus_closed(D, W) != full) viol_W_dom++;
                        if (!is_dag(D, V[0] | (Xk & ~Kk))) viol_W_col++;
                        if (k == 3 && n <= 11) {
                            k3_n11++;
                            uint32_t K_w = 0;
                            bool hk = has_kernel_in_sub(D, W, K_w);
                            bool sm = (2 * __builtin_popcount(Kk) <= n);
                            if (hk) k3_W_has_kernel++;
                            if (sm) k3_K3_small++;
                            if (!hk && !sm) {
                                k3_both_fail++;
                                // Check if there is any QK Q2 <= W
                                bool found_qk_in_W = false;
                                for (uint32_t sub = W; sub; sub = (sub - 1) & W) {
                                    if (is_qk(D, sub)) { found_qk_in_W = true; break; }
                                }
                                if (found_qk_in_W) k3_both_fail_has_d2++;
                            }
                        }
                        break;
                    }
                    // Pick random nonempty subset P of avail
                    uint32_t P = 0;
                    while (!P) {
                        for (uint32_t m = avail; m; m &= m - 1) {
                            int v = __builtin_ctz(m);
                            if (rng() & 1) P |= (1u << v);
                        }
                    }
                    if (P & moved_U_to_Vk) viol_no_return++;

                    vector<uint32_t> S(k - 1, 0);
                    uint32_t S_acc = 0;
                    for (int i = 0; i < k - 1; ++i) {
                        uint32_t check_set = V[k-1] | S_acc;
                        for (uint32_t m = V[i]; m; m &= m - 1) {
                            int v = __builtin_ctz(m);
                            if (((D.in[v] & check_set) & ~P) == 0) {
                                S[i] |= (1u << v);
                            }
                        }
                        S_acc |= S[i];
                    }
                    moved_U_to_Vk |= S_acc;
                    V[0] = (V[0] & ~S[0]) | P;
                    for (int i = 1; i < k - 1; ++i) V[i] = V[i] & ~S[i];
                    V[k-1] = (V[k-1] & ~P) | S_acc;
                    steps++;
                    for (int i = 0; i < k; ++i) if (!is_dag(D, V[i])) viol_dag++;
                    uint32_t U_new = 0;
                    for (int i = 0; i < k - 1; ++i) U_new |= V[i];
                    if ((U_new & ~nplus_closed(D, V[k-1])) != 0) viol_cov++;
                    if (steps > v_k0_sz) { viol_no_return++; break; }
                }
                if (k == 3) max_steps_k3 = max(max_steps_k3, steps);
                else max_steps_k4 = max(max_steps_k4, steps);
            }
        }
    }
    cout << "Theorem 3.A test: k3=" << total_k3 << " (max_steps=" << max_steps_k3 << ")"
         << " k4=" << total_k4 << " (max_steps=" << max_steps_k4 << ")\n";
    cout << "Violations: dag=" << viol_dag << " cov=" << viol_cov
         << " no_return=" << viol_no_return << " W_dom=" << viol_W_dom
         << " W_col=" << viol_W_col << "\n";
    cout << "For k=3 (n<=11): total=" << k3_n11
         << " W_has_kernel=" << k3_W_has_kernel
         << " K3_small=" << k3_K3_small
         << " both_fail=" << k3_both_fail
         << " (of which QK_in_W=" << k3_both_fail_has_d2 << ")\n";
    return 0;
}
