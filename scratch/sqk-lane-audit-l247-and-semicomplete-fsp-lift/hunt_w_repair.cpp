#include <bits/stdc++.h>
using namespace std;

using Mask = uint32_t;

struct Digraph {
    int n;
    Mask out[20], inn[20];
};

inline bool is_indep(const Digraph& D, Mask S) {
    Mask m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        if (D.out[u] & S) return false;
    }
    return true;
}

inline Mask n1_closed(const Digraph& D, Mask S) {
    Mask res = S, m = S;
    while (m) {
        int u = __builtin_ctz(m);
        m &= m - 1;
        res |= D.out[u];
    }
    return res;
}

inline Mask n2_closed(const Digraph& D, Mask S) {
    return n1_closed(D, n1_closed(D, S));
}

bool find_out_kernel(const Digraph& D, Mask sub, Mask& K_out) {
    if (sub == 0) { K_out = 0; return true; }
    Mask rem = sub, K = 0;
    while (rem) {
        Mask srcs = 0, m = rem;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((D.inn[v] & rem) == 0) srcs |= (1u << v);
        }
        if (!srcs) break;
        K |= srcs;
        rem &= ~n1_closed(D, srcs);
    }
    if (!rem) { K_out = K; return true; }
    int verts[20], k = 0;
    Mask m = rem;
    while (m) { verts[k++] = __builtin_ctz(m); m &= m - 1; }
    bool found = false;
    function<void(int, Mask, Mask)> bt = [&](int idx, Mask cur, Mask dom) {
        if (found) return;
        if (dom == rem) { K_out = K | cur; found = true; return; }
        if (idx == k) return;
        int v = verts[idx];
        if (((D.out[v] | D.inn[v]) & cur) == 0) {
            bt(idx + 1, cur | (1u << v), dom | (((1u << v) | D.out[v]) & rem));
        }
        if (!found) bt(idx + 1, cur, dom);
    };
    bt(0, 0, 0);
    return found;
}

void find_all_out_kernels(const Digraph& D, Mask sub, vector<Mask>& ks, int cap = 64) {
    ks.clear();
    if (sub == 0) { ks.push_back(0); return; }
    int verts[20], k = 0;
    Mask m = sub;
    while (m) { verts[k++] = __builtin_ctz(m); m &= m - 1; }
    function<void(int, Mask, Mask)> bt = [&](int idx, Mask cur, Mask dom) {
        if ((int)ks.size() >= cap) return;
        if (dom == sub) { ks.push_back(cur); return; }
        if (idx == k) return;
        int v = verts[idx];
        if (((D.out[v] | D.inn[v]) & cur) == 0) {
            bt(idx + 1, cur | (1u << v), dom | (((1u << v) | D.out[v]) & sub));
        }
        bt(idx + 1, cur, dom);
    };
    bt(0, 0, 0);
}

bool two_kp_strong_p(const Digraph& D, Mask W, Mask U0, Mask T0, Mask& Q1, Mask& Q2) {
    Digraph DW; DW.n = D.n;
    for (int i = 0; i < D.n; i++) { DW.out[i] = D.out[i] & W; DW.inn[i] = D.inn[i] & W; }
    Mask S_init = 0, m = U0;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if ((DW.inn[u] & T0) == 0) S_init |= (1u << u);
    }
    Mask U = U0 & ~S_init, T = T0 | S_init;
    for (int step = 0; step <= D.n; step++) {
        Mask K2 = 0;
        if (!find_out_kernel(DW, T, K2)) return false;
        Mask X = 0; m = T;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((DW.inn[v] & U) == 0) X |= (1u << v);
        }
        Mask srcX = 0; m = X;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if ((DW.inn[v] & X) == 0) srcX |= (1u << v);
        }
        Mask P = K2 & srcX;
        if (!P) {
            Mask W1 = U | (X & ~K2);
            if (!find_out_kernel(DW, W1, Q1)) return false;
            Q2 = K2;
            return true;
        }
        Mask Up = U | P, Tp = T & ~P;
        Mask S = 0; m = Up;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            if ((DW.inn[u] & Tp) == 0) S |= (1u << u);
        }
        U = Up & ~S; T = Tp | S;
    }
    return false;
}

int check_side(const Digraph& D, Mask QW, Mask all_mask) {
    int half = D.n / 2;
    Mask M = all_mask & ~n2_closed(D, QW);
    Mask KM = 0;
    if (!find_out_kernel(D, M, KM)) return 0;
    Mask B = QW & n1_closed(D, KM);
    if (B == 0) {
        Mask cand = QW | KM;
        if (__builtin_popcount(cand) <= half && is_indep(D, cand) && n2_closed(D, cand) == all_mask)
            return 1;
    }
    Mask Qhat = (QW & ~B) | KM;
    Mask R = all_mask & ~n2_closed(D, Qhat);
    if (R == 0) {
        if (__builtin_popcount(Qhat) <= half && is_indep(D, Qhat))
            return 2;
    }
    Mask NB = n1_closed(D, B) & ~B;
    Mask Y = 0, m = NB;
    while (m) {
        int y = __builtin_ctz(m); m &= m - 1;
        if (D.out[y] & R) Y |= (1u << y);
    }
    vector<Mask> kys;
    find_all_out_kernels(D, Y, kys, 64);
    Mask QW_rem = QW & ~B;
    for (Mask KY : kys) {
        if (n1_closed(D, KY) & QW_rem) continue;
        Mask cand = Qhat | KY;
        if (__builtin_popcount(cand) <= half && is_indep(D, cand) && n2_closed(D, cand) == all_mask)
            return 3;
    }
    return 0;
}

// Check 1-step Bridge-with-Drop and Iterated Bridge-with-Drop
// returns: 1 = 1-step Bridge-with-Drop closes, 2 = Iterated Bridge-with-Drop closes, 0 = fail
int check_bridge_with_drop(const Digraph& D, Mask QW, Mask all_mask) {
    int half = D.n / 2;
    Mask M = all_mask & ~n2_closed(D, QW);
    Mask KM = 0;
    if (!find_out_kernel(D, M, KM)) return 0;
    Mask B = QW & n1_closed(D, KM);
    Mask Qhat = (QW & ~B) | KM;
    Mask R = all_mask & ~n2_closed(D, Qhat);
    if (R == 0) return (__builtin_popcount(Qhat) <= half && is_indep(D, Qhat)) ? 1 : 0;
    Mask NB = n1_closed(D, B) & ~B;
    Mask Y = 0, m = NB;
    while (m) { int y = __builtin_ctz(m); m &= m - 1; if (D.out[y] & R) Y |= (1u << y); }
    vector<Mask> kys;
    find_all_out_kernels(D, Y, kys, 32);
    for (Mask KY : kys) {
        Mask B2 = Qhat & n1_closed(D, KY);
        Mask Q2 = (Qhat & ~B2) | KY;
        if (n2_closed(D, Q2) == all_mask && __builtin_popcount(Q2) <= half && is_indep(D, Q2))
            return 1;
    }
    // Iterated Bridge-with-Drop (up to 6 rounds)
    Mask curQ = Qhat, lastB = B;
    for (int round = 0; round < 6; round++) {
        Mask curR = all_mask & ~n2_closed(D, curQ);
        if (curR == 0) return (__builtin_popcount(curQ) <= half && is_indep(D, curQ)) ? 2 : 0;
        Mask curNB = n1_closed(D, lastB) & ~lastB;
        Mask curY = 0; m = curNB;
        while (m) { int y = __builtin_ctz(m); m &= m - 1; if (D.out[y] & curR) curY |= (1u << y); }
        Mask KY = 0;
        if (!curY || !find_out_kernel(D, curY, KY)) return 0;
        Mask rev = 0, mm = curQ;
        while (mm) { int u = __builtin_ctz(mm); mm &= mm - 1; if (D.out[u] & KY) rev |= (1u << u); }
        Mask nextB = curQ & (n1_closed(D, KY) | rev);
        curQ = (curQ & ~nextB) | KY;
        lastB = nextB;
    }
    Mask curR = all_mask & ~n2_closed(D, curQ);
    return (curR == 0 && __builtin_popcount(curQ) <= half && is_indep(D, curQ)) ? 2 : 0;
}

int main() {
    mt19937 rng(20261205);
    long long tested = 0, both_blocked = 0, all3_fail = 0, bdrop1_closed = 0, bdrop_iter_closed = 0;
    auto t0 = chrono::steady_clock::now();
    int best_n = 99;
    Digraph best_D; Mask best_W = 0, best_Q1 = 0, best_Q2 = 0;

    while (true) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - t0).count() >= 12) break;

        int n = 7 + (rng() % 7);
        int v3_sz = 1 + (rng() % max(1, min(4, n - 4)));
        int w_sz = n - v3_sz;
        int u_sz = 1 + (rng() % (w_sz - 1));
        Mask all_mask = (1u << n) - 1;
        Mask W = (1u << w_sz) - 1;
        Mask U0 = (1u << u_sz) - 1;
        Mask T0 = W & ~U0;

        Digraph D; D.n = n;
        memset(D.out, 0, sizeof(D.out));
        memset(D.inn, 0, sizeof(D.inn));

        auto add_arc = [&](int u, int v) {
            if (u == v) return;
            D.out[u] |= (1u << v);
            D.inn[v] |= (1u << u);
        };

        int p_in = 25 + 25 * (rng() % 3);
        for (int u = 0; u < u_sz; u++)
            for (int v = u + 1; v < u_sz; v++)
                if ((int)(rng() % 100) < p_in) add_arc(u, v);
        for (int u = u_sz; u < w_sz; u++)
            for (int v = u + 1; v < w_sz; v++)
                if ((int)(rng() % 100) < p_in) add_arc(u, v);
        for (int u = 0; u < u_sz; u++)
            for (int v = u_sz; v < w_sz; v++) {
                if ((int)(rng() % 100) < 35) add_arc(u, v);
                if ((int)(rng() % 100) < 35) add_arc(v, u);
            }
        for (int v = 0; v < w_sz; v++) {
            if ((D.inn[v] & W) == 0) {
                int u = (v < u_sz) ? (u_sz + rng() % (w_sz - u_sz)) : (rng() % u_sz);
                add_arc(u, v);
            }
        }
        for (int u = w_sz; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if ((int)(rng() % 100) < 35) add_arc(u, v);
        for (int v = w_sz; v < n; v++) {
            int deg = 1 + (rng() % 2);
            for (int d = 0; d < deg; d++) add_arc(rng() % w_sz, v);
            for (int u = 0; u < w_sz; u++)
                if ((int)(rng() % 100) < 55) add_arc(v, u);
        }

        Mask Q1 = 0, Q2 = 0;
        if (!two_kp_strong_p(D, W, U0, T0, Q1, Q2)) continue;
        tested++;

        int r1 = check_side(D, Q1, all_mask);
        int r2 = check_side(D, Q2, all_mask);
        if (r1 != 1 && r2 != 1) both_blocked++;
        if (r1 == 0 && r2 == 0) {
            all3_fail++;
            int bd1 = check_bridge_with_drop(D, Q1, all_mask);
            int bd2 = check_bridge_with_drop(D, Q2, all_mask);
            if (bd1 == 1 || bd2 == 1) bdrop1_closed++;
            else if (bd1 == 2 || bd2 == 2) bdrop_iter_closed++;
            if (n < best_n) {
                best_n = n; best_D = D; best_W = W; best_Q1 = Q1; best_Q2 = Q2;
            }
        }
    }
    cout << "tested=" << tested << " both_blocked=" << both_blocked
         << " all3_fail=" << all3_fail
         << " bdrop1_closed=" << bdrop1_closed
         << " bdrop_iter_closed=" << bdrop_iter_closed << "\n";
    if (best_n < 99) {
        cout << "MINIMAL ALL-3-FAIL WITNESS: n=" << best_n
             << " W=" << best_W << " Q1=" << best_Q1 << " Q2=" << best_Q2 << "\n";
        for (int u = 0; u < best_n; u++) {
            cout << "  " << u << ":";
            for (int v = 0; v < best_n; v++) if (best_D.out[u] & (1u << v)) cout << " " << v;
            cout << "\n";
        }
    }
    return 0;
}
