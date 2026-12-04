#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    uint32_t adj[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj, 0, sizeof(adj));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v);
            adj[v] &= ~(1u << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t N1(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    uint32_t N2(uint32_t S) const {
        uint32_t n1 = N1(S);
        uint32_t res = n1;
        for (uint32_t m = n1; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool has_IS_8_rec(uint32_t cand, int sz) const {
        if (sz >= 8) return true;
        if (sz + __builtin_popcount(cand) < 8) return false;
        while (cand) {
            if (sz + __builtin_popcount(cand) < 8) return false;
            int v = __builtin_ctz(cand);
            cand &= ~(1u << v);
            if (has_IS_8_rec(cand & ~adj[v], sz + 1)) return true;
        }
        return false;
    }
    bool alpha_le_7() const {
        return !has_IS_8_rec((1u << n) - 1, 0);
    }
    void enum_max_qks(uint32_t R_set, uint32_t P, uint32_t X, vector<uint32_t>& qks) const {
        if (P == 0 && X == 0) {
            uint32_t all = (1u << n) - 1;
            if (N2(R_set) == all) qks.push_back(R_set);
            return;
        }
        uint32_t PX = P | X;
        int u = __builtin_ctz(PX);
        uint32_t cand = P & (adj[u] | (1u << u));
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= ~(1u << v);
            uint32_t non_adj_v = ~adj[v] & ~(1u << v);
            enum_max_qks(R_set | (1u << v), P & non_adj_v, X & non_adj_v, qks);
            P &= ~(1u << v);
            X |= (1u << v);
        }
    }
};

uint32_t E_mask[7];
uint32_t U_N1[7];

void init_paley() {
    for (int i = 0; i < 7; i++) {
        E_mask[i] = 0;
        U_N1[i] = 0;
        int shifts[4] = {0, 1, 2, 4};
        for (int s : shifts) {
            int k = (i + s) % 7;
            E_mask[i] |= (1u << (7 + k));
            U_N1[i] |= (1u << k);
        }
    }
}

Digraph make_base(int r) {
    Digraph D(14 + r);
    for (int i = 0; i < 7; i++) {
        D.add_arc(i, (i + 1) % 7);
        D.add_arc(i, (i + 2) % 7);
        D.add_arc(i, (i + 4) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

struct Stats {
    int k_succ, k_Q, k_R;
    int avoidable_kings;
    int max_avoid_Q;
    int num_max_qks;
    uint32_t best_qk;
};

Stats analyze(const Digraph& D) {
    Stats st{0, 0, 0, 0, 0, 0, 0};
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t all = (1u << D.n) - 1;
    for (int i = 0; i < 7; i++) {
        uint32_t q_out = Q_mask & ~E_mask[i];
        if (D.in[i] & q_out) {
            st.k_Q++;
            continue;
        }
        uint32_t Xi = all & ~D.N2(1u << i);
        uint32_t Bi = Xi & D.in[i];
        uint32_t n1 = q_out;
        for (uint32_t m = q_out; m; m &= m - 1) n1 |= (D.out[__builtin_ctz(m)] & Xi);
        uint32_t n2 = n1;
        for (uint32_t m = n1; m; m &= m - 1) n2 |= (D.out[__builtin_ctz(m)] & Xi);
        if ((Bi & ~n2) == 0) st.k_succ++;
        else st.k_R++;
    }
    vector<uint32_t> qks;
    D.enum_max_qks(0, all, 0, qks);
    st.num_max_qks = (int)qks.size();
    int king_ok = 0;
    for (uint32_t F : qks) {
        int av = 7 - __builtin_popcount(F & Q_mask);
        if (av > st.max_avoid_Q) {
            st.max_avoid_Q = av;
            st.best_qk = F;
        }
        for (int i = 0; i < 7; i++) {
            if ((F & E_mask[i]) == 0) king_ok |= (1 << i);
        }
    }
    st.avoidable_kings = __builtin_popcount(king_ok);
    return st;
}

Digraph build_133(int r, mt19937& rng) {
    Digraph D = make_base(r);
    D.add_arc(7 + 6, 1);
    D.add_arc(7 + 5, 2);
    D.add_arc(7 + 3, 4);
    int targets[3] = {3, 5, 6};
    for (int idx = 0; idx < 3; idx++) {
        int v = 14 + idx;
        int i = targets[idx];
        D.add_arc(v, i);
        int allowed_q[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
        int mask = 1 + (rng() % 7);
        for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed_q[b], v);
        for (int u = 0; u < 7; u++) {
            if (u == i) continue;
            if (!((U_N1[i] >> u) & 1u)) {
                int c = rng() % 4;
                if (c == 1) D.add_arc(v, u);
                else if (c == 2) D.add_arc(u, v);
                else if (c == 3) { D.add_arc(v, u); D.add_arc(u, v); }
            } else {
                if (rng() % 3 == 0) D.add_arc(v, u);
            }
        }
    }
    for (int v = 17; v < 14 + r; v++) {
        int qm = 1 + (rng() % 127);
        for (int q = 0; q < 7; q++) if ((qm >> q) & 1) D.add_arc(7 + q, v);
        for (int u = 0; u < 7; u++) {
            int c = rng() % 4;
            if (c & 1) D.add_arc(v, u);
            if (c & 2) D.add_arc(u, v);
        }
    }
    for (int a = 14; a < 14 + r; a++) {
        for (int b = a + 1; b < 14 + r; b++) {
            int c = rng() % 4;
            if (c & 1) D.add_arc(a, b);
            if (c & 2) D.add_arc(b, a);
        }
    }
    return D;
}

Digraph build_007(int r, mt19937& rng) {
    Digraph D = make_base(r);
    for (int i = 0; i < 7; i++) {
        int v = 14 + i;
        D.add_arc(v, i);
        int allowed_q[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
        int mask = 1 + (rng() % 7);
        for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed_q[b], v);
        for (int u = 0; u < 7; u++) {
            if (u == i) continue;
            if (!((U_N1[i] >> u) & 1u)) {
                int c = rng() % 4;
                if (c & 1) D.add_arc(v, u);
                if (c & 2) D.add_arc(u, v);
            } else {
                if (rng() % 3 == 0) D.add_arc(v, u);
            }
        }
    }
    for (int a = 14; a < 14 + r; a++) {
        for (int b = a + 1; b < 14 + r; b++) {
            int c = rng() % 3;
            if (c == 0) D.add_arc(a, b);
            else if (c == 1) D.add_arc(b, a);
            else { D.add_arc(a, b); D.add_arc(b, a); }
        }
    }
    return D;
}

int main() {
    init_paley();
    mt19937 rng(42);

    cout << "=== Testing (1,3,3) with r=3,4,5 ===" << endl;
    for (int r : {3, 4, 5}) {
        int valid = 0, exact_133 = 0;
        int min_av_kings = 99, min_max_avQ = 99;
        int fail_5_and_2 = 0;
        for (int t = 0; t < 2000; t++) {
            Digraph D = build_133(r, rng);
            if (!D.alpha_le_7()) continue;
            valid++;
            Stats st = analyze(D);
            if (st.k_succ == 1 && st.k_Q == 3 && st.k_R == 3) {
                exact_133++;
                min_av_kings = min(min_av_kings, st.avoidable_kings);
                min_max_avQ = min(min_max_avQ, st.max_avoid_Q);
                if (st.max_avoid_Q < 5 && st.avoidable_kings < 2) fail_5_and_2++;
            }
        }
        cout << "r=" << r << " valid_alpha7=" << valid << " exact_133=" << exact_133
             << " min_avoidable_kings=" << min_av_kings
             << " min_max_avoid_Q=" << min_max_avQ
             << " fail(avQ<5 && kings<2)=" << fail_5_and_2 << endl;
    }

    cout << "=== Testing (0,0,7) with r=7 ===" << endl;
    {
        int r = 7;
        int valid = 0, exact_007 = 0;
        int min_av_kings = 99, min_max_avQ = 99;
        int fail_5_and_2 = 0;
        for (int t = 0; t < 3000; t++) {
            Digraph D = build_007(r, rng);
            if (!D.alpha_le_7()) continue;
            valid++;
            Stats st = analyze(D);
            if (st.k_succ == 0 && st.k_Q == 0 && st.k_R == 7) {
                exact_007++;
                min_av_kings = min(min_av_kings, st.avoidable_kings);
                min_max_avQ = min(min_max_avQ, st.max_avoid_Q);
                if (st.max_avoid_Q < 5 && st.avoidable_kings < 2) fail_5_and_2++;
            }
        }
        cout << "r=7 valid_alpha7=" << valid << " exact_007=" << exact_007
             << " min_avoidable_kings=" << min_av_kings
             << " min_max_avoid_Q=" << min_max_avQ
             << " fail(avQ<5 && kings<2)=" << fail_5_and_2 << endl;
    }

    cout << "=== Targeted SA on (1,3,3) r=3 ===" << endl;
    {
        int best_avQ = 99, best_kings = 99;
        for (int run = 0; run < 20; run++) {
            Digraph D;
            bool ok = false;
            for (int tries = 0; tries < 500; tries++) {
                D = build_133(3, rng);
                if (D.alpha_le_7()) {
                    auto st = analyze(D);
                    if (st.k_succ == 1 && st.k_Q == 3 && st.k_R == 3) { ok = true; break; }
                }
            }
            if (!ok) continue;
            auto cur = analyze(D);
            int cur_score = cur.max_avoid_Q * 10 + cur.avoidable_kings;
            for (int step = 0; step < 300; step++) {
                Digraph D2 = D;
                int kind = rng() % 3;
                int a, b;
                if (kind == 0) {
                    a = 14 + (rng() % 3); b = rng() % 7;
                    if (rng() % 2) swap(a, b);
                } else if (kind == 1) {
                    a = 7 + (rng() % 7);
                    b = (rng() % 2) ? (14 + (rng() % 3)) : (rng() % 7);
                } else {
                    a = 14 + (rng() % 3); b = 14 + (rng() % 3);
                    if (a == b) continue;
                }
                if (D2.has_arc(a, b)) D2.rem_arc(a, b);
                else D2.add_arc(a, b);
                if (!D2.alpha_le_7()) continue;
                auto st2 = analyze(D2);
                if (st2.k_succ > 1) continue;
                int s2 = st2.max_avoid_Q * 10 + st2.avoidable_kings;
                if (s2 <= cur_score || (rng() % 20 == 0)) {
                    D = D2; cur = st2; cur_score = s2;
                    if (cur.max_avoid_Q < best_avQ || (cur.max_avoid_Q == best_avQ && cur.avoidable_kings < best_kings)) {
                        best_avQ = cur.max_avoid_Q;
                        best_kings = cur.avoidable_kings;
                    }
                }
            }
        }
        cout << "SA (1,3,3) r=3 best: max_avoid_Q=" << best_avQ << " avoidable_kings=" << best_kings << endl;
    }

    cout << "=== Targeted SA on (0,0,7) r=7 ===" << endl;
    {
        int best_avQ = 99, best_kings = 99;
        for (int run = 0; run < 20; run++) {
            Digraph D;
            bool ok = false;
            for (int tries = 0; tries < 500; tries++) {
                D = build_007(7, rng);
                if (D.alpha_le_7()) {
                    auto st = analyze(D);
                    if (st.k_succ == 0 && st.k_Q == 0 && st.k_R == 7) { ok = true; break; }
                }
            }
            if (!ok) continue;
            auto cur = analyze(D);
            int cur_score = cur.max_avoid_Q * 10 + cur.avoidable_kings;
            for (int step = 0; step < 300; step++) {
                Digraph D2 = D;
                int kind = rng() % 3;
                int a, b;
                if (kind == 0) {
                    a = 14 + (rng() % 7); b = rng() % 7;
                    if (rng() % 2) swap(a, b);
                } else if (kind == 1) {
                    a = 7 + (rng() % 7);
                    b = (rng() % 2) ? (14 + (rng() % 7)) : (rng() % 7);
                } else {
                    a = 14 + (rng() % 7); b = 14 + (rng() % 7);
                    if (a == b) continue;
                }
                if (D2.has_arc(a, b)) D2.rem_arc(a, b);
                else D2.add_arc(a, b);
                if (!D2.alpha_le_7()) continue;
                auto st2 = analyze(D2);
                if (st2.k_succ > 1) continue;
                int s2 = st2.max_avoid_Q * 10 + st2.avoidable_kings;
                if (s2 <= cur_score || (rng() % 20 == 0)) {
                    D = D2; cur = st2; cur_score = s2;
                    if (cur.max_avoid_Q < best_avQ || (cur.max_avoid_Q == best_avQ && cur.avoidable_kings < best_kings)) {
                        best_avQ = cur.max_avoid_Q;
                        best_kings = cur.avoidable_kings;
                    }
                }
            }
        }
        cout << "SA (0,0,7) r=7 best: max_avoid_Q=" << best_avQ << " avoidable_kings=" << best_kings << endl;
    }
    return 0;
}
