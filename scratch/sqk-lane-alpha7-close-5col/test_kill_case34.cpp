#include <bits/stdc++.h>
using namespace std;

uint32_t E_mask[7], U_N1[7];
void init_paley() {
    for (int i = 0; i < 7; i++) {
        E_mask[i] = U_N1[i] = 0;
        for (int s : {0, 1, 2, 4}) {
            int k = (i + s) % 7;
            E_mask[i] |= (1u << (7 + k));
            U_N1[i] |= (1u << k);
        }
    }
}

struct Digraph {
    int n;
    uint32_t out[24], in[24], adj[24];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
        memset(adj, 0, sizeof(adj));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
    void rem_arc(int u, int v) {
        out[u] &= ~(1u << v); in[v] &= ~(1u << u);
        if (!((out[u] >> v) & 1u) && !((out[v] >> u) & 1u)) {
            adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t N1(uint32_t S) const {
        uint32_t res = S;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    uint32_t N2(uint32_t S) const {
        uint32_t n1 = N1(S), res = n1;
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
    bool alpha_le_7() const { return !has_IS_8_rec((1u << n) - 1, 0); }
};

Digraph make_case3() {
    Digraph D(21);
    for (int i = 0; i < 7; i++) {
        D.add_arc(i, (i+1)%7); D.add_arc(i, (i+2)%7); D.add_arc(i, (i+4)%7);
        D.add_arc(i, 7 + i);
        int v = 14 + i;
        D.add_arc(v, i);
        for (int s : {1, 2, 4}) D.add_arc(7 + (i + s) % 7, v);
    }
    return D;
}

tuple<int,int,int> get_partition(const Digraph& D) {
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t all = (1u << D.n) - 1;
    int ks = 0, kq = 0, kr = 0;
    for (int i = 0; i < 7; i++) {
        uint32_t q_out = Q_mask & ~E_mask[i];
        if (D.in[i] & q_out) { kq++; continue; }
        uint32_t Xi = all & ~D.N2(1u << i);
        uint32_t Bi = Xi & D.in[i];
        uint32_t n2 = D.N2(q_out);
        if ((Bi & ~n2) == 0) ks++; else kr++;
    }
    return {ks, kq, kr};
}

struct QKStats {
    int kings, max_av, cnt5, cnt4;
    uint32_t sample;
};

QKStats exact_qks(const Digraph& D) {
    uint32_t Q_mask = ((1u << 7) - 1) << 7;
    uint32_t all = (1u << D.n) - 1;
    int r = D.n - 14;
    vector<uint32_t> ind_R;
    function<void(int, uint32_t)> gen_R = [&](int idx, uint32_t cur) {
        if (idx == r) { ind_R.push_back(cur); return; }
        gen_R(idx + 1, cur);
        int v = 14 + idx;
        if ((D.adj[v] & cur) == 0) gen_R(idx + 1, cur | (1u << v));
    };
    gen_R(0, 0);
    int king_ok = 0, max_av = 0, cnt5 = 0, cnt4 = 0;
    uint32_t sample = 0;
    for (int ui = -1; ui < 7; ui++) {
        uint32_t su = (ui == -1) ? 0u : (1u << ui);
        uint32_t su_adj = (ui == -1) ? 0u : D.adj[ui];
        for (uint32_t sr : ind_R) {
            if (sr & su_adj) continue;
            uint32_t S = su | sr;
            uint32_t forb_Q = 0;
            for (uint32_t m = S; m; m &= m - 1) forb_Q |= D.adj[__builtin_ctz(m)];
            forb_Q &= Q_mask;
            uint32_t q_avail = Q_mask & ~forb_Q;
            for (uint32_t sub = q_avail; ; sub = (sub - 1) & q_avail) {
                int qsz = __builtin_popcount(sub);
                if (qsz <= 3) {
                    uint32_t F = S | sub;
                    if (D.N2(F) == all) {
                        int av = 7 - qsz;
                        if (av > max_av) { max_av = av; sample = F; }
                        if (av >= 5) cnt5++;
                        cnt4++;
                        for (int k = 0; k < 7; k++) if ((sub & E_mask[k]) == 0) king_ok |= (1 << k);
                    }
                }
                if (sub == 0) break;
            }
        }
    }
    return {__builtin_popcount(king_ok), max_av, cnt5, cnt4, sample};
}

int main() {
    init_paley();
    mt19937 rng(424242);
    // General (0,0,7) with 1..3 inQ arcs allowed
    {
        int best_av = 99, best_kings = 99, best_cnt5 = 999999;
        Digraph bestD;
        for (int run = 0; run < 50; run++) {
            Digraph D(21);
            for (int i = 0; i < 7; i++) {
                D.add_arc(i, (i+1)%7); D.add_arc(i, (i+2)%7); D.add_arc(i, (i+4)%7);
                D.add_arc(i, 7 + i);
                int v = 14 + i;
                D.add_arc(v, i);
                int allowed[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
                int mask = (run % 2 == 0) ? (1 << (rng() % 3)) : (1 + (rng() % 7));
                for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed[b], v);
            }
            for (int tr = 0; tr < 150 && !D.alpha_le_7(); tr++) {
                int kind = rng() % 3;
                int a, b;
                if (kind == 0) { a = 14 + (rng() % 7); b = rng() % 7; if (rng() % 2) swap(a, b); }
                else if (kind == 1) { a = 14 + (rng() % 7); b = 14 + (rng() % 7); if (a == b) continue; }
                else { a = 7 + (rng() % 7); b = 14 + (rng() % 7); }
                Digraph D2 = D; D2.add_arc(a, b);
                if (get_partition(D2) == make_tuple(0, 0, 7)) D = D2;
            }
            if (!D.alpha_le_7() || get_partition(D) != make_tuple(0, 0, 7)) continue;
            auto cur = exact_qks(D);
            int cur_s = cur.max_av * 10000 + cur.kings * 1000 + cur.cnt5 * 20 + cur.cnt4;
            for (int step = 0; step < 500; step++) {
                Digraph D2 = D;
                int flips = (rng() % 3 == 0) ? 2 : 1;
                for (int f = 0; f < flips; f++) {
                    int kind = rng() % 3;
                    int a, b;
                    if (kind == 0) { a = 14 + (rng() % 7); b = rng() % 7; if (rng() % 2) swap(a, b); }
                    else if (kind == 1) { a = 14 + (rng() % 7); b = 14 + (rng() % 7); if (a == b) continue; }
                    else { a = 7 + (rng() % 7); b = 14 + (rng() % 7); }
                    if (D2.has_arc(a, b)) D2.rem_arc(a, b); else D2.add_arc(a, b);
                }
                if (!D2.alpha_le_7()) continue;
                if (get_partition(D2) != make_tuple(0, 0, 7)) continue;
                auto st2 = exact_qks(D2);
                int s2 = st2.max_av * 10000 + st2.kings * 1000 + st2.cnt5 * 20 + st2.cnt4;
                if (s2 <= cur_s || (rng() % 25 == 0)) {
                    D = D2; cur = st2; cur_s = s2;
                    if (cur.max_av < best_av || (cur.max_av == best_av && cur.kings < best_kings) ||
                        (cur.max_av == best_av && cur.kings == best_kings && cur.cnt5 < best_cnt5)) {
                        best_av = cur.max_av; best_kings = cur.kings; best_cnt5 = cur.cnt5; bestD = D;
                    }
                }
            }
        }
        cout << "True B_i** (0,0,7) SA best: max_av=" << best_av << " kings=" << best_kings << " cnt5=" << best_cnt5 << endl;
        if (best_av < 99) {
            auto st = exact_qks(bestD);
            cout << "  cnt4=" << st.cnt4 << " sample=" << bitset<21>(st.sample) << endl;
            for (int i = 0; i < 7; i++) {
                int v = 14 + i;
                cout << "  r" << i << ": inQ=" << bitset<7>((bestD.in[v] >> 7) & 127)
                     << " inU=" << bitset<7>(bestD.in[v] & 127)
                     << " outU=" << bitset<7>(bestD.out[v] & 127)
                     << " outR=" << bitset<7>(bestD.out[v] >> 14) << endl;
            }
        }
    }
    return 0;
}
