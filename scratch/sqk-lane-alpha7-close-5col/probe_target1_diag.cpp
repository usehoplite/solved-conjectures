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

Digraph make_base(int r) {
    Digraph D(14 + r);
    for (int i = 0; i < 7; i++) {
        D.add_arc(i, (i+1)%7); D.add_arc(i, (i+2)%7); D.add_arc(i, (i+4)%7);
        D.add_arc(i, 7 + i);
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
        uint32_t n1 = q_out;
        for (uint32_t m = q_out; m; m &= m - 1) n1 |= (D.out[__builtin_ctz(m)] & Xi);
        uint32_t n2 = n1;
        for (uint32_t m = n1; m; m &= m - 1) n2 |= (D.out[__builtin_ctz(m)] & Xi);
        if ((Bi & ~n2) == 0) ks++; else kr++;
    }
    return {ks, kq, kr};
}

struct QKStats {
    int avoidable_kings;
    int max_avoid_Q;
    int max_avoid_with_U;
    int max_avoid_no_U;
    vector<uint32_t> good_qks;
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

    int king_ok = 0, max_av = 0, max_u = 0, max_nou = 0;
    vector<uint32_t> good;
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
                        if (av > max_av) max_av = av;
                        if (ui != -1 && av > max_u) max_u = av;
                        if (ui == -1 && av > max_nou) max_nou = av;
                        for (int k = 0; k < 7; k++) if ((sub & E_mask[k]) == 0) king_ok |= (1 << k);
                        good.push_back(F);
                    }
                }
                if (sub == 0) break;
            }
        }
    }
    return {__builtin_popcount(king_ok), max_av, max_u, max_nou, good};
}

void print_mask(uint32_t m) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < 24; i++) if ((m >> i) & 1u) {
        if (!first) cout << ",";
        first = false;
        if (i < 7) cout << "u" << i;
        else if (i < 14) cout << "q" << (i - 7);
        else cout << "r" << (i - 14);
    }
    cout << "}";
}

// General (0,0,7): r_i -> u_i, Q -> r_i nonempty in E_i\{q_i}, NO forced u_k -> r_i!
Digraph build_gen_007(mt19937& rng) {
    Digraph D = make_base(7);
    for (int i = 0; i < 7; i++) {
        int v = 14 + i;
        D.add_arc(v, i);
        int allowed_q[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
        int mask = 1 + (rng() % 7);
        for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed_q[b], v);
    }
    // Add random R<->U (not u_k -> r_i for u_k in U_N1[i]) and R<->R preserving (0,0,7)
    for (int step = 0; step < 80; step++) {
        Digraph D2 = D;
        int a, b;
        if (rng() % 2 == 0) {
            a = 14 + (rng() % 7); b = rng() % 7;
            if (rng() % 2) swap(a, b);
        } else {
            a = 14 + (rng() % 7); b = 14 + (rng() % 7);
            if (a == b) continue;
        }
        D2.add_arc(a, b);
        if (get_partition(D2) == make_tuple(0, 0, 7)) D = D2;
    }
    return D;
}

int main() {
    init_paley();
    mt19937 rng(2026);

    // Heavy SA on general (0,0,7)
    int best_avQ = 99, best_kings = 99, best_u = 99, best_nou = 99;
    Digraph bestD;
    for (int run = 0; run < 40; run++) {
        Digraph D;
        bool ok = false;
        for (int tr = 0; tr < 200; tr++) {
            D = build_gen_007(rng);
            if (D.alpha_le_7() && get_partition(D) == make_tuple(0,0,7)) { ok = true; break; }
        }
        if (!ok) continue;
        auto cur = exact_qks(D);
        int cur_s = cur.max_avoid_Q * 100 + cur.avoidable_kings * 10;
        for (int step = 0; step < 500; step++) {
            Digraph D2 = D;
            int kind = rng() % 3;
            int a, b;
            if (kind == 0) { a = 14 + (rng() % 7); b = rng() % 7; if (rng() % 2) swap(a, b); }
            else if (kind == 1) { a = 7 + (rng() % 7); b = 14 + (rng() % 7); }
            else { a = 14 + (rng() % 7); b = 14 + (rng() % 7); if (a == b) continue; }
            if (D2.has_arc(a, b)) D2.rem_arc(a, b); else D2.add_arc(a, b);
            if (!D2.alpha_le_7()) continue;
            if (get_partition(D2) != make_tuple(0,0,7)) continue;
            auto st2 = exact_qks(D2);
            int s2 = st2.max_avoid_Q * 100 + st2.avoidable_kings * 10;
            if (s2 <= cur_s || (rng() % 20 == 0)) {
                D = D2; cur = st2; cur_s = s2;
                if (cur.max_avoid_Q < best_avQ || (cur.max_avoid_Q == best_avQ && cur.avoidable_kings < best_kings)) {
                    best_avQ = cur.max_avoid_Q;
                    best_kings = cur.avoidable_kings;
                    best_u = cur.max_avoid_with_U;
                    best_nou = cur.max_avoid_no_U;
                    bestD = D;
                }
            }
        }
    }
    cout << "General (0,0,7) SA best: max_avoid_Q=" << best_avQ
         << " avoidable_kings=" << best_kings
         << " (with_U=" << best_u << ", no_U=" << best_nou << ")" << endl;
    if (best_avQ < 99) {
        auto st = exact_qks(bestD);
        uint32_t Q_mask = ((1u << 7) - 1) << 7;
        cout << "Best (0,0,7) good QKs (count=" << st.good_qks.size() << "):" << endl;
        for (int i = 0; i < min((int)st.good_qks.size(), 15); i++) {
            cout << "  "; print_mask(st.good_qks[i]);
            cout << " (avQ=" << (7 - __builtin_popcount(st.good_qks[i] & Q_mask)) << ")" << endl;
        }
        // Check alpha(D[R_in])
        int max_r_is = 0;
        for (int m = 0; m < 128; m++) {
            uint32_t S = (uint32_t)m << 14;
            bool ok = true;
            for (int a = 14; a < 21; a++) if ((S >> a) & 1u) if (bestD.adj[a] & S) ok = false;
            if (ok) max_r_is = max(max_r_is, __builtin_popcount(m));
        }
        cout << "  alpha(D[R_in]) = " << max_r_is << endl;
    }
    return 0;
}
