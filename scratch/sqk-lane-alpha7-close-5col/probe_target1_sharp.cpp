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
    int cnt_av5;
    int cnt_av4_distinct; // number of distinct Q-subsets of size <= 3
    vector<uint32_t> av5_qks;
    int king_mask;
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

    int king_ok = 0, max_av = 0, cnt5 = 0;
    uint32_t seen_q[128] = {0};
    int distinct4 = 0;
    vector<uint32_t> av5;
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
                        if (av >= 5) { cnt5++; if (av5.size() < 20) av5.push_back(F); }
                        int qbits = (sub >> 7) & 127;
                        if (!seen_q[qbits]) { seen_q[qbits] = 1; distinct4++; }
                        for (int k = 0; k < 7; k++) if ((sub & E_mask[k]) == 0) king_ok |= (1 << k);
                    }
                }
                if (sub == 0) break;
            }
        }
    }
    return {__builtin_popcount(king_ok), max_av, cnt5, distinct4, av5, king_ok};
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

Digraph build_sparse_007(mt19937& rng) {
    Digraph D = make_base(7);
    for (int i = 0; i < 7; i++) {
        int v = 14 + i;
        D.add_arc(v, i);
        int allowed_q[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
        int mask = 1 + (rng() % 7);
        for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed_q[b], v);
    }
    return D;
}

Digraph build_sparse_133(mt19937& rng) {
    Digraph D = make_base(3);
    D.add_arc(7 + 6, 1);
    D.add_arc(7 + 5, 2);
    D.add_arc(7 + 3, 4);
    int targets[3] = {3, 5, 6};
    for (int idx = 0; idx < 3; idx++) {
        int v = 14 + idx, i = targets[idx];
        D.add_arc(v, i);
        int allowed_q[3] = {(i+1)%7, (i+2)%7, (i+4)%7};
        int mask = 1 + (rng() % 7);
        for (int b = 0; b < 3; b++) if ((mask >> b) & 1) D.add_arc(7 + allowed_q[b], v);
    }
    return D;
}

void run_sharp_sa(const string& name, bool is_007, mt19937& rng) {
    int r = is_007 ? 7 : 3;
    int best_avQ = 99, best_kings = 99, best_cnt5 = 999999;
    Digraph bestD;
    for (int run = 0; run < 40; run++) {
        Digraph D = is_007 ? build_sparse_007(rng) : build_sparse_133(rng);
        // Ensure alpha<=7 by adding a few random valid arcs if needed
        for (int tr = 0; tr < 100 && !D.alpha_le_7(); tr++) {
            int a = 14 + (rng() % r), b = rng() % (14 + r);
            if (a == b || (b >= 7 && b < 14)) continue;
            Digraph D2 = D; D2.add_arc(a, b);
            auto p = get_partition(D2);
            if (is_007 ? (p == make_tuple(0,0,7)) : (p == make_tuple(1,3,3))) D = D2;
        }
        if (!D.alpha_le_7()) continue;
        auto cur = exact_qks(D);
        auto score = [&](const QKStats& s) {
            return s.cnt_av5 * 100 + s.avoidable_kings * 1000 + s.cnt_av4_distinct * 10;
        };
        int cur_s = score(cur);
        for (int step = 0; step < 600; step++) {
            Digraph D2 = D;
            int kind = rng() % 3;
            int a, b;
            if (kind == 0) { a = 14 + (rng() % r); b = rng() % 7; if (rng() % 2) swap(a, b); }
            else if (kind == 1) { a = 7 + (rng() % 7); b = (rng() % 2) ? (14 + (rng() % r)) : (rng() % 7); }
            else { a = 14 + (rng() % r); b = 14 + (rng() % r); if (a == b) continue; }
            if (D2.has_arc(a, b)) D2.rem_arc(a, b); else D2.add_arc(a, b);
            if (!D2.alpha_le_7()) continue;
            auto p = get_partition(D2);
            if (is_007 ? (p != make_tuple(0,0,7)) : (p != make_tuple(1,3,3))) continue;
            auto st2 = exact_qks(D2);
            int s2 = score(st2);
            if (s2 <= cur_s || (rng() % 30 == 0)) {
                D = D2; cur = st2; cur_s = s2;
                if (cur.cnt_av5 < best_cnt5 || (cur.cnt_av5 == best_cnt5 && cur.avoidable_kings < best_kings)) {
                    best_cnt5 = cur.cnt_av5;
                    best_avQ = cur.max_avoid_Q;
                    best_kings = cur.avoidable_kings;
                    bestD = D;
                }
            }
        }
    }
    cout << "=== " << name << " ===" << endl;
    cout << "best: cnt_av5=" << best_cnt5 << " max_avoid_Q=" << best_avQ << " avoidable_kings=" << best_kings << endl;
    if (best_avQ < 99) {
        auto st = exact_qks(bestD);
        cout << "  king_mask=" << bitset<7>(st.king_mask) << " distinct_av4=" << st.cnt_av4_distinct << endl;
        cout << "  av5 QKs (up to 10): ";
        for (int i = 0; i < min((int)st.av5_qks.size(), 10); i++) { print_mask(st.av5_qks[i]); cout << " "; }
        cout << endl;
        // Print R_in arcs
        for (int i = 0; i < r; i++) {
            int v = 14 + i;
            cout << "  r" << i << ": inQ="; print_mask(bestD.in[v] & (((1u<<7)-1)<<7));
            cout << " inU="; print_mask(bestD.in[v] & 127);
            cout << " outU="; print_mask(bestD.out[v] & 127);
            cout << " outR="; print_mask(bestD.out[v] & ~((1u<<14)-1));
            cout << endl;
        }
    }
}

int main() {
    init_paley();
    mt19937 rng(999);
    run_sharp_sa("(1,3,3) r=3", false, rng);
    run_sharp_sa("(0,0,7) r=7", true, rng);
    return 0;
}
