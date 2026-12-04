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

void analyze_print(const string& label, const Digraph& D) {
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
                        if (av >= 5) cnt5++;
                        for (int k = 0; k < 7; k++) if ((sub & E_mask[k]) == 0) king_ok |= (1 << k);
                        if (good.size() < 10) good.push_back(F);
                    }
                }
                if (sub == 0) break;
            }
        }
    }
    auto p = get_partition(D);
    cout << label << ": alpha<=7=" << D.alpha_le_7()
         << " part=(" << get<0>(p) << "," << get<1>(p) << "," << get<2>(p) << ")"
         << " max_avQ=" << max_av << " kings=" << __builtin_popcount(king_ok)
         << " cnt_av5=" << cnt5 << " king_mask=" << bitset<7>(king_ok) << endl;
    cout << "  sample QKs: ";
    for (uint32_t F : good) { print_mask(F); cout << " "; }
    cout << endl;
}

int main() {
    init_paley();
    // 1. (1,3,3) with ALL 3 inQ arcs on r3, r5, r6, and r3,r5,r6 -> u0!
    {
        Digraph D = make_base(3);
        D.add_arc(7+6, 1); D.add_arc(7+5, 2); D.add_arc(7+3, 4);
        int targets[3] = {3, 5, 6};
        for (int idx = 0; idx < 3; idx++) {
            int v = 14 + idx, i = targets[idx];
            D.add_arc(v, i);
            D.add_arc(v, 0); // block {u0, r} too!
            for (int s : {1, 2, 4}) D.add_arc(7 + (i + s) % 7, v);
        }
        // Add R<->R clique to ensure alpha<=7
        D.add_arc(14, 15); D.add_arc(15, 16); D.add_arc(16, 14);
        analyze_print("(1,3,3) all3-inQ + r->u0 + C3(R)", D);
    }
    // 2. (1,3,3) with ALL 3 inQ arcs, NO r->u0, C3(R)
    {
        Digraph D = make_base(3);
        D.add_arc(7+6, 1); D.add_arc(7+5, 2); D.add_arc(7+3, 4);
        int targets[3] = {3, 5, 6};
        for (int idx = 0; idx < 3; idx++) {
            int v = 14 + idx, i = targets[idx];
            D.add_arc(v, i);
            for (int s : {1, 2, 4}) D.add_arc(7 + (i + s) % 7, v);
        }
        D.add_arc(14, 15); D.add_arc(15, 16); D.add_arc(16, 14);
        analyze_print("(1,3,3) all3-inQ + no r->u0 + C3(R)", D);
    }
    // 3. (0,0,7) with ALL 3 inQ arcs on all 7 r_i, and NO R->R arcs
    {
        Digraph D = make_base(7);
        for (int i = 0; i < 7; i++) {
            int v = 14 + i;
            D.add_arc(v, i);
            for (int s : {1, 2, 4}) D.add_arc(7 + (i + s) % 7, v);
        }
        analyze_print("(0,0,7) all3-inQ + empty R", D);
    }
    // 4. (0,0,7) with ALL 3 inQ arcs + u_k -> r_i (k in {i+3,i+5,i+6}) + no R->R
    {
        Digraph D = make_base(7);
        for (int i = 0; i < 7; i++) {
            int v = 14 + i;
            D.add_arc(v, i);
            for (int s : {1, 2, 4}) D.add_arc(7 + (i + s) % 7, v);
            for (int s : {3, 5, 6}) D.add_arc((i + s) % 7, v);
        }
        analyze_print("(0,0,7) all3-inQ + inU + empty R", D);
    }
    return 0;
}
