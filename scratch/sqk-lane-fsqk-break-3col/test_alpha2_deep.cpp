#include "sqk_common.hpp"
#include <iomanip>

bool has_indep_3(const Digraph& D) {
    int n = D.n;
    uint32_t adj[32];
    for (int i = 0; i < n; ++i) adj[i] = D.out[i] | D.in[i] | (1u << i);
    uint32_t full = (1u << n) - 1u;
    for (int i = 0; i < n; ++i) {
        uint32_t non_i = full & ~adj[i];
        uint32_t m = non_i >> (i + 1);
        while (m) {
            int j = i + 1 + __builtin_ctz(m); m &= m - 1;
            if ((non_i & ~adj[j]) >> (j + 1)) return true;
        }
    }
    return false;
}

Digraph make_paley(int p) {
    Digraph D(p);
    std::vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int i = 0; i < p; ++i)
        for (int j = 0; j < p; ++j)
            if (i != j && qr[(j - i + p) % p]) D.add_arc(i, j);
    return D;
}

int count_kings(const Digraph& D) {
    int c = 0;
    uint32_t full = (1u << D.n) - 1u;
    for (int i = 0; i < D.n; ++i)
        if (D.two_dom(1u << i) == full) ++c;
    return c;
}

int main() {
    std::cout << std::fixed << std::setprecision(4);

    for (int p : {7, 11}) {
        Digraph P = make_paley(p);
        P.remove_arc(0, 1);
        assert(P.alpha() == 2 && P.is_source_free());
        auto minQ = enumerate_minimal_qks(P);
        auto allQ = enumerate_all_qks(P);
        double v = compute_val_fsqk(p, minQ);
        double vhp = compute_val_fsqk_H_plus(P, allQ);
        auto lhp = lift_to_H_plus(P, allQ);
        std::cout << "Paley_" << p << " - (0,1): kings=" << count_kings(P)
                  << " |minQ|=" << minQ.size() << " disj=" << count_disjoint_pairs(minQ)
                  << " val(D)=" << v
                  << " |H+ minQ|=" << lhp.size() << " disj(H+)=" << count_disjoint_pairs(lhp)
                  << " val(H+)=" << vhp << "\n";
    }

    std::mt19937 rng(314159);
    {
        double max_v = 0, max_vhp = 0;
        int no_disj = 0, no_disj_hp = 0, zero_kings = 0, one_king = 0;
        Digraph w_zero_king, w_no_disj;
        bool got_zk = false, got_nd = false;
        for (int trial = 0; trial < 300; ++trial) {
            Digraph D = make_paley(7);
            for (int step = 0; step < 300; ++step) {
                Digraph cand = D;
                int i = rng() % 7, j = rng() % 7;
                if (i == j) continue;
                if (i > j) std::swap(i, j);
                int m = rng() % 3;
                cand.remove_arc(i, j); cand.remove_arc(j, i);
                if (m == 1) cand.add_arc(i, j);
                else if (m == 2) cand.add_arc(j, i);
                if (!cand.is_source_free() || has_indep_3(cand)) continue;

                int k = count_kings(cand);
                auto minQ = enumerate_minimal_qks(cand);
                int d = count_disjoint_pairs(minQ);
                if (cand.alpha() == 2) {
                    if (k == 0) { ++zero_kings; if (!got_zk) { got_zk = true; w_zero_king = cand; } }
                    if (k == 1) ++one_king;
                    if (d == 0) { ++no_disj; if (!got_nd) { got_nd = true; w_no_disj = cand; } }
                    double v = compute_val_fsqk(7, minQ);
                    if (v > max_v) max_v = v;
                    if (trial < 40) {
                        auto allQ = enumerate_all_qks(cand);
                        double vhp = compute_val_fsqk_H_plus(cand, allQ);
                        if (vhp > max_vhp) max_vhp = vhp;
                        if (!has_disjoint_pair(lift_to_H_plus(cand, allQ))) ++no_disj_hp;
                    }
                }
                int k_old = count_kings(D);
                if (k <= k_old || (rng() % 5 == 0)) D = cand;
            }
        }
        std::cout << "[alpha=2 n=7 king-minimizing SA] zero_kings=" << zero_kings
                  << " one_king=" << one_king << " no_disj=" << no_disj
                  << " no_disj(H+)=" << no_disj_hp << " max_val=" << max_v
                  << " max_val(H+)=" << max_vhp << "\n";
        if (got_zk) { std::cout << "  [0-king alpha=2 n=7] "; print_digraph(w_zero_king); }
        if (got_nd) { std::cout << "  [NO DISJ alpha=2 n=7] "; print_digraph(w_no_disj); }
    }

    for (bool dig : {false, true}) {
        for (int n : {6, 8, 9, 10}) {
            int zero_kings = 0, one_king = 0, no_disj = 0;
            double max_v = 0;
            Digraph w_nd, w_zk;
            bool got_nd = false, got_zk = false;
            for (int trial = 0; trial < 80; ++trial) {
                Digraph D(n);
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j)
                        if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                if (!D.is_source_free()) continue;
                int cur_score = count_kings(D) * 10 + count_disjoint_pairs(enumerate_minimal_qks(D));
                for (int step = 0; step < 300; ++step) {
                    Digraph cand = D;
                    int i = rng() % n, j = rng() % n;
                    if (i == j) continue;
                    if (i > j) std::swap(i, j);
                    int m = dig ? (rng() % 4) : (rng() % 3);
                    cand.remove_arc(i, j); cand.remove_arc(j, i);
                    if (m == 1) cand.add_arc(i, j);
                    else if (m == 2) cand.add_arc(j, i);
                    else if (m == 3) { cand.add_arc(i, j); cand.add_arc(j, i); }
                    if (!cand.is_source_free() || has_indep_3(cand)) continue;
                    auto minQ = enumerate_minimal_qks(cand);
                    int k = count_kings(cand);
                    int d = count_disjoint_pairs(minQ);
                    int sc = k * 10 + d;
                    if (cand.alpha() == 2) {
                        if (k == 0) { ++zero_kings; if (!got_zk) { got_zk = true; w_zk = cand; } }
                        if (k == 1) ++one_king;
                        if (d == 0) { ++no_disj; if (!got_nd) { got_nd = true; w_nd = cand; } }
                        double v = compute_val_fsqk(n, minQ);
                        if (v > max_v) max_v = v;
                    }
                    if (sc <= cur_score || (rng() % 8 == 0)) { D = cand; cur_score = sc; }
                }
            }
            std::cout << "[alpha=2 n=" << n << " dig=" << dig << "] 0-king=" << zero_kings
                      << " 1-king=" << one_king << " no_disj=" << no_disj
                      << " max_val=" << max_v << "\n";
            if (got_nd) { std::cout << "  [NO DISJ] "; print_digraph(w_nd); }
            if (got_zk && n <= 8) { std::cout << "  [0-KING] "; print_digraph(w_zk); }
        }
    }
    return 0;
}
