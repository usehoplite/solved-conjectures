#include "sqk_common.hpp"

int main() {
    // Vertices: 0=a, 1=b, 2=c, 3=x, 4=y, 5=z, 6=u, 7=v, 8=w
    // Fixed: 6->7->8->6, 6->{0,3}, 7->{1,4}, 8->{2,5}
    // Plus a~x (0~3), b~y (1~4), c~z (2~5): test oriented (0->3, 1->4, 2->5) and digons
    // Variable: 18 arcs from {0..5} to {6,7,8} (note: no arcs from 6->{1,2,4,5}, etc.,
    // because A=N^-(0), B=N^-(1), C=N^-(2) must be disjoint, etc.!)
    // Wait: let's also allow digons on (0,3),(1,4),(2,5) in a second loop.

    int found_total = 0;
    for (int pair_mode = 0; pair_mode < 2; ++pair_mode) {
        // pair_mode=0: 0->3, 1->4, 2->5 (oriented)
        // pair_mode=1: 0<->3, 1<->4, 2<->5 (digons)
        int valid_pasch = 0, no_small = 0, no_disj = 0;
        uint32_t pasch[4] = {
            (1u<<0)|(1u<<1)|(1u<<2),
            (1u<<0)|(1u<<4)|(1u<<5),
            (1u<<1)|(1u<<5)|(1u<<3),
            (1u<<2)|(1u<<3)|(1u<<4)
        };
        for (int mask = 0; mask < (1 << 18); ++mask) {
            Digraph D(9);
            D.add_arc(6, 7); D.add_arc(7, 8); D.add_arc(8, 6);
            D.add_arc(6, 0); D.add_arc(6, 3);
            D.add_arc(7, 1); D.add_arc(7, 4);
            D.add_arc(8, 2); D.add_arc(8, 5);
            D.add_arc(0, 3); D.add_arc(1, 4); D.add_arc(2, 5);
            if (pair_mode == 1) { D.add_arc(3, 0); D.add_arc(4, 1); D.add_arc(5, 2); }

            for (int i = 0; i < 6; ++i) {
                for (int j = 0; j < 3; ++j) {
                    int bit = i * 3 + j;
                    if ((mask >> bit) & 1) D.add_arc(i, 6 + j);
                }
            }
            // Check all 4 Pasch triples are QKs
            bool ok = true;
            for (int p = 0; p < 4; ++p) {
                if (D.dom2(pasch[p]) != D.all_mask()) { ok = false; break; }
            }
            if (!ok) continue;
            ++valid_pasch;
            if (D.alpha() > 3) continue;
            auto qks = D.all_qks(3);
            int small = 0;
            for (uint32_t q : qks) if (__builtin_popcount(q) <= 2) ++small;
            if (small == 0) ++no_small;
            int disj = D.count_disjoint_pairs(qks);
            if (disj == 0) {
                ++no_disj;
                ++found_total;
                if (no_disj <= 5) {
                    std::cout << "FOUND 0-DISJ PASCH-9! pair_mode=" << pair_mode
                              << " alpha=" << D.alpha() << " |Q|=" << qks.size()
                              << " val=" << val_fsqk(D, qks) << " ";
                    D.print_arcs(); std::cout << "\n";
                }
            }
        }
        std::cout << "pair_mode=" << pair_mode << " valid_pasch=" << valid_pasch
                  << " no_small=" << no_small << " no_disj=" << no_disj << "\n";
    }
    std::cout << "found_total=" << found_total << "\n";
    return 0;
}
