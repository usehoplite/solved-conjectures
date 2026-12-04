#include <bits/stdc++.h>
using namespace std;

// For each king i in 0..6, Q\E_i = {i+3, i+5, i+6} mod 7.
// A back-arc pattern specifies for each i a 3-bit mask of arcs from Q\E_i to u_i.
// In D[U U Q] (ignoring E_i -> u_i arcs):
//   q_w -> u_i -> q_i gives 2-step domination q_w => q_i on Q.
// For king i, u_i fails via K_Q (true K_Q in D[U U Q]) iff NO subset S subseteq Q\E_i
// is a 2-dominating set of Q\E_i (under =>) that avoids N^-(u_i) cap (Q\E_i).
// Wait: even simpler! In D[U U Q], F_i = {u_i} U S (S subseteq Q\E_i) is a QK avoiding E_i
// iff S avoids N^-(u_i) cap (Q\E_i) AND every q in (Q\E_i)\S is 2-dominated by S (via q_w -> u_q -> q for some q_w in S)!
// Note that if S has size <= 2, F_i avoids >= 5 vertices of Q (immediate win!).

int main() {
    int qme[7][3];
    for (int i = 0; i < 7; ++i) {
        qme[i][0] = (i + 3) % 7;
        qme[i][1] = (i + 5) % 7;
        qme[i][2] = (i + 6) % 7;
    }
    int max_true_kq = 0;
    int max_true_kq_no_av5 = 0;
    long long cnt_by_true_kq[8] = {};
    long long cnt_no_av5_by_kq[8] = {};
    uint32_t sample_pattern[8] = {};

    for (uint32_t mask = 0; mask < (1u << 21); ++mask) {
        // dom[w] = bitmask of i such that q_w -> u_i (with w in Q\E_i)
        uint8_t dom[7] = {};
        uint8_t in_q[7] = {};
        for (int i = 0; i < 7; ++i) {
            uint32_t m = (mask >> (3 * i)) & 7u;
            for (int k = 0; k < 3; ++k) {
                if ((m >> k) & 1u) {
                    int w = qme[i][k];
                    dom[w] |= (1u << i);
                    in_q[i] |= (1u << w);
                }
            }
        }
        int true_kq = 0;
        bool has_av5 = false;
        for (int i = 0; i < 7; ++i) {
            uint8_t qset = (1u << qme[i][0]) | (1u << qme[i][1]) | (1u << qme[i][2]);
            uint8_t allowed = qset & ~in_q[i];
            // Does allowed 2-dominate qset?
            uint8_t cov = allowed;
            for (int k = 0; k < 3; ++k) {
                int w = qme[i][k];
                if ((allowed >> w) & 1u) cov |= (dom[w] & qset);
            }
            if ((cov & qset) != qset) {
                true_kq++;
            } else {
                // Check if a proper subset of allowed (size <= 2) already covers qset
                if (__builtin_popcount(allowed) <= 2) has_av5 = true;
                else {
                    // allowed has size 3; check if any 2-subset covers qset
                    for (int skip = 0; skip < 3; ++skip) {
                        uint8_t sub = allowed & ~(1u << qme[i][skip]);
                        uint8_t c2 = sub;
                        for (int k = 0; k < 3; ++k) if (k != skip) c2 |= (dom[qme[i][k]] & qset);
                        if ((c2 & qset) == qset) { has_av5 = true; break; }
                    }
                }
            }
        }
        cnt_by_true_kq[true_kq]++;
        max_true_kq = max(max_true_kq, true_kq);
        if (!has_av5) {
            cnt_no_av5_by_kq[true_kq]++;
            if (true_kq > max_true_kq_no_av5) {
                max_true_kq_no_av5 = true_kq;
                sample_pattern[true_kq] = mask;
            }
        }
    }
    cout << "Exhaustive 2^21 scan of Q\\E_i -> U back-arcs on Paley_7 + Q:" << endl;
    cout << "max_true_kq = " << max_true_kq << ", max_true_kq_no_av5 = " << max_true_kq_no_av5 << endl;
    for (int k = 0; k <= 7; ++k) {
        cout << "  true_kq=" << k << ": total=" << cnt_by_true_kq[k]
             << "  no_u_av5=" << cnt_no_av5_by_kq[k] << endl;
    }
    return 0;
}
