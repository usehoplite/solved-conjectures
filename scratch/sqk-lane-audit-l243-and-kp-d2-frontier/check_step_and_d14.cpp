#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

int main() {
    // 1. Verify D14_sink: P_7 on 0..6, sinks 7..13 with arc i -> i+7
    int n = 14;
    int qr7[7] = {0, 1, 1, 0, 1, 0, 0};
    vector<u32> out(n, 0), in(n, 0);
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            if (i != j && qr7[(j - i + 7) % 7]) {
                out[i] |= (1u << j);
                in[j] |= (1u << i);
            }
        }
        out[i] |= (1u << (i + 7));
        in[i + 7] |= (1u << i);
    }
    u32 all = (1u << n) - 1;
    // Enumerate ALL independent QKs of D14_sink
    vector<u32> qks;
    function<void(int, u32)> gen = [&](int idx, u32 cur) {
        if (idx == n) {
            if (!cur) return;
            u32 d1 = cur;
            for (u32 m = cur; m; m &= m - 1) d1 |= out[__builtin_ctz(m)];
            u32 d2 = d1;
            for (u32 m = d1; m; m &= m - 1) d2 |= out[__builtin_ctz(m)];
            if (d2 == all) qks.push_back(cur);
            return;
        }
        gen(idx + 1, cur);
        if (((out[idx] | in[idx]) & cur) == 0) gen(idx + 1, cur | (1u << idx));
    };
    gen(0, 0);
    int disj = 0;
    for (size_t i = 0; i < qks.size(); ++i)
        for (size_t j = i + 1; j < qks.size(); ++j)
            if ((qks[i] & qks[j]) == 0) disj++;
    cout << "[D14_sink] total_QKs=" << qks.size() << " disjoint_pairs=" << disj << "\n";
    for (u32 q : qks) {
        cout << "  QK (size " << __builtin_popcount(q) << "):";
        for (int i = 0; i < n; ++i) if ((q >> i) & 1) cout << " " << i;
        cout << "\n";
    }
    return 0;
}
