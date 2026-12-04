#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <vector>

using namespace std;

// Canonicalize a 7-vertex tournament by trying all 7! = 5040 perms (fast since only 7520 non-2-KP!)
uint32_t canon7(const uint8_t out[7]) {
    int p[7] = {0,1,2,3,4,5,6};
    uint32_t best = ~0u;
    do {
        uint32_t code = 0;
        int bit = 0;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j) {
                if ((out[p[i]] >> p[j]) & 1) code |= (1u << bit);
                bit++;
            }
        if (code < best) best = code;
    } while (next_permutation(p, p + 7));
    return best;
}

int main() {
    int tri[35][3], nt = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j)
            for (int k = j+1; k < 7; ++k) { tri[nt][0]=i; tri[nt][1]=j; tri[nt][2]=k; nt++; }
    vector<int> qmasks;
    int qtris[35][4], comp_t[35];
    for (int m = 0; m < 128; ++m) {
        if (__builtin_popcount(m) == 4) {
            int id = qmasks.size();
            qmasks.push_back(m);
            int c = 0;
            for (int t = 0; t < 35; ++t) {
                int tm = (1<<tri[t][0])|(1<<tri[t][1])|(1<<tri[t][2]);
                if ((tm & m) == tm) qtris[id][c++] = t;
                if (tm == (127 ^ m)) comp_t[id] = t;
            }
        }
    }
    int edges[21][2], ne = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) { edges[ne][0]=i; edges[ne][1]=j; ne++; }

    map<uint32_t, int> classes;
    for (uint32_t bits = 0; bits < (1u << 21); ++bits) {
        uint8_t out[7] = {0};
        for (int e = 0; e < 21; ++e) {
            if ((bits >> e) & 1) out[edges[e][0]] |= (1 << edges[e][1]);
            else out[edges[e][1]] |= (1 << edges[e][0]);
        }
        bool is_c3[35];
        for (int t = 0; t < 35; ++t) {
            int a = tri[t][0], b = tri[t][1], c = tri[t][2];
            bool ab = (out[a] >> b) & 1, bc = (out[b] >> c) & 1, ca = (out[c] >> a) & 1;
            is_c3[t] = (ab == bc) && (bc == ca);
        }
        bool two_kp = false;
        for (int id = 0; id < 35; ++id) {
            if (!is_c3[qtris[id][0]] && !is_c3[qtris[id][1]] && !is_c3[qtris[id][2]] && !is_c3[qtris[id][3]]) {
                if (!is_c3[comp_t[id]]) { two_kp = true; break; }
            }
        }
        if (!two_kp) {
            classes[canon7(out)]++;
        }
    }
    cout << "Total isomorphism classes of non-2-KP 7-tournaments: " << classes.size() << endl;
    for (auto& [code, cnt] : classes) {
        cout << "CLASS " << code << " count=" << cnt << endl;
    }
    return 0;
}
