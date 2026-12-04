#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], all_mask;
    void init(int n_) {
        n = n_;
        all_mask = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
    void set_arc(int u, int v, bool on) {
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool is_sf() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    void enum_qks_rec(int idx, uint32_t cur, uint32_t banned, uint32_t cov2,
                      const uint32_t* npp, vector<uint32_t>& qks) const {
        if (cov2 == all_mask) qks.push_back(cur);
        for (int v = idx; v < n; ++v) {
            if ((banned >> v) & 1u) continue;
            enum_qks_rec(v + 1, cur | (1u << v), banned | out[v] | in[v] | (1u << v), cov2 | npp[v], npp, qks);
        }
    }
    vector<uint32_t> get_qks() const {
        uint32_t npp[20];
        for (int i = 0; i < n; ++i) {
            uint32_t r = out[i] | (1u << i);
            uint32_t o = out[i];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            npp[i] = r;
        }
        vector<uint32_t> qks;
        enum_qks_rec(0, 0, 0, 0, npp, qks);
        return qks;
    }
};

int main() {
    mt19937_64 rng(20261204333ULL);
    int total_tested = 0, total_fails = 0;
    int saved_by_other_part = 0, saved_by_split_Cs = 0;

    for (int k : {3, 4, 5, 6}) {
        for (int cs : {2, 3, 4}) {
            for (int bsz : {k - 1, k + 1, k + 3}) {
                int n = cs + bsz;
                if (n > 16) continue;
                for (int trial = 0; trial < 3000; ++trial) {
                    bool digons = (trial % 2 == 1);
                    vector<int> col(n);
                    for (int i = 0; i < cs; ++i) col[i] = 0;
                    for (int i = 0; i < k - 1; ++i) col[cs + i] = i + 1;
                    for (int i = k - 1; i < bsz; ++i) col[cs + i] = 1 + (rng() % (k - 1));

                    Digraph D; D.init(n);
                    for (int i = cs; i < n; ++i) {
                        for (int j = i + 1; j < n; ++j) {
                            if (col[i] == col[j]) continue;
                            int r = rng() % (digons ? 3 : 2);
                            if (r == 0) D.set_arc(i, j, true);
                            else if (r == 1) D.set_arc(j, i, true);
                            else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                        }
                    }
                    vector<int> miss(k, 0);
                    for (int j = 1; j < k; ++j) miss[j] = rng() % cs;
                    for (int u = 0; u < cs; ++u) {
                        for (int v = cs; v < n; ++v) {
                            if (u == miss[col[v]]) {
                                D.set_arc(u, v, true);
                            } else {
                                int r = rng() % (digons ? 3 : 2);
                                if (r == 0) D.set_arc(u, v, true);
                                else if (r == 1) D.set_arc(v, u, true);
                                else { D.set_arc(u, v, true); D.set_arc(v, u, true); }
                            }
                        }
                    }
                    if (!D.is_sf()) continue;
                    uint32_t cs_mask = (1u << cs) - 1u;
                    uint32_t np_cs = cs_mask;
                    for (int u = 0; u < cs; ++u) np_cs |= D.out[u];
                    if (np_cs != D.all_mask) continue;

                    total_tested++;
                    auto qks = D.get_qks();
                    int m = (int)qks.size();
                    vector<uint32_t> cov(m);
                    for (int i = 0; i < m; ++i) {
                        uint32_t c = qks[i], q = qks[i];
                        while (q) { int u = __builtin_ctz(q); q &= q - 1; c |= D.out[u]; }
                        cov[i] = c;
                    }
                    bool ok_other = false, ok_split = false, ok_any = false;
                    for (int i = 0; i < m; ++i) {
                        if ((qks[i] & cs_mask) == 0) ok_other = true;
                    }
                    for (int i = 0; i < m && !ok_any; ++i) {
                        for (int j = i + 1; j < m; ++j) {
                            if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == D.all_mask) {
                                ok_any = true;
                                if ((qks[i] & cs_mask) == qks[i] && (qks[j] & cs_mask) == qks[j]) ok_split = true;
                                break;
                            }
                        }
                    }
                    if (!ok_any) {
                        total_fails++;
                        cout << "FAIL! k=" << k << " cs=" << cs << " n=" << n << " digons=" << digons << "\n";
                        for (int u = 0; u < n; ++u) {
                            cout << "  " << u << "(c" << col[u] << "):";
                            for (int v = 0; v < n; ++v) if ((D.out[u] >> v) & 1u) cout << " " << v;
                            cout << "\n";
                        }
                        if (total_fails >= 3) return 0;
                    } else {
                        if (ok_other) saved_by_other_part++;
                        else if (ok_split) saved_by_split_Cs++;
                    }
                }
            }
        }
    }
    cout << "Source-in-T(D) tested=" << total_tested
         << " fails=" << total_fails
         << " saved_by_other_part=" << saved_by_other_part
         << " saved_by_split_Cs_only=" << saved_by_split_Cs << "\n";
    return 0;
}
