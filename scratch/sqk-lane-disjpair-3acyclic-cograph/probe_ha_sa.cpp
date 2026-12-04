#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; i++) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; res |= out[u]; }
        return res;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t tmp = Q, n1 = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (out[u] & Q) return false;
            n1 |= out[u];
        }
        uint32_t n2 = n1, d1 = n1 & ~Q;
        while (d1) { int u = __builtin_ctz(d1); d1 &= d1 - 1; n2 |= out[u]; }
        return n2 == ((1u << n) - 1u);
    }
};

void enum_qks_rec(const Digraph& D, int idx, uint32_t Q, uint32_t forbidden, vector<uint32_t>& qks) {
    if (idx == D.n) {
        if (Q != 0 && D.is_qk(Q)) qks.push_back(Q);
        return;
    }
    enum_qks_rec(D, idx + 1, Q, forbidden, qks);
    if (!((forbidden >> idx) & 1u)) {
        uint32_t nf = forbidden | D.out[idx] | D.in[idx] | (1u << idx);
        enum_qks_rec(D, idx + 1, Q | (1u << idx), nf, qks);
    }
}

vector<uint32_t> get_qks(const Digraph& D) {
    vector<uint32_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    return qks;
}

int count_disj_pairs(const Digraph& D) {
    auto qks = get_qks(D);
    int k = (int)qks.size(), p = 0;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            if ((qks[i] & qks[j]) == 0) p++;
    return p;
}

int main() {
    mt19937 rng(98765);
    // Test: D = H U A where H = A1 U A2 is source-free 2-acyclic, A = A3 is acyclic, D is source-free!
    // Try to break Two Disjoint QKs via SA!
    // Wait: what if D = P_7^+ where A1, A2, A3 is a 3-acyclic partition?
    // In P_7^+, is P_7^+ - A3 source-free? NO, because every sink z_i has in-degree 1 from i!
    // What if we take P_7^+ (n=14), and put ALL 7 sinks z_i into A3 (making A3 = {z_0..z_6} independent),
    // and H = P_7? Wait: P_7 is NOT 2-acyclic!
    // What if H is a 2-acyclic tournament (max size 6? No, T_5 is 2-acyclic!) + sinks in A3?
    // Wait: if H is 2-acyclic, H has 2 disjoint QKs R1, R2 with N+[R1] U N+[R2] = V(H)!
    // Let's run SA on n = 6..12 trying to find D = H U A (H sf 2-acyclic, A acyclic, D sf) with 0 disjoint QK pairs!
    cout << "=== SA for D = H U A (H sf 2-acyclic, A acyclic, D sf) with 0 disjoint QKs ===\n";
    int total_eval = 0, zero_pairs = 0;
    for (int n = 6; n <= 12; n++) {
        int min_pairs = 1e9;
        Digraph best_D(n);
        for (int r = 0; r < 60; r++) {
            int nH = 3 + (rng() % (n - 3));
            int n1 = 1 + (rng() % (nH - 1));
            Digraph D(n);
            bool digons = (r % 3 == 0);
            // Make H source-free 2-acyclic: put a cycle across A1, A2
            for (int i = 0; i < nH; i++) D.add_arc(i, (i + 1) % nH);
            // Make sure A1 and A2 are acyclic: actually force arcs inside A1, A2, A3 to go u -> v (u < v)
            D = Digraph(n);
            for (int i = 0; i < n1; i++) D.add_arc(i, n1 + (i % (nH - n1)));
            for (int i = n1; i < nH; i++) D.add_arc(i, (i - n1) % n1);
            for (int i = nH; i < n; i++) D.add_arc(rng() % nH, i); // source-free A
            // Add random valid arcs
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    int cu = (u < n1 ? 0 : (u < nH ? 1 : 2));
                    int cv = (v < n1 ? 0 : (v < nH ? 1 : 2));
                    if (rng() % 3 != 0) continue;
                    if (cu == cv) D.add_arc(u, v);
                    else {
                        int d = rng() % (digons ? 3 : 2);
                        if (d == 0) D.add_arc(u, v);
                        else if (d == 1) D.add_arc(v, u);
                        else { D.add_arc(u, v); D.add_arc(v, u); }
                    }
                }
            }
            uint32_t mH = (1u << nH) - 1u;
            bool ok = D.is_source_free();
            for (int i = 0; i < nH; i++) if ((D.in[i] & mH) == 0) ok = false;
            if (!ok) continue;

            int cur = count_disj_pairs(D);
            total_eval++;
            if (cur < min_pairs) { min_pairs = cur; best_D = D; }
            for (int s = 0; s < 100; s++) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int cu = (u < n1 ? 0 : (u < nH ? 1 : 2));
                int cv = (v < n1 ? 0 : (v < nH ? 1 : 2));
                if (cu == cv && u > v) continue; // keep acyclic
                if (cand.has_arc(u, v)) cand.del_arc(u, v);
                else {
                    if (!digons && cand.has_arc(v, u)) continue;
                    cand.add_arc(u, v);
                }
                if (!cand.is_source_free()) continue;
                bool hsf = true;
                for (int i = 0; i < nH; i++) if ((cand.in[i] & mH) == 0) { hsf = false; break; }
                if (!hsf) continue;
                int cp = count_disj_pairs(cand);
                total_eval++;
                if (cp < min_pairs) { min_pairs = cp; best_D = cand; }
                if (cp <= cur || ((double)(rng() % 1000) / 1000.0 < 0.05)) { D = cand; cur = cp; }
                if (min_pairs == 0) break;
            }
            if (min_pairs == 0) break;
        }
        cout << "  n=" << n << " min_disj_pairs=" << min_pairs;
        if (min_pairs == 0) {
            zero_pairs++;
            cout << "  <<< 0 DISJOINT PAIRS FOUND! >>> arcs: ";
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (best_D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        } else cout << "\n";
    }
    cout << "Total evals=" << total_eval << " zero_pairs=" << zero_pairs << "\n";
    return 0;
}
