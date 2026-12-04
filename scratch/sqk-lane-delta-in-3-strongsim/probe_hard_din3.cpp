#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n_=0) : n(n_) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_oriented() const {
        for (int i = 0; i < n; i++) if ((out[i] & (1u << i)) || (out[i] & in[i])) return false;
        return true;
    }
    int max_in_deg() const {
        int m = 0; for (int i = 0; i < n; i++) m = max(m, __builtin_popcount(in[i])); return m;
    }
    bool is_sc() const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all;
    }
    bool is_acyclic(uint32_t mask) const {
        uint32_t rem = mask;
        while (rem) {
            uint32_t src = 0, m = rem;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; if ((in[u] & rem) == 0) src |= (1u << u); }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    bool is_2acyclic() const {
        uint32_t all = (1u << n) - 1u;
        int half = 1 << (n - 1);
        for (int s = 0; s < half; s++) {
            uint32_t a1 = (s << 1) | 1u, a2 = all ^ a1;
            if (is_acyclic(a1) && is_acyclic(a2)) return true;
        }
        return false;
    }
    void get_all_qks(vector<pair<uint32_t, uint32_t>>& qks, int limit = 200000) const {
        qks.clear();
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        uint32_t reach2[32], rev2[32];
        memset(rev2, 0, sizeof(rev2));
        for (int i = 0; i < n; i++) {
            uint32_t r = (1u << i) | out[i];
            uint32_t m = out[i];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; r |= out[u]; }
            reach2[i] = r;
            uint32_t mm = r;
            while (mm) { int v = __builtin_ctz(mm); mm &= mm - 1; rev2[v] |= (1u << i); }
        }
        function<void(uint32_t, uint32_t, uint32_t)> enum_indep =
            [&](uint32_t Q, uint32_t cov1, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            qks.push_back({Q, cov1});
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                enum_indep(Q | (1u << v), cov1 | (1u << v) | out[v], avail & ~(out[v] | in[v]));
            }
        };
        function<void(uint32_t, uint32_t, uint32_t, uint32_t)> dfs =
            [&](uint32_t Q, uint32_t cov1, uint32_t cov2, uint32_t avail) {
            if ((int)qks.size() >= limit) return;
            uint32_t uncov = all & ~cov2;
            if (!uncov) { enum_indep(Q, cov1, avail); return; }
            int best_cnt = 100; uint32_t best_cands = 0, m = uncov;
            while (m) {
                int u = __builtin_ctz(m); m &= m - 1;
                uint32_t cands = avail & rev2[u];
                int cnt = __builtin_popcount(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
            }
            uint32_t rem_avail = avail;
            while (best_cands) {
                int v = __builtin_ctz(best_cands); best_cands &= best_cands - 1;
                dfs(Q | (1u << v), cov1 | (1u << v) | out[v], cov2 | reach2[v],
                    rem_avail & ~((1u << v) | out[v] | in[v]));
                rem_avail &= ~(1u << v);
            }
        };
        dfs(0, 0, 0, all);
    }
    int count_2covers(const vector<pair<uint32_t, uint32_t>>& qks, pair<uint32_t,uint32_t>* witness = nullptr) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        int cnt = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++) {
            uint32_t q1 = qks[i].first, c1 = qks[i].second;
            for (int j = i + 1; j < m; j++) {
                if ((q1 & qks[j].first) == 0 && ((c1 | qks[j].second) == all)) {
                    if (cnt == 0 && witness) *witness = {q1, qks[j].first};
                    cnt++;
                }
            }
        }
        return cnt;
    }
    int count_disj_pairs(const vector<pair<uint32_t, uint32_t>>& qks) const {
        int cnt = 0, m = (int)qks.size();
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                if ((qks[i].first & qks[j].first) == 0) cnt++;
        return cnt;
    }
};

Digraph make_P7() {
    Digraph D(7);
    int steps[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++) for (int s : steps) D.add_arc(i, (i + s) % 7);
    return D;
}

void report(const string& name, const Digraph& D) {
    vector<pair<uint32_t, uint32_t>> qks;
    D.get_all_qks(qks, 50000);
    pair<uint32_t, uint32_t> wit = {0, 0};
    int c2 = D.count_2covers(qks, &wit);
    int dp = D.count_disj_pairs(qks);
    cout << name << " (n=" << D.n << ", ori=" << D.is_oriented() << ", sc=" << D.is_sc()
         << ", D-=" << D.max_in_deg() << "): #QKs=" << qks.size()
         << ", #disj=" << dp << ", #2covers=" << c2;
    if (D.n <= 13) cout << ", 2acyc=" << D.is_2acyclic();
    cout << endl;
}

int main() {
    // 1. Subdivide 1 arc of P7: 0->1 replaced by 0->7->1
    {
        Digraph D = make_P7();
        D.n = 8;
        D.del_arc(0, 1);
        D.add_arc(0, 7);
        D.add_arc(7, 1);
        report("P7_subdiv1", D);
    }
    // 2. Subdivide 1 arc of P7 + add 2 extra in-arcs to 7 (preserving oriented & Delta^-<=3)
    {
        Digraph D = make_P7();
        D.n = 8;
        D.del_arc(0, 1);
        D.add_arc(0, 7);
        D.add_arc(7, 1);
        D.add_arc(2, 7);
        D.add_arc(4, 7);
        report("P7_subdiv1_plus2in", D);
    }
    // 3. Two copies of P7 linked by replacing 0->1 in copy 1 and 7->8 in copy 2 with 0->8 and 7->1!
    // BOTH copies are 3-regular! n=14, 3-regular, oriented, SC!
    {
        Digraph D(14);
        int steps[3] = {1, 2, 4};
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 7; i++)
                for (int s : steps) D.add_arc(7*c + i, 7*c + (i + s) % 7);
        D.del_arc(0, 1);
        D.del_arc(7, 8);
        D.add_arc(0, 8);
        D.add_arc(7, 1);
        report("Two_P7_2switch_3reg", D);
    }
    // 4. Two copies of P7 linked by a 3-switch or 2-switch with different offsets!
    for (int k = 1; k <= 3; k++) {
        Digraph D(14);
        int steps[3] = {1, 2, 4};
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 7; i++)
                for (int s : steps) D.add_arc(7*c + i, 7*c + (i + s) % 7);
        for (int j = 0; j < k; j++) {
            D.del_arc(j, (j+1)%7);
            D.del_arc(7+j, 7+(j+1)%7);
            D.add_arc(j, 7+(j+1)%7);
            D.add_arc(7+j, (j+1)%7);
        }
        report("Two_P7_" + to_string(k) + "switch", D);
    }
    // 5. Two copies of P7 linked via an intermediate vertex x (n=15):
    // 0->1 deleted, 0->14->1; 7->8 deleted, 7->14->8!
    {
        Digraph D(15);
        int steps[3] = {1, 2, 4};
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < 7; i++)
                for (int s : steps) D.add_arc(7*c + i, 7*c + (i + s) % 7);
        D.del_arc(0, 1);
        D.del_arc(7, 8);
        D.add_arc(0, 14); D.add_arc(14, 1);
        D.add_arc(7, 14); D.add_arc(14, 8);
        report("Two_P7_via_x", D);
    }
    // 6. P7 with one vertex split into 2 (0 -> 0a, 0b): in-arcs split, out-arcs duplicated (Delta^-<=3!)
    {
        Digraph D(8);
        int steps[3] = {1, 2, 4};
        for (int i = 1; i < 7; i++)
            for (int s : steps) {
                int j = (i + s) % 7;
                if (j != 0) D.add_arc(i, j);
            }
        // In-neighbors of 0 in P7: 3, 5, 6. Out-neighbors of 0: 1, 2, 4.
        // Give 0 in-neighbors {3, 5}, 7 in-neighbors {6, 0}; give 0 out {1,2,4}, 7 out {1,2,4} (wait: indeg of 1,2,4 would be 4!)
        // So split out-neighbors of 0 too: 0 -> {1,2}, 7 -> {4}, and 0->7!
        D.add_arc(3, 0); D.add_arc(5, 0); D.add_arc(6, 7); D.add_arc(0, 7);
        D.add_arc(0, 1); D.add_arc(0, 2); D.add_arc(7, 4);
        report("P7_split0", D);
    }
    // 7. Three copies of P7 linked in a cycle (n=21, 3-regular, oriented, SC!)
    // Use fast partner check instead of all QKs since n=21
    {
        Digraph D(21);
        int steps[3] = {1, 2, 4};
        for (int c = 0; c < 3; c++)
            for (int i = 0; i < 7; i++)
                for (int s : steps) D.add_arc(7*c + i, 7*c + (i + s) % 7);
        for (int c = 0; c < 3; c++) {
            D.del_arc(7*c + 0, 7*c + 1);
            D.add_arc(7*c + 0, 7*((c+1)%3) + 1);
        }
        vector<pair<uint32_t, uint32_t>> qks;
        D.get_all_qks(qks, 50000);
        int c2 = D.count_2covers(qks);
        cout << "Three_P7_cycle (n=21, ori=" << D.is_oriented() << ", sc=" << D.is_sc()
             << ", D-=" << D.max_in_deg() << "): #QKs=" << qks.size()
             << (qks.size()>=50000?"+":"") << ", #2covers=" << c2 << endl;
    }
    // 8. Check 2-covers on ALL non-2-acyclic 3-regular circulants at n=9!
    {
        int n = 9;
        cout << "\nNon-2-acyclic 3-regular circulants at n=9:" << endl;
        for (int a = 1; a < n; a++)
            for (int b = a + 1; b < n; b++)
                for (int c = b + 1; c < n; c++) {
                    if (a+b==n || a+c==n || b+c==n) continue;
                    if (__gcd(n, __gcd(a, __gcd(b, c))) != 1) continue;
                    Digraph D(n);
                    int st[3] = {a, b, c};
                    for (int i = 0; i < n; i++) for (int s : st) D.add_arc(i, (i+s)%n);
                    if (!D.is_2acyclic()) {
                        report("Circ(9,{" + to_string(a)+","+to_string(b)+","+to_string(c)+"})", D);
                    }
                }
    }
    return 0;
}
