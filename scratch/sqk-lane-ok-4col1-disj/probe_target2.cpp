#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint64_t mask) const {
        uint64_t m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (out[u] & mask) return false;
        }
        return true;
    }
    uint64_t nplus_closed(uint64_t mask) const {
        uint64_t res = mask, m = mask;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            res |= out[u];
        }
        return res;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(nplus_closed(mask)) == full;
    }
    bool has_ok_subset(uint64_t S) const {
        // Check if D[S] has an out-kernel (for small |S|)
        // Branch on independent sets of S
        vector<int> vs;
        for (int i = 0; i < n; i++) if (S & (1ULL << i)) vs.push_back(i);
        int m = (int)vs.size();
        function<bool(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t ban) {
            if (idx == m) return (nplus_closed(cur) & S) == S;
            if (dfs(idx + 1, cur, ban)) return true;
            int v = vs[idx];
            if (!(ban & (1ULL << v))) {
                if (dfs(idx + 1, cur | (1ULL << v), ban | out[v] | in[v] | (1ULL << v))) return true;
            }
            return false;
        };
        return dfs(0, 0, 0);
    }
};

void enum_qks_dfs(const Digraph& D, int idx, uint64_t cur, uint64_t banned, vector<uint64_t>& qks) {
    if (idx == D.n) {
        if (D.is_qk(cur)) qks.push_back(cur);
        return;
    }
    enum_qks_dfs(D, idx + 1, cur, banned, qks);
    if (!(banned & (1ULL << idx))) {
        enum_qks_dfs(D, idx + 1, cur | (1ULL << idx), banned | D.out[idx] | D.in[idx] | (1ULL << idx), qks);
    }
}

// Check if D is 2-KP via exact 2^n DP (for n <= 13)
bool is_2kp(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> has_ok(N, 0), is_okp(N, 0);
    has_ok[0] = 1; is_okp[0] = 1;
    for (int mask = 1; mask < N; mask++) {
        // Check if all proper submasks are OKP
        bool sub_ok = true;
        int m = mask;
        while (m) {
            int b = m & -m;
            if (!is_okp[mask ^ b]) { sub_ok = false; break; }
            m ^= b;
        }
        if (!sub_ok) continue;
        if (D.has_ok_subset(mask)) is_okp[mask] = 1;
    }
    int full = N - 1;
    for (int mask = 0; mask <= full; mask++) {
        if (is_okp[mask] && is_okp[full ^ mask]) return true;
    }
    return false;
}

// Generate random 2-acyclic + 1v digraph (A1 = {0..a1-1}, A2 = {a1..n-2}, r = n-1)
Digraph random_2acyc_1v(int n, int a1, bool digons, mt19937& rng) {
    Digraph D(n);
    int r = n - 1;
    // A1 acyclic: only i -> j for i < j
    for (int i = 0; i < a1; i++)
        for (int j = i + 1; j < a1; j++)
            if ((rng() % 100) < 75) D.add_arc(i, j);
    // A2 acyclic: only i -> j for i < j
    for (int i = a1; i < r; i++)
        for (int j = i + 1; j < r; j++)
            if ((rng() % 100) < 75) D.add_arc(i, j);
    // Between A1 and A2, and with r
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            bool sameA1 = (i < a1 && j < a1);
            bool sameA2 = (i >= a1 && i < r && j >= a1 && j < r);
            if (sameA1 || sameA2) continue;
            if (digons) {
                if ((rng() % 100) < 50) D.add_arc(i, j);
                if ((rng() % 100) < 50) D.add_arc(j, i);
            } else {
                if ((rng() % 100) < 85) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    return D;
}

int count_disj_qks(const Digraph& D) {
    vector<uint64_t> qks;
    enum_qks_dfs(D, 0, 0, 0, qks);
    int cnt = 0;
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i] & qks[j]) == 0) cnt++;
    return cnt;
}

int main() {
    mt19937 rng(2026);

    cout << "=== 1. SA test: Does 2-Acyclic + 1 Vertex ALWAYS have Two Disjoint QKs? ===\n";
    for (int digons : {0, 1}) {
        cout << (digons ? "--- DIGONS ---\n" : "--- ORIENTED ---\n");
        for (int n = 6; n <= 13; n++) {
            int a1 = (n - 1) / 2;
            int r = n - 1;
            int best = 1e9;
            Digraph bestD;
            for (int rep = 0; rep < 30; rep++) {
                Digraph D = random_2acyc_1v(n, a1, digons, rng);
                if (!D.source_free()) continue;
                int cur = count_disj_qks(D);
                if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                double temp = 3.0;
                for (int st = 0; st < 400; st++) {
                    temp *= 0.995;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool sameA1 = (u < a1 && v < a1);
                    bool sameA2 = (u >= a1 && u < r && v >= a1 && v < r);
                    Digraph D2 = D;
                    if (sameA1 || sameA2) {
                        int lo = min(u, v), hi = max(u, v);
                        if (D2.has_arc(lo, hi)) D2.del_arc(lo, hi);
                        else D2.add_arc(lo, hi);
                    } else if (digons) {
                        if (D2.has_arc(u, v)) D2.del_arc(u, v);
                        else D2.add_arc(u, v);
                    } else {
                        int state = D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0);
                        int nstate = (state + 1 + (rng() % 2)) % 3;
                        D2.del_arc(u, v); D2.del_arc(v, u);
                        if (nstate == 1) D2.add_arc(u, v);
                        else if (nstate == 2) D2.add_arc(v, u);
                    }
                    if (!D2.source_free()) continue;
                    int nxt = count_disj_qks(D2);
                    if (nxt <= cur || exp(-(nxt - cur) / max(0.05, temp)) > (double)(rng() % 10000) / 10000.0) {
                        D = D2; cur = nxt;
                        if (cur < best) { best = cur; bestD = D; if (best == 0) break; }
                    }
                }
                if (best == 0) break;
            }
            cout << "n=" << n << " (a1=" << a1 << "): min_disj_qks=" << best << "\n";
            if (best == 0) {
                cout << "FOUND 2-ACYC+1V 0-DISJ-QK CE!\n";
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " -> [";
                    for (int j = 0; j < n; j++) if (bestD.has_arc(i, j)) cout << j << ",";
                    cout << "]\n";
                }
                break;
            }
        }
    }

    cout << "\n=== 2. Test 4-Colorable + 1v: Collect non-2-KP instances at n=9,10 and test Q1/Q2 structure ===\n";
    // Color classes: C0={0,1}, C1={2,3}, C2={4,5}, C3={6,7}, r={8} (for n=9)
    int non2kp_found = 0;
    int r_in_one_works = 0; // exists disj PC pair with r in Q1 U Q2
    int r_in_neither_works = 0; // exists disj PC pair with r not in Q1 U Q2
    int r_1cov_by_Q1_and_disj_partner = 0; // exists Q1 with r in Q1 that has a disj PC partner Q2
    for (int trial = 0; trial < 3000; trial++) {
        int n = 9;
        Digraph D(n);
        int col[9] = {0, 0, 1, 1, 2, 2, 3, 3, 4};
        int p = 60 + (rng() % 35);
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (col[i] == col[j]) continue;
                if ((int)(rng() % 100) < p) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
        if (!D.source_free()) continue;
        // Quick filter: check no out-kernel
        vector<uint64_t> qks;
        enum_qks_dfs(D, 0, 0, 0, qks);
        uint64_t full = (1ULL << n) - 1;
        bool has_ok = false;
        for (auto q : qks) if (D.nplus_closed(q) == full) { has_ok = true; break; }
        if (has_ok) continue;
        if (is_2kp(D)) continue;
        non2kp_found++;
        bool has_r_in_pair = false, has_r_out_pair = false;
        int total_pc = 0;
        vector<uint64_t> cov(qks.size());
        for (size_t i = 0; i < qks.size(); i++) cov[i] = D.nplus_closed(qks[i]);
        for (size_t i = 0; i < qks.size(); i++) {
            for (size_t j = i + 1; j < qks.size(); j++) {
                if ((qks[i] & qks[j]) == 0 && (cov[i] | cov[j]) == full) {
                    total_pc++;
                    if ((qks[i] | qks[j]) & (1ULL << 8)) has_r_in_pair = true;
                    else has_r_out_pair = true;
                }
            }
        }
        if (has_r_in_pair) r_in_one_works++;
        if (has_r_out_pair) r_in_neither_works++;
        if (non2kp_found <= 5) {
            cout << "Non-2-KP 4col+1v #" << non2kp_found << " (n=9): qks=" << qks.size()
                 << " disj_pc=" << total_pc << " r_in_pair=" << has_r_in_pair
                 << " r_out_pair=" << has_r_out_pair << "\n";
        }
    }
    cout << "Total non-2-KP 4col+1v (n=9) found: " << non2kp_found
         << " | r_in_pair=" << r_in_one_works << "/" << non2kp_found
         << " | r_out_pair=" << r_in_neither_works << "/" << non2kp_found << "\n";
    return 0;
}
