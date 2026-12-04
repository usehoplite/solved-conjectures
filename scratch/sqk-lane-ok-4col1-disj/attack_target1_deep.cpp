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
    bool is_ok(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        return nplus_closed(mask) == full;
    }
    bool is_qk(uint64_t mask) const {
        if (!is_is(mask)) return false;
        uint64_t full = (1ULL << n) - 1;
        uint64_t c1 = nplus_closed(mask);
        return nplus_closed(c1) == full;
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

struct Metrics {
    int qks = 0, qk_disj_K = 0, disj_qk = 0, disj_pc = 0;
};

Metrics eval_digraph(const Digraph& D, uint64_t K) {
    vector<uint64_t> qks;
    enum_qks_dfs(D, 0, 0, 0, qks);
    Metrics m;
    m.qks = (int)qks.size();
    uint64_t full = (1ULL << D.n) - 1;
    vector<uint64_t> cov(qks.size());
    for (size_t i = 0; i < qks.size(); i++) {
        cov[i] = D.nplus_closed(qks[i]);
        if ((qks[i] & K) == 0) m.qk_disj_K++;
    }
    for (size_t i = 0; i < qks.size(); i++) {
        for (size_t j = i + 1; j < qks.size(); j++) {
            if ((qks[i] & qks[j]) == 0) {
                m.disj_qk++;
                if ((cov[i] | cov[j]) == full) m.disj_pc++;
            }
        }
    }
    return m;
}

void print_digraph(const Digraph& D, const string& label) {
    cout << label << " (n=" << D.n << "):\n";
    for (int i = 0; i < D.n; i++) {
        cout << "  " << i << " -> [";
        bool first = true;
        for (int j = 0; j < D.n; j++) {
            if (D.has_arc(i, j)) {
                if (!first) cout << ",";
                cout << j;
                first = false;
            }
        }
        cout << "]\n";
    }
}

Digraph random_ok_digraph(int n, int k, bool digons, mt19937& rng) {
    int b = n - k;
    Digraph D(n);
    int p = 50 + (rng() % 51);
    for (int i = 0; i < b; i++) {
        for (int j = i + 1; j < b; j++) {
            if (digons) {
                if ((int)(rng() % 100) < p) D.add_arc(i, j);
                if ((int)(rng() % 100) < p) D.add_arc(j, i);
            } else {
                if ((int)(rng() % 100) < p) {
                    if (rng() & 1) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        }
    }
    for (int i = 0; i < k; i++) D.add_arc(rng() % b, b + i);
    for (int j = 0; j < b; j++) {
        int x = rng() % k;
        if (!digons && D.has_arc(j, b + x)) {
            int alt = (x + 1) % k;
            if (!D.has_arc(j, b + alt)) x = alt;
            else D.del_arc(j, b + x);
        }
        D.add_arc(b + x, j);
    }
    for (int i = 0; i < k; i++) {
        if (D.in[b + i] == 0) {
            for (int j = 0; j < b; j++) {
                if (digons || !D.has_arc(b + i, j)) {
                    D.add_arc(j, b + i);
                    break;
                }
            }
        }
    }
    return D;
}

void run_sa(int n, int k, bool digons, int obj_mode, int restarts, int steps, mt19937& rng,
            int& best_val, Digraph& best_D) {
    int b = n - k;
    uint64_t Kmask = (((1ULL << k) - 1) << b);
    best_val = 1e9;
    for (int r = 0; r < restarts; r++) {
        Digraph D = random_ok_digraph(n, k, digons, rng);
        if (!D.source_free() || !D.is_ok(Kmask)) continue;
        auto m = eval_digraph(D, Kmask);
        int cur = (obj_mode == 0) ? m.qk_disj_K : (obj_mode == 1 ? m.disj_pc : m.disj_qk);
        if (cur < best_val) { best_val = cur; best_D = D; if (best_val == 0) return; }
        double temp = 4.0;
        for (int st = 0; st < steps; st++) {
            temp *= 0.996;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u >= b && v >= b) continue;
            Digraph D2 = D;
            if (digons) {
                if (D2.has_arc(u, v)) D2.del_arc(u, v);
                else D2.add_arc(u, v);
            } else {
                int state = D2.has_arc(u, v) ? 1 : (D2.has_arc(v, u) ? 2 : 0);
                int nstate = (state + 1 + (rng() % 2)) % 3;
                D2.del_arc(u, v); D2.del_arc(v, u);
                if (nstate == 1) D2.add_arc(u, v);
                else if (nstate == 2) D2.add_arc(v, u);
            }
            if (!D2.source_free() || !D2.is_ok(Kmask)) continue;
            auto m2 = eval_digraph(D2, Kmask);
            int nxt = (obj_mode == 0) ? m2.qk_disj_K : (obj_mode == 1 ? m2.disj_pc : m2.disj_qk);
            int diff = nxt - cur;
            if (diff <= 0 || exp(-diff / max(0.05, temp)) > (double)(rng() % 10000) / 10000.0) {
                D = D2; cur = nxt;
                if (cur < best_val) {
                    best_val = cur; best_D = D;
                    if (best_val == 0) return;
                }
            }
        }
    }
}

int main() {
    mt19937 rng(12345);

    cout << "=== 1. Test |K|=2 for qk_disj_K == 0 (n=4..10, digons & oriented) ===\n";
    for (int digons : {0, 1}) {
        cout << (digons ? "--- DIGONS ---\n" : "--- ORIENTED ---\n");
        for (int n = 4; n <= 10; n++) {
            int best; Digraph bestD;
            run_sa(n, 2, digons, 0, 40, 400, rng, best, bestD);
            cout << "n=" << n << " |K|=2: min qk_disj_K = " << best << "\n";
            if (best == 0) {
                print_digraph(bestD, "FOUND |K|=2 CE");
                break;
            }
        }
    }

    cout << "\n=== 2. SA for DIGONS disj_pc == 0 and disj_qk == 0 (n=6..13) ===\n";
    for (int n = 6; n <= 13; n++) {
        int best_pc = 1e9, best_dqk = 1e9;
        int best_k_pc = -1, best_k_dqk = -1;
        Digraph D_pc, D_dqk;
        for (int k = 2; k <= n - 3; k++) {
            int b1; Digraph tmp1;
            run_sa(n, k, true, 1, (n <= 10 ? 25 : 15), (n <= 10 ? 500 : 400), rng, b1, tmp1);
            if (b1 < best_pc) { best_pc = b1; best_k_pc = k; D_pc = tmp1; }
            if (best_pc == 0) break;
        }
        for (int k = 2; k <= n - 3; k++) {
            int b2; Digraph tmp2;
            run_sa(n, k, true, 2, (n <= 10 ? 25 : 15), (n <= 10 ? 500 : 400), rng, b2, tmp2);
            if (b2 < best_dqk) { best_dqk = b2; best_k_dqk = k; D_dqk = tmp2; }
            if (best_dqk == 0) break;
        }
        cout << "n=" << n << " (digons): min_disj_pc=" << best_pc << " (|K|=" << best_k_pc
             << "), min_disj_qk=" << best_dqk << " (|K|=" << best_k_dqk << ")\n";
        if (best_pc == 0) print_digraph(D_pc, "DIGON PC CE");
        if (best_dqk == 0) print_digraph(D_dqk, "DIGON DQK CE");
    }

    cout << "\n=== 3. SA for ORIENTED disj_pc == 0 and disj_qk == 0 (n=6..15) ===\n";
    for (int n = 6; n <= 15; n++) {
        int best_pc = 1e9, best_dqk = 1e9;
        int best_k_pc = -1, best_k_dqk = -1;
        Digraph D_pc, D_dqk;
        for (int k = 2; k <= min(n - 3, 8); k++) {
            int b1; Digraph tmp1;
            run_sa(n, k, false, 1, (n <= 11 ? 20 : 12), (n <= 11 ? 500 : 400), rng, b1, tmp1);
            if (b1 < best_pc) { best_pc = b1; best_k_pc = k; D_pc = tmp1; }
            if (best_pc == 0) break;
        }
        for (int k = 2; k <= min(n - 3, 8); k++) {
            int b2; Digraph tmp2;
            run_sa(n, k, false, 2, (n <= 11 ? 20 : 12), (n <= 11 ? 500 : 400), rng, b2, tmp2);
            if (b2 < best_dqk) { best_dqk = b2; best_k_dqk = k; D_dqk = tmp2; }
            if (best_dqk == 0) break;
        }
        cout << "n=" << n << " (oriented): min_disj_pc=" << best_pc << " (|K|=" << best_k_pc
             << "), min_disj_qk=" << best_dqk << " (|K|=" << best_k_dqk << ")\n";
        if (best_pc == 0) print_digraph(D_pc, "ORIENTED PC CE");
        if (best_dqk == 0) print_digraph(D_dqk, "ORIENTED DQK CE");
    }
    return 0;
}
