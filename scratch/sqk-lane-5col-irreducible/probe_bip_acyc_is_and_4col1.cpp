#include <bits/stdc++.h>
using namespace std;

struct FastD {
    int n;
    uint32_t out[32], in[32];
    FastD(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    inline void add(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void del(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S, t = S;
        while (t) { int u = __builtin_ctz(t); res |= out[u]; t &= t - 1; }
        return res;
    }
    struct Eval {
        int max_disj_cov;
        int disj_pc_pairs;
        int num_qks;
        bool has_ok;
    };
    Eval eval(int cap_pairs = 50) const {
        uint32_t full = (1u << n) - 1;
        vector<uint32_t> qks, covs;
        qks.reserve(256); covs.reserve(256);
        bool has_ok = false;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t banned) {
            if ((int)qks.size() > 4000) return;
            if (idx == n) {
                uint32_t d1 = nplus_closed(S);
                if (d1 == full) has_ok = true;
                uint32_t d2 = nplus_closed(d1);
                if (d2 == full) {
                    qks.push_back(S);
                    covs.push_back(d1);
                }
                return;
            }
            dfs(idx + 1, S, banned);
            if (!((banned >> idx) & 1u)) {
                dfs(idx + 1, S | (1u << idx), banned | out[idx] | in[idx]);
            }
        };
        dfs(0, 0, 0);
        int best = 0, pairs = 0;
        int m = (int)qks.size();
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                if (qks[i] & qks[j]) continue;
                int c = __builtin_popcount(covs[i] | covs[j]);
                if (c > best) best = c;
                if (c == n) {
                    pairs++;
                    if (pairs >= cap_pairs) return {n, pairs, m, has_ok};
                }
            }
        }
        return {best, pairs, m, has_ok};
    }
};

struct Instance {
    int n, mode;
    bool allow_digons;
    vector<pair<int,int>> slots;
    vector<bool> acyc_only_fwd;
    FastD D;
};

Instance make_instance(int n, int mode, bool allow_digons, mt19937_64& rng) {
    Instance inst;
    inst.n = n; inst.mode = mode; inst.allow_digons = allow_digons;
    inst.D = FastD(n);
    vector<int> grp(n);
    if (mode == 0) {
        for (int i = 0; i < n; ++i) grp[i] = i;
    } else if (mode == 1) {
        int szI = max(1, (int)(rng() % max(2, n / 3)) + 1);
        int rem = n - szI;
        int szA = max(2, rem / 2);
        int szB = rem - szA;
        if (szB < 2) { szB = 2; szA = rem - szB; }
        int szB0 = szB / 2, szB1 = szB - szB0;
        int idx = 0;
        for (int i = 0; i < szB0; ++i) grp[idx++] = 0;
        for (int i = 0; i < szB1; ++i) grp[idx++] = 1;
        for (int i = 0; i < szA; ++i) grp[idx++] = 2;
        for (int i = 0; i < szI; ++i) grp[idx++] = 3;
    } else if (mode == 2) {
        grp[0] = 4;
        for (int i = 1; i < n; ++i) grp[i] = (i - 1) % 4;
    } else {
        for (int i = 0; i < n; ++i) grp[i] = i % 5;
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            bool allowed = false, fwd_only = false;
            if (mode == 0) {
                allowed = true;
            } else if (mode == 1) {
                if (grp[u] == 3 && grp[v] == 3) allowed = false;
                else if (grp[u] == 0 && grp[v] == 0) allowed = false;
                else if (grp[u] == 1 && grp[v] == 1) allowed = false;
                else if (grp[u] == 2 && grp[v] == 2) { allowed = true; fwd_only = true; }
                else allowed = true;
            } else {
                allowed = (grp[u] != grp[v]);
            }
            if (allowed) {
                inst.slots.push_back({u, v});
                inst.acyc_only_fwd.push_back(fwd_only);
                int r = rng() % 100;
                if (mode == 0) {
                    if (rng() & 1) inst.D.add(u, v); else inst.D.add(v, u);
                } else if (fwd_only) {
                    if (r < 75) inst.D.add(u, v);
                } else {
                    if (r < 85) {
                        if (allow_digons && (rng() % 5 == 0)) { inst.D.add(u, v); inst.D.add(v, u); }
                        else if (rng() & 1) inst.D.add(u, v);
                        else inst.D.add(v, u);
                    }
                }
            }
        }
    }
    for (int v = 0; v < n; ++v) {
        if (inst.D.in[v] == 0) {
            for (size_t k = 0; k < inst.slots.size(); ++k) {
                auto [u1, u2] = inst.slots[k];
                if (u2 == v) { inst.D.add(u1, u2); break; }
                if (u1 == v && !inst.acyc_only_fwd[k]) { inst.D.add(u2, u1); break; }
            }
        }
    }
    return inst;
}

void run_sa_suite(const string& label, int mode, int n, bool allow_digons, int restarts, int steps, uint64_t seed) {
    mt19937_64 rng(seed);
    int best_cov_overall = n + 1;
    int min_pairs_overall = 1e9;
    int ce_count = 0;
    FastD best_D(n);
    for (int r = 0; r < restarts; ++r) {
        Instance inst = make_instance(n, mode, allow_digons, rng);
        if (!inst.D.source_free()) continue;
        auto cur = inst.D.eval(50);
        auto score = [&](const FastD::Eval& e) -> double {
            return (e.max_disj_cov == n ? 1000.0 : 0.0)
                 + 50.0 * e.max_disj_cov
                 + 10.0 * e.disj_pc_pairs
                 + (e.has_ok ? 200.0 : 0.0);
        };
        double cur_s = score(cur);
        if (cur.max_disj_cov < best_cov_overall || (cur.max_disj_cov == best_cov_overall && cur.disj_pc_pairs < min_pairs_overall)) {
            best_cov_overall = cur.max_disj_cov;
            min_pairs_overall = cur.disj_pc_pairs;
            best_D = inst.D;
        }
        if (cur.max_disj_cov < n) { ce_count++; continue; }
        int m = (int)inst.slots.size();
        for (int st = 0; st < steps; ++st) {
            double T = 30.0 * pow(0.02, (double)st / steps);
            int k = rng() % m;
            auto [u, v] = inst.slots[k];
            bool old_uv = inst.D.has(u, v), old_vu = inst.D.has(v, u);
            if (mode == 0) {
                inst.D.del(u, v); inst.D.del(v, u);
                if (old_uv) inst.D.add(v, u); else inst.D.add(u, v);
            } else if (inst.acyc_only_fwd[k]) {
                if (old_uv) inst.D.del(u, v); else inst.D.add(u, v);
            } else {
                int max_states = allow_digons ? 4 : 3;
                int cur_state = (old_uv ? 1 : 0) + (old_vu ? 2 : 0);
                int choice = (cur_state + 1 + (rng() % (max_states - 1))) % max_states;
                inst.D.del(u, v); inst.D.del(v, u);
                if (choice & 1) inst.D.add(u, v);
                if (choice & 2) inst.D.add(v, u);
            }
            if (!inst.D.source_free()) {
                inst.D.del(u, v); inst.D.del(v, u);
                if (old_uv) inst.D.add(u, v);
                if (old_vu) inst.D.add(v, u);
                continue;
            }
            auto nxt = inst.D.eval(50);
            double nxt_s = score(nxt);
            if (nxt.max_disj_cov < best_cov_overall || (nxt.max_disj_cov == best_cov_overall && nxt.disj_pc_pairs < min_pairs_overall)) {
                best_cov_overall = nxt.max_disj_cov;
                min_pairs_overall = nxt.disj_pc_pairs;
                best_D = inst.D;
            }
            if (nxt.max_disj_cov < n) {
                ce_count++;
                break;
            }
            double delta = nxt_s - cur_s;
            if (delta <= 0 || exp(-delta / T) > ((double)(rng() % 100000) / 100000.0)) {
                cur = nxt; cur_s = nxt_s;
            } else {
                inst.D.del(u, v); inst.D.del(v, u);
                if (old_uv) inst.D.add(u, v);
                if (old_vu) inst.D.add(v, u);
            }
        }
    }
    cout << label << " (n=" << n << ", " << (allow_digons ? "dig" : "ori") << "): "
         << "CEs=" << ce_count << "/" << restarts
         << " best_cov=" << best_cov_overall << "/" << n
         << " min_disj_pc_pairs=" << min_pairs_overall << "\n";
    if (ce_count > 0 && mode != 0) {
        cout << "  FOUND CE! Adjacency list:\n";
        for (int u = 0; u < n; ++u) {
            cout << "    " << u << ":";
            for (int v = 0; v < n; ++v) if (best_D.has(u, v)) cout << " " << v;
            cout << "\n";
        }
    }
}

int main() {
    cout << "=== Calibration: K_7 ===\n";
    run_sa_suite("Calib K_7", 0, 7, false, 10, 400, 101);

    cout << "\n=== Deep SA: Bipartite + Acyclic + IS (n=7..14) ===\n";
    for (int n = 7; n <= 14; ++n) {
        int restarts = (n <= 11 ? 30 : 15);
        int steps = (n <= 11 ? 800 : 400);
        run_sa_suite("Bip+Acyc+IS", 1, n, false, restarts, steps, 1000 + n);
        run_sa_suite("Bip+Acyc+IS", 1, n, true, restarts / 2, steps, 2000 + n);
    }

    cout << "\n=== Deep SA: 4-Colorable + 1 Vertex (n=6..14) ===\n";
    for (int n = 6; n <= 14; ++n) {
        int restarts = (n <= 11 ? 25 : 12);
        int steps = (n <= 11 ? 600 : 350);
        run_sa_suite("4Col+1v", 2, n, false, restarts, steps, 3000 + n);
        run_sa_suite("4Col+1v", 2, n, true, restarts / 2, steps, 4000 + n);
    }
    return 0;
}
