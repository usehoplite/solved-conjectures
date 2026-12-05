#include <bits/stdc++.h>
using namespace std;

static constexpr int N = 6;
static constexpr int ALL = (1 << N) - 1;

static constexpr int U[15] = {0,0,0,0,0, 1,1,1,1, 2,2,2, 3,3, 4};
static constexpr int V[15] = {1,2,3,4,5, 2,3,4,5, 3,4,5, 4,5, 5};

inline bool is_sc(const uint8_t out[N], const uint8_t in[N]) {
    uint8_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint8_t nxt = out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != ALL) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint8_t nxt = in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == ALL;
}

inline uint64_t canonical_code(const uint8_t out[N], const uint8_t cur_od[N], const uint8_t cur_id[N]) {
    // Bucket vertices by (od, id)
    int ord[N] = {0,1,2,3,4,5};
    int key[N];
    for (int i = 0; i < N; i++) key[i] = (cur_od[i] << 3) | cur_id[i];
    sort(ord, ord + N, [&](int a, int b) {
        return key[a] != key[b] ? key[a] < key[b] : a < b;
    });

    // Find bucket boundaries
    int bstart[N], blen[N], nb = 0;
    for (int i = 0; i < N; ) {
        int j = i + 1;
        while (j < N && key[ord[j]] == key[ord[i]]) j++;
        bstart[nb] = i;
        blen[nb] = j - i;
        nb++;
        i = j;
    }

    uint64_t best = ~0ULL;
    int p[N];
    for (int i = 0; i < N; i++) p[i] = ord[i];

    auto eval = [&]() {
        uint64_t code = 0;
        for (int i = 0; i < N; i++) {
            uint8_t m = out[p[i]];
            uint8_t nm = 0;
            for (int j = 0; j < N; j++) {
                if ((m >> p[j]) & 1) nm |= (1 << j);
            }
            code = (code << 6) | nm;
            int rem = (N - 1 - i) * 6;
            if ((code << rem) > best) return;
        }
        if (code < best) best = code;
    };

    auto rec = [&](auto&& self, int b) -> void {
        if (b == nb) {
            eval();
            return;
        }
        int s = bstart[b], l = blen[b];
        if (l == 1) {
            self(self, b + 1);
            return;
        }
        sort(p + s, p + s + l);
        do {
            self(self, b + 1);
        } while (next_permutation(p + s, p + s + l));
    };
    rec(rec, 0);
    return best;
}

bool check_strong_p(const uint8_t out[N], uint8_t& q1_out, uint8_t& q2_out) {
    pair<uint8_t,uint8_t> qks[64];
    int m = 0;
    for (int mask = 1; mask < (1 << N); mask++) {
        uint8_t n1 = 0;
        bool indep = true;
        for (int u = 0; u < N; u++) {
            if ((mask >> u) & 1) {
                if (out[u] & mask) { indep = false; break; }
                n1 |= out[u];
            }
        }
        if (!indep) continue;
        uint8_t reach1 = mask | n1;
        uint8_t reach2 = reach1;
        uint8_t tmp = n1;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            reach2 |= out[u];
        }
        if (reach2 == ALL) {
            qks[m++] = {(uint8_t)mask, reach1};
        }
    }
    for (int i = 0; i < m; i++) {
        for (int j = i + 1; j < m; j++) {
            if ((qks[i].first & qks[j].first) == 0 &&
                (qks[i].second | qks[j].second) == ALL) {
                q1_out = qks[i].first;
                q2_out = qks[j].first;
                return true;
            }
        }
    }
    return false;
}

int main() {
    unordered_set<uint64_t> seen;
    seen.reserve(200000);

    uint8_t out[N] = {0}, in[N] = {0};
    long long labeled_sc = 0;
    long long iso_sc = 0;
    long long strong_p_pass = 0;
    vector<uint64_t> non_strong_p;
    vector<tuple<uint64_t, uint8_t, uint8_t>> certs;

    uint8_t rem_deg[N] = {5,5,5,5,5,5};
    uint8_t cur_od[N] = {0}, cur_id[N] = {0};

    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == 15) {
            if (!is_sc(out, in)) return;
            labeled_sc++;
            uint64_t c = canonical_code(out, cur_od, cur_id);
            if (seen.insert(c).second) {
                iso_sc++;
                uint8_t cout_adj[N];
                uint64_t tmp = c;
                for (int i = N - 1; i >= 0; i--) {
                    cout_adj[i] = tmp & 63;
                    tmp >>= 6;
                }
                uint8_t q1 = 0, q2 = 0;
                if (check_strong_p(cout_adj, q1, q2)) {
                    strong_p_pass++;
                    certs.push_back({c, q1, q2});
                } else {
                    non_strong_p.push_back(c);
                }
            }
            return;
        }
        int u = U[idx], v = V[idx];
        rem_deg[u]--; rem_deg[v]--;

        if (cur_od[u] + rem_deg[u] >= 1 && cur_id[u] + rem_deg[u] >= 1 &&
            cur_od[v] + rem_deg[v] >= 1 && cur_id[v] + rem_deg[v] >= 1) {
            self(self, idx + 1);
        }
        out[u] |= (1 << v); in[v] |= (1 << u);
        cur_od[u]++; cur_id[v]++;
        if (cur_od[u] + rem_deg[u] >= 1 && cur_id[u] + rem_deg[u] >= 1 &&
            cur_od[v] + rem_deg[v] >= 1 && cur_id[v] + rem_deg[v] >= 1) {
            self(self, idx + 1);
        }
        out[u] ^= (1 << v); in[v] ^= (1 << u);
        cur_od[u]--; cur_id[v]--;

        out[v] |= (1 << u); in[u] |= (1 << v);
        cur_od[v]++; cur_id[u]++;
        if (cur_od[u] + rem_deg[u] >= 1 && cur_id[u] + rem_deg[u] >= 1 &&
            cur_od[v] + rem_deg[v] >= 1 && cur_id[v] + rem_deg[v] >= 1) {
            self(self, idx + 1);
        }
        out[v] ^= (1 << u); in[u] ^= (1 << v);
        cur_od[v]--; cur_id[u]--;

        rem_deg[u]++; rem_deg[v]++;
    };

    dfs(dfs, 0);

    cout << "n=6 oriented SC: labeled=" << labeled_sc
         << " iso=" << iso_sc
         << " strong_p=" << strong_p_pass
         << " non_strong_p=" << non_strong_p.size() << "\n";
    for (size_t i = 0; i < min<size_t>(20, non_strong_p.size()); i++) {
        cout << "  non_strong_p[" << i << "] = " << non_strong_p[i] << "\n";
    }
    ofstream ofs("scratch/sqk-lane-audit-l177-and-pm-dual/n6_ori_sc_certs.txt");
    for (auto& [c, q1, q2] : certs) {
        ofs << c << " " << (int)q1 << " " << (int)q2 << "\n";
    }
    return 0;
}
