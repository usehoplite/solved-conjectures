#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_edge(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_edge(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_edge(int u, int v) const { return (out[u] >> v) & 1u; }
    u32 closed_out(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); res |= out[u]; m &= m - 1; }
        return res;
    }
    vector<pair<u32, u32>> maximal_qk_neighborhoods() const {
        u32 all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        vector<u32> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];
        vector<pair<u32, u32>> raw;
        function<void(int, u32, u32, u32)> dfs = [&](int start, u32 Q, u32 forbid, u32 N1) {
            if (Q != 0 && closed_out(N1) == all_mask) raw.push_back({N1, Q});
            for (int v = start; v < n; ++v) {
                if ((forbid >> v) & 1u) continue;
                dfs(v + 1, Q | (1u << v), forbid | adj[v] | (1u << v), N1 | (1u << v) | out[v]);
            }
        };
        dfs(0, 0, 0, 0);
        sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
            int pa = __builtin_popcount(a.first), pb = __builtin_popcount(b.first);
            if (pa != pb) return pa > pb;
            return a.first > b.first;
        });
        vector<pair<u32, u32>> res;
        for (auto& p : raw) {
            bool dom = false;
            for (auto& q : res) if ((p.first & q.first) == p.first) { dom = true; break; }
            if (!dom) res.push_back(p);
        }
        return res;
    }
};

bool solve_dh(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    assign.assign(n, -1);
    vector<int> assigned(n, 0);
    function<bool(int, vector<vector<int>>&)> bt = [&](int depth, vector<vector<int>>& cur) -> bool {
        if (depth == n) return true;
        int bx = -1; size_t bsz = 1e9;
        for (int x = 0; x < n; ++x) if (!assigned[x]) {
            if (cur[x].empty()) return false;
            if (cur[x].size() < bsz) { bsz = cur[x].size(); bx = x; }
        }
        assigned[bx] = 1;
        for (int qi : cur[bx]) {
            assign[bx] = qi;
            u32 cov = qks[qi].first;
            vector<vector<int>> nxt = cur;
            bool ok = true;
            for (int y = 0; y < n; ++y) {
                if (assigned[y] || ((cov >> y) & 1u)) continue;
                vector<int> f;
                for (int qj : nxt[y]) if ((qks[qj].first >> bx) & 1u) f.push_back(qj);
                if (f.empty()) { ok = false; break; }
                nxt[y] = move(f);
            }
            if (ok && bt(depth + 1, nxt)) return true;
        }
        assigned[bx] = 0; assign[bx] = -1;
        return false;
    };
    return bt(0, dom);
}

// Check 1-out-covered: for every x, exists Q in Q(D) with N^+[x] subseteq N^+[Q]
bool is_1_out_covered(const Digraph& D, const vector<pair<u32, u32>>& qks, int& bad_x) {
    for (int x = 0; x < D.n; ++x) {
        u32 req = (1u << x) | D.out[x];
        bool ok = false;
        for (auto& q : qks) {
            if ((q.first & req) == req) { ok = true; break; }
        }
        if (!ok) { bad_x = x; return false; }
    }
    return true;
}

// Check if a vertex x has a Q in Q(D) containing x
int count_blocked(int n, const vector<pair<u32, u32>>& qks) {
    u32 un = 0;
    for (auto& q : qks) un |= q.second;
    return n - __builtin_popcount(un);
}

// Compute average incompatibility rate among pairs
double incompat_score(int n, const vector<pair<u32, u32>>& qks) {
    int m = (int)qks.size();
    vector<vector<int>> C(n);
    for (int x = 0; x < n; ++x)
        for (int i = 0; i < m; ++i)
            if ((qks[i].first >> x) & 1u) C[x].push_back(i);
    double total_incompat = 0.0;
    double max_pair_incompat = 0.0;
    int forced_pairs = 0;
    for (int x = 0; x < n; ++x) {
        for (int y = x + 1; y < n; ++y) {
            int bad = 0, tot = (int)C[x].size() * (int)C[y].size();
            for (int qi : C[x])
                for (int qj : C[y])
                    if (!((qks[qi].first >> y) & 1u) && !((qks[qj].first >> x) & 1u))
                        bad++;
            double r = (tot > 0) ? (double)bad / tot : 1.0;
            total_incompat += r;
            max_pair_incompat = max(max_pair_incompat, r);
            if (bad == tot) forced_pairs++;
        }
    }
    return total_incompat / (n * (n - 1) / 2.0) + 0.5 * max_pair_incompat + 10.0 * forced_pairs;
}

void print_digraph(const Digraph& D, const string& name) {
    cout << "Digraph " << name << " (n=" << D.n << "): edges = [";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_edge(u, v)) {
                if (!first) cout << ", ";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    // 1. Test 1-out-covered on n<=4 all digraphs and n=5 oriented graphs
    cout << "=== 1. Testing 1-out-covered property (forall x, exists Q: N^+[x] <= N^+[Q]) ===\n";
    for (int n = 3; n <= 4; ++n) {
        int E = n * (n - 1);
        vector<pair<int,int>> arcs;
        for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (u != v) arcs.push_back({u, v});
        int fail = 0;
        for (int mask = 0; mask < (1 << E); ++mask) {
            Digraph D(n);
            for (int i = 0; i < E; ++i) if ((mask >> i) & 1) D.add_edge(arcs[i].first, arcs[i].second);
            auto qks = D.maximal_qk_neighborhoods();
            int bx = -1;
            if (!is_1_out_covered(D, qks, bx)) {
                fail++;
                if (fail == 1) {
                    print_digraph(D, "n=" + to_string(n) + " NOT-1-out-covered (x=" + to_string(bx) + ")");
                }
            }
        }
        cout << "n=" << n << " all digraphs: 1-out-covered fails = " << fail << "\n";
    }
    {
        int n = 5;
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
        int fail = 0;
        for (int code = 0; code < 59049; ++code) {
            Digraph D(n);
            int tmp = code;
            for (int i = 0; i < 10; ++i) {
                int s = tmp % 3; tmp /= 3;
                if (s == 1) D.add_edge(pairs[i].first, pairs[i].second);
                else if (s == 2) D.add_edge(pairs[i].second, pairs[i].first);
            }
            auto qks = D.maximal_qk_neighborhoods();
            int bx = -1;
            if (!is_1_out_covered(D, qks, bx)) {
                fail++;
                if (fail == 1) {
                    print_digraph(D, "n=5 oriented NOT-1-out-covered (x=" + to_string(bx) + ")");
                }
            }
        }
        cout << "n=5 oriented: 1-out-covered fails = " << fail << "\n";
    }

    // 2. SA maximizing incompatibility density (trying to break DH!)
    cout << "\n=== 2. SA Maximizing DH Incompatibility Density ===\n";
    mt19937 rng(13371337);
    for (int n : {7, 8, 9, 10, 11}) {
        int dh_fails = 0;
        double best_inc = 0.0;
        Digraph best_D(n);
        for (int r = 0; r < 25; ++r) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int k = rng() % 3;
                    if (k == 1) D.add_edge(u, v); else if (k == 2) D.add_edge(v, u);
                }
            auto qks = D.maximal_qk_neighborhoods();
            double cur = incompat_score(n, qks);
            for (int s = 0; s < 350; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                int cur_s = D2.has_edge(u, v) ? 1 : (D2.has_edge(v, u) ? 2 : 0);
                int nxt_s = (cur_s + 1 + (rng() & 1)) % 3;
                D2.rem_edge(u, v); D2.rem_edge(v, u);
                if (nxt_s == 1) D2.add_edge(u, v); else if (nxt_s == 2) D2.add_edge(v, u);
                auto qks2 = D2.maximal_qk_neighborhoods();
                vector<int> assign;
                if (!solve_dh(n, qks2, assign)) {
                    dh_fails++;
                    if (dh_fails <= 3) {
                        print_digraph(D2, "Incompat-SA n=" + to_string(n) + " DH-FAIL!");
                    }
                }
                double nxt = incompat_score(n, qks2);
                if (nxt > best_inc) { best_inc = nxt; best_D = D2; }
                double temp = 0.03 * pow(0.05, (double)s / 350);
                if (nxt > cur || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt - cur) / temp)) {
                    D = move(D2); cur = nxt;
                }
            }
        }
        auto bq = best_D.maximal_qk_neighborhoods();
        cout << "n=" << n << ": DH_fails=" << dh_fails << ", max_incompat_score=" << fixed << setprecision(4)
             << best_inc << ", |Q_max|=" << bq.size() << ", blocked=" << count_blocked(n, bq) << "\n";
    }
    return 0;
}
