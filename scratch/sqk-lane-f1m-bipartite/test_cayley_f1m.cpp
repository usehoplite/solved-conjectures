#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in, out2;
    uint32_t all;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0), out2(n_, 0), all((1u << n_) - 1) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void build_out2() {
        for (int v = 0; v < n; v++) {
            uint32_t c = (1u << v) | out[v];
            for (uint32_t m = out[v]; m; m &= m - 1) c |= out[__builtin_ctz(m)];
            out2[v] = c;
        }
    }
};

bool has_v0_lift(const Digraph& D) {
    uint32_t sub = D.all & ~(1u | D.out[0] | D.in[0]);
    vector<int> verts;
    for (uint32_t m = sub; m; m &= m - 1) verts.push_back(__builtin_ctz(m));
    int k = verts.size();
    if (k == 0) return D.out2[0] == D.all;

    vector<uint32_t> adj(k, 0), sub_out2(k, 0), full_out2(k, 0);
    for (int i = 0; i < k; i++) {
        int u = verts[i];
        full_out2[i] = D.out2[u];
        uint32_t o = D.out[u] & sub;
        uint32_t o2 = (1u << u) | o;
        for (uint32_t m = o; m; m &= m - 1) o2 |= (D.out[__builtin_ctz(m)] & sub);
        sub_out2[i] = o2;
        uint32_t nb = (D.out[u] | D.in[u]) & sub;
        for (int j = 0; j < k; j++) if (nb & (1u << verts[j])) adj[i] |= (1u << j);
    }
    vector<uint32_t> suf_sub(k + 1, 0), suf_full(k + 1, 0);
    for (int i = k - 1; i >= 0; i--) {
        suf_sub[i] = suf_sub[i + 1] | sub_out2[i];
        suf_full[i] = suf_full[i + 1] | full_out2[i];
    }
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cov_sub, uint32_t cov_full, uint32_t forb) {
        if (found) return;
        if ((cov_sub | suf_sub[idx]) != sub) return;
        if ((cov_full | suf_full[idx]) != D.all) return;
        if (idx == k) {
            if (cov_sub == sub && cov_full == D.all) found = true;
            return;
        }
        if (!(forb & (1u << idx))) {
            dfs(idx + 1, cov_sub | sub_out2[idx], cov_full | full_out2[idx], forb | adj[idx]);
        }
        dfs(idx + 1, cov_sub, cov_full, forb);
    };
    dfs(0, 0, D.out2[0], 0);
    return found;
}

void test_abelian(int a, int b, bool allow_digon) {
    int n = a * b;
    auto id = [&](int x, int y) { return ((x % a + a) % a) * b + ((y % b + b) % b); };
    vector<pair<int,int>> gens;
    vector<pair<pair<int,int>, pair<int,int>>> pairs;
    set<int> seen;
    for (int x = 0; x < a; x++) {
        for (int y = 0; y < b; y++) {
            if (x == 0 && y == 0) continue;
            int u = id(x, y), iu = id(-x, -y);
            if (allow_digon) {
                gens.push_back({x, y});
            } else {
                if (u == iu) continue;
                if (seen.count(u)) continue;
                seen.insert(u); seen.insert(iu);
                pairs.push_back({{x, y}, {(a - x) % a, (b - y) % b}});
            }
        }
    }
    int empty_cnt = 0, tested = 0;
    if (allow_digon) {
        int m = gens.size();
        for (int mask = 1; mask < (1 << m); mask++) {
            Digraph D(n);
            for (int i = 0; i < m; i++) {
                if ((mask >> i) & 1) {
                    auto [dx, dy] = gens[i];
                    for (int x = 0; x < a; x++)
                        for (int y = 0; y < b; y++)
                            D.add_arc(id(x, y), id(x + dx, y + dy));
                }
            }
            D.build_out2();
            tested++;
            if (!has_v0_lift(D)) {
                empty_cnt++;
                cout << "EMPTY F_1^M CAYLEY Z" << a << "xZ" << b << " (digon) S={";
                for (int i = 0; i < m; i++) if ((mask >> i) & 1) cout << "(" << gens[i].first << "," << gens[i].second << ") ";
                cout << "}\n";
                if (empty_cnt >= 3) break;
            }
        }
    } else {
        int m = pairs.size();
        int total = 1;
        for (int i = 0; i < m; i++) total *= 3;
        for (int code = 1; code < total; code++) {
            int tmp = code;
            Digraph D(n);
            for (int i = 0; i < m; i++) {
                int st = tmp % 3; tmp /= 3;
                if (st == 0) continue;
                auto [dx, dy] = (st == 1) ? pairs[i].first : pairs[i].second;
                for (int x = 0; x < a; x++)
                    for (int y = 0; y < b; y++)
                        D.add_arc(id(x, y), id(x + dx, y + dy));
            }
            D.build_out2();
            tested++;
            if (!has_v0_lift(D)) {
                empty_cnt++;
                cout << "EMPTY F_1^M CAYLEY Z" << a << "xZ" << b << " (oriented) S={";
                int tmp2 = code;
                for (int i = 0; i < m; i++) {
                    int st = tmp2 % 3; tmp2 /= 3;
                    if (st == 1) cout << "(" << pairs[i].first.first << "," << pairs[i].first.second << ") ";
                    if (st == 2) cout << "(" << pairs[i].second.first << "," << pairs[i].second.second << ") ";
                }
                cout << "}\n";
                if (empty_cnt >= 3) break;
            }
        }
    }
    cout << "Z" << a << "xZ" << b << " digon=" << allow_digon << ": tested=" << tested << " empty=" << empty_cnt << "\n";
}

int main() {
    test_abelian(3, 4, false);
    test_abelian(3, 4, true);
    test_abelian(3, 5, false);
    test_abelian(4, 4, false);
    test_abelian(3, 6, false);
    return 0;
}
