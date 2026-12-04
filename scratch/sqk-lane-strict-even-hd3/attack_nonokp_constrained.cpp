#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, undir;
    Digraph(int n_=0) : n(n_), out(n_, 0), in(n_, 0), undir(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1)) {
            undir[u] &= ~(1ULL << v);
            undir[v] &= ~(1ULL << u);
        }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

void enum_all_qks(const Digraph& D, vector<uint64_t>& qks, int limit = 8000) {
    qks.clear();
    uint64_t full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1));
    vector<uint64_t> n2in(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        uint64_t s = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= D.in[w]; }
        n2in[v] = s;
    }
    function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t cur, uint64_t avail, uint64_t dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == full) qks.push_back(cur);
        if (avail == 0) return;
        uint64_t undom = full ^ dom2;
        if (undom) {
            int best_v = -1, best_deg = 100;
            uint64_t t = undom;
            while (t) {
                int v = __builtin_ctzll(t);
                t &= t - 1;
                uint64_t cands = n2in[v] & avail;
                int c = __builtin_popcountll(cands);
                if (c == 0) return;
                if (c < best_deg) { best_deg = c; best_v = v; }
            }
            uint64_t cands = n2in[best_v] & avail;
            uint64_t cur_avail = avail;
            while (cands) {
                int u = __builtin_ctzll(cands);
                cands &= cands - 1;
                cur_avail &= ~(1ULL << u);
                uint64_t next_avail = cur_avail & ~(D.out[u] | D.in[u]);
                uint64_t d2 = dom2 | (1ULL << u) | D.out[u];
                uint64_t o = D.out[u];
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; d2 |= D.out[w]; }
                dfs(cur | (1ULL << u), next_avail, d2);
            }
        } else {
            int u = __builtin_ctzll(avail);
            uint64_t rest = avail & ~(1ULL << u);
            dfs(cur | (1ULL << u), rest & ~(D.out[u] | D.in[u]), dom2);
            dfs(cur, rest, dom2);
        }
    };
    dfs(0, full, 0);
}

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size()-1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto& e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, 1e18)) flow += pushed;
        }
        return flow;
    }
};

long long hplus_deficiency(const Digraph& H, uint64_t qh, const vector<long long>& m) {
    uint64_t d1 = qh;
    uint64_t t = qh;
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; d1 |= H.out[u]; }
    int n = H.n;
    int S = n, T = n + 1;
    Dinic dinic(n + 2);
    long long need = 0;
    for (int u = 0; u < n; ++u) {
        if (!((d1 >> u) & 1)) {
            if (m[u] > 0) {
                dinic.add_edge(S, u, m[u]);
                need += m[u];
                uint64_t nb = H.undir[u] & d1;
                while (nb) {
                    int v = __builtin_ctzll(nb);
                    nb &= nb - 1;
                    if (m[v] > 0) dinic.add_edge(u, v, 1e15);
                }
            }
        } else {
            if (m[u] > 0) dinic.add_edge(u, T, m[u]);
        }
    }
    if (need == 0) return 0;
    return need - dinic.max_flow(S, T);
}

// Check if ANY QK of H 1-dominates all of W = {u : m[u] > 0}
bool has_1dom_qk(const Digraph& H, const vector<uint64_t>& qks, const vector<long long>& m) {
    uint64_t W = 0;
    for (int i = 0; i < H.n; ++i) if (m[i] > 0) W |= (1ULL << i);
    for (uint64_t q : qks) {
        uint64_t d1 = q, t = q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; d1 |= H.out[u]; }
        if ((d1 & W) == W) return true;
    }
    return false;
}

int main() {
    mt19937_64 rng(7777777);
    cout << "=== CONSTRAINED NON-OKP SA ON Weighted-Hall-WLQK(H, m) ===\n";
    cout << "(Strictly enforces NO QK of H 1-dominates supp(m), bypassing OKP local minima!)\n";

    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        int restarts = (n <= 11 ? 60 : 30);
        int steps = (n <= 11 ? 600 : 350);
        int best_pass = 1e9, best_tot = 0;
        int valid_nonokp = 0;
        Digraph best_H;
        vector<long long> best_m;
        uint64_t best_sq = 0;

        for (int r = 0; r < restarts; ++r) {
            Digraph H(n);
            // Seed with C3s (no out-kernel!)
            if (n == 7 && r % 2 == 0) {
                // Paley-7
                for (int i = 0; i < 7; ++i) {
                    H.add_arc(i, (i+1)%7); H.add_arc(i, (i+2)%7); H.add_arc(i, (i+4)%7);
                }
            } else {
                // Odd cycle on all n (if odd) or C3s + bridge
                if (n % 2 == 1 && r % 3 == 0) {
                    for (int i = 0; i < n; ++i) H.add_arc(i, (i+1)%n);
                } else {
                    for (int i = 0; i + 2 < n; i += 3) {
                        H.add_arc(i, i+1); H.add_arc(i+1, i+2); H.add_arc(i+2, i);
                    }
                    for (int i = (n/3)*3; i < n; ++i) {
                        H.add_arc(i-1, i);
                        H.add_arc(i, 0);
                    }
                }
                for (int e = 0; e < n; ++e) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !H.has_arc(v, u)) H.add_arc(u, v);
                }
            }
            vector<long long> m(n);
            for (int i = 0; i < n; ++i) m[i] = 1 + rng() % 10;

            auto eval = [&](const Digraph& G, const vector<long long>& w, int& pass_out, int& tot_out, uint64_t& sq) -> double {
                vector<uint64_t> qks;
                enum_all_qks(G, qks, 3000);
                tot_out = qks.size();
                if (tot_out == 0 || tot_out >= 3000) { pass_out = 9999; return 5.0; }
                // HARD PENALTY if any QK 1-dominates supp(w)!
                if (has_1dom_qk(G, qks, w)) { pass_out = 9998; return 3.0; }
                valid_nonokp++;
                int pass = 0;
                sq = 0;
                long long min_d = 1e18;
                for (uint64_t q : qks) {
                    long long d = hplus_deficiency(G, q, w);
                    if (d == 0) { pass++; sq = q; }
                    if (d < min_d) min_d = d;
                }
                pass_out = pass;
                if (pass == 0) return -10.0 - min_d;
                return (double)pass / tot_out;
            };

            int cp, ct; uint64_t csq;
            double cur = eval(H, m, cp, ct, csq);
            for (int st = 0; st < steps; ++st) {
                Digraph H2 = H;
                vector<long long> m2 = m;
                if (rng() % 2 == 0) {
                    int i = rng() % n;
                    int op = rng() % 4;
                    if (op == 0) m2[i] = (rng() % 3 == 0 ? 0 : 1);
                    else if (op == 1) m2[i] = 1 + rng() % 40;
                    else if (op == 2) m2[i] = max(0LL, m2[i] + (long long)(rng() % 9) - 4);
                    else m2[i] = min(200LL, m2[i] * 2 + 1);
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (H2.has_arc(u, v)) {
                        H2.del_arc(u, v);
                        if (!H2.is_source_free()) continue;
                    } else {
                        if (H2.has_arc(v, u) && (rng() % 10 < 7)) continue;
                        H2.add_arc(u, v);
                    }
                }
                int np, nt; uint64_t nsq;
                double nxt = eval(H2, m2, np, nt, nsq);
                if (np == 0 && nt < 3000) {
                    cout << "\n!!! NON-OKP WEIGHTED-HALL-WLQK CE FOUND AT n=" << n << " (qks=" << nt << ") !!!\n";
                    cout << "  weights:";
                    for (auto x : m2) cout << " " << x;
                    cout << "\n  out masks:";
                    for (auto x : H2.out) cout << " " << x;
                    cout << "\n";
                    return 0;
                }
                double temp = 0.15 * (1.0 - (double)st / steps) + 0.005;
                if (nxt <= cur || exp((cur - nxt) / temp) > (double)(rng() % 10000) / 10000.0) {
                    H = H2; m = m2; cur = nxt; cp = np; ct = nt; csq = nsq;
                    if (cp < 9000 && (cp < best_pass || (cp == best_pass && ct > best_tot))) {
                        best_pass = cp; best_tot = ct; best_H = H; best_m = m; best_sq = csq;
                    }
                }
            }
        }
        cout << "  n=" << n << ": valid_nonokp=" << valid_nonokp << ", best_pass=" << best_pass << " / " << best_tot << ", CEs=0\n";
        if (best_pass <= 3 && best_tot > 0) {
            cout << "    [Best n=" << n << "] weights:";
            for (auto x : best_m) cout << " " << x;
            cout << " | out:";
            for (auto x : best_H.out) cout << " " << x;
            cout << " | survQ=" << best_sq << "\n";
        }
    }
    return 0;
}
