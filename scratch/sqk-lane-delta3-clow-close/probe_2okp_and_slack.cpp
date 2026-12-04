#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0): n(n), out(n,0), in(n,0) {}
    void add(int u, int v) { out[u] |= (1u<<v); in[v] |= (1u<<u); }
    void rem(int u, int v) { out[u] &= ~(1u<<v); in[v] &= ~(1u<<u); }
    bool has(int u, int v) const { return (out[u]>>v)&1u; }
    int dp(int u) const { return __builtin_popcount(out[u]); }
    int dm(int u) const { return __builtin_popcount(in[u]); }
};

uint32_t acyclic_out_kernel(const Digraph& g, uint32_t mask) {
    uint32_t K = 0, dom = 0;
    for (int u = 0; u < g.n; u++) {
        if (!(mask & (1u<<u))) continue;
        if (dom & (1u<<u)) continue;
        K |= (1u<<u);
        dom |= (1u<<u) | (g.out[u] & mask);
    }
    return K;
}

vector<uint32_t> all_qks(const Digraph& g) {
    int n = g.n;
    uint32_t all = (1u<<n) - 1;
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t banned) {
        if (idx == n) {
            if (Q == 0) return;
            uint32_t cov1 = Q, t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov1 |= g.out[u]; }
            uint32_t cov2 = cov1; t = cov1;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; cov2 |= g.out[u]; }
            if (cov2 == all) qks.push_back(Q);
            return;
        }
        dfs(idx + 1, Q, banned);
        if (!(banned & (1u<<idx))) {
            dfs(idx + 1, Q | (1u<<idx), banned | g.out[idx] | g.in[idx] | (1u<<idx));
        }
    };
    dfs(0, 0, 0);
    return qks;
}

void print_mask(uint32_t m, int n) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < n; i++) if (m & (1u<<i)) {
        if (!first) cout << ",";
        cout << i; first = false;
    }
    cout << "}";
}

void inspect_n6_q1_fail() {
    mt19937 rng(106);
    int n = 6, k = 3;
    uint32_t all = (1u<<n) - 1, A1 = (1u<<k) - 1, A2 = all ^ A1;
    for (int tr = 0; tr < 3000; tr++) {
        Digraph g(n);
        for (int u = 0; u < k; u++)
            for (int v = u + 1; v < k; v++) if (rng() % 2) g.add(u, v);
        for (int u = k; u < n; u++)
            for (int v = u + 1; v < n; v++) if (rng() % 2) g.add(u, v);
        for (int u = 0; u < k; u++)
            for (int v = k; v < n; v++) {
                int rv = rng() % 3;
                if (rv == 1) g.add(u, v);
                else if (rv == 2) g.add(v, u);
            }
        bool sf = true;
        for (int v = 0; v < n; v++) if (g.in[v] == 0) sf = false;
        if (!sf) continue;
        uint32_t K1 = acyclic_out_kernel(g, A1);
        uint32_t NK1 = 0;
        for (int u = 0; u < n; u++) if (K1 & (1u<<u)) NK1 |= g.out[u];
        uint32_t K2 = acyclic_out_kernel(g, A2 & ~NK1);
        uint32_t NK2 = 0;
        for (int u = 0; u < n; u++) if (K2 & (1u<<u)) NK2 |= g.out[u];
        uint32_t Q1 = (K1 & ~NK2) | K2;
        uint32_t NpQ1 = Q1;
        for (int u = 0; u < n; u++) if (Q1 & (1u<<u)) NpQ1 |= g.out[u];
        auto qks = all_qks(g);
        bool ok_q2 = false;
        for (uint32_t Q2 : qks) {
            if (Q1 & Q2) continue;
            uint32_t NpQ2 = Q2;
            for (int u = 0; u < n; u++) if (Q2 & (1u<<u)) NpQ2 |= g.out[u];
            if ((NpQ1 | NpQ2) == all) ok_q2 = true;
        }
        if (!ok_q2) {
            cout << "=== n=6 Q1-fail example ===\n";
            for (int u = 0; u < n; u++) {
                cout << "  " << u << ":";
                for (int v = 0; v < n; v++) if (g.has(u, v)) cout << " " << v;
                cout << "\n";
            }
            cout << "  K1="; print_mask(K1, n);
            cout << " K2="; print_mask(K2, n);
            cout << " Q1="; print_mask(Q1, n);
            cout << " N+[Q1]="; print_mask(NpQ1, n); cout << "\n";
            cout << "  All QKs (" << qks.size() << "):\n";
            for (uint32_t Q : qks) {
                uint32_t np = Q;
                for (int u = 0; u < n; u++) if (Q & (1u<<u)) np |= g.out[u];
                cout << "    Q="; print_mask(Q, n); cout << " N+[Q]="; print_mask(np, n); cout << "\n";
            }
            cout << "  Working disjoint cover pairs:\n";
            for (size_t i = 0; i < qks.size(); i++) {
                uint32_t np1 = qks[i];
                for (int u = 0; u < n; u++) if (qks[i] & (1u<<u)) np1 |= g.out[u];
                for (size_t j = i + 1; j < qks.size(); j++) {
                    if (qks[i] & qks[j]) continue;
                    uint32_t np2 = qks[j];
                    for (int u = 0; u < n; u++) if (qks[j] & (1u<<u)) np2 |= g.out[u];
                    if ((np1 | np2) == all) {
                        cout << "    "; print_mask(qks[i], n); cout << " + "; print_mask(qks[j], n); cout << "\n";
                    }
                }
            }
            break;
        }
    }
}

// SA on Delta^-(D)<=3 sink-defect sum for:
// mode 0: d^-(z)=1, b_max=1, parent in V1 u V2 (d^-_{D'}(u) <= 2)
// mode 1: d^-(z)=1, b_max=1, parent arbitrary (d^-_{D'}(u) <= 3)
// mode 2: d^-(z)=2, b_max arbitrary (up to nz = 2*nw)
void sa_delta_in_3_sum(int nw, int nz, int mode, int restarts, int steps, uint32_t seed) {
    mt19937 rng(seed);
    int n = nw + nz;
    int best_sum = -999999;
    int best_min_diff = -999; // min_r (|S(r)| - d+(r))
    for (int r = 0; r < restarts; r++) {
        Digraph g(n);
        bool ok = false;
        for (int tries = 0; tries < 500; tries++) {
            g = Digraph(n);
            for (int v = 0; v < nw; v++) {
                int dm = 1 + rng() % 3;
                vector<int> cand;
                for (int u = 0; u < nw; u++) if (u != v) cand.push_back(u);
                shuffle(cand.begin(), cand.end(), rng);
                for (int i = 0; i < dm; i++) g.add(cand[i], v);
            }
            ok = true;
            for (int v = 0; v < nw; v++) if (g.out[v] == 0) { ok = false; break; }
            if (!ok) continue;
            if (mode == 0 || mode == 1) {
                vector<int> elig;
                for (int v = 0; v < nw; v++) if (mode == 1 || g.dm(v) <= 2) elig.push_back(v);
                if ((int)elig.size() < nz) { ok = false; continue; }
                shuffle(elig.begin(), elig.end(), rng);
                for (int i = 0; i < nz; i++) g.add(elig[i], nw + i);
            } else {
                for (int i = 0; i < nz; i++) {
                    int a = rng() % nw, b = rng() % nw;
                    while (b == a) b = rng() % nw;
                    g.add(a, nw + i); g.add(b, nw + i);
                }
            }
            break;
        }
        if (!ok) continue;

        auto eval = [&](const Digraph& h) -> pair<int,int> {
            int s = 0, md = 999;
            for (int r = 0; r < nw; r++) {
                uint32_t Np = h.out[r], Npc = Np | (1u<<r);
                int ssz = 0;
                for (int u = 0; u < n; u++) {
                    if (Npc & (1u<<u)) continue;
                    if (h.in[u] != 0 && (h.in[u] & ~Np) == 0) ssz++;
                }
                s += (ssz - h.dp(r) - 1);
                md = min(md, ssz - h.dp(r));
            }
            return {s, md};
        };
        auto cur = eval(g);
        best_sum = max(best_sum, cur.first);
        best_min_diff = max(best_min_diff, cur.second);
        uint32_t wmask = (1u<<nw) - 1;
        for (int st = 0; st < steps; st++) {
            Digraph h = g;
            int op = rng() % 3;
            if (op == 0) {
                // rewire an in-arc of v in W
                int v = rng() % nw;
                vector<int> ins, nonins;
                for (int u = 0; u < nw; u++) if (u != v) {
                    if (h.has(u, v)) ins.push_back(u);
                    else nonins.push_back(u);
                }
                if (ins.empty() || nonins.empty()) continue;
                h.rem(ins[rng()%ins.size()], v);
                h.add(nonins[rng()%nonins.size()], v);
            } else if (op == 1) {
                // add or remove an in-arc of v in W (staying in 1..3)
                int v = rng() % nw;
                int dm = h.dm(v);
                if (rng() % 2 && dm < 3) {
                    vector<int> nonins;
                    for (int u = 0; u < nw; u++) if (u != v && !h.has(u, v)) nonins.push_back(u);
                    if (nonins.empty()) continue;
                    h.add(nonins[rng()%nonins.size()], v);
                } else if (dm > 1) {
                    vector<int> ins;
                    for (int u = 0; u < nw; u++) if (h.has(u, v)) ins.push_back(u);
                    h.rem(ins[rng()%ins.size()], v);
                } else continue;
            } else {
                // rewire a sink in-arc
                if (nz == 0) continue;
                int z = nw + (rng() % nz);
                if (mode == 0 || mode == 1) {
                    int oldp = __builtin_ctz(h.in[z]);
                    vector<int> elig;
                    for (int u = 0; u < nw; u++) {
                        if ((h.out[u] & ~wmask) != 0) continue; // b_max=1
                        if (mode == 0 && h.dm(u) > 2) continue;
                        elig.push_back(u);
                    }
                    if (elig.empty()) continue;
                    h.rem(oldp, z);
                    h.add(elig[rng()%elig.size()], z);
                } else {
                    vector<int> ins, nonins;
                    for (int u = 0; u < nw; u++) {
                        if (h.has(u, z)) ins.push_back(u);
                        else nonins.push_back(u);
                    }
                    h.rem(ins[rng()%ins.size()], z);
                    h.add(nonins[rng()%nonins.size()], z);
                }
            }
            bool valid = true;
            for (int v = 0; v < nw; v++) {
                if ((h.out[v] & wmask) == 0) { valid = false; break; }
                if (mode == 0 && (h.out[v] & ~wmask) != 0 && h.dm(v) > 2) { valid = false; break; }
            }
            if (!valid) continue;
            auto nxt = eval(h);
            double T = max(0.2, 3.0 * (1.0 - (double)st / steps));
            if (nxt.first >= cur.first || uniform_real_distribution<>(0,1)(rng) < exp((nxt.first - cur.first)/T)) {
                g = h; cur = nxt;
                best_sum = max(best_sum, cur.first);
                best_min_diff = max(best_min_diff, cur.second);
            }
        }
    }
    cout << "SA Delta-<=3 mode=" << mode << " nw=" << nw << " nz=" << nz
         << " max_sum=" << best_sum << " max_min(|S|-d+)=" << best_min_diff << "\n";
}

int main() {
    inspect_n6_q1_fail();
    for (int nw : {6, 8}) {
        sa_delta_in_3_sum(nw, nw/2, 0, 20, 3000, 100 + nw);
        sa_delta_in_3_sum(nw, nw,   0, 20, 3000, 200 + nw);
        sa_delta_in_3_sum(nw, nw,   1, 20, 3000, 300 + nw);
        sa_delta_in_3_sum(nw, 2*nw, 2, 20, 3000, 400 + nw);
    }
    return 0;
}
