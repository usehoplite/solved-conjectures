#include <bits/stdc++.h>
using namespace std;

struct QK {
    uint32_t q;
    uint32_t np; // Q u N+(Q)
};

vector<QK> find_qks(int n, const vector<uint32_t>& adj) {
    vector<uint32_t> undir(n, 0);
    for (int u = 0; u < n; u++) {
        undir[u] |= adj[u];
        uint32_t m = adj[u];
        while (m) {
            int v = __builtin_ctz(m);
            undir[v] |= (1u << u);
            m &= m - 1;
        }
    }
    uint32_t full = (1u << n) - 1;
    vector<QK> qks;
    function<void(int, uint32_t, uint32_t)> bt = [&](int i, uint32_t cur, uint32_t forb) {
        if (i == n) {
            if (!cur) return;
            uint32_t n1 = 0;
            uint32_t t = cur;
            while (t) {
                int u = __builtin_ctz(t);
                n1 |= adj[u];
                t &= t - 1;
            }
            uint32_t np = cur | n1;
            uint32_t n2 = 0;
            t = n1;
            while (t) {
                int u = __builtin_ctz(t);
                n2 |= adj[u];
                t &= t - 1;
            }
            if ((np | n2) == full) {
                qks.push_back({cur, np});
            }
            return;
        }
        bt(i + 1, cur, forb);
        if (!(forb & (1u << i))) {
            bt(i + 1, cur | (1u << i), forb | undir[i]);
        }
    };
    bt(0, 0, 0);
    return qks;
}

bool is_sc(int n, const vector<uint32_t>& adj) {
    uint32_t full = (1u << n) - 1;
    for (int s = 0; s < n; s++) {
        uint32_t vis = 1u << s, q = 1u << s;
        while (q) {
            int u = __builtin_ctz(q);
            q &= q - 1;
            uint32_t nxt = adj[u] & ~vis;
            vis |= nxt;
            q |= nxt;
        }
        if (vis != full) return false;
    }
    return true;
}

bool is_source_free(int n, const vector<uint32_t>& adj) {
    uint32_t hit = 0;
    for (int u = 0; u < n; u++) hit |= adj[u];
    return hit == ((1u << n) - 1);
}

// Fast MWU estimate for relaxed_hd(S, v, alpha=0.5):
// We want to check if there exists mu in Delta(QKs) such that:
//   for all u != v: 1 - Pr[u in Q] >= 0.5  AND  Pr[u in N+[Q]] >= 0.5
//   for v: 0.5 * Pr[v in Q] + Pr[v in N+(Q)] >= 0.5
// Equivalently, maximize t s.t. all 2(n-1)+1 constraints >= t!
// (If max t < 0.5, we found a counterexample to Single-Vertex Relaxed HDLottery!)
double mwu_relaxed_hd(int n, const vector<QK>& qks, int v_sub, int iters = 300) {
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    int C = 2 * n - 1;
    vector<double> w(C, 1.0 / C);
    vector<double> avg(C, 0.0);
    double eta = 0.25;
    for (int it = 0; it < iters; it++) {
        int best_q = 0;
        double best_score = -1e18;
        for (int qi = 0; qi < m; qi++) {
            uint32_t Q = qks[qi].q, NP = qks[qi].np;
            double sc = 0.0;
            int ci = 0;
            for (int u = 0; u < n; u++) {
                if (u == v_sub) continue;
                sc += w[ci++] * ((Q & (1u << u)) ? 0.0 : 1.0);
                sc += w[ci++] * ((NP & (1u << u)) ? 1.0 : 0.0);
            }
            double vval = (Q & (1u << v_sub)) ? 0.5 : ((NP & (1u << v_sub)) ? 1.0 : 0.0);
            sc += w[ci] * vval;
            if (sc > best_score) {
                best_score = sc;
                best_q = qi;
            }
        }
        uint32_t Q = qks[best_q].q, NP = qks[best_q].np;
        int ci = 0;
        double sumw = 0.0;
        for (int u = 0; u < n; u++) {
            if (u == v_sub) continue;
            double val1 = (Q & (1u << u)) ? 0.0 : 1.0;
            avg[ci] += val1;
            w[ci] *= exp(-eta * val1);
            sumw += w[ci++];
            double val2 = (NP & (1u << u)) ? 1.0 : 0.0;
            avg[ci] += val2;
            w[ci] *= exp(-eta * val2);
            sumw += w[ci++];
        }
        double vval = (Q & (1u << v_sub)) ? 0.5 : ((NP & (1u << v_sub)) ? 1.0 : 0.0);
        avg[ci] += vval;
        w[ci] *= exp(-eta * vval);
        sumw += w[ci];
        for (int c = 0; c < C; c++) w[c] /= sumw;
    }
    double mn = 1e9;
    for (int c = 0; c < C; c++) mn = min(mn, avg[c] / iters);
    return mn;
}

// Also check ALL-vertices relaxed HDLottery (no Pr[u in Q] <= 1/2 at all, just 0.5*Pr[u in Q] + Pr[u in N+(Q)] >= 0.5)!
double mwu_all_relaxed_hd(int n, const vector<QK>& qks, int iters = 300) {
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<double> w(n, 1.0 / n), avg(n, 0.0);
    double eta = 0.25;
    for (int it = 0; it < iters; it++) {
        int best_q = 0;
        double best_score = -1e18;
        for (int qi = 0; qi < m; qi++) {
            uint32_t Q = qks[qi].q, NP = qks[qi].np;
            double sc = 0.0;
            for (int u = 0; u < n; u++) {
                double val = (Q & (1u << u)) ? 0.5 : ((NP & (1u << u)) ? 1.0 : 0.0);
                sc += w[u] * val;
            }
            if (sc > best_score) { best_score = sc; best_q = qi; }
        }
        uint32_t Q = qks[best_q].q, NP = qks[best_q].np;
        double sumw = 0.0;
        for (int u = 0; u < n; u++) {
            double val = (Q & (1u << u)) ? 0.5 : ((NP & (1u << u)) ? 1.0 : 0.0);
            avg[u] += val;
            w[u] *= exp(-eta * val);
            sumw += w[u];
        }
        for (int u = 0; u < n; u++) w[u] /= sumw;
    }
    double mn = 1e9;
    for (int u = 0; u < n; u++) mn = min(mn, avg[u] / iters);
    return mn;
}

int main() {
    mt19937 rng(20261205);

    // PART 1: SA search for Single-Vertex Relaxed HDLottery < 0.5 (n = 5..10, oriented & digons)
    double global_min_single = 1.0;
    double global_min_all = 1.0;
    int total_checked = 0;
    for (int n : {5, 6, 7, 8, 9, 10}) {
        for (int restart = 0; restart < 150; restart++) {
            bool allow_digon = (restart % 3 == 0);
            vector<uint32_t> adj(n, 0);
            double p = 0.25 + 0.35 * (rng() % 100) / 100.0;
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (allow_digon) {
                        if ((rng() % 1000) < p * 1000) adj[i] |= (1u << j);
                        if ((rng() % 1000) < p * 1000) adj[j] |= (1u << i);
                    } else {
                        if ((rng() % 1000) < p * 1000) {
                            if (rng() & 1) adj[i] |= (1u << j);
                            else adj[j] |= (1u << i);
                        }
                    }
                }
            }
            if (!is_source_free(n, adj)) continue;
            auto qks = find_qks(n, adj);
            if (qks.empty() || qks.size() > 250) continue;
            total_checked++;
            double best_s = 1.0;
            int best_v = 0;
            for (int v = 0; v < n; v++) {
                double val = mwu_relaxed_hd(n, qks, v, 150);
                if (val < best_s) { best_s = val; best_v = v; }
            }
            double val_all = mwu_all_relaxed_hd(n, qks, 150);
            if (val_all < global_min_all) {
                global_min_all = val_all;
                if (val_all < 0.495) {
                    cout << "ALL_RELAXED_HD < 0.5! n=" << n << " val=" << val_all << " SC=" << is_sc(n, adj) << " adj:";
                    for (int u = 0; u < n; u++) cout << " " << adj[u];
                    cout << "\n";
                }
            }
            // Local SA descent on best_s
            for (int step = 0; step < 30; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                vector<uint32_t> nxt = adj;
                if (allow_digon) {
                    nxt[u] ^= (1u << v);
                } else {
                    int st = ((nxt[u] >> v) & 1) + 2 * ((nxt[v] >> u) & 1);
                    int nst = (st + 1 + (rng() % 2)) % 3;
                    nxt[u] &= ~(1u << v); nxt[v] &= ~(1u << u);
                    if (nst == 1) nxt[u] |= (1u << v);
                    else if (nst == 2) nxt[v] |= (1u << u);
                }
                if (!is_source_free(n, nxt)) continue;
                auto nqks = find_qks(n, nxt);
                if (nqks.empty() || nqks.size() > 250) continue;
                total_checked++;
                double ns = 1.0;
                int nv = 0;
                for (int vv = 0; vv < n; vv++) {
                    double val = mwu_relaxed_hd(n, nqks, vv, 150);
                    if (val < ns) { ns = val; nv = vv; }
                }
                if (ns <= best_s + 0.005) {
                    adj = nxt; qks = nqks; best_s = ns; best_v = nv;
                }
            }
            if (best_s < global_min_single) {
                global_min_single = best_s;
                double refined = mwu_relaxed_hd(n, qks, best_v, 1000);
                cout << "New min single_relaxed_hd=" << best_s << " (refined=" << refined << ") n=" << n
                     << " v=" << best_v << " SC=" << is_sc(n, adj) << " digon=" << allow_digon
                     << " #QKs=" << qks.size() << " adj:";
                for (int u = 0; u < n; u++) cout << " " << adj[u];
                cout << "\n";
            }
        }
    }
    cout << "Part 1 done. Checked " << total_checked << " digraphs. global_min_single=" << global_min_single
         << " global_min_all=" << global_min_all << "\n";

    // PART 2: Oriented SC Kernel-Bearing Strong P search (n = 7..14)
    int kb_checked = 0, kb_non_sp = 0;
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        for (int trial = 0; trial < 3000; trial++) {
            int k = 2 + (rng() % (n - 3)); // size of out-kernel K = {n-k .. n-1}
            int h = n - k;
            vector<uint32_t> adj(n, 0);
            // Random oriented arcs inside H = {0..h-1}
            double ph = 0.4 + 0.5 * (rng() % 100) / 100.0;
            for (int i = 0; i < h; i++) {
                for (int j = i + 1; j < h; j++) {
                    if ((rng() % 1000) < ph * 1000) {
                        if (rng() & 1) adj[i] |= (1u << j);
                        else adj[j] |= (1u << i);
                    }
                }
            }
            // Ensure every v in H has at least one in-arc from K (K is out-kernel)
            for (int v = 0; v < h; v++) {
                int kv = h + (rng() % k);
                adj[kv] |= (1u << v);
            }
            // Ensure every kv in K has at least one in-arc from H (oriented, so not from its out-neighbors)
            for (int kv = h; kv < n; kv++) {
                int tries = 0;
                while (tries < 20) {
                    int v = rng() % h;
                    if (!(adj[kv] & (1u << v))) {
                        adj[v] |= (1u << kv);
                        break;
                    }
                    tries++;
                }
            }
            // Optional extra oriented arcs between H and K
            double pb = 0.05 + 0.25 * (rng() % 100) / 100.0;
            for (int v = 0; v < h; v++) {
                for (int kv = h; kv < n; kv++) {
                    if ((adj[v] & (1u << kv)) || (adj[kv] & (1u << v))) continue;
                    if ((rng() % 1000) < pb * 1000) {
                        if (rng() & 1) adj[v] |= (1u << kv);
                        else adj[kv] |= (1u << v);
                    }
                }
            }
            if (!is_sc(n, adj)) continue;
            auto qks = find_qks(n, adj);
            if (qks.empty()) continue;
            kb_checked++;
            uint32_t full = (1u << n) - 1;
            bool sp = false;
            for (size_t i = 0; i < qks.size() && !sp; i++) {
                for (size_t j = i + 1; j < qks.size(); j++) {
                    if ((qks[i].q & qks[j].q) == 0 && (qks[i].np | qks[j].np) == full) {
                        sp = true;
                        break;
                    }
                }
            }
            if (!sp) {
                kb_non_sp++;
                cout << "FOUND ORIENTED SC KERNEL-BEARING NON-SP! n=" << n << " k=" << k << " #QKs=" << qks.size() << " adj:";
                for (int u = 0; u < n; u++) cout << " " << adj[u];
                cout << "\n";
                if (kb_non_sp >= 3) break;
            }
        }
        if (kb_non_sp >= 3) break;
    }
    cout << "Part 2 done. Checked " << kb_checked << " oriented SC kernel-bearing digraphs. non_sp=" << kb_non_sp << "\n";
    return 0;
}
