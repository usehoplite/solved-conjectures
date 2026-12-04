#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    bool is_oriented() const {
        for (int u = 0; u < n; ++u)
            if (out[u] & in[u]) return false;
        return true;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            uint32_t q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= (q - 1);
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
};

// Chvatal-Lovasz QK for a given permutation perm
uint32_t cl_qk(const Digraph& D, const vector<int>& perm) {
    int n = D.n;
    uint32_t rem = (1u << n) - 1u;
    vector<int> chosen;
    chosen.reserve(n);
    for (int v : perm) {
        if ((rem >> v) & 1u) {
            chosen.push_back(v);
            rem &= ~((1u << v) | D.out[v]);
        }
    }
    uint32_t Q = 0;
    for (int i = (int)chosen.size() - 1; i >= 0; --i) {
        int v = chosen[i];
        if ((D.in[v] & Q) == 0) {
            Q |= (1u << v);
        }
    }
    return Q;
}

struct ROCLStats {
    double max_inc;
    double min_cov;
    double avg_size_ratio;
    double min_sim; // min_v (Pr[v in N+[Q]] - Pr[v in Q])
    int argmax_inc;
    int argmin_cov;
};

ROCLStats eval_rocl_exact(const Digraph& D) {
    int n = D.n;
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    vector<long long> inc(n, 0), cov(n, 0);
    long long total = 0;
    long long sum_sz = 0;
    do {
        uint32_t Q = cl_qk(D, perm);
        uint32_t Np = Q;
        uint32_t m = Q;
        while (m) {
            int u = __builtin_ctz(m);
            m &= (m - 1);
            Np |= D.out[u];
        }
        for (int v = 0; v < n; ++v) {
            if ((Q >> v) & 1u) inc[v]++;
            if ((Np >> v) & 1u) cov[v]++;
        }
        sum_sz += __builtin_popcount(Q);
        total++;
    } while (next_permutation(perm.begin(), perm.end()));

    ROCLStats st{0.0, 1.0, (double)sum_sz / (total * n), 1.0, -1, -1};
    for (int v = 0; v < n; ++v) {
        double p_inc = (double)inc[v] / total;
        double p_cov = (double)cov[v] / total;
        if (p_inc > st.max_inc) { st.max_inc = p_inc; st.argmax_inc = v; }
        if (p_cov < st.min_cov) { st.min_cov = p_cov; st.argmin_cov = v; }
        if (p_cov - p_inc < st.min_sim) st.min_sim = p_cov - p_inc;
    }
    return st;
}

ROCLStats eval_rocl_mc(const Digraph& D, int samples, mt19937& rng) {
    int n = D.n;
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    vector<long long> inc(n, 0), cov(n, 0);
    long long sum_sz = 0;
    for (int s = 0; s < samples; ++s) {
        shuffle(perm.begin(), perm.end(), rng);
        uint32_t Q = cl_qk(D, perm);
        uint32_t Np = Q;
        uint32_t m = Q;
        while (m) {
            int u = __builtin_ctz(m);
            m &= (m - 1);
            Np |= D.out[u];
        }
        for (int v = 0; v < n; ++v) {
            if ((Q >> v) & 1u) inc[v]++;
            if ((Np >> v) & 1u) cov[v]++;
        }
        sum_sz += __builtin_popcount(Q);
    }
    ROCLStats st{0.0, 1.0, (double)sum_sz / ((double)samples * n), 1.0, -1, -1};
    for (int v = 0; v < n; ++v) {
        double p_inc = (double)inc[v] / samples;
        double p_cov = (double)cov[v] / samples;
        if (p_inc > st.max_inc) { st.max_inc = p_inc; st.argmax_inc = v; }
        if (p_cov < st.min_cov) { st.min_cov = p_cov; st.argmin_cov = v; }
        if (p_cov - p_inc < st.min_sim) st.min_sim = p_cov - p_inc;
    }
    return st;
}

Digraph make_cycle(int n) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

Digraph make_paley7() {
    Digraph D(7);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, (i + 1) % 7);
        D.add_arc(i, (i + 2) % 7);
        D.add_arc(i, (i + 4) % 7);
    }
    return D;
}

Digraph make_t5() {
    Digraph D(5);
    for (int i = 0; i < 5; ++i) {
        D.add_arc(i, (i + 1) % 5);
        D.add_arc(i, (i + 2) % 5);
    }
    return D;
}

void print_arcs(const Digraph& D) {
    cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n";
}

int main() {
    cout << fixed << setprecision(6);
    cout << "=== 1. Exact Uniform RO-CL on Named Oriented SC Digraphs ===\n";
    vector<pair<string, Digraph>> named = {
        {"C3", make_cycle(3)},
        {"C4", make_cycle(4)},
        {"C5", make_cycle(5)},
        {"C6", make_cycle(6)},
        {"T5", make_t5()},
        {"P7", make_paley7()},
    };
    for (auto& [name, D] : named) {
        auto st = eval_rocl_exact(D);
        cout << name << ": max_inc=" << st.max_inc << " min_cov=" << st.min_cov
             << " avg_sz/n=" << st.avg_size_ratio << " min_sim=" << st.min_sim << "\n";
    }

    cout << "\n=== 2. Search for Smallest Oriented SC Witness where Uniform RO-CL Fails ===\n";
    mt19937 rng(42);
    for (int n = 4; n <= 7; ++n) {
        int trials = (n <= 6) ? 2000 : 400;
        bool found_inc = false, found_cov = false, found_sim = false, found_fsqk = false;
        Digraph w_inc, w_cov, w_sim, w_fsqk;
        ROCLStats s_inc, s_cov, s_sim, s_fsqk;

        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            double p = 0.25 + 0.55 * (t % 10) / 9.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
            }
            if (!D.is_sc()) continue;
            auto st = eval_rocl_exact(D);
            if (st.max_inc > 0.5 + 1e-9 && (!found_inc || st.max_inc > s_inc.max_inc)) {
                found_inc = true; w_inc = D; s_inc = st;
            }
            if (st.min_cov < 0.5 - 1e-9 && (!found_cov || st.min_cov < s_cov.min_cov)) {
                found_cov = true; w_cov = D; s_cov = st;
            }
            if (st.min_sim < -1e-9 && (!found_sim || st.min_sim < s_sim.min_sim)) {
                found_sim = true; w_sim = D; s_sim = st;
            }
            if (st.avg_size_ratio > 0.5 + 1e-9 && (!found_fsqk || st.avg_size_ratio > s_fsqk.avg_size_ratio)) {
                found_fsqk = true; w_fsqk = D; s_fsqk = st;
            }
        }
        cout << "n=" << n << ": inc>0.5=" << found_inc
             << (found_inc ? " (" + to_string(s_inc.max_inc) + ")" : "")
             << " cov<0.5=" << found_cov
             << (found_cov ? " (" + to_string(s_cov.min_cov) + ")" : "")
             << " sim<0=" << found_sim
             << (found_sim ? " (" + to_string(s_sim.min_sim) + ")" : "")
             << " avg>0.5=" << found_fsqk << "\n";
        if (found_inc && n <= 5) { cout << "  w_inc: "; print_arcs(w_inc); }
        if (found_cov && n <= 5) { cout << "  w_cov: "; print_arcs(w_cov); }
        if (found_sim && n <= 6) { cout << "  w_sim: "; print_arcs(w_sim); }
    }

    cout << "\n=== 3. Monte Carlo RO-CL on Random Oriented SC Digraphs (n=8..12) ===\n";
    for (int n = 8; n <= 12; ++n) {
        double worst_inc = 0, worst_cov = 1, worst_sim = 1, worst_avg = 0;
        for (int t = 0; t < 200; ++t) {
            Digraph D(n);
            double p = 0.25 + 0.6 * (t % 10) / 9.0;
            uniform_real_distribution<double> U(0.0, 1.0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
            if (!D.is_sc()) continue;
            auto st = eval_rocl_mc(D, 3000, rng);
            worst_inc = max(worst_inc, st.max_inc);
            worst_cov = min(worst_cov, st.min_cov);
            worst_sim = min(worst_sim, st.min_sim);
            worst_avg = max(worst_avg, st.avg_size_ratio);
        }
        cout << "n=" << n << ": worst_inc=" << worst_inc << " worst_cov=" << worst_cov
             << " worst_sim=" << worst_sim << " worst_avg=" << worst_avg << "\n";
    }
    return 0;
}
