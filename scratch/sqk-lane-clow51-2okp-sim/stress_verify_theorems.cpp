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
};

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
}

bool is_qk(const Digraph& D, uint64_t Q) {
    for (uint64_t q = Q; q; q &= q - 1)
        if (D.out[__builtin_ctzll(q)] & Q) return false;
    uint64_t n1 = nplus(D, Q);
    uint64_t n2 = nplus(D, n1);
    uint64_t all = (1ULL << D.n) - 1ULL;
    return ((Q | n1 | n2) & all) == all;
}

// Exact strict Clow Conj 5.1 check: |N+(v) u N+(S(v))| >= |S(v)| + 1
pair<int, int> clow_eval(const Digraph& D, int v, uint64_t& S_out) {
    uint64_t Np = D.out[v];
    uint64_t Npc = Np | (1ULL << v);
    uint64_t R = ((1ULL << D.n) - 1ULL) & ~Npc;
    uint64_t S = 0;
    for (uint64_t rem = R; rem; rem &= rem - 1) {
        int u = __builtin_ctzll(rem);
        if ((D.in[u] & ~Npc) == 0) S |= (1ULL << u);
    }
    S_out = S;
    uint64_t E = Np | nplus(D, S);
    int s_sz = __builtin_popcountll(S);
    int e_sz = __builtin_popcountll(E);
    int dp = __builtin_popcountll(Np);
    return {s_sz - dp, e_sz - s_sz - 1}; // (Delta(v), strict_margin(v))
}

// Verify Target 1 Theorem (b_max=1, a(v)>=2, Delta*>=0):
// For EVERY v in B1, at least one of {v, x1, x2, y1, y2} passes strict Clow Conj 5.1!
void verify_target1_local_5v() {
    cout << "=== STRESS VERIFY TARGET 1: b_max=1, a>=2, Delta*>=0 local {v,x1,x2,y1,y2} theorem ===\n";
    mt19937_64 rng(424242);
    for (int digons = 0; digons <= 1; ++digons) {
        long long tested_graphs = 0, tested_delta_ge0 = 0, tested_v_in_B1 = 0, failures = 0;
        for (int nw : {4, 5, 6, 7, 8, 9, 10, 12}) {
            for (int nz = 1; nz <= nw; ++nz) {
                int n = nw + nz;
                if (n > 24) continue;
                int trials = (nw <= 8) ? 3000 : 1500;
                for (int tr = 0; tr < trials; ++tr) {
                    Digraph D(n);
                    uint64_t Wmask = (1ULL << nw) - 1ULL;
                    uint64_t Zmask = ((1ULL << n) - 1ULL) & ~Wmask;
                    vector<int> b(nw, 0), wp(nw);
                    iota(wp.begin(), wp.end(), 0);
                    shuffle(wp.begin(), wp.end(), rng);
                    int ptr = 0;
                    bool ok = true;
                    for (int z = nw; z < n; ++z) {
                        int k = (ptr + 1 < nw && rng() % 3 == 0) ? 2 : 1;
                        if (ptr + k > nw) k = nw - ptr;
                        if (k <= 0) { ok = false; break; }
                        for (int j = 0; j < k; ++j) { D.add_arc(wp[ptr], z); b[wp[ptr]]++; ptr++; }
                    }
                    if (!ok) continue;
                    for (int u = 0; u < nw; ++u) {
                        int max_a = 3 - b[u];
                        int ta = (max_a == 2) ? 2 : (2 + (rng() % 2));
                        vector<int> cand;
                        for (int v = 0; v < nw; ++v) if (v != u && (digons || !((D.out[v] >> u) & 1ULL))) cand.push_back(v);
                        if ((int)cand.size() < ta) { ok = false; break; }
                        shuffle(cand.begin(), cand.end(), rng);
                        for (int j = 0; j < ta; ++j) D.add_arc(u, cand[j]);
                    }
                    if (!ok) continue;
                    for (int u = 0; u < n; ++u) if (D.in[u] == 0) { ok = false; break; }
                    if (!ok) continue;
                    tested_graphs++;

                    vector<int> delta(nw), margin(nw);
                    vector<uint64_t> Sv(nw);
                    int dstar = 1e9;
                    for (int u = 0; u < nw; ++u) {
                        auto [du, mu] = clow_eval(D, u, Sv[u]);
                        delta[u] = du; margin[u] = mu;
                        dstar = min(dstar, du);
                    }
                    if (dstar < 0) continue;
                    tested_delta_ge0++;

                    for (int v = 0; v < nw; ++v) {
                        if (b[v] != 1) continue;
                        tested_v_in_B1++;
                        bool local_pass = (margin[v] >= 0);
                        uint64_t xmask = D.out[v] & Wmask;
                        for (uint64_t it = xmask; it && !local_pass; it &= it - 1) {
                            int x = __builtin_ctzll(it);
                            if (margin[x] >= 0) { local_pass = true; break; }
                            uint64_t ymask = (D.out[x] & ~Sv[v]) & Wmask;
                            for (uint64_t iy = ymask; iy && !local_pass; iy &= iy - 1) {
                                int y = __builtin_ctzll(iy);
                                if (margin[y] >= 0) { local_pass = true; break; }
                            }
                        }
                        if (!local_pass) failures++;
                    }
                }
            }
        }
        cout << "digons=" << digons << ": valid=" << tested_graphs
             << " Delta*>=0=" << tested_delta_ge0
             << " B1_vertices_checked=" << tested_v_in_B1
             << " local_5v_failures=" << failures << "\n";
    }
}

// Out-kernel for any induced subgraph of an acyclic digraph (topo order 0..n-1)
uint64_t ok_acyc(const Digraph& D, uint64_t mask) {
    uint64_t K = 0, dom = 0;
    for (int u = 0; u < D.n; ++u) {
        if (!((mask >> u) & 1ULL)) continue;
        if (!((dom >> u) & 1ULL)) {
            K |= (1ULL << u);
            dom |= (1ULL << u) | (D.out[u] & mask);
        }
    }
    return K;
}

// Out-kernel for any induced subgraph of a bipartite digraph with bipartition (L, R)
// Richardson's 3-line constructive algorithm for bipartite digraphs:
// Wait: even simpler, any bipartite digraph has NO odd cycles; how to compute an out-kernel of a bipartite digraph?
// Standard Richardson / Gale-Shapley / sink-peeling? Actually for a bipartite digraph D[L u R],
// let's compute an out-kernel by exact backtracking (n <= 14 is instant!) OR exact Richardson!
// Wait: in a bipartite digraph D[L u R], take L and R:
// Actually for general bipartite digraphs, an out-kernel is a kernel of the reversed digraph;
// for small mask (|mask| <= 12), backtracking on independent sets is 100% exact and takes microseconds.
bool find_ok_bt(const Digraph& D, const vector<int>& verts, int idx, uint64_t cur, uint64_t blocked, uint64_t mask, uint64_t& res) {
    if (idx == (int)verts.size()) {
        if (((cur | nplus(D, cur)) & mask) == mask) { res = cur; return true; }
        return false;
    }
    int u = verts[idx];
    if (!((blocked >> u) & 1ULL)) {
        if (find_ok_bt(D, verts, idx + 1, cur | (1ULL << u), blocked | D.out[u] | D.in[u] | (1ULL << u), mask, res))
            return true;
    }
    return find_ok_bt(D, verts, idx + 1, cur, blocked, mask, res);
}

uint64_t ok_general(const Digraph& D, uint64_t mask, bool is_acyc) {
    if (is_acyc) return ok_acyc(D, mask);
    vector<int> verts;
    for (uint64_t m = mask; m; m &= m - 1) verts.push_back(__builtin_ctzll(m));
    uint64_t res = 0;
    bool ok = find_ok_bt(D, verts, 0, 0, 0, mask, res);
    assert(ok);
    return res;
}

// Out-kernel of D[H] where H <= tA1 = A1 u X (with no arcs from A1 to X)
uint64_t ok_shifted(const Digraph& D, uint64_t H, uint64_t A1, uint64_t X, bool is_acyc) {
    uint64_t KX = ok_general(D, H & X, is_acyc);
    uint64_t K1 = ok_general(D, (H & A1) & ~nplus(D, KX), is_acyc);
    return KX | K1;
}

void verify_target2_constructive() {
    cout << "\n=== STRESS VERIFY TARGET 2: Exact 12-line 2-OKP 2-Disjoint-QK N+-Cover Algorithm ===\n";
    mt19937_64 rng(987654);
    for (int type = 0; type <= 1; ++type) { // 0 = 2-acyclic, 1 = 2-bipartite (4-colorable)
        for (int digons = 0; digons <= 1; ++digons) {
            long long tested = 0, failures = 0, sink_sqk_failures = 0;
            vector<int> ns = (type == 0) ? vector<int>{5, 6, 7, 8, 9, 10, 12, 16, 20} : vector<int>{5, 6, 7, 8, 9, 10, 12};
            for (int n : ns) {
                int trials = (type == 0) ? 4000 : 1500;
                for (int tr = 0; tr < trials; ++tr) {
                    int n1 = 1 + (rng() % (n - 1));
                    int a1a = n1 / 2, a2a = (n - n1) / 2;
                    Digraph D(n);
                    int p = 20 + (rng() % 65);
                    auto valid = [&](int u, int v) -> bool {
                        if (u == v) return false;
                        bool u1 = u < n1, v1 = v < n1;
                        if (u1 != v1) return true;
                        if (type == 0) return u < v;
                        if (u1) return (u < a1a) != (v < a1a);
                        return (u < n1 + a2a) != (v < n1 + a2a);
                    };
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v) {
                            bool uv = valid(u, v), vu = valid(v, u);
                            if (digons) {
                                if (uv && (int)(rng() % 100) < p) D.add_arc(u, v);
                                if (vu && (int)(rng() % 100) < p) D.add_arc(v, u);
                            } else {
                                if (uv && vu) {
                                    int x = rng() % 100;
                                    if (x < p / 2) D.add_arc(u, v);
                                    else if (x < p) D.add_arc(v, u);
                                } else if (uv && (int)(rng() % 100) < p) D.add_arc(u, v);
                                else if (vu && (int)(rng() % 100) < p) D.add_arc(v, u);
                            }
                        }
                    bool sf = true;
                    for (int u = 0; u < n; ++u) if (D.in[u] == 0) { sf = false; break; }
                    if (!sf) continue;
                    tested++;

                    uint64_t all = (1ULL << n) - 1ULL;
                    uint64_t A1 = (1ULL << n1) - 1ULL;
                    uint64_t A2 = all & ~A1;

                    // Exact 12-line algorithm:
                    uint64_t X = A2 & ~nplus(D, A1);
                    uint64_t tA1 = A1 | X;
                    uint64_t tA2 = A2 & ~X;

                    uint64_t U = tA1 & ~nplus(D, tA2);
                    uint64_t KU = ok_shifted(D, U, A1, X, type == 0);
                    uint64_t Wp = tA2 & ~nplus(D, KU);
                    uint64_t KWp = ok_general(D, Wp, type == 0);
                    uint64_t Q1 = KU | KWp;

                    uint64_t B1 = tA1 & ~KU;
                    uint64_t Y = tA2 & ~KWp;
                    uint64_t Y0 = Y & ~nplus(D, B1);
                    uint64_t KY0 = ok_general(D, Y0, type == 0);
                    uint64_t B1p = B1 & ~nplus(D, KY0);
                    uint64_t KB1p = ok_shifted(D, B1p, A1, X, type == 0);
                    uint64_t Q2 = KY0 | KB1p;

                    uint64_t cov1 = Q1 | nplus(D, Q1);
                    uint64_t cov2 = Q2 | nplus(D, Q2);
                    if (!is_qk(D, Q1) || !is_qk(D, Q2) || (Q1 & Q2) != 0 || (cov1 | cov2) != all) {
                        failures++;
                    }

                    // Also verify Arbitrary-Sink Integral SQK by attaching random sinks!
                    int nz = 1 + (rng() % (n + 1));
                    int sz1 = __builtin_popcountll(Q1), sz2 = __builtin_popcountll(Q2);
                    for (int z = 0; z < nz; ++z) {
                        uint64_t in_z = 0;
                        int deg = 1 + (rng() % min(4, n));
                        for (int j = 0; j < deg; ++j) in_z |= (1ULL << (rng() % n));
                        if ((in_z & cov1) == 0) sz1++;
                        if ((in_z & cov2) == 0) sz2++;
                    }
                    if (min(sz1, sz2) > (n + nz) / 2) sink_sqk_failures++;
                }
            }
            cout << "type=" << (type == 0 ? "2-acyc" : "2-bip") << " digons=" << digons
                 << ": tested=" << tested << " failures=" << failures
                 << " arb_sink_sqk_failures=" << sink_sqk_failures << "\n";
        }
    }
}

int main() {
    verify_target1_local_5v();
    verify_target2_constructive();
    return 0;
}
