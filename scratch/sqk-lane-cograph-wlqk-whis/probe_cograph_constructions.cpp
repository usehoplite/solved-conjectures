#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using i64 = long long;

struct Digraph {
    int n;
    vector<u32> out, in, und;
    vector<i64> w;
};

u32 closed_out(const Digraph &D, u32 S) {
    u32 C = S, x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; C |= D.out[u]; }
    return C;
}

bool is_is(const Digraph &D, u32 S) {
    u32 x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; if (D.und[u] & S) return false; }
    return true;
}

bool is_qk(const Digraph &D, u32 S) {
    if (!is_is(D, S)) return false;
    u32 C = closed_out(D, S);
    return closed_out(D, C) == ((1u << D.n) - 1u);
}

i64 weight_of(const Digraph &D, u32 mask) {
    i64 s = 0;
    while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += D.w[u]; }
    return s;
}

struct CotreeNode {
    bool is_join;
    vector<int> verts;
    vector<CotreeNode> ch;
};

mt19937_64 rng(2026);

void build_cograph_rec(int l, int r, bool want_join, vector<u32> &und, CotreeNode &node) {
    node.is_join = want_join;
    for (int i = l; i < r; ++i) node.verts.push_back(i);
    int len = r - l;
    if (len == 1) return;
    int k = 2;
    if (len >= 3 && (rng() % 3 == 0)) k = 2 + (rng() % min(4, len - 1));
    vector<int> cuts;
    cuts.push_back(l);
    vector<int> pts(len - 1);
    iota(pts.begin(), pts.end(), l + 1);
    shuffle(pts.begin(), pts.end(), rng);
    pts.resize(k - 1);
    sort(pts.begin(), pts.end());
    for (int p : pts) cuts.push_back(p);
    cuts.push_back(r);
    node.ch.resize(k);
    for (int i = 0; i < k; ++i) build_cograph_rec(cuts[i], cuts[i + 1], !want_join, und, node.ch[i]);
    if (want_join) {
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                for (int u : node.ch[i].verts)
                    for (int v : node.ch[j].verts) {
                        und[u] |= (1u << v);
                        und[v] |= (1u << u);
                    }
    }
}

Digraph gen_cograph_join(int n, bool allow_digons, CotreeNode &root) {
    Digraph D; D.n = n;
    D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
    root = CotreeNode{};
    build_cograph_rec(0, n, true, D.und, root);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.und[u] & (1u << v)) {
                int r = rng() % (allow_digons ? 5 : 2);
                if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
                else {
                    D.out[u] |= (1u << v); D.in[v] |= (1u << u);
                    D.out[v] |= (1u << u); D.in[u] |= (1u << v);
                }
            }
        }
    }
    int mode = rng() % 4;
    for (int u = 0; u < n; ++u) {
        if (mode == 0) D.w[u] = 1 + rng() % 100;
        else if (mode == 1) { int e = rng() % 4; D.w[u] = (e==0?1:(e==1?10:(e==2?100:1000))); }
        else if (mode == 2) D.w[u] = (rng() % 4 == 0 ? 0 : 1 + rng() % 50);
        else D.w[u] = 1 + rng() % 10;
    }
    return D;
}

void enum_is_rec(const Digraph &D, int idx, u32 cur, u32 avail, vector<u32> &res) {
    res.push_back(cur);
    for (int v = idx; v < D.n; ++v) {
        if (avail & (1u << v))
            enum_is_rec(D, v + 1, cur | (1u << v), avail & ~D.und[v] & ~((1u << (v + 1)) - 1u), res);
    }
}

Digraph induced(const Digraph &D, u32 mask, vector<int> &orig) {
    orig.clear();
    for (int u = 0; u < D.n; ++u) if (mask & (1u << u)) orig.push_back(u);
    int m = orig.size();
    Digraph H; H.n = m;
    H.out.assign(m, 0); H.in.assign(m, 0); H.und.assign(m, 0); H.w.assign(m, 0);
    for (int i = 0; i < m; ++i) {
        int u = orig[i]; H.w[i] = D.w[u];
        for (int j = 0; j < m; ++j) {
            int v = orig[j];
            if (D.out[u] & (1u << v)) { H.out[i] |= (1u << j); H.in[j] |= (1u << i); }
            if (D.und[u] & (1u << v)) H.und[i] |= (1u << j);
        }
    }
    return H;
}

int main() {
    // Check:
    // (1) If S* = argmax_{S in I(H)} (w(N^+[S]), |N^+[S]|) is NOT a QK, what does Z = V \ N^{++}[S*] look like?
    //     Is Z ALWAYS disjoint from S*'s part D_i? Or ALWAYS inside S*'s part D_i?
    // (2) If S is a Plain-WLQK of H[V \ N^{++}[S*]], is it a QK of H?
    // (3) Even better: Consider the 2-part join H = D_1 bowtie D_2 (root split into 2 parts).
    //     Does there ALWAYS exist Q in Q(D_1) U Q(D_2) whose Thm 2.2 lift (Q if Z=0 else Plain-WLQK(H[Z]))
    //     is a Plain-WLQK of H?
    // (4) Wait: what if we pick S* maximizing w(N^+[S]) ONLY OVER QKs of D_i (for each i), and lift via Thm 2.2?
    int tested = 0;
    int max_is_not_qk = 0;
    int max_is_Z_in_same_part = 0;
    int max_is_Z_outside_part = 0;
    int max_is_Z_both = 0;
    int cand4_fail = 0; // max-H-cov over union_i Q(D_i), lifted by Thm 2.2
    int cand5_fail = 0; // ANY Q_i in Q(D_i) (not necessarily Plain-WLQK of D_i!) lifted by Thm 2.2
    int printed = 0;

    for (int trial = 0; trial < 10000; ++trial) {
        int n = 5 + (trial % 7); // 5..11
        bool dig = (trial % 2 == 1);
        CotreeNode root;
        Digraph D = gen_cograph_join(n, dig, root);
        i64 totW = weight_of(D, (1u << n) - 1u);
        if (totW == 0) continue;
        tested++;

        vector<u32> all_is;
        enum_is_rec(D, 0, 0, (1u << n) - 1u, all_is);

        u32 best_is = 0;
        pair<i64, int> best_val = {-1, -1};
        for (u32 S : all_is) {
            if (S == 0) continue;
            u32 C = closed_out(D, S);
            pair<i64, int> val = {weight_of(D, C), __builtin_popcount(C)};
            if (val > best_val) { best_val = val; best_is = S; }
        }
        if (!is_qk(D, best_is)) {
            max_is_not_qk++;
            u32 C = closed_out(D, best_is);
            u32 Z = ((1u << n) - 1u) & ~closed_out(D, C);
            u32 pm = 0;
            for (auto &ch : root.ch) {
                u32 m = 0; for (int v : ch.verts) m |= (1u << v);
                if (best_is & m) { pm = m; break; }
            }
            bool in_same = (Z & pm) != 0;
            bool in_out = (Z & ~pm) != 0;
            if (in_same && in_out) max_is_Z_both++;
            else if (in_same) max_is_Z_in_same_part++;
            else if (in_out) max_is_Z_outside_part++;

            if (printed < 3) {
                printed++;
                cout << "\n[max_is_not_qk #" << printed << "] n=" << n << " dig=" << dig << " totW=" << totW << "\n";
                cout << "  parts:";
                for (auto &ch : root.ch) { cout << " {"; for (int v : ch.verts) cout << v << ","; cout << "}"; }
                cout << "\n  w:"; for (i64 x : D.w) cout << " " << x; cout << "\n";
                cout << "  best_is=" << bitset<12>(best_is) << " cov=" << best_val.first
                     << " C=" << bitset<12>(C) << " Z=" << bitset<12>(Z)
                     << " in_same=" << in_same << " in_out=" << in_out << "\n";
            }
        }

        // Test Cand 4 & 5: Over all parts D_i and all Q_i in Q(D_i), find Q_i maximizing (w(N^+_H[Q_i]), |N^+_H[Q_i]|)
        u32 best_qi_glob = 0, best_ci_glob = 0, best_pm = 0;
        pair<i64, int> best_qi_val = {-1, -1};
        bool any_thm22_works = false;
        for (auto &ch : root.ch) {
            u32 pm = 0; for (int v : ch.verts) pm |= (1u << v);
            vector<int> orig;
            Digraph Di = induced(D, pm, orig);
            vector<u32> is_di;
            enum_is_rec(Di, 0, 0, (1u << Di.n) - 1u, is_di);
            for (u32 q : is_di) {
                if (q == 0 || !is_qk(Di, q)) continue;
                u32 q_glob = 0, ci_glob = 0;
                u32 ci_loc = closed_out(Di, q);
                for (int j = 0; j < Di.n; ++j) {
                    if (q & (1u << j)) q_glob |= (1u << orig[j]);
                    if (ci_loc & (1u << j)) ci_glob |= (1u << orig[j]);
                }
                u32 C_glob = closed_out(D, q_glob);
                pair<i64, int> val = {weight_of(D, C_glob), __builtin_popcount(C_glob)};
                if (val > best_qi_val) {
                    best_qi_val = val; best_qi_glob = q_glob; best_ci_glob = ci_glob; best_pm = pm;
                }
                // Check if this q's Thm 2.2 lift gives Plain WLQK >= 1/2
                u32 zi = (((1u << n) - 1u) ^ pm) & ~closed_out(D, ci_glob);
                if (zi == 0) {
                    if (2 * val.first >= totW) any_thm22_works = true;
                } else {
                    if (2 * weight_of(D, ci_glob) + weight_of(D, zi) >= totW) any_thm22_works = true;
                }
            }
        }
        // Check Cand 4: Does best_qi_glob (max H-cov among Q(D_i)) ALWAYS have Z=0 or lift to >= totW/2?
        u32 zi = (((1u << n) - 1u) ^ best_pm) & ~closed_out(D, best_ci_glob);
        bool c4_ok = false;
        if (zi == 0) {
            if (2 * best_qi_val.first >= totW) c4_ok = true;
        } else {
            if (2 * weight_of(D, best_ci_glob) + weight_of(D, zi) >= totW) c4_ok = true;
            else {
                // check actual max Plain-WLQK of H[zi]
                vector<int> orig;
                Digraph Hz = induced(D, zi, orig);
                vector<u32> is_z;
                enum_is_rec(Hz, 0, 0, (1u << Hz.n) - 1u, is_z);
                for (u32 qz : is_z) {
                    if (qz == 0 || !is_qk(Hz, qz)) continue;
                    u32 qz_glob = 0;
                    for (int j = 0; j < Hz.n; ++j) if (qz & (1u << j)) qz_glob |= (1u << orig[j]);
                    if (2 * weight_of(D, closed_out(D, qz_glob)) >= totW) { c4_ok = true; break; }
                }
            }
        }
        if (!c4_ok) cand4_fail++;
        if (!any_thm22_works) cand5_fail++;
    }

    cout << "\ntested=" << tested << "\n";
    cout << "max_is_not_qk=" << max_is_not_qk << " (same_part=" << max_is_Z_in_same_part
         << ", out_part=" << max_is_Z_outside_part << ", both=" << max_is_Z_both << ")\n";
    cout << "cand4_fail (best_H_cov_Qi Thm22 lift)=" << cand4_fail << "\n";
    cout << "cand5_fail (any_Qi Thm22 LB)=" << cand5_fail << "\n";
    return 0;
}
