#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_source() const {
        for (int v = 0; v < n; v++) if (in[v] == 0) return true;
        return false;
    }
    bool has_indom() const {
        for (int w = 0; w < n; w++)
            for (int v = 0; v < n; v++) if (out[w] & (1u << v))
                if ((in[w] & ~in[v]) == 0) return true;
        return false;
    }
    uint32_t nplus_closed(uint32_t mask) const {
        uint32_t res = mask;
        for (int u = 0; u < n; u++) if (mask & (1u << u)) res |= out[u];
        return res;
    }
    uint32_t npp_closed(uint32_t mask) const {
        return nplus_closed(nplus_closed(mask));
    }
    bool is_qk(uint32_t mask) const {
        for (int u = 0; u < n; u++) if (mask & (1u << u)) if (out[u] & mask) return false;
        return npp_closed(mask) == ((1u << n) - 1);
    }
};

bool has_handshaking_assignment(int n, const vector<uint32_t>& covs) {
    vector<vector<uint32_t>> cand(n);
    for (uint32_t c : covs) {
        for (int v = 0; v < n; v++) if (c & (1u << v)) cand[v].push_back(c);
    }
    for (int v = 0; v < n; v++) {
        sort(cand[v].begin(), cand[v].end());
        cand[v].erase(unique(cand[v].begin(), cand[v].end()), cand[v].end());
        vector<uint32_t> maxc;
        for (uint32_t c : cand[v]) {
            bool sub = false;
            for (uint32_t d : cand[v]) if (d != c && (d & c) == c) { sub = true; break; }
            if (!sub) maxc.push_back(c);
        }
        cand[v] = maxc;
        if (cand[v].empty()) return false;
    }
    vector<uint32_t> chosen(n, 0);
    function<bool(int)> dfs = [&](int v) -> bool {
        if (v == n) return true;
        for (uint32_t c : cand[v]) {
            bool ok = true;
            for (int u = 0; u < v; u++) {
                bool vu = (c & (1u << u)) != 0;
                bool uv = (chosen[u] & (1u << v)) != 0;
                if (!vu && !uv) { ok = false; break; }
            }
            if (ok) {
                chosen[v] = c;
                if (dfs(v + 1)) return true;
            }
        }
        return false;
    };
    return dfs(0);
}

int main() {
    mt19937 rng(456);
    int case2 = 0, hs_all = 0, hs_spec = 0, fail_all = 0, fail_spec = 0;
    for (int trial = 0; trial < 300000; trial++) {
        int nA = 2 + rng() % 3;
        int nB = 2 + rng() % 3;
        int nT = 2 + rng() % 3;
        int n = nA + nB + nT;
        Digraph D(n);
        uint32_t B = ((1u << nB) - 1) << nA;
        uint32_t T = ((1u << nT) - 1) << (nA + nB);

        for (int a = 0; a < nA; a++)
            for (int b = nA; b < nA + nB; b++) {
                if (a == 0) { if (rng() % 2) D.add_arc(a, b); }
                else {
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(a, b);
                    else if (r == 1) D.add_arc(b, a);
                }
            }
        for (int i = nA + nB; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int r = rng() % 5;
                if (r < 2) D.add_arc(i, j);
                else if (r < 4) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
        for (int s = 0; s < nA + nB; s++)
            for (int t = nA + nB; t < n; t++) {
                int r = rng() % 4;
                if (r == 0) D.add_arc(s, t);
                else if (r == 1) D.add_arc(t, s);
            }
        if (D.has_source() || D.has_indom()) continue;
        uint32_t nppB = D.npp_closed(B);
        if ((nppB & T) != T) continue;
        if (nppB == ((1u << n) - 1)) continue;

        case2++;
        vector<uint32_t> all_covs, spec_covs;
        for (uint32_t m = 1; m < (1u << n); m++) {
            if (!D.is_qk(m)) continue;
            uint32_t c = D.nplus_closed(m);
            all_covs.push_back(c);
            uint32_t mt = m & T;
            if (mt == 0) spec_covs.push_back(c);
            else if (__builtin_popcount(mt) == 1) {
                int v = __builtin_ctz(mt);
                uint32_t mv = (((1u << n) - 1) & ~(D.out[v] | D.in[v] | (1u << v)));
                uint32_t ms = m & ~mt;
                if ((ms & mv) == ms && (D.nplus_closed(ms) & mv) == mv) spec_covs.push_back(c);
            }
        }
        bool ok_all = has_handshaking_assignment(n, all_covs);
        bool ok_spec = has_handshaking_assignment(n, spec_covs);
        if (ok_all) hs_all++; else fail_all++;
        if (ok_spec) hs_spec++; else fail_spec++;
        if (!ok_spec && fail_spec <= 3) {
            cout << "SPEC HANDSHAKING FAILED (ok_all=" << ok_all << ") nA=" << nA << " nB=" << nB << " nT=" << nT << ":\n";
            for (int i = 0; i < n; i++) {
                cout << "  " << i << (i < nA ? "(A)" : (i < nA+nB ? "(B)" : "(T)")) << " ->";
                for (int j = 0; j < n; j++) if (D.out[i] & (1u << j)) cout << " " << j;
                cout << "\n";
            }
        }
    }
    cout << "Case 2 tested: " << case2 << "\n";
    cout << "  all QKs handshaking: " << hs_all << " / " << case2 << " (fails=" << fail_all << ")\n";
    cout << "  spec QKs handshaking: " << hs_spec << " / " << case2 << " (fails=" << fail_spec << ")\n";
    return 0;
}
