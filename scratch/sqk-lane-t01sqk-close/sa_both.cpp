#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void rem(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool is_sf() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_is(uint32_t S) const {
        uint32_t x = S;
        while (x) {
            int u = __builtin_ctz(x);
            if (out[u] & S) return false;
            x &= x - 1;
        }
        return true;
    }
    uint32_t Nplus_closed(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) {
            int u = __builtin_ctz(x);
            res |= out[u];
            x &= x - 1;
        }
        return res;
    }
    bool is_qk(uint32_t Q, uint32_t mask) const {
        if ((Q & mask) != Q) return false;
        if (!is_is(Q)) return false;
        uint32_t d1 = Nplus_closed(Q) & mask;
        uint32_t d2 = Nplus_closed(d1) & mask;
        return d2 == mask;
    }
    bool is_t01_qk(uint32_t Q, int v, uint32_t mask) const {
        if (!is_qk(Q, mask)) return false;
        uint32_t d1 = Nplus_closed(Q) & mask;
        return (d1 >> v) & 1;
    }
    uint32_t find_t01_sqk(int v, uint32_t mask, uint32_t allowed_sub, int max_sz) const {
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((allowed_sub >> i) & 1) verts.push_back(i);
        int m = verts.size();
        uint32_t best = 0;
        function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden, int sz) {
            if (best) return;
            if (cur && is_t01_qk(cur, v, mask)) { best = cur; return; }
            if (sz == max_sz || idx == m) return;
            int u = verts[idx];
            if (!((forbidden >> u) & 1)) {
                dfs(idx + 1, cur | (1u << u), forbidden | out[u] | in[u] | (1u << u), sz + 1);
            }
            dfs(idx + 1, cur, forbidden, sz);
        };
        dfs(0, 0, 0, 0);
        return best;
    }
    uint32_t find_out_kernel(uint32_t mask) const {
        if (mask == 0) return 0;
        vector<int> verts;
        for (int i = 0; i < n; i++) if ((mask >> i) & 1) verts.push_back(i);
        int m = verts.size();
        uint32_t found = 0;
        bool has_found = false;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forbidden) {
            if (has_found) return;
            if ((Nplus_closed(cur) & mask) == mask) { found = cur; has_found = true; return; }
            if (idx == m) return;
            int u = verts[idx];
            if (!((forbidden >> u) & 1)) {
                dfs(idx + 1, cur | (1u << u), forbidden | out[u] | in[u] | (1u << u));
            }
            dfs(idx + 1, cur, forbidden);
        };
        dfs(0, 0, 0);
        return has_found ? found : (1u << 30);
    }
    uint32_t build_2kp_qk(uint32_t X1, uint32_t X2) const {
        uint32_t K1 = find_out_kernel(X1);
        if (K1 & (1u << 30)) return (1u << 30);
        uint32_t X2_rem = X2 & ~Nplus_closed(K1);
        uint32_t K2 = find_out_kernel(X2_rem);
        if (K2 & (1u << 30)) return (1u << 30);
        uint32_t K1p = K1 & ~Nplus_closed(K2);
        return K1p | K2;
    }
    uint32_t build_2kp_t01_qk(int v, uint32_t mask, uint32_t mA1, uint32_t mA2, bool swap_order=false) const {
        uint32_t Npv = Nplus_closed(1u << v);
        uint32_t U = mask & ~Npv;
        uint32_t Q0 = swap_order ? build_2kp_qk(U & mA2, U & mA1) : build_2kp_qk(U & mA1, U & mA2);
        return (Nplus_closed(Q0) & (1u << v)) ? Q0 : (Q0 | (1u << v));
    }
    // Min size of T01-QK in allowed_sub
    int min_t01_qk_size(int v, uint32_t mask, uint32_t allowed_sub) const {
        for (int s = 1; s <= __builtin_popcount(allowed_sub); s++) {
            if (find_t01_sqk(v, mask, allowed_sub, s)) return s;
        }
        return 999;
    }
};

mt19937 rng(777);

// Test 1: Generate MANY 2-KP digraphs where minimal T01-QK Q1 has |Q1| > m/2
// by explicitly building a 2-acyclic digraph with a large IS Q1 that is a minimal T01-QK!
void stress_2kp_complement() {
    cout << "=== ADVERSARIAL 2-KP COMPLEMENT STRESS TEST ===" << endl;
    int found_big = 0;
    int r_ok_cnt = 0, rv_ok_cnt = 0, both_2kp_fail_cnt = 0, total_t01_fail = 0;
    int r_fail_examples = 0, rv_fail_examples = 0;

    for (int trial = 0; trial < 100000; trial++) {
        int m = 5 + rng() % 7; // 5..11
        int k = m / 2 + 1; // size of big IS I
        Digraph G(m);
        // Partition into A1 (0..s1-1) and A2 (s1..m-1), both acyclic (i < j => arc i->j)
        int s1 = 1 + rng() % (m - 1);
        uint32_t mA1 = 0, mA2 = 0;
        for (int i = 0; i < s1; i++) mA1 |= (1u << i);
        for (int i = s1; i < m; i++) mA2 |= (1u << i);

        // Pick I of size k
        vector<int> perm(m); iota(perm.begin(), perm.end(), 0);
        shuffle(perm.begin(), perm.end(), rng);
        uint32_t I = 0;
        for (int i = 0; i < k; i++) I |= (1u << perm[i]);
        uint32_t R = ((1u << m) - 1) ^ I;

        // Add arcs: inside A1 only i->j (i<j), inside A2 only i->j (i<j), cross arcs arbitrary,
        // NO arcs inside I!
        double p_R = 0.3 + 0.5 * (rng() % 100) / 100.0;
        double p_RI = 0.2 + 0.4 * (rng() % 100) / 100.0;
        double p_IR = 0.2 + 0.5 * (rng() % 100) / 100.0;
        for (int u = 0; u < m; u++) {
            for (int w = 0; w < m; w++) {
                if (u == w) continue;
                bool uI = (I >> u) & 1, wI = (I >> w) & 1;
                if (uI && wI) continue;
                bool uA1 = (mA1 >> u) & 1, wA1 = (mA1 >> w) & 1;
                if (uA1 == wA1 && u > w) continue; // keep A1, A2 acyclic
                double p = (!uI && !wI) ? p_R : (uI ? p_IR : p_RI);
                if ((rng() % 1000) < p * 1000) G.add(u, w);
            }
        }
        if (!G.is_sf()) continue;
        uint32_t full = (1u << m) - 1;
        int v = perm[0]; // test v in I (hardest case!) or random v
        if (rng() % 3 == 0) v = perm[k]; // v in R
        if (!G.is_t01_qk(I, v, full)) continue;
        // Check inclusion-minimal T01-QK
        bool min_ok = true;
        for (int i = 0; i < m; i++) {
            if (((I >> i) & 1) && G.is_t01_qk(I ^ (1u << i), v, full)) { min_ok = false; break; }
        }
        if (!min_ok) continue;
        found_big++;

        uint32_t Rv = R | (1u << v);
        bool has_any = G.find_t01_sqk(v, full, full, m / 2) != 0;
        if (!has_any) total_t01_fail++;

        bool r_ok = G.find_t01_sqk(v, full, R, m / 2) != 0;
        bool rv_ok = G.find_t01_sqk(v, full, Rv, m / 2) != 0;
        if (r_ok) r_ok_cnt++;
        if (rv_ok) rv_ok_cnt++;
        if (!rv_ok && rv_fail_examples < 3) {
            rv_fail_examples++;
            cout << "Rv_FAIL! m=" << m << " k=" << k << " v=" << v
                 << " v_in_I=" << ((I >> v) & 1)
                 << " has_any=" << has_any
                 << " min_t01_all=" << G.min_t01_qk_size(v, full, full) << endl;
        }
        // Check 2kp construction on Rv
        uint32_t c1 = G.build_2kp_qk(Rv & mA1, Rv & mA2);
        uint32_t c2 = G.build_2kp_qk(Rv & mA2, Rv & mA1);
        uint32_t c3 = G.build_2kp_t01_qk(v, Rv, mA1, mA2, false);
        uint32_t c4 = G.build_2kp_t01_qk(v, Rv, mA1, mA2, true);
        bool ok2kp = (__builtin_popcount(c1) <= m/2 && G.is_t01_qk(c1, v, full)) ||
                     (__builtin_popcount(c2) <= m/2 && G.is_t01_qk(c2, v, full)) ||
                     (__builtin_popcount(c3) <= m/2 && G.is_t01_qk(c3, v, full)) ||
                     (__builtin_popcount(c4) <= m/2 && G.is_t01_qk(c4, v, full));
        if (!ok2kp) both_2kp_fail_cnt++;
    }
    cout << "found_big_min_T01_QK=" << found_big
         << " total_t01_fail=" << total_t01_fail
         << " R_has_t01sqk=" << r_ok_cnt
         << " Rv_has_t01sqk=" << rv_ok_cnt
         << " 4_2kp_constructions_fail=" << both_2kp_fail_cnt << endl;
}

// Test 2: General complete join H = L bowtie S (NOT even cograph!) with |S| <= (m-1)/2, S_all == empty
// Check if T01-SQK holds for ALL source-free joins where H[L] is a disjoint union of cographs,
// and specifically check if our 9-vertex obstruction can be extended to break ALL Q_S!
void test_join_all_QS() {
    cout << "\n=== TESTING ALL Q_S ON HEAVY JOINS (INCLUDING ADVERSARIAL) ===" << endl;
    int tested = 0, s_has_no_t01 = 0, all_qs_wstar_big = 0, any_fail = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int m = 6 + rng() % 6; // 6..11
        int szL = m / 2 + 1 + rng() % (m - m / 2 - 1);
        int szS = m - szL;
        if (szS <= 1) continue;
        Digraph G(m);
        uint32_t mL = 0, mS = 0;
        for (int i = 0; i < szL; i++) mL |= (1u << i);
        for (int i = szL; i < m; i++) mS |= (1u << i);
        // Make H[L] sparse (lots of isolated vertices + small arcs, so big IS in L!)
        int num_iso = szL / 2 + rng() % (szL - szL / 2);
        for (int i = num_iso; i < szL; i++)
            for (int j = i + 1; j < szL; j++)
                if (rng() % 3 == 0) G.add(i, j);
        // Random digraph on S (arbitrary, not even cograph!)
        for (int i = szL; i < m; i++)
            for (int j = szL; j < m; j++)
                if (i != j && rng() % 3 == 0) G.add(i, j);
        // Complete join L bowtie S
        for (int i = 0; i < szL; i++)
            for (int j = szL; j < m; j++) {
                int r = rng() % 3;
                if (r == 0) G.add(i, j);
                else if (r == 1) G.add(j, i);
                else { G.add(i, j); G.add(j, i); }
            }
        if (!G.is_sf()) continue;
        bool has_sall = false;
        for (int j = szL; j < m; j++) if ((G.in[j] & mL) == 0) has_sall = true;
        if (has_sall) continue;
        uint32_t full = (1u << m) - 1;
        for (int v = szL; v < m; v++) {
            tested++;
            if (!G.find_t01_sqk(v, full, full, m / 2)) any_fail++;
            if (G.find_t01_sqk(v, full, mS, m / 2)) continue;
            s_has_no_t01++;
            // Check ALL T01-QKs of H[S] for v: does at least one give a W* with min QK <= m/2?
            bool some_qs_good = false;
            for (uint32_t sub = 1; sub < (1u << szS); sub++) {
                uint32_t QS = sub << szL;
                if (!G.is_t01_qk(QS, v, mS)) continue;
                uint32_t Wstar = mL & ~G.Nplus_closed(G.Nplus_closed(QS) & mS);
                if (Wstar == 0) { some_qs_good = true; break; }
                // Check if H[Wstar] has QK of size <= m/2
                int min_qk = 999;
                // Quick check: find any QK of H[Wstar] of size <= m/2
                vector<int> wv;
                for (int i = 0; i < szL; i++) if ((Wstar >> i) & 1) wv.push_back(i);
                bool ok = false;
                function<void(int, uint32_t, uint32_t, int)> dfs = [&](int idx, uint32_t cur, uint32_t forb, int sz) {
                    if (ok) return;
                    if (cur && G.is_qk(cur, Wstar)) { ok = true; return; }
                    if (sz == m / 2 || idx == (int)wv.size()) return;
                    int u = wv[idx];
                    if (!((forb >> u) & 1)) dfs(idx+1, cur|(1u<<u), forb|G.out[u]|G.in[u]|(1u<<u), sz+1);
                    dfs(idx+1, cur, forb, sz);
                };
                dfs(0, 0, 0, 0);
                if (ok) { some_qs_good = true; break; }
            }
            if (!some_qs_good) all_qs_wstar_big++;
        }
    }
    cout << "tested=" << tested << " any_fail=" << any_fail
         << " s_has_no_t01=" << s_has_no_t01
         << " all_qs_wstar_big=" << all_qs_wstar_big << endl;
}

int main() {
    stress_2kp_complement();
    test_join_all_QS();
    return 0;
}
