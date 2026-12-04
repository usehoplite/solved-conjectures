#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    uint32_t nonadj(int v) const { return ((1u << n) - 1) & ~(out[v] | in[v] | (1u << v)); }
    bool has_indom() const {
        for (int w = 0; w < n; w++) for (int v = 0; v < n; v++)
            if ((out[w] & (1u << v)) && (in[w] & ~in[v]) == 0) return true;
        return false;
    }
    bool is_qk(uint32_t m) const {
        for (int u = 0; u < n; u++) if ((m & (1u << u)) && (out[u] & m)) return false;
        uint32_t d1 = m; for (int u = 0; u < n; u++) if (m & (1u << u)) d1 |= out[u];
        uint32_t d2 = d1; for (int u = 0; u < n; u++) if (d1 & (1u << u)) d2 |= out[u];
        return d2 == ((1u << n) - 1);
    }
    uint32_t nplus(uint32_t m) const {
        uint32_t r = m; for (int u = 0; u < n; u++) if (m & (1u << u)) r |= out[u]; return r;
    }
    vector<uint32_t> all_qks() const {
        vector<uint32_t> qks;
        for (int v = 0; v < n; v++) if (is_qk(1u << v)) qks.push_back(1u << v);
        for (int u = 0; u < n; u++) {
            uint32_t mu = nonadj(u);
            for (int v = u + 1; v < n; v++) if ((mu & (1u << v)) && is_qk((1u << u) | (1u << v)))
                qks.push_back((1u << u) | (1u << v));
        }
        return qks;
    }
    vector<uint32_t> f1m_alpha2() const {
        set<uint32_t> res;
        for (int v = 0; v < n; v++) {
            uint32_t mv = nonadj(v);
            if (mv == 0) { if (is_qk(1u << v)) res.insert(1u << v); }
            else {
                for (int u = 0; u < n; u++) if (mv & (1u << u)) {
                    uint32_t d1 = (1u << u) | (out[u] & mv);
                    uint32_t d2 = d1;
                    for (int x = 0; x < n; x++) if (d1 & (1u << x)) d2 |= (out[x] & mv);
                    if (d2 == mv && is_qk((1u << v) | (1u << u))) res.insert((1u << v) | (1u << u));
                }
            }
        }
        return vector<uint32_t>(res.begin(), res.end());
    }
};

bool has_handshaking(int n, const vector<uint32_t>& covs) {
    vector<vector<uint32_t>> cand(n);
    for (uint32_t c : covs) for (int v = 0; v < n; v++) if (c & (1u << v)) cand[v].push_back(c);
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
            for (int u = 0; u < v; u++) if (!(c & (1u << u)) && !(chosen[u] & (1u << v))) { ok = false; break; }
            if (ok) { chosen[v] = c; if (dfs(v + 1)) return true; }
        }
        return false;
    };
    return dfs(0);
}

int main() {
    mt19937 rng(202612);
    // 1. Complement = Petersen graph (10 verts, 3-regular triangle-free, non-bipartite!)
    vector<pair<int,int>> pet_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    vector<vector<int>> pet_non(10, vector<int>(10, 0));
    for (auto [u, v] : pet_edges) pet_non[u][v] = pet_non[v][u] = 1;
    int pet_tested = 0, pet_if = 0, pet_q_hs_fail = 0, pet_f1m_hs_fail = 0;
    for (int t = 0; t < 2000; t++) {
        Digraph D(10);
        for (int i = 0; i < 10; i++) for (int j = i + 1; j < 10; j++) if (!pet_non[i][j]) {
            if (rng() % 2) D.add(i, j); else D.add(j, i);
        }
        pet_tested++;
        bool indf = !D.has_indom();
        if (indf) pet_if++;
        auto qks = D.all_qks();
        auto f1m = D.f1m_alpha2();
        vector<uint32_t> qc, fc;
        for (uint32_t q : qks) qc.push_back(D.nplus(q));
        for (uint32_t q : f1m) fc.push_back(D.nplus(q));
        if (!has_handshaking(10, qc)) pet_q_hs_fail++;
        if (!has_handshaking(10, fc)) pet_f1m_hs_fail++;
    }
    cout << "Complement=Petersen (n=10): tested=" << pet_tested << " indom_free=" << pet_if
         << " Q_hs_fail=" << pet_q_hs_fail << " F1M_hs_fail=" << pet_f1m_hs_fail << "\n";

    // 2. Complement = blow-up of C_5 (10 verts: 5 pairs, non-edges between consecutive pairs)
    vector<vector<int>> c5b_non(10, vector<int>(10, 0));
    for (int b = 0; b < 5; b++) {
        int nb = (b + 1) % 5;
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++)
            c5b_non[2*b+i][2*nb+j] = c5b_non[2*nb+j][2*b+i] = 1;
    }
    int c5_tested = 0, c5_if = 0, c5_q_fail = 0, c5_f1m_fail = 0;
    for (int t = 0; t < 2000; t++) {
        Digraph D(10);
        for (int i = 0; i < 10; i++) for (int j = i + 1; j < 10; j++) if (!c5b_non[i][j]) {
            if (rng() % 2) D.add(i, j); else D.add(j, i);
        }
        c5_tested++;
        if (!D.has_indom()) c5_if++;
        auto qks = D.all_qks();
        auto f1m = D.f1m_alpha2();
        vector<uint32_t> qc, fc;
        for (uint32_t q : qks) qc.push_back(D.nplus(q));
        for (uint32_t q : f1m) fc.push_back(D.nplus(q));
        if (!has_handshaking(10, qc)) c5_q_fail++;
        if (!has_handshaking(10, fc)) c5_f1m_fail++;
    }
    cout << "Complement=C_5[E_2] (n=10): tested=" << c5_tested << " indom_free=" << c5_if
         << " Q_hs_fail=" << c5_q_fail << " F1M_hs_fail=" << c5_f1m_fail << "\n";

    // 3. Complement = Grotzsch graph (11 verts, triangle-free, chi(G_bar)=4!)
    vector<pair<int,int>> gr_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,1},{5,4},{6,0},{6,2},{7,1},{7,3},{8,2},{8,4},{9,3},{9,0},
        {10,5},{10,6},{10,7},{10,8},{10,9}
    };
    vector<vector<int>> gr_non(11, vector<int>(11, 0));
    for (auto [u, v] : gr_edges) gr_non[u][v] = gr_non[v][u] = 1;
    int gr_tested = 0, gr_if = 0, gr_q_fail = 0, gr_f1m_fail = 0;
    for (int t = 0; t < 2000; t++) {
        Digraph D(11);
        for (int i = 0; i < 11; i++) for (int j = i + 1; j < 11; j++) if (!gr_non[i][j]) {
            if (rng() % 2) D.add(i, j); else D.add(j, i);
        }
        gr_tested++;
        if (!D.has_indom()) gr_if++;
        auto qks = D.all_qks();
        auto f1m = D.f1m_alpha2();
        vector<uint32_t> qc, fc;
        for (uint32_t q : qks) qc.push_back(D.nplus(q));
        for (uint32_t q : f1m) fc.push_back(D.nplus(q));
        if (!has_handshaking(11, qc)) gr_q_fail++;
        if (!has_handshaking(11, fc)) gr_f1m_fail++;
    }
    cout << "Complement=Grotzsch (n=11): tested=" << gr_tested << " indom_free=" << gr_if
         << " Q_hs_fail=" << gr_q_fail << " F1M_hs_fail=" << gr_f1m_fail << "\n";
    return 0;
}
