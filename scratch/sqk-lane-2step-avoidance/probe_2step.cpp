#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[32];
    uint32_t in[32];
    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    uint32_t nplus_closed(uint32_t S) const {
        uint32_t res = S;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            res |= out[u];
            tmp &= tmp - 1;
        }
        return res;
    }
    uint32_t npp_closed(uint32_t S) const {
        return nplus_closed(nplus_closed(S));
    }
};

uint32_t npp_induced(const Digraph& D, uint32_t mask, uint32_t S) {
    uint32_t d1 = S;
    uint32_t tmp = S;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        d1 |= (D.out[u] & mask);
        tmp &= tmp - 1;
    }
    uint32_t d2 = d1;
    tmp = d1;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        d2 |= (D.out[u] & mask);
        tmp &= tmp - 1;
    }
    return d2;
}

void get_qks_induced(const Digraph& D, uint32_t mask, vector<uint32_t>& qks) {
    qks.clear();
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & mask;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (npp_induced(D, mask, cur) == mask) {
            qks.push_back(cur);
        }
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, mask);
}

// Check if there exists F in Q(D) with (F & E) == 0
bool exists_qk_avoiding(const Digraph& D, uint32_t E, uint32_t* witness = nullptr) {
    uint32_t all = (1u << D.n) - 1;
    uint32_t adj[32];
    for (int i = 0; i < D.n; ++i) adj[i] = (D.out[i] | D.in[i]) & all;
    bool found = false;
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if (found) return;
        if (D.npp_closed(cur) == all) {
            found = true;
            if (witness) *witness = cur;
            return;
        }
        if (D.npp_closed(cur | avail) != all) return;
        while (avail && !found) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            self(self, cur | (1u << v), avail & ~adj[v]);
        }
    };
    dfs(dfs, 0, all & ~E);
    return found;
}

void test_back_arc_lifting() {
    cout << "=== TEST 1: Back-Arc Lifting (Target 2a) ===" << endl;
    mt19937 rng(42);
    int fails_sf = 0, fails_gen = 0;
    int total_checks_sf = 0, total_checks_gen = 0;

    for (int n = 5; n <= 11; ++n) {
        int trials = (n <= 8 ? 3000 : (n <= 10 ? 1500 : 600));
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            int mode = t % 4;
            int qsize = 2 + (rng() % (n - 2));
            if (qsize > n - 2) qsize = n - 2;
            uint32_t Q = (1u << qsize) - 1;
            uint32_t U = ((1u << n) - 1) ^ Q;

            double p_u = (mode == 1 ? 0.35 : (mode == 3 ? 1.0 : 0.6));
            for (int i = qsize; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (mode == 2) {
                        if (uniform_real_distribution<>(0,1)(rng) < 0.4) D.add_arc(i, j);
                        if (uniform_real_distribution<>(0,1)(rng) < 0.4) D.add_arc(j, i);
                    } else {
                        if (uniform_real_distribution<>(0,1)(rng) < p_u) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                }
            }
            double p_uq = (mode == 1 ? 0.3 : 0.5);
            double p_qu = (mode == 1 ? 0.3 : 0.6);
            for (int u = qsize; u < n; ++u) {
                for (int q = 0; q < qsize; ++q) {
                    if (mode == 2) {
                        if (uniform_real_distribution<>(0,1)(rng) < p_uq) D.add_arc(u, q);
                        if (uniform_real_distribution<>(0,1)(rng) < p_qu) D.add_arc(q, u);
                    } else {
                        double r = uniform_real_distribution<>(0,1)(rng);
                        if (r < p_uq * 0.6) D.add_arc(u, q);
                        else if (r < p_uq * 0.6 + p_qu * 0.6) D.add_arc(q, u);
                    }
                }
            }

            bool sf = D.is_source_free();
            vector<uint32_t> qks_u;
            get_qks_induced(D, U, qks_u);
            for (uint32_t S : qks_u) {
                uint32_t E = Q & D.npp_closed(S);
                if (E == 0) continue;
                if (sf) total_checks_sf++;
                total_checks_gen++;
                if (!exists_qk_avoiding(D, E)) {
                    if (sf) fails_sf++;
                    fails_gen++;
                    if (fails_gen <= 5 || (sf && fails_sf <= 5)) {
                        cout << "COUNTEREXAMPLE FOUND! n=" << n << " sf=" << sf
                             << " |Q|=" << qsize << " S=" << S << " E=" << E << endl;
                        cout << "  Arcs: ";
                        for (int i = 0; i < n; ++i)
                            for (int j = 0; j < n; ++j)
                                if (D.has_arc(i, j)) cout << i << "->" << j << " ";
                        cout << endl;
                    }
                }
            }
        }
    }
    cout << "Random Back-Arc Lifting: sf_checks=" << total_checks_sf << " sf_fails=" << fails_sf
         << " | gen_checks=" << total_checks_gen << " gen_fails=" << fails_gen << endl;
}

void test_subset_lifting() {
    cout << "\n=== TEST 2: Subset U (with external R) 2-Step Avoidance ===" << endl;
    mt19937 rng(123);
    int fails_sf = 0, total_sf = 0;
    for (int n = 6; n <= 10; ++n) {
        for (int t = 0; t < 1500; ++t) {
            Digraph D(n);
            int qsize = 2 + (rng() % (n - 3));
            int usize = 2 + (rng() % (n - qsize - 1));
            uint32_t Q = (1u << qsize) - 1;
            uint32_t U = ((1u << usize) - 1) << qsize;
            bool digons = (t % 3 == 0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (i < qsize && j < qsize) continue;
                    if (digons) {
                        if (rng() % 3 == 0) D.add_arc(i, j);
                        if (rng() % 3 == 0) D.add_arc(j, i);
                    } else {
                        int r = rng() % 3;
                        if (r == 0) D.add_arc(i, j);
                        else if (r == 1) D.add_arc(j, i);
                    }
                }
            }
            if (!D.is_source_free()) continue;
            vector<uint32_t> qks_u;
            get_qks_induced(D, U, qks_u);
            for (uint32_t S : qks_u) {
                uint32_t n1u = S;
                uint32_t tmp = S;
                while (tmp) {
                    int u = __builtin_ctz(tmp);
                    n1u |= (D.out[u] & U);
                    tmp &= tmp - 1;
                }
                uint32_t E = Q & D.nplus_closed(n1u);
                if (E == 0) continue;
                total_sf++;
                if (!exists_qk_avoiding(D, E)) {
                    fails_sf++;
                    if (fails_sf <= 3) {
                        cout << "SUBSET LIFTING FAIL! n=" << n << " |Q|=" << qsize << " |U|=" << usize
                             << " S=" << S << " E=" << E << endl;
                        cout << "  Arcs: ";
                        for (int i = 0; i < n; ++i)
                            for (int j = 0; j < n; ++j)
                                if (D.has_arc(i, j)) cout << i << "->" << j << " ";
                        cout << endl;
                    }
                }
            }
        }
    }
    cout << "Subset U 2-Step Avoidance: sf_checks=" << total_sf << " sf_fails=" << fails_sf << endl;
}

void test_paley7_with_backarcs() {
    cout << "\n=== TEST 3: Paley_7 + Q (bijection) + back-arcs ===" << endl;
    mt19937 rng(777);
    auto make_paley7_base = []() {
        Digraph D(14);
        for (int i = 0; i < 7; ++i) {
            D.add_arc(7 + i, i);
            for (int d : {1, 2, 4}) {
                D.add_arc(7 + i, 7 + (i + d) % 7);
            }
        }
        return D;
    };
    int king_fails = 0, total_king_checks = 0;
    for (int t = 0; t < 2000; ++t) {
        Digraph D = make_paley7_base();
        double p = (t % 4 == 0 ? 0.2 : (t % 4 == 1 ? 0.5 : (t % 4 == 2 ? 0.8 : 0.95)));
        for (int q = 0; q < 7; ++q) {
            for (int u = 0; u < 7; ++u) {
                if (u == q && (t % 2 == 0)) continue;
                if (uniform_real_distribution<>(0, 1)(rng) < p) {
                    D.add_arc(q, 7 + u);
                }
            }
        }
        for (int u = 0; u < 7; ++u) {
            uint32_t E = (1u << u) | (1u << ((u+1)%7)) | (1u << ((u+2)%7)) | (1u << ((u+4)%7));
            total_king_checks++;
            if (!exists_qk_avoiding(D, E)) {
                king_fails++;
                if (king_fails <= 3) {
                    cout << "PALEY7 KING AVOIDANCE FAIL! trial=" << t << " u=" << u << " E=" << E << endl;
                }
            }
        }
    }
    cout << "Paley_7 + back-arcs king avoidance: checks=" << total_king_checks << " fails=" << king_fails << endl;
}

bool check_hplus_pairsplit(const Digraph& H) {
    uint32_t all = (1u << H.n) - 1;
    vector<uint32_t> qks;
    get_qks_induced(H, all, qks);
    vector<uint32_t> cov;
    cov.reserve(qks.size());
    for (uint32_t S : qks) cov.push_back(H.nplus_closed(S));
    sort(cov.begin(), cov.end());
    cov.erase(unique(cov.begin(), cov.end()), cov.end());
    for (size_t i = 0; i < cov.size(); ++i) {
        for (size_t j = i; j < cov.size(); ++j) {
            if ((cov[i] | cov[j]) == all) return true;
        }
    }
    return false;
}

void test_5col_hplus_pairsplit() {
    cout << "\n=== TEST 4: 5-Colorable H+ Pair-Split ===" << endl;
    mt19937 rng(999);
    int part9[9] = {0,0,1,1,2,2,3,3,4};
    int fails = 0;
    for (int t = 0; t < 10000; ++t) {
        Digraph H(9);
        for (int i = 0; i < 9; ++i) {
            for (int j = i + 1; j < 9; ++j) {
                if (part9[i] == part9[j]) continue;
                if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
            }
        }
        if (!H.is_source_free()) continue;
        if (!check_hplus_pairsplit(H)) {
            fails++;
            if (fails <= 3) {
                cout << "5-COL K_{2,2,2,2,1}^+ PAIR-SPLIT FAIL! trial=" << t << endl;
                cout << "  Arcs: ";
                for (int i = 0; i < 9; ++i)
                    for (int j = 0; j < 9; ++j)
                        if (H.has_arc(i, j)) cout << i << "->" << j << " ";
                cout << endl;
            }
        }
    }
    cout << "Random orientations of K_{2,2,2,2,1}: fails=" << fails << "/10000" << endl;

    int part10[10] = {0,0,1,1,2,2,3,3,4,4};
    int fails10 = 0;
    for (int t = 0; t < 5000; ++t) {
        Digraph H(10);
        for (int i = 0; i < 10; ++i) {
            for (int j = i + 1; j < 10; ++j) {
                if (part10[i] == part10[j]) continue;
                if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
            }
        }
        if (!H.is_source_free()) continue;
        if (!check_hplus_pairsplit(H)) {
            fails10++;
            if (fails10 <= 3) {
                cout << "5-COL K_{2,2,2,2,2}^+ PAIR-SPLIT FAIL! trial=" << t << endl;
                cout << "  Arcs: ";
                for (int i = 0; i < 10; ++i)
                    for (int j = 0; j < 10; ++j)
                        if (H.has_arc(i, j)) cout << i << "->" << j << " ";
                cout << endl;
            }
        }
    }
    cout << "Random orientations of K_{2,2,2,2,2}: fails=" << fails10 << "/5000" << endl;
}

int main() {
    test_back_arc_lifting();
    test_subset_lifting();
    test_paley7_with_backarcs();
    test_5col_hplus_pairsplit();
    return 0;
}
