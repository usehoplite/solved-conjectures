#include <bits/stdc++.h>
using namespace std;

struct D3Info {
    bool valid;
    int bcov_viol;
    vector<int> S_ok, T;
    vector<uint64_t> M, B;
    bool has_closed_T_scc;
};

D3Info analyze_d3(int n, const vector<uint64_t>& out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> inn(n, 0), M(n, 0), n2(n, 0), B(n, 0);
    for (int u = 0; u < n; u++) {
        uint64_t o = out[u];
        while (o) { int v = __builtin_ctzll(o); o &= o - 1; inn[v] |= (1ULL << u); }
    }
    for (int u = 0; u < n; u++) {
        M[u] = all & ~(out[u] | inn[u] | (1ULL << u));
        if (__builtin_popcountll(M[u]) > 3) return {false, 999, {}, {}, {}, {}, false};
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = M[u];
        while (mu) {
            int x = __builtin_ctzll(mu); mu &= mu - 1;
            if (M[u] & M[x]) return {false, 999, {}, {}, {}, {}, false};
        }
    }
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | out[u];
        uint64_t o = out[u];
        while (o) { int y = __builtin_ctzll(o); o &= o - 1; r |= out[y]; }
        n2[u] = r;
        B[u] = all & ~(r | M[u]);
    }
    int bcov = 0;
    for (int u = 0; u < n; u++) {
        uint64_t bu = B[u];
        while (bu) { int b = __builtin_ctzll(bu); bu &= bu - 1; if ((M[u] & inn[b]) == 0) bcov++; }
    }
    vector<int> S_ok, T;
    for (int u = 0; u < n; u++) {
        bool ok = false;
        if (M[u] == 0) ok = (B[u] == 0);
        else {
            vector<int> mq;
            uint64_t mu = M[u];
            while (mu) { int m = __builtin_ctzll(mu); mu &= mu - 1; if ((n2[u] | n2[m]) == all) mq.push_back(m); }
            for (int m : mq) if ((M[u] & ~((1ULL << m) | out[m])) == 0) ok = true;
            for (size_t i = 0; i < mq.size() && !ok; i++)
                for (size_t j = i + 1; j < mq.size() && !ok; j++)
                    if ((M[u] & ~((1ULL << mq[i]) | out[mq[i]] | (1ULL << mq[j]) | out[mq[j]])) == 0) ok = true;
        }
        if (ok) S_ok.push_back(u); else T.push_back(u);
    }
    uint64_t reach = 0;
    for (int s : S_ok) reach |= (1ULL << s);
    bool ch = true;
    while (ch) {
        ch = false;
        for (int u : T) if (!((reach >> u) & 1) && (B[u] & reach)) { reach |= (1ULL << u); ch = true; }
    }
    bool closed = false;
    for (int u : T) if (!((reach >> u) & 1)) closed = true;
    return {true, bcov, S_ok, T, M, B, closed};
}

// 1. Test Z_7 circulant on 14 vertices (0..6 = C, 7..13 = m_0..m_6) over ALL Z_7-invariant orientations!
void search_z7_circulant() {
    // Non-edges: (i, i+3), (i, i+4), (i, 7+i).
    // Fixed arcs in C: (i+1)->i, (i+2)->i (so i -> i+5, i+6).
    // Fixed arcs for M(i) = {i+3, i+4, 7+i} to be C3: (i+4)->(i+3)->(7+i)->(i+4).
    // Free Z_7-invariant arc choices (each 0 or 1, or digon=2):
    //   Between 7+i and (i+d)%7 for d in {1, 2, 5, 6}: 4 choices!
    //   Between 7+i and 7+(i+s)%7 for s in {1, 2, 3}: 3 choices!
    // Total oriented choices = 2^7 = 128; with digons = 3^7 = 2187! Let's check ALL 2187!
    int found_closed = 0, found_ori_closed = 0;
    for (int mask = 0; mask < 2187; mask++) {
        int tmp = mask;
        int d_choice[4], s_choice[3];
        bool has_digon = false;
        for (int k = 0; k < 4; k++) { d_choice[k] = tmp % 3; tmp /= 3; if (d_choice[k] == 2) has_digon = true; }
        for (int k = 0; k < 3; k++) { s_choice[k] = tmp % 3; tmp /= 3; if (s_choice[k] == 2) has_digon = true; }

        int n = 14;
        vector<uint64_t> out(n, 0);
        for (int i = 0; i < 7; i++) {
            out[(i + 1) % 7] |= (1ULL << i);
            out[(i + 2) % 7] |= (1ULL << i);
            out[(i + 3) % 7] |= (1ULL << (7 + i));
            out[7 + i] |= (1ULL << ((i + 4) % 7));
            int ds[4] = {1, 2, 5, 6};
            for (int k = 0; k < 4; k++) {
                int j = (i + ds[k]) % 7;
                if (d_choice[k] == 0 || d_choice[k] == 2) out[7 + i] |= (1ULL << j);
                if (d_choice[k] == 1 || d_choice[k] == 2) out[j] |= (1ULL << (7 + i));
            }
            for (int s = 1; s <= 3; s++) {
                int j = (i + s) % 7;
                if (s_choice[s - 1] == 0 || s_choice[s - 1] == 2) out[7 + i] |= (1ULL << (7 + j));
                if (s_choice[s - 1] == 1 || s_choice[s - 1] == 2) out[7 + j] |= (1ULL << (7 + i));
            }
        }
        auto info = analyze_d3(n, out);
        if (info.valid && info.bcov_viol == 0 && info.has_closed_T_scc) {
            found_closed++;
            if (!has_digon) found_ori_closed++;
            if (found_closed <= 3 || (!has_digon && found_ori_closed == 1)) {
                cout << "!!! FOUND CLOSED T-SCC (n=14, digons=" << has_digon << ")! |T|=" << info.T.size()
                     << " d_choice=(" << d_choice[0] << "," << d_choice[1] << "," << d_choice[2] << "," << d_choice[3] << ")"
                     << " s_choice=(" << s_choice[0] << "," << s_choice[1] << "," << s_choice[2] << ")\n";
                cout << "    T = "; for (int u : info.T) cout << u << " "; cout << "\n";
                cout << "    B(0) = "; for (int b = 0; b < n; b++) if ((info.B[0] >> b) & 1) cout << b << " "; cout << "\n";
            }
        }
    }
    cout << "[Z7 circulant search] total closed_T_scc=" << found_closed << " (oriented=" << found_ori_closed << ")\n";
}

// 2. Seeded SA from W20_allT and SBS(3), SBS(5) minimizing min_{w>=0} w^T H w!
double min_copos_H(int n, const vector<uint64_t>& out, const D3Info& info) {
    if (info.has_closed_T_scc) return -999.0;
    vector<bool> inS(n, false);
    for (int s : info.S_ok) inS[s] = true;
    vector<vector<double>> beta(n, vector<double>(n, 0.0));
    for (int s : info.S_ok) beta[s][s] = 1.0;
    for (int it = 0; it < 50; it++) {
        auto nxt = beta;
        for (int u : info.T) {
            int deg = __builtin_popcountll(info.B[u]);
            if (deg == 0) continue;
            fill(nxt[u].begin(), nxt[u].end(), 0.0);
            uint64_t bu = info.B[u];
            while (bu) {
                int b = __builtin_ctzll(bu); bu &= bu - 1;
                for (int s : info.S_ok) nxt[u][s] += beta[b][s] / deg;
            }
        }
        beta.swap(nxt);
    }
    auto Fh = [&](int v, int x) -> double {
        if (v == x || ((out[x] >> v) & 1)) return 0.5;
        if ((info.M[x] >> v) & 1) return 0.0;
        return -0.5;
    };
    vector<vector<double>> Q(n, vector<double>(n, 0.0)), H(n, vector<double>(n, 0.0));
    for (int v = 0; v < n; v++)
        for (int u = 0; u < n; u++) {
            if (inS[u]) Q[v][u] = Fh(v, u);
            else {
                double val = 0.0;
                for (int s : info.S_ok) if (beta[u][s] > 0) val += beta[u][s] * Fh(v, s);
                Q[v][u] = val;
            }
        }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) H[i][j] = Q[i][j] + Q[j][i];

    double min_val = 1e9;
    mt19937 rng(777);
    for (int st = 0; st < 12; st++) {
        vector<double> w(n, 0.0);
        if (st == 0) { for (int u : info.T) w[u] = 1.0 / max(1, (int)info.T.size()); }
        else {
            double s = 0;
            for (int i = 0; i < n; i++) {
                double r = (inS[i] ? 0.4 : 1.0) * uniform_real_distribution<double>(0, 1)(rng);
                w[i] = r; s += r;
            }
            for (int i = 0; i < n; i++) w[i] /= s;
        }
        for (int it = 0; it < 60; it++) {
            vector<double> g(n, 0.0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++) g[i] += H[i][j] * w[j];
            int k = min_element(g.begin(), g.end()) - g.begin();
            double ww = 0, wk = g[k], kk = H[k][k];
            for (int i = 0; i < n; i++) ww += w[i] * g[i];
            double denom = ww - 2 * wk + kk;
            double a = (denom > 1e-15) ? max(0.0, min(1.0, (ww - wk) / denom)) : (wk < ww ? 1.0 : 0.0);
            for (int i = 0; i < n; i++) w[i] *= (1.0 - a);
            w[k] += a;
        }
        double val = 0.0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) val += w[i] * H[i][j] * w[j];
        if (val < min_val) min_val = val;
    }
    return min_val;
}

void sa_from_w20() {
    int n = 20;
    vector<uint64_t> base(n, 0);
    set<pair<int,int>> ne;
    vector<pair<int, vector<int>>> groups = {
        {0, {1,2,3}}, {18, {1,2,3}}, {4, {6,7,8}}, {11, {6,7,8}}, {5, {12,13,14}}, {17, {12,13,14}}
    };
    for (auto& [u0, ms] : groups) for (int m : ms) ne.insert({min(u0, m), max(u0, m)});
    auto add = [&](int u, int v) { base[u] |= (1ULL << v); };
    for (auto [a,b,c] : vector<tuple<int,int,int>>{{1,2,3},{6,7,8},{12,13,14}}) { add(a,b); add(b,c); add(c,a); }
    add(4,0); add(5,0); add(1,4); add(4,2); add(4,3); add(2,5); add(5,3); add(5,1);
    for (int v : {6,7,12,13,19}) add(0,v);
    for (int v : {8,9,10,11,14,15,16,17,18}) add(v,0);
    add(9,4); add(10,4); add(6,9); add(9,7); add(9,8); add(7,10); add(10,8); add(10,6);
    add(15,5); add(16,5); add(12,15); add(15,13); add(15,14); add(13,16); add(16,14); add(16,12);
    for (int v : {11,17,18}) add(19,v);
    add(4,19); add(5,19); add(11,17); add(17,18); add(18,11);
    vector<pair<int, set<int>>> helpers = {{11,{6,7,8}}, {17,{12,13,14}}, {18,{1,2,3}}};
    for (auto& [h, excl] : helpers)
        for (int v = 0; v < n; v++)
            if (v != h && !excl.count(v) && !((base[v] >> h) & 1) && !((base[h] >> v) & 1)) add(h, v);
    for (int b : {9,10,15,16,4,5})
        for (int v = 0; v < n; v++)
            if (v != b && !ne.count({min(b,v), max(b,v)}) && !((base[b] >> v) & 1) && !((base[v] >> b) & 1)) add(b, v);
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!ne.count({i, j}) && !((base[i] >> j) & 1) && !((base[j] >> i) & 1)) add(i, j);

    mt19937_64 rng(9999);
    int valid_evals = 0, neg_hits = 0;
    double gmin = 1e9;
    for (int restart = 0; restart < 30; restart++) {
        auto out = base;
        auto cur = analyze_d3(n, out);
        double cur_val = min_copos_H(n, out, cur);
        for (int step = 0; step < 600; step++) {
            int u = rng() % n, v = rng() % n;
            if (u == v || ne.count({min(u,v), max(u,v)})) continue;
            auto old_out = out;
            if ((out[u] >> v) & 1) { out[u] &= ~(1ULL << v); out[v] |= (1ULL << u); }
            else { out[v] &= ~(1ULL << u); out[u] |= (1ULL << v); }
            auto nxt = analyze_d3(n, out);
            if (!nxt.valid || nxt.bcov_viol > 0 || nxt.T.empty()) {
                out = old_out;
                continue;
            }
            valid_evals++;
            double val = min_copos_H(n, out, nxt);
            if (val < gmin) {
                gmin = val;
                if (val < -1e-6) {
                    neg_hits++;
                    cout << "!!! W20-seeded SA BROKE COPOSITIVITY: min w^T H w = " << val << " |T|=" << nxt.T.size() << "\n";
                }
            }
            double Temp = 0.05 * pow(0.01, step / 600.0);
            if (val <= cur_val || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_val - val) / Temp)) {
                cur_val = val;
            } else {
                out = old_out;
            }
        }
    }
    cout << "[W20-seeded SA] valid_evals=" << valid_evals << " neg_hits=" << neg_hits << " gmin_copos=" << gmin << "\n";
}

int main() {
    search_z7_circulant();
    sa_from_w20();
    return 0;
}
