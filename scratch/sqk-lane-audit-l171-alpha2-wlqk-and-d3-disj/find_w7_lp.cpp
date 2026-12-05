#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add(int u, int v) { if (u != v) { out[u] |= 1u << v; in[v] |= 1u << u; } }
    bool has(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    uint32_t np(uint32_t S) const {
        uint32_t r = S;
        for (uint32_t m = S; m; m &= m - 1) r |= out[__builtin_ctz(m)];
        return r;
    }
    uint32_t npp(uint32_t S) const { return np(np(S)); }
    bool is_alpha_le_2() const {
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (has(i, j) || has(j, i)) continue;
                for (int k = j + 1; k < n; k++)
                    if (!has(i, k) && !has(k, i) && !has(j, k) && !has(k, j)) return false;
            }
        return true;
    }
};

int main() {
    mt19937 rng(174171);
    const int n = 7;
    const uint32_t all = (1u << n) - 1;
    bool got_b2 = false, got_bi = false;
    int n_sf = 0, n_phi = 0, n_phi_int = 0, n_bstar_nonempty = 0;
    double min_bi_ratio = 1.0, min_b2_ratio = 1.0, min_b12_ratio = 1.0;

    for (int trial = 0; trial < 100000 && (!got_b2 || !got_bi); trial++) {
        Digraph G(n);
        // Random oriented digraph with alpha <= 2: start with tournament, remove random edges keeping triangle-free non-edges
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
        shuffle(pairs.begin(), pairs.end(), rng);
        uint32_t nonedge[7] = {};
        int target_ne = 3 + (rng() % 8); // 3..10 non-edges
        int ne = 0;
        for (auto [u, v] : pairs) {
            if (ne < target_ne && (nonedge[u] & nonedge[v]) == 0 && (rng() % 100) < 65) {
                nonedge[u] |= 1u << v;
                nonedge[v] |= 1u << u;
                ne++;
            } else {
                if (rng() & 1) G.add(u, v); else G.add(v, u);
            }
        }
        if (!G.source_free() || !G.is_alpha_le_2()) continue;
        n_sf++;

        vector<uint32_t> iss, qks;
        uint32_t vqk = 0;
        for (int i = 0; i < n; i++) {
            iss.push_back(1u << i);
            if (G.npp(1u << i) == all) { qks.push_back(1u << i); vqk |= 1u << i; }
            for (int j = i + 1; j < n; j++) {
                if (!G.has(i, j) && !G.has(j, i)) {
                    uint32_t m = (1u << i) | (1u << j);
                    iss.push_back(m);
                    if (G.npp(m) == all) { qks.push_back(m); vqk |= m; }
                }
            }
        }
        // Precompute Phi_QK rows for v in V_QK
        vector<array<double, 7>> phi_rows;
        for (int v = 0; v < n; v++) {
            if (!((vqk >> v) & 1u)) continue;
            array<double, 7> row{};
            uint32_t npv = G.np(1u << v);
            for (int u = 0; u < n; u++) {
                if ((npv >> u) & 1u) row[u] = 1.0;
                else if (u != v && !G.has(v, u) && !G.has(u, v) && G.npp((1u << v) | (1u << u)) == all)
                    row[u] = 0.5;
            }
            phi_rows.push_back(row);
        }

        // Multiplicative weights to minimize max(Phi_QK, B(I*)-QK) or max(Phi_QK, B2-QK)
        // First check if min_w max Phi_QK(v)/W < 1/2
        array<double, 7> w;
        w.fill(1.0 / n);
        for (int it = 0; it < 250; it++) {
            int best_r = 0;
            double best_v = -1.0;
            for (int r = 0; r < (int)phi_rows.size(); r++) {
                double s = 0;
                for (int i = 0; i < n; i++) s += phi_rows[r][i] * w[i];
                if (s > best_v) { best_v = s; best_r = r; }
            }
            double eta = 0.25 / sqrt(1.0 + it * 0.1);
            double sumw = 0;
            for (int i = 0; i < n; i++) {
                w[i] *= exp(-eta * phi_rows[best_r][i]);
                sumw += w[i];
            }
            for (int i = 0; i < n; i++) w[i] /= sumw;
        }
        // Check if phi < 0.5
        double best_phi_f = 0;
        for (auto& row : phi_rows) {
            double s = 0; for (int i = 0; i < n; i++) s += row[i] * w[i];
            best_phi_f = max(best_phi_f, s);
        }
        if (best_phi_f >= 0.495) continue;
        n_phi++;

        // Try both modes: mode 0 = minimize max(Phi_QK, B(I*)-QK), mode 1 = minimize max(Phi_QK, B2-QK)
        for (int mode = 0; mode < 2; mode++) {
            if (mode == 0 && got_bi) continue;
            if (mode == 1 && got_b2) continue;
            array<double, 7> wm = w;
            for (int it = 0; it < 200; it++) {
                array<double, 7> worst_row{};
                double worst_val = -1.0;
                for (auto& row : phi_rows) {
                    double s = 0; for (int i = 0; i < n; i++) s += row[i] * wm[i];
                    if (s > worst_val) { worst_val = s; worst_row = row; }
                }
                // Find current B* or B2 under wm
                uint32_t B_target = 0;
                if (mode == 0) {
                    uint32_t I_s = 0; double bv = -1;
                    for (uint32_t S : iss) {
                        uint32_t npS = G.np(S);
                        double s = 0; for (int i = 0; i < n; i++) if ((npS >> i) & 1u) s += wm[i];
                        if (s > bv) { bv = s; I_s = S; }
                    }
                    B_target = all ^ G.npp(I_s);
                } else {
                    for (uint32_t S : iss) {
                        if (__builtin_popcount(S) != 2) continue;
                        uint32_t npS = G.np(S);
                        double s = 0; for (int i = 0; i < n; i++) if ((npS >> i) & 1u) s += wm[i];
                        if (s > 0.5) B_target |= (all ^ G.npp(S));
                    }
                }
                for (uint32_t q : qks) {
                    if ((q & B_target) == 0) continue;
                    uint32_t npq = G.np(q);
                    double s = 0; for (int i = 0; i < n; i++) if ((npq >> i) & 1u) s += wm[i];
                    if (s > worst_val) {
                        worst_val = s;
                        worst_row.fill(0.0);
                        for (int i = 0; i < n; i++) if ((npq >> i) & 1u) worst_row[i] = 1.0;
                    }
                }
                double eta = 0.25 / sqrt(1.0 + it * 0.1);
                double sumw = 0;
                for (int i = 0; i < n; i++) { wm[i] *= exp(-eta * worst_row[i]); sumw += wm[i]; }
                for (int i = 0; i < n; i++) wm[i] /= sumw;
            }
            vector<int> wi(n);
            int W = 0;
            for (int i = 0; i < n; i++) { wi[i] = max(1, (int)llround(wm[i] * 78.0)); W += wi[i]; }
            auto wmask = [&](uint32_t m) {
                int s = 0;
                for (; m; m &= m - 1) s += wi[__builtin_ctz(m)];
                return s;
            };
            int max_2phi = 0;
            for (int v = 0; v < n; v++) {
                if (!((vqk >> v) & 1u)) continue;
                uint32_t mqk = 0;
                for (int u = 0; u < n; u++)
                    if (u != v && !G.has(v, u) && !G.has(u, v) && G.npp((1u << v) | (1u << u)) == all)
                        mqk |= 1u << u;
                int val = 2 * wmask(G.np(1u << v)) + wmask(mqk);
                if (val > max_2phi) max_2phi = val;
            }
            if (max_2phi >= W) continue;
            n_phi_int++;

            uint32_t I_star = 0;
            pair<int,int> best_key = {-1, -1};
            for (uint32_t S : iss) {
                uint32_t npS = G.np(S);
                pair<int,int> k = {wmask(npS), __builtin_popcount(npS)};
                if (k > best_key) { best_key = k; I_star = S; }
            }
            uint32_t B_star = all ^ G.npp(I_star);
            if (B_star != 0) n_bstar_nonempty++;
            int max_bi = 0, max_b2 = 0, max_b12 = 0, max_qk = 0;
            for (uint32_t q : qks) {
                int vq = wmask(G.np(q));
                if (vq > max_qk) max_qk = vq;
                if ((q & B_star) != 0 && vq > max_bi) max_bi = vq;
            }
            for (uint32_t S : iss) {
                if (2 * wmask(G.np(S)) > W) {
                    uint32_t BS = all ^ G.npp(S);
                    for (uint32_t q : qks) {
                        if ((q & BS) != 0) {
                            int vq = wmask(G.np(q));
                            if (vq > max_b12) max_b12 = vq;
                            if (__builtin_popcount(S) == 2 && vq > max_b2) max_b2 = vq;
                        }
                    }
                }
            }
            if (B_star != 0) min_bi_ratio = min(min_bi_ratio, max((double)max_2phi / (2.0 * W), (double)max_bi / W));
            min_b2_ratio = min(min_b2_ratio, max((double)max_2phi / (2.0 * W), (double)max_b2 / W));
            min_b12_ratio = min(min_b12_ratio, max((double)max_2phi / (2.0 * W), (double)max_b12 / W));
            if (2 * max_b12 < W) {
                cout << "WHOA_BREAK_B12 W=" << W << " 2phi=" << max_2phi << " b12=" << max_b12 << " maxqk=" << max_qk << "\n";
            }
            if (mode == 0 && !got_bi && B_star != 0 && 2 * max_bi < W) {
                got_bi = true;
                cout << "FOUND_BISTAR W=" << W << " 2phi=" << max_2phi << " bi=" << max_bi
                     << " b2=" << max_b2 << " b12=" << max_b12 << " maxqk=" << max_qk << "\n";
                cout << "w = [";
                for (int i = 0; i < n; i++) cout << wi[i] << (i + 1 < n ? ", " : "]\n");
                cout << "arcs = [";
                bool first = true;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        if (G.has(i, j)) { cout << (first ? "" : ", ") << "(" << i << "," << j << ")"; first = false; }
                cout << "]\n";
            }
            if (mode == 1 && !got_b2 && 2 * max_b2 < W) {
                got_b2 = true;
                cout << "FOUND_B2 W=" << W << " 2phi=" << max_2phi << " bi=" << max_bi
                     << " b2=" << max_b2 << " b12=" << max_b12 << " maxqk=" << max_qk << "\n";
                cout << "w = [";
                for (int i = 0; i < n; i++) cout << wi[i] << (i + 1 < n ? ", " : "]\n");
                cout << "arcs = [";
                bool first = true;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        if (G.has(i, j)) { cout << (first ? "" : ", ") << "(" << i << "," << j << ")"; first = false; }
                cout << "]\n";
            }
        }
    }
    cout << "Summary: sf=" << n_sf << " phi=" << n_phi << " phi_int=" << n_phi_int
         << " bstar_ne=" << n_bstar_nonempty
         << " min_bi=" << min_bi_ratio << " min_b2=" << min_b2_ratio << " min_b12=" << min_b12_ratio
         << " got_bi=" << got_bi << " got_b2=" << got_b2 << "\n";
    return 0;
}
