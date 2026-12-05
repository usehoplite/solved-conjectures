#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// Classify all 2^21 = 2,097,152 labeled 7-vertex tournaments under k-step Theorem 2.20 peeling.
// On a tournament, OKP <=> acyclic <=> transitive.
// We precompute is_trans[mask] for a given tournament, or just check out-degrees directly.

static inline int popc(int x) { return __builtin_popcount(x); }

static inline int is_trans(const int adj[7], int mask) {
    int k = popc(mask);
    if (k <= 2) return 1;
    int seen = 0;
    int m = mask;
    while (m) {
        int v = __builtin_ctz(m);
        int d = popc(adj[v] & mask);
        if (seen & (1 << d)) return 0;
        seen |= (1 << d);
        m &= m - 1;
    }
    return 1;
}

static uint8_t bad_seen[128];
static int bad_list[128];
static int bad_cnt;

static void dfs_bad(const int adj[7], int rem, int bad) {
    if (is_trans(adj, rem)) {
        if (!bad_seen[bad]) {
            bad_seen[bad] = 1;
            bad_list[bad_cnt++] = bad;
        }
        return;
    }
    int m = rem;
    while (m) {
        int v = __builtin_ctz(m);
        int out_v = adj[v] & rem;
        int new_rem = rem & ~(out_v | (1 << v));
        dfs_bad(adj, new_rem, bad | out_v);
        m &= m - 1;
    }
}

int main(void) {
    int pairs[21][2];
    int p = 0;
    for (int i = 0; i < 7; i++)
        for (int j = i + 1; j < 7; j++) {
            pairs[p][0] = i;
            pairs[p][1] = j;
            p++;
        }

    long long cnt_0step = 0;
    long long cnt_2disj = 0;
    long long cnt_rem = 0;
    long long cnt_rem_minbad4 = 0;
    long long cnt_rem_minbad3 = 0;

    FILE *fout = fopen("scratch/sqk-lane-audit-l273-and-okp100-wlqk-fsp/t7_survivors.txt", "w");

    for (int bits = 0; bits < (1 << 21); bits++) {
        int adj[7] = {0,0,0,0,0,0,0};
        for (int e = 0; e < 21; e++) {
            int u = pairs[e][0], v = pairs[e][1];
            if ((bits >> e) & 1) adj[u] |= (1 << v);
            else adj[v] |= (1 << u);
        }
        if (is_trans(adj, 127)) {
            cnt_0step++;
            continue;
        }
        // Quick check: does it have a sink? (out-degree 0)
        // Even faster: just run dfs_bad
        memset(bad_seen, 0, sizeof(bad_seen));
        bad_cnt = 0;
        dfs_bad(adj, 127, 0);

        // Check if two disjoint bad sets exist
        int found_disj = 0;
        for (int i = 0; i < bad_cnt && !found_disj; i++) {
            for (int j = i + 1; j < bad_cnt; j++) {
                if ((bad_list[i] & bad_list[j]) == 0) {
                    found_disj = 1;
                    break;
                }
            }
        }
        if (found_disj) {
            cnt_2disj++;
            continue;
        }
        cnt_rem++;
        int min_b = 7;
        for (int i = 0; i < bad_cnt; i++) {
            int sz = popc(bad_list[i]);
            if (sz < min_b) min_b = sz;
        }
        if (min_b >= 4) cnt_rem_minbad4++;
        else cnt_rem_minbad3++;
        fprintf(fout, "%d %d %d %d %d %d %d %d\n",
                adj[0], adj[1], adj[2], adj[3], adj[4], adj[5], adj[6], min_b);
    }
    fclose(fout);
    printf("Total 7-tournaments: %d\n", 1 << 21);
    printf("  0-step (transitive): %lld\n", cnt_0step);
    printf("  2-disjoint k-step bad sets: %lld\n", cnt_2disj);
    printf("  Survivors (no 2 disjoint): %lld (min_bad<=3: %lld, min_bad>=4: %lld)\n",
           cnt_rem, cnt_rem_minbad3, cnt_rem_minbad4);
    return 0;
}
