from fractions import Fraction
import random

def nplus_closed(adj, S):
    res = set(S)
    for u in S:
        res.update(adj[u])
    return res

def is_indep(adj, S):
    for u in S:
        for v in adj[u]:
            if v in S:
                return False
    return True

def is_qk(adj, n, S):
    if not is_indep(adj, S):
        return False
    c1 = nplus_closed(adj, S)
    c2 = nplus_closed(adj, c1)
    return len(c2) == n

def is_kernel(adj, n, S):
    return is_indep(adj, S) and len(nplus_closed(adj, S)) == n

W8 = {
    0: [1, 3], 1: [2, 4], 2: [0, 5],
    3: [0, 1, 2], 4: [6], 5: [7],
    6: [7], 7: [6]
}
print("W8: K={3,4,5} kernel?", is_kernel(W8, 8, {3,4,5}))
print("W8: Q0={3,6} QK?", is_qk(W8, 8, {3,6}), "Q1={0,4,5} QK?", is_qk(W8, 8, {0,4,5}))
print("W8: 1-cover union:", len(nplus_closed(W8, {3,6}) | nplus_closed(W8, {0,4,5})))
print("W8: K\\{3} QK?", is_qk(W8, 8, {4, 5}))

D18 = {i: [] for i in range(18)}
for c in range(3):
    b = 3*c
    D18[b].append(b+1); D18[b+1].append(b+2); D18[b+2].append(b)
for i in range(3):
    for j in range(3):
        q = 9 + 3*i + j
        D18[i].append(q)
        D18[3+j].append(q)
for v in range(9):
    D18[9+v].append(v)

Q0_try = set(range(10, 18))
Q1_try = {1, 4, 7, 9}
print("D18 SIMPLE B-MOVE:")
print("  Q0 = K\\{9} QK?", is_qk(D18, 18, Q0_try))
print("  Q1 = Q1(0,3,6) U {9} QK?", is_qk(D18, 18, Q1_try))
print("  Disjoint?", len(Q0_try & Q1_try) == 0)
print("  1-cover union:", len(nplus_closed(D18, Q0_try) | nplus_closed(D18, Q1_try)))

T1 = {i: [] for i in range(18)}
T1[0].append(1); T1[1].append(2); T1[2].append(0)
T1[3].append(4); T1[4].append(5); T1[5].append(3)
for i in range(3):
    for j in range(3):
        q = 6 + 3*i + j
        T1[i].append(q)
        T1[3+j].append(q)
for v in range(6):
    T1[6+v].append(v)
T1[0].extend([15, 16, 17])
T1[12].append(15); T1[13].append(16); T1[14].append(17)

Q0_t1 = set(range(7, 15))
Q1_t1 = {1, 4, 6, 15, 16, 17}
print("T1 SIMPLE B-MOVE (u1=0, u2=3, B={6}):")
print("  Q0 = K\\{6} QK?", is_qk(T1, 18, Q0_t1))
print("  Q1 = Q1(0,3) U {6} QK?", is_qk(T1, 18, Q1_t1))
print("  Disjoint?", len(Q0_t1 & Q1_t1) == 0)
print("  1-cover union:", len(nplus_closed(T1, Q0_t1) | nplus_closed(T1, Q1_t1)))
