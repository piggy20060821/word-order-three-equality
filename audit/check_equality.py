#!/usr/bin/env python3
"""Exact, exhaustive finite certificates for the C6 layer decomposition.
No floating-point arithmetic and no third-party dependencies.
The real-weight classification follows by the nonnegative layer expansion;
this script verifies the finite coefficient identities, not arbitrary reals.
"""
from fractions import Fraction
from itertools import permutations, combinations_with_replacement

V = tuple(range(6))
PERMS = tuple(permutations(V))
REF = (0, 1, 5, 2, 4, 3)
PAIRS = tuple(combinations_with_replacement(range(1, 7), 2))
HIGH, LOW = {1, 2, 6}, {4, 5, 6}
DEG_HIGH, DEG_LOW = {1, 6}, {5, 6}

def d(u, v):
    r = abs(u-v)
    return min(r, 6-r)

def H(order, i, j):
    return sum(d(u, v) for u in order[:i] for v in order[:j])

def allowed(i, j, hi, lo):
    return {i,j} <= hi or {i,j} <= lo

def off(i,j):
    return min(i,j)*(max(i,j)-1)

W = {(i,j): H(REF,i,j) for i,j in PAIRS}
C = {p: {(i,j): H(p,i,j) for i,j in PAIRS} for p in PERMS}
M = {k: max(c[k] for c in C.values()) for k in PAIRS}
N = {k: min(c[k] for c in C.values()) for k in PAIRS}
assert N == W
print('i j min ref max global_slack mean_slack')
for i,j in PAIRS:
    k = i,j
    B = 9*off(i,j)-2*M[k]-3*W[k]
    G = 9*off(i,j)-5*W[k]
    assert B >= 0 and G >= 0
    assert (B == 0) == (6 in {i,j} or allowed(i,j,HIGH,LOW))
    assert (G == 0) == (6 in {i,j} or allowed(i,j,DEG_HIGH,DEG_LOW))
    print(i,j,N[k],W[k],M[k],B,G)

# Also checks the exact placement-sensitive zero conditions, not just M_ij.
for p, cost in C.items():
    top = d(p[0],p[1]) == 3
    bottom = d(p[4],p[5]) == 3
    assert (cost[2,2] == 6) == top
    assert (cost[4,4] == 24) == bottom
    for i,j in PAIRS:
        zero = 2*cost[i,j]+3*W[i,j] == 9*off(i,j)
        pred = ((6 in {i,j} or allowed(i,j,HIGH,LOW))
                and (not (i == 2 and j != 6) or top)
                and (not (j == 2 and i != 6) or top)
                and (not (i == 4 and j != 6) or bottom)
                and (not (j == 4 and i != 6) or bottom))
        assert zero == pred, (p,i,j)

# Direct checks of the finite subset certificates used in the Lean candidate.
SUBSETS = tuple(frozenset(i for i in V if mask & (1 << i)) for mask in range(1,64))
subset_checks = 0
for A in SUBSETS:
    for B in SUBSETS:
        if not (A <= B or B <= A):
            continue
        i,j = len(A),len(B)
        k = tuple(sorted((i,j)))
        cost = sum(d(u,v) for u in A for v in B)
        aa = sum(d(u,v) for u in A for v in A)
        bb = sum(d(u,v) for u in B for v in B)
        assert W[k] <= cost
        zero = (2*cost + 3*W[k] == 9*off(i,j))
        pred = ((6 in {i,j} or allowed(i,j,HIGH,LOW))
                and (not (i == 2 and j != 6) or aa == 6)
                and (not (j == 2 and i != 6) or bb == 6)
                and (not (i == 4 and j != 6) or aa == 24)
                and (not (j == 4 and i != 6) or bb == 24))
        assert zero == pred
        subset_checks += 1
assert subset_checks == 1267
print(f'PASS: {subset_checks} ordered, nonempty nested subset certificates.')

# This is exhaustive for arbitrary real gaps
# since nonnegative coefficient sums vanish iff every active coefficient vanishes.
for mask in range(64):
    S = {i for i in range(1,7) if mask & (1 << (i-1))}
    K = tuple(combinations_with_replacement(sorted(S),2))
    degenerate = all(9*off(i,j)==5*W[i,j] for i,j in K)
    assert degenerate == (S <= DEG_HIGH or S <= DEG_LOW)
    for p,cost in C.items():
        zero = all(2*cost[i,j]+3*W[i,j]==9*off(i,j) for i,j in K)
        pred = ((S <= HIGH and (2 not in S or d(p[0],p[1])==3))
                or (S <= LOW and (4 not in S or d(p[4],p[5])==3)))
        assert zero == pred
        defined_extremal = ((S <= HIGH and 2 in S and d(p[0],p[1])==3)
                            or (S <= LOW and 4 in S and d(p[4],p[5])==3))
        assert (zero and not degenerate) == defined_extremal

# Actual energies, over all 720 permutations including repeated vectors.
def energy(q):
    return sum(q[u]*q[v]*d(u,v) for u in V for v in V)

def values(q):
    energies = [energy(tuple(q[u] for u in p)) for p in PERMS]
    D, L, R, U = energy(q), min(energies), Fraction(sum(energies),720), max(energies)
    return D,L,R,U,None if R == L else (R-D)/(R-L)

# Regression examples include both zero-weight and undefined cases.
for q in [(3,1,1,2,1,1),(1,0,0,1,0,0),(0,1,1,0,1,1),
          (0,2,2,1,2,2),(1,3,3,2,3,3), (3,1,1,1,1,1),
          (0,1,1,1,1,1),(0,0,0,0,0,0),(1,1,1,1,1,1),
          (1,0,0,0,0,0),(1,1,1,0,0,0)]:
    D,L,R,U,omega = values(q)
    print(f'{q}: D={D}, L={L}, R={R}, max={U}, Omega={omega}')
assert values((3,1,1,2,1,1)) == (120,112,Fraction(576,5),120,Fraction(-3,2))
print('PASS: 21 extrema; 15,120 placement/pair tests; 46,080 placement/support tests.')
