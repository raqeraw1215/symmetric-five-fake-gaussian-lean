"""Small exact checks for the article, proof notes and the scope comparison."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, lcm

from check import ascending, count_test, descending, reachable, require, subset_checks


def check_case(s, m, powers, S):
    C = m + 2 * s + 6
    B = tuple(s + i for i, e in enumerate(powers, 1) for _ in range(e))
    A = tuple(C - b for b in B)
    counts = [(d, sum(b % d == 0 for b in B), sum(a % d == 0 for a in A))
              for d in range(1, max(B) + 1) if any(b % d == 0 for b in B)]
    require(count_test(A, B), (A, B))
    p = descending(A, B)
    require(p == ascending(A, B) and min(p) >= 0 and p[0] == 1, (A, B))
    require(len(p) == m * len(A) + 1, "Degree mismatch")
    stats = Counter()
    subset_checks(A, B, stats)
    G = reachable(S, max(A + B))
    D = [b for a, b in zip(A, B) if b in S and not G[a]]
    T = [a for a, b in zip(A, B) if b not in S and G[a]]
    print(f"s={s}, m={m}, powers={powers}, C={C}")
    print("  B =", B, "A =", A)
    print("  (modulus, denominator count, numerator count) =", counts)
    print("  generators =", S, "missing weights by label =", D, "outside degrees =", T)
    print("  degree =", len(p)-1, "subsets =", stats["label_subsets"])
    return A, B, D, T


def check_splitting(A, B, *, splits=False):
    # Test all proper nonempty selections of labels, including copies.
    tested = 0
    regular = 0
    for mask in range(1, (1 << len(B)) - 1):
        def part(L, flag):
            return tuple(x for j, x in enumerate(L) if ((mask >> j) & 1) == flag)
        regular += int(all(count_test(part(A, i), part(B, i)) for i in (0, 1)))
        tested += 1
    print(f"  {regular} of {tested} ordered splits into complementary sublists are polynomial on both sides.")
    require(bool(regular) == splits, (A, B, regular))


def geometry():
    # Work with offsets, hence independently of the absolute position.
    shapes = [(x, y, z, w, v) for x, y, z, w, v in permutations(range(5))
              if y >= x + 3 and abs(w-v) >= 3]
    require(len(shapes) == 4, shapes)
    for x, y, z, w, v in shapes:
        require(y-x == abs(w-v) == 3 and z == 2 and 2*z-w in (x, y), (x, y, z, w, v))
    print("All two-pair offset patterns (x,y,z,w,v) =", shapes)
    triples = [t for t in combinations(range(5), 3) if all(b-a >= 2 for a,b in zip(t,t[1:]))]
    require(triples == [(0, 2, 4)], triples)
    print("Only possible three-way target offsets =", triples)
    # In the secondary, equality-only calculation, z divides 11 and z >= 3.
    # The two adjacent triples below exhaust both orientations at z=11.
    candidates = []
    for z in range(3, 12):
        if 11 % z:
            continue
        for x in (z-2, z-1):
            y = x+3
            if gcd(x, y) != 3:
                continue
            M = lcm(x, y)
            w = 2*z - y
            v = w + 3
            N = M-3
            C = M+w
            B = tuple(range(z-2, z+3))
            A = tuple(C-b for b in B)
            require(set((x,y,z,w,v)) == set(B) and N == C-v and N % z == 0, B)
            missing_targets = [b for b in B if not any(a % b == 0 for a in A)]
            require(C-z == z + (M-y) and not count_test(A, B), B)
            candidates.append((z, x, y, w, v, M, N, C, missing_targets))
    require(candidates == [(11,9,12,10,13,36,33,46,[10,13])], candidates)
    print("Equality candidate (z,x,y,w,v,M,N,C,absent divisor targets) =", candidates)


def boundaries():
    # Equality in the naive diameter-three estimate, with g=x=2.
    A, B, D, T = check_case(0, 3, (1,1,0,1,1), (2,4))
    require(D == [2,4] and T == [8,4] and A[0] == A[-1] + 4, "diameter boundary")
    # M=N at different labels. All three even weights divide 12.
    A, B, D, T = check_case(1, 7, (1,2,1,2,1), (2,4,6))
    require(D == [2,4,6] and T.count(12) == 2, "shared degree")
    # Positive complements below C >= 2s+7. The surplus unit has degree 5.
    B = (1,1,2,4,5)
    A = tuple(6-b for b in B)
    require(count_test(A,B) and descending(A,B) == [1]*5, "positive-complement example")
    print("C=6 below the original bound gives coefficients [1,1,1,1,1].")


def linear_counts():
    # Counts are linear in a,b,c. Evaluating the three unit vectors supplies
    # the full coefficient rows for all nonnegative powers, without a cutoff.
    rows = {}
    for d in range(1, 13):
        row = tuple(sum(int((108-x) % d == 0) - int(x % d == 0) for x in S)
                    for S in ((8,12), (9,11), (10,)))
        if any(row):
            rows[d] = row
    require(rows == {5:(1,0,-1), 7:(0,0,1), 10:(1,0,-1)}, rows)
    print("s=7, m=88 nonzero linear surplus rows (a,b,c) =", rows)
    require(not count_test((11,10,10,9,9,8,8,7), (6,7,7,8,8,9,9,10)), "m=1 obstruction")


def newton_check():
    # Newton, Zenodo 25007880, length-19 example. A test of scope only.
    powers = (2,0,7,0,0,1,3,6,0,10,0,6,3,1,0,0,7,0,2)
    B = tuple(i for i, e in enumerate(powers, 1) for _ in range(e))
    A = tuple(27 - x for x in B)
    p = descending(A, B)
    require(count_test(A, B) and p == ascending(A, B) and min(p) >= 0, "Newton polynomial")
    S = (8,10,12)
    G = reachable(S, max(A))
    need = sum(b in S for b in B)
    got = sum(G[a] for a in A)
    require((need, got, len(p)-1) == (22,21,336), "Newton subset")
    print(f"Newton's length-19 example has degree {len(p)-1}, minimum coefficient {min(p)}, "
          f"and {got} represented labels for {need} selected labels.")


if __name__ == "__main__":
    geometry()
    boundaries()
    linear_counts()
    A, B, D, T = check_case(3, 49, (1,2,2,2,1), (4,6,8))
    require(D == [4,6,6,8] and T == [56,56,54,54], (D,T))
    check_splitting(A, B, splits=True)
    A, B, D, T = check_case(5, 63, (1,2,2,2,1), (6,9))
    require(D == [6,9,9] and T == [72,72,69], (D,T))
    check_splitting(A, B)
    A, B, D, T = check_case(7, 639, (1,2,2,2,1), (8,12))
    require(all(659 % b for b in B), "divisor")
    check_splitting(A, B)
    check_case(7, 88, (1,2,1,2,1), (8,12))
    newton_check()
    print("All examples passed.")
