"""Exact independent checks of the two polynomial families. Standard library only.

Method one counts divisors and expands the Taylor series through the predicted
degree. Method two rejects missing singleton targets, multiplies the numerator
and divides from the leading end by each denominator factor, with remainder.
Also check the short divisor test and logarithmic-derivative coefficients of
instance.py. For every polynomial, test the subset inequalities by reachability.
The computations are diagnostics and play no part in the Lean proof.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import gcd, prod
import sys

import instance


def require(test, details):
    if not test:
        raise ArithmeticError(details)


@lru_cache(maxsize=None)
def divisors(n):
    return tuple(d for d in range(2, n + 1) if n % d == 0)


def count_test(A, B):
    # d=1 gives equality. Other d need checking only if they divide some B_i.
    for d in {k for b in B for k in divisors(b)}:
        if sum(x % d == 0 for x in A) < sum(x % d == 0 for x in B):
            return False
    return True


def ascending(A, B):
    degree = sum(A) - sum(B)
    require(degree >= 0, ("degree", A, B))
    p = [1] + [0] * degree
    for b in B:
        for j in range(b, degree + 1):
            p[j] += p[j - b]
    for a in A:
        for j in range(degree, a - 1, -1):
            p[j] -= p[j - a]
    return p


def descending(A, B):
    # Each primitive b-th root must annihilate some numerator factor.
    # No cardinality test and no cyclotomic factorization are used here.
    if any(all(a % b for a in A) for b in set(B)):
        return None
    p = [1]
    for a in A:
        p.extend([0] * a)
        for j in range(len(p) - a - 1, -1, -1):
            p[j + a] -= p[j]
    for b in reversed(B):
        if len(p) <= b:
            return None
        q = [0] * (len(p) - b)
        for j in range(len(q) - 1, -1, -1):
            q[j] = -p[j + b]
            p[j] -= q[j]
        if any(p[:b]):
            return None
        p = q
    return p


@lru_cache(maxsize=8192)
def reachable(generators, limit):
    seen = bytearray(limit + 1)
    seen[0] = 1
    for i in range(limit + 1):
        if seen[i]:
            for x in generators:
                if i + x <= limit:
                    seen[i + x] = 1
    return seen


def subset_checks(A, B, stats):
    # All subsets with support S have the same monoid, and their maximum
    # cardinality is obtained by using every copy of every member of S.
    # The number of subsets with this support is prod(2^mult - 1).
    mult = Counter(B)
    support = sorted(mult)
    total = 0
    for n in range(1 + len(support)):
        for S in combinations(support, n):
            total += prod(2 ** mult[x] - 1 for x in S)
            seen = reachable(S, max(A + B, default=0))
            need = sum(mult[x] for x in S)
            found = sum(seen[a] for a in A)
            require(need <= found, ("semigroup", A, B, S))
            stats["supports"] += 1
            U = sorted({b for a, b in zip(A, B) if b in S and not seen[a]})
            T = {j for j, (a, b) in enumerate(zip(A, B)) if seen[a] and b not in S}
            require(len(U) <= 3, ("four missing values", A, B, S))
            if not U:
                continue
            targets = {x: {j for j, a in enumerate(A) if a % x == 0} for x in U}
            require(all(targets[x] and targets[x] <= T for x in U), ("outside", A, B, S))
            pairs = [(gcd(x, y), x, y) for x, y in combinations(U, 2)
                     if targets[x] & targets[y]]
            if not pairs:
                stats["separate"] += 1
                continue
            for g, x, y in pairs:
                H = {j for j, a in enumerate(A) if a % g == 0}
                require(g >= 2 and (A[0] + B[0]) % g and H <= T, ("gcd", A, B, S, x, y))
                if g < x:
                    require(y >= 6 and min(A) >= x, ("room", A, B, S))
            g, x, y = min(pairs)
            H = {j for j, a in enumerate(A) if a % g == 0}
            off = [z for z in U if z % g]
            if off:
                require(g >= 3 and len(off) == 1 and H.isdisjoint(targets[off[0]]),
                        ("two counts", A, B, S))
                stats["two_counts"] += 1
            else:
                stats["one_gcd"] += 1
            if len(U) == 3:
                stats["three_with_collision"] += 1
    require(total == 2 ** len(B), ("subset partition", A, B))
    stats["label_subsets"] += total


def symmetric_instances():
    for s in range(21):
        for m in range(1, 201):
            for a, b, c in product(range(4), repeat=3):
                powers = (a, b, c, b, a)
                B = tuple(s + j for j, e in enumerate(powers, 1) for _ in range(e))
                A = tuple(m + x for x in reversed(B))
                C = m + 2 * s + 6
                require(all(x + y == C for x, y in zip(A, B)), ("reversal", s, m, powers))
                yield s, C, powers, A, B


def complementary_instances():
    for s in range(11):
        for C in range(s + 2, 2 * s + 108):
            for powers in product(range(3), repeat=5):
                B = tuple(s + j for j, e in enumerate(powers, 1) for _ in range(e))
                if B and B[-1] >= C:
                    continue
                A = tuple(C - x for x in B)
                yield s, C, powers, A, B


def run(name, cases):
    print(name, flush=True)
    stats = Counter()
    digest = sha256()
    for s, C, powers, A, B in cases:
        stats["tested"] += 1
        poly = count_test(A, B)
        triples = instance.positions(s, C, powers)
        rows = list(instance.tests(s, triples))
        require(len(rows) <= 8 and all(nb <= na for d, nb, na in rows) == poly,
                ("short test", s, C, powers))
        q = descending(A, B)
        require(poly == (q is not None), ("polynomiality mismatch", A, B))
        if not poly:
            continue
        stats["polynomial"] += 1
        stats["empty"] += int(not B)
        stats["outside_original_bound"] += int(C < 2 * s + 7 and bool(B))
        stats["full_unequal"] += int(all(powers) and len(set(powers)) > 1)
        p = ascending(A, B)
        require(p == q, ("coefficient mismatch", A, B))
        require(p == list(instance.series(triples, len(p)-1)), ("recurrence", A, B))
        require(instance.coefficient(triples, len(p)) == 0, "Outside polynomial degree")
        require(instance.coefficient(triples, max(0, len(p)-4)) == p[max(0, len(p)-4)],
                "Reciprocal lookup")
        require(p[0] == p[-1] == 1 and min(p) >= 0 and p == p[::-1], ("sign or symmetry", A, B))
        require(sum(p) * prod(B) == prod(A), ("value at one", A, B))
        stats["coefficients"] += len(p)
        digest.update((repr((s, C, powers, p)) + "\n").encode("ascii"))
        subset_checks(A, B, stats)
    for key in sorted(stats):
        print(f"  {key} = {stats[key]}")
    print("  SHA256 of instance keys and coefficients =", digest.hexdigest(), flush=True)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    print("Exact integers. Coefficient counts include internal zeros and the empty product.")
    run("Symmetric: 0 <= s <= 20, 1 <= m <= 200, 0 <= a,b,c <= 3", symmetric_instances())
    run("Complementary: 0 <= s <= 10, s+2 <= C <= 2s+107, 0 <= powers <= 2, all B < C",
        complementary_instances())
    print("All divisor, division, series, recurrence and subset checks passed.")
