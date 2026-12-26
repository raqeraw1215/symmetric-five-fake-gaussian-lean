"""Test a five-position quotient exactly, without expanding repeated labels.

Examples
  python scripts/instance.py symmetric 5 63 1 2 2 --coeff 69
  python scripts/instance.py symmetric 5 1 1 2 2
  python scripts/instance.py complementary 0 6 2 1 0 1 1 --coeff 3

The two input formats are s m a b c and s C e1 e2 e3 e4 e5.
The optional coefficient uses the logarithmic derivative of the quotient.
"""
from argparse import ArgumentParser, ArgumentTypeError
from collections import Counter
from itertools import islice


def positions(s, C, powers):
    if len(powers) != 5 or min(s, C, *powers) < 0:
        raise ValueError("Expected nonnegative parameters and five powers")
    triples = [(s + i, C - (s + i), p) for i, p in enumerate(powers, 1) if p]
    if any(a <= 0 for _, a, _ in triples):
        raise ValueError("The complement C - B must be positive at every occupied position")
    return triples


def tests(s, triples):
    """Compute the counts in SymmetricFive.eight_tests_iff."""
    for d in sorted({2, 3, 4, *range(s + 1, s + 6)}):
        nb = sum(p for b, _, p in triples if b % d == 0)
        na = sum(p for _, a, p in triples if a % d == 0)
        yield d, nb, na


def degree(triples):
    return sum((a - b) * p for b, a, p in triples)


def series(triples, last):
    """Generate f_0 through f_last over the integers, keeping one sum per residue."""
    signed = Counter()
    for b, a, p in triples:
        signed[b] += b * p
        signed[a] -= a * p
    terms = [(d, v, [0] * d) for d, v in signed.items() if d <= last and v]
    prev = 1
    yield prev
    for n in range(1, last + 1):
        # At n, bucket n mod d contains f_(n-d) + f_(n-2d) + ...
        rhs = 0
        for d, v, buckets in terms:
            buckets[(n-1) % d] += prev
            rhs += v * buckets[n % d]
        prev, rem = divmod(rhs, n)
        if rem:
            raise ArithmeticError("The logarithmic derivative recurrence lost integrality")
        yield prev


def coefficient(triples, k):
    """Call after the finite counts have passed. Reciprocity shortens the recurrence."""
    if k < 0:
        raise ValueError("The coefficient index must be nonnegative")
    n = degree(triples)
    if k > n:
        return 0
    target = min(k, n-k)
    return next(islice(series(triples, target), target, target + 1))


def natural(s):
    n = int(s)
    if n < 0:
        raise ArgumentTypeError("Use a nonnegative integer")
    return n


def main():
    cli = ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(required=True, dest="mode")
    for command, names in [("symmetric", "s m a b c"), ("complementary", "s C e1 e2 e3 e4 e5")]:
        sp = sub.add_parser(command)
        for name in names.split():
            sp.add_argument(name, type=natural)
        sp.add_argument("--coeff", type=natural, metavar="K", help="also compute coefficient K")
    args = cli.parse_args()
    if args.mode == "symmetric":
        if args.m == 0:
            cli.error("The shift m must be positive")
        C = args.m + 2 * args.s + 6
        powers = (args.a, args.b, args.c, args.b, args.a)
    else:
        C = args.C
        powers = (args.e1, args.e2, args.e3, args.e4, args.e5)
    try:
        triples = positions(args.s, C, powers)
    except ValueError as e:
        cli.error(str(e))
    rows = list(tests(args.s, triples))
    print(f"s={args.s}  C={C}  powers={powers}  labels={sum(powers)}")
    table = [("modulus", "denominator", "numerator", "surplus")]
    table.extend((str(d), str(nb), str(na), str(na-nb)) for d, nb, na in rows)
    widths = [max(map(len, column)) for column in zip(*table)]
    for row in table:
        print("  ".join(col.rjust(n) for col, n in zip(row, widths)))
    failed = [d for d, nb, na in rows if nb > na]
    if failed:
        print("The quotient is not a polynomial. A deficient modulus is", failed[0])
        return
    print("Polynomial of degree", degree(triples))
    print("All coefficients are nonnegative by the five-position theorem.")
    if args.coeff is not None:
        print(f"[q^{args.coeff}] =", coefficient(triples, args.coeff))


if __name__ == "__main__":
    main()
