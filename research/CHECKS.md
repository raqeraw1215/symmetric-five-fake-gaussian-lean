# Exact computation

The Lean proofs handle unbounded inputs. The scripts here provide quick decisions on examples and an additional check of the mathematics. They use the Python standard library.

## At most eight tests

Let $p_j$ be the multiplicity at $x_j=s+j$, $1\le j\le5$, and let $y_j=C-x_j$ at occupied positions. For a positive integer $d$, define
$$
 \Delta_d=\sum_{j=1}^5 p_j\bigl(\mathbf 1_{d\mid y_j}-\mathbf 1_{d\mid x_j}\bigr).
$$
A polynomial requires $\Delta_d\ge0$ at every order. Conversely, the cyclotomic factorization of the quotient is $\prod_{d=1}^C\Phi_d(q)^{\Delta_d}$, since the numbers of numerator and denominator factors are equal.

Test $S=\{2,3,4\}\cup\{s+1,\ldots,s+5\}$. At $d=1$ the counts always agree. When $d>4$ occurs in the denominator, only one value $x$ in the interval is divisible by $d$. All its copies contribute to the count at $x$. The numerator multiples of $x$ are a subset of those of $d$. Thus the inequality at $x$ implies the inequality at $d$. A modulus absent from the denominator requires no test. See [the Lean reduction](../SymmetricFive/Finite.lean) and [the equivalence](../Certificates.lean).

The [command-line checker](../scripts/instance.py) accepts either form. For example,

```sh
python scripts/instance.py symmetric 5 63 1 2 2 --coeff 69
python scripts/instance.py symmetric 5 1 1 2 2
python scripts/instance.py complementary 0 6 2 1 0 1 1 --coeff 3
python scripts/instance.py symmetric 7 88 1 1000000000000 1 --coeff 26
```

The arguments following the mode are $s,m,a,b,c$ or $s,C,p_1,p_2,p_3,p_4,p_5$. The script prints a count table in both cases. It reports a deficient modulus when the input fails. Positions with zero powers impose no constraint on $C$. Without a requested coefficient, the number of arithmetic operations is bounded independently of the multiplicities and the padding. The cost of arithmetic on large integers still depends on their bit lengths.

## A coefficient without expanding the labels

Set $P=\sum_n f_nq^n$. With signed weights
$w_d=d\sum_j p_j(\mathbf 1_{x_j=d}-\mathbf 1_{y_j=d})$, logarithmic differentiation gives the formal identity
$$
  qP'(q)=P(q)\sum_{d\ge1}w_d\frac{q^d}{1-q^d},\qquad
  n f_n=\sum_{d\ge1}w_d\sum_{j\ge1,\ jd\le n}f_{n-jd}.
$$
Only the finitely many positive degrees at occupied positions enter. Each inner sum is the running total of earlier coefficients in residue $n\bmod d$. Starting with $f_0=1$, the program updates these totals and checks that each division by $n$ is exact. For a polynomial of degree $D=\sum_j p_j(y_j-x_j)$, substitution of $q^{-1}$ gives $q^D P(q^{-1})=P(q)$, so it suffices to run to $\min(k,D-k)$ for an index $0\le k\le D$. The answer above the degree is zero. There are at most ten distinct degrees to track.

For $s=7,m=88,a=c=1$ and arbitrary $b$, the coefficient at 26 is $1+\binom{b+1}{2}$. The smallest numerator degree is 96, and the only denominator sums of 26 are $8+8+10$ and $8+9+9$. This checks a large-multiplicity run without listing the labels.

## Regression ranges and methods

[The range checker](../scripts/check.py) uses the following independent comparisons.

1. Check all divisors appearing in the denominator and compare with the short test above. Separately, reject a missing singleton target using a primitive root of that order, then multiply out the numerator and divide by each $1-q^b$ in descending order. Each remainder must vanish. This second procedure uses no divisor cardinalities.
2. Expand the denominator reciprocals from degree zero and multiply by the numerator factors through the predicted degree. Compare every coefficient with descending division and with the logarithmic-derivative recurrence. Check nonnegativity, reciprocity and the evaluation at 1 after cancellation of the factors $1-q$.
3. For every subset of the occupied **values**, compute additive reachability using nonnegative steps. Check the strongest labeled subset inequality with that support, the outside-target property, the bound on missing values, the collision inequalities and the disjoint counts. If a value $x$ has $p_x$ copies, including it in a fixed support permits $2^{p_x}-1$ nonempty selections of its copies. The sum of the resulting numbers over all supports must equal $2^r$. This accounts for partial selections of a repeated block without recomputing the same monoid.

| Quantity | Symmetric sweep | Complementary sweep |
|---|---:|---:|
| Parameter tuples | 268,800 | 287,331 |
| Polynomial tuples | 22,200 | 29,649 |
| Empty products among them | 4,200 | 1,221 |
| Polynomial tuples with all five powers positive and unequal somewhere | 6,146 | 3,800 |
| Coefficients including internal zeros | 13,878,802 | 7,297,946 |
| Distinct support checks summed over tuples | 331,108 | 369,461 |
| Labeled subsets accounted for | 36,346,044 | 2,191,595 |
| Supports with three missing values and a collision | 242 | 97 |
| Supports using two disjoint counts in the selected branch | 11 | 4 |

The symmetric sweep uses $0\le s\le20,\ 1\le m\le200,\ 0\le a,b,c\le3$. The complementary sweep uses $0\le s\le10,\ s+2\le C\le2s+107$ and five independent powers from 0 through 2. Tuples with a nonpositive occupied complement are excluded. The second range includes 708 nonempty polynomial cases below $2s+7$. The sweeps can overlap. Counts refer to parameter tuples, without deduplication of equal polynomials. See the [log and coefficient digests](../logs/check.log).

The [example checker](../scripts/examples.py) verifies the examples in the paper, the four ordered offset patterns, the alternative equality calculation, selected partitions of eight-label examples and Newton's length-19 obstruction. See [the example log](../logs/examples.log). Only the explicitly stated Lean results constitute formal verification.
