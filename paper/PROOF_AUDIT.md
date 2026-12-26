# Proof audit

**Scope.** This is a mathematical and formal correspondence check for [the six-page article](main.pdf), dated 26 December 2026. The [obligation ledger](PROOF_SKELETON.md) gives the dependencies, statements and location pointers. The evidence consists of the Lean checks, the arguments below and exact arithmetic tests. An external cross-model review service was unavailable. No independent referee verdict is claimed.

## 1. Starting assumptions

The denominator is a product of polynomials of constant term 1, even for an empty list. Thus the quotient premise in the article agrees with the identity in Lean. Both lists have the same finite number of terms. Every $B_i$ is positive. The stronger theorem assumes $A_i>0$ at each actual label. The requested bound implies $A_i\ge s+2$. The factors with exponent zero in the symmetric product are 1, implemented by empty label blocks.

The counts at a primitive root use simple zeros. The integer identity maps to the complex polynomial ring, where the numerator is nonzero. In the other direction every $1-X^n$ contributes one minus sign and one copy of $\Phi_d$ for each divisor $d\mid n$. The signs $(-1)^r$ cancel. For positive lists paired to $C$ the factorization can be taken over $1\le d\le C$. The input test needs only $1\le d\le s+5$, since at every larger modulus the denominator count is zero. The [finite proof](../SymmetricFive/Finite.lean) uses natural subtraction only after checking that the surplus is nonnegative.

In fact $d=1$ is automatic, and any $d>4$ dividing a weight occurs at a unique value $x$ in the interval. This gives $V_d(B)=V_x(B)$, with all copies of $x$, and $V_x(A)\subseteq V_d(A)$. Thus at most eight moduli suffice. [The certificate theorem](../Certificates.lean) shows equivalence to existence of the nonnegative polynomial over the integers. This bounds the number of divisibility tests per instance, with no bound on the multiplicities themselves.

## 2. Shared targets and the strict inequality

For $x=B_i$ missing and $M=A_h$ a target, $M>0$ and $x\mid M$, so $M-x$ is a nonnegative multiple of $x$. Consequently $C-x=(M-x)+B_h$ excludes $B_h\in G$. This holds for every label with that same degree, with no choice of a preferred copy.

Let $x<y$ collide and put $g=\gcd(x,y)$.

1. If $g\mid C$, then $C-x$ is a positive multiple of $g$ and $(C-x)+x+y=C+y>M$. The two-generator lemma contradicts missingness. Thus $g\nmid C$, $g\ge2$, and $g\le y-x\le4$.
2. If $g=x$, every multiple counted at $g$ is already a direct target. The tempting strict inequality $M<A_k+y$ can fail in this branch. With $B=(1,2,4,5)$, $C=9$, $I$ selecting 2 and 4, we have $M=8$, $A_4=4$, $y=4$. The quotient reduces to $(1+q^2+q^4+q^6)(1+q+\cdots+q^6)$.
3. If $g<x$, then $x\ge2g,\ y\ge x+g\ge6$. Since $y\mid M$ and $M=y$ would force $x\mid y$, we get $M\ge2y$. It follows that $A_k\ge M-4\ge2y-4\ge x$ and $M\le A_k+4<A_k+y$. At $g\mid A_k$ we can therefore apply the two-generator lemma to $t=A_k-x$. Adding $x$ gives $A_k\in G$, and adding $B_k$ would represent the missing $C-x$. Thus $B_k\notin G$, in particular $k\notin I$.
4. A missing value congruent to $C\bmod g$ would have a represented complement by step 3 or step 2. For $g=2$, this excludes odd missing values because $C$ is odd.

The strict inequality in the generator lemma itself cannot be relaxed for general inputs. For $x=2,\ y=3,\ M=6,\ t=1$, its right side is exactly $6$, and 1 is absent from the monoid.

## 3. Three missing values, shared degrees and reflection

If four values were missing, every target would have to be at the same outside value. All four would divide the same positive degree. Their successive gaps would be at least two, giving span at least six. There can therefore be at most three missing values, even without first choosing a collision.

The article minimizes the collision gcd among pairs in $U$. Formally, Lean first asks whether any two labels with weights in $G$ and complements outside $G$ collide with gcd two. Such a pair controls all missing labels, even if it was found outside $D$. If none exists, every collision under consideration has gcd at least three. This suffices for the same argument. In particular, the proof never chooses an arbitrary gcd-four pair when another collision of gcd two could account for the entire deficit.

For $z$ outside the gcd class let $N=C-v$ be divisible by both $z$ and $g$, and $M=C-w$ the common target of $x,y$. If $M=N$, all three divide that degree, even when the target labels differ. Pairwise gaps at least three contradict span four. Prioritizing gcd two is necessary for this argument. For instance, the symmetric list $B=(2,3,3,4,5,5,6)$, $C=15$, has two copies of degree $12$ that all of $2,4,6$ divide. These three are missing for the subset of even weights. The gcd-two branch handles it.

If $M\ne N$, then $|w-v|\ge g$. The outside weights $w,v$ cannot equal any of $x,y,z$. An endpoint pair of gap four leaves a span of two, excluding a second gap of three or more. Hence both gaps are three, $z=L+2$ where $L=s+1$, and $\{x,y\}$ and $\{w,v\}$ are the two pairs $\{L,L+3\}$, $\{L+1,L+4\}$ in some order. This deduction forces all five positions to be present only in the hypothetical overlap. It never presupposes full support. Reflecting $w$ about $z$ produces one of the divisors $x,y$ of $M$. The identity $C-z=z+(M-(2z-w))$ then contradicts missingness.

## 4. Independent check of the proposed equality calculation

This section explains the alternative route in the problem statement. The main proof and Lean use reflection and do not need the following divisibility reduction.

In the two arrangements above let $H=\operatorname{lcm}(x,y)=xy/3$, $u=2z-w$, and $t=C-x-2z=M-x-u$. We have $u\in\{x,y\}$ and $3\mid t$ as an integer. There are two orders for the outside values in each arrangement.

- If $w$ is the larger outside weight, then $u=x$. Thus $t=M-2x$ is a nonnegative multiple of $x$, since $M$ is a multiple of $x$ strictly larger than $x$. Here $t+x+y=M+3>H$.
- If $w$ is the smaller outside weight, then $u=y$, $N=M-3$, and $t+x+y=M$. If $M>H$, then $M\ge2H$. We have the explicit representation $t=(H-x)+(M-H-y)$, a sum of nonnegative multiples of $x$ and $y$. Thus in every strict case $C-x=2z+t\in G$.
- Equality with $H$ is possible in the calculation only when $w$ is smaller and $M=H$. One should not assume $t\ge0$ merely from the formula $H-x-y$. Instead $z\mid N$ gives $z\mid 3N=xy-9$. In the two orientations $(x,y)=(z-2,z+1)$ or $(z-1,z+2)$, so $xy\equiv-2\pmod z$. Hence $z\mid11$. Since $z=L+2\ge3$, $z=11$.
- At $z=11$ the pair $(10,13)$ has gcd one. The other pair gives $(x,y,w,v,M,N,C)=(9,12,10,13,36,33,46)$. The five degrees are $37,36,35,34,33$. Neither 10 nor 13 divides any of these degrees. Both outside weights must occur, so the original counts fail at both moduli, regardless of repetitions. Also $C-z=35=11+2\cdot12$ directly contradicts missingness.

The [example checks](../scripts/examples.py) enumerate all four ordered offset patterns and test the surviving equality candidate.

## 5. Multiplicities, ambient rings and stress tests

In the no-collision case the fibers of $D\to U$ count actual labels. A fiber has size at most the denominator count at its value. The corresponding numerator sets are pairwise disjoint. In the two-count case the denominator union only needs subadditivity, whereas the numerator union uses equality of cardinalities from disjointness. No argument counts distinct numerical values in place of the required labeled cardinality.

The [principal proof](../SymmetricFive.lean) uses the finitely supported sums of the Open Math Agents criterion. The additional [certificate module](../Certificates.lean) gives the same inequality written with $f_i$ for each label in $I$. The criterion is applied over the rational numbers. Mapping integer polynomials preserves the product identity and casts each coefficient into the rationals, which reflects nonnegativity. The regular-sequence argument is part of the imported proof source, without an added assumption.

The [test log](../logs/check.log) records two separate parameter ranges. A third check uses the logarithmic derivative as explained in the [computational notes](../research/CHECKS.md). A direct division from the leading term and an expansion from the constant term agree on the polynomial cases. For a selected support $S$, the monoid is fixed and the largest subset with that support contains all copies. Consequently reachability for that support tests the strongest inequality among the $\prod_{x\in S}(2^{e_x}-1)$ labeled selections with that support. The totals in the log count those selections, without representing them as separate monoid computations.

Additional tests include the empty product, small padding, vanishing blocks, repeated targets, a quotient with positive complements below $2s+7$, and the length-19 obstruction from Newton. In the example $C=61$ there are 16 ordered nontrivial splits into two polynomial complementary sublists. The no-split argument in the article is only for $C=79$, for which all 254 ordered splits fail. The [example log](../logs/examples.log) records these contrasts and checks the linear divisor-count formulas at $s=7,m=88$.
