# Proof obligations and source map

The line numbers refer to [main.tex](main.tex) and the indicated Lean files in this release. The [audit](PROOF_AUDIT.md) records edge cases and the separate equality calculation. The [verification script](../scripts/verify.py) audits the elaborated Lean statements.

## Domains and quantifiers

- $r,s,C,a,b,c$ are nonnegative integers. The shift $m$ is a positive integer. The coefficient index $k$ is arbitrary in $\mathbb Z_{\ge0}$. The variable is $q$ in the article and $X$ in Lean.
- $A,B$ are functions on $r$ labels with positive integer values. Lean indexes them by `Fin r`. In Theorem 1, for **all** such $r,s,C,A,B$ with $s+1\le B_i\le s+5,\ A_i+B_i=C$, and for **all** $F\in\mathbb Z[X]$, the identity $(\prod_i(1-X^{B_i}))F=\prod_i(1-X^{A_i})$ implies $\forall k,\ [X^k]F\ge0$. The displayed quotient is equivalent since the denominator has constant term 1.
- In Corollary 2, fix any $s,m,a,b,c$ in the indicated domains. For all $F\in\mathbb Z[X]$ with $D_s F=D_{m+s}$, all coefficients are nonnegative. No quantification over other shifts occurs in the premise.
- $I,K,D,T,V_d(A),V_d(B)$ are sets of labels, with $I$ arbitrary and $d\ge1$. $G=G_I$ is an additive submonoid of $\mathbb Z_{\ge0}$, and $U=B(D)$ is a set of **values**. The variable $k$ in a statement about a label ranges over the labels rather than coefficient indices.
- In a collision, $x<y$ are distinct members of $U$, $g=\gcd(x,y)$, $M=A_h=C-w$ and $w=B_h$. A second target has degree $N=C-v$ and outside weight $v$. The variable $z$ is a third member of $U$ when $g\nmid z$. The letter $u$ is local, denoting a multiplier in (3) and a reflected weight in (4).

## Dependency order

The graph below lists prerequisites before dependants. The grouped arrows express implication or use.

1. Positive exponents and the polynomial identity → root counts (1) → existence of a direct target.
2. Complementarity and missingness → transfer (3). CRT → Lemma 3.
3. Lemma 3 and (3) → Lemma 4 → spacing, residue exclusion and the parity branch.
4. Target existence, (3), spacing and width → Lemma 5.
5. Complementarity, divisibility and addition → Lemma 6. Spacing, (3), the width and Lemma 6 → Lemma 7.
6. Counts (1), target transfer and Lemmas 4, 5, 7 → the labeled inequality (2).
7. Positive lists, (2) and the polynomial identity → the complete-intersection criterion → Theorem 1.
8. Five symmetric blocks and Theorem 1 → Corollary 2.

There is no dependency from the counting proof to the positivity result. The converse cyclotomic factorization and the two example certificates are separate from the main implication. The finite test uses both implications. The proof is finite for each input, without asymptotic or probabilistic claims or exchanges of limits.

## Obligation ledger

The notation “lines” in the middle column refers to the article. Each row specifies the needed hypotheses and their use.

| ID | Obligation and article location | Lean location |
|---|---|---|
| 01 | Lines 71–84 and 92–103. Positive exponents give nonzero factors and simple zeros. At every positive order $d$, divisibility gives a multiplicity inequality. | [Counts](../SymmetricFive/Counts.lean), lines 18–56 |
| 02 | Lines 107–130. Both lists are positive and equally long. It remains to show (2) for every nonempty $I$. The empty case is harmless. | [Main](../SymmetricFive.lean), lines 22–61 and [GLY](../SymmetricFive/GLY.lean), final M4C theorem |
| 03 | Lines 132–144. For all $x,y,M>0$ with $x,y\mid M$ and $t\ge0$, CRT applies when the gcd divides $t$. The strict bound $M<t+x+y$ forces $u\le t$. | [Coins](../SymmetricFive/Coins.lean), lines 21–32 |
| 04 | Lines 146–160. Fix any $I$. For each $x\in U$, the count at $x$ supplies a target. For **each** such label, $A_h>0$ allows one copy of $x$ to be removed. | [Window](../SymmetricFive/Window.lean), lines 45–66 |
| 05 | Lines 163–178. For each collision $x<y$, $g\mid C$ would allow Lemma 3 with $t=C-x$ since $C+y>M$. The positive difference $y-x$ is a multiple of $g$. | [Window](../SymmetricFive/Window.lean), lines 68–84 |
| 06 | Lines 178–193. If $g=x$, (3) applies. Otherwise $x\ge2g,\ y\ge3g,\ M\ge2y$. The width gives $A_k\ge x$ and $M<A_k+y$ for each $k$. With $g\mid A_k$, use Lemma 3 on $A_k-x$. | [Window](../SymmetricFive/Window.lean), lines 89–124 |
| 07 | Lines 190–200 and 214–224. A selected gap in residue $C$ is excluded by 06. At gcd two this leaves only even missing weights. | [Window](../SymmetricFive/Window.lean), lines 126–138 |
| 08 | Lines 202–212. Four distinct values in $U$ leave at most one outside position. Use 04 for existence and common degree, then 05 to bound separated values. | [Geometry](../SymmetricFive/Geometry.lean), lines 26–88 |
| 09 | Lines 226–235. For any positive $u,z\in G$ with $u\mid M=C-w>0$ and $w+u=2z$, $z+(M-u)$ represents $C-z$. | [Geometry](../SymmetricFive/Geometry.lean), lines 116–122 |
| 10 | Lines 238–277. Assume all collisions have gcd at least three. For each $z\in U$ outside the gcd class, equal target degrees would give three pairwise distances at least three. Distinct degrees give two disjoint pairs separated by at least three each. The remaining position is their centre. Apply 09. | [Geometry](../SymmetricFive/Geometry.lean), lines 92–166 |
| 11 | Lines 278–290. With no collision, group $D$ by value and bound its fibers by the counts at those values. Direct numerator target sets are disjoint by hypothesis. | [Hall](../SymmetricFive/Hall.lean), lines 19–47 |
| 12 | Lines 291–308. With a collision, 06 and 07 suffice if all missing weights are multiples of $g$. Otherwise 08 leaves at most one further value, and 10 permits a disjoint union on the numerator side. | [Hall](../SymmetricFive/Hall.lean), lines 49–121 |
| 13 | Lines 146–152 and 303–309. Cancel $I\cap K$ and use the criterion from 02. The count with a coefficient for each original label is also available. | [Hall](../SymmetricFive/Hall.lean), lines 125–139, [Finite](../SymmetricFive/Finite.lean), lines 21–33 and [Certificates](../Certificates.lean), lines 17–25 |
| 14 | Lines 311–320. Every positive shift gives $C=m+2s+6$. The involution $j\mapsto6-j$ preserves the multiplicities, including empty blocks. | [Pack](../SymmetricFive/Pack.lean), lines 16–51 and [Main](../SymmetricFive.lean), lines 64–80 |
| 15 | Lines 322–383. The examples use the converse to (1). Lines 101–105 also justify the short test. A divisor larger than four occurs at a unique position when present. Above $s+5$ there is no denominator contribution. | [Finite](../SymmetricFive/Finite.lean), lines 35 onward, [Certificates](../Certificates.lean), lines 28–101 and [example checks](../scripts/examples.py) |

The statement checks in [Audit.lean](../Audit.lean) use an expanded identity, the literal formula $A_i=C-B_i$, and the original four-position bound. The external algebraic proof is compiled from source. The proof ledger describes how the article and Lean statements correspond and makes no claim of an independent external review.
