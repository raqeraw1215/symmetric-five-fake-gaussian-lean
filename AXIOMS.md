# Lean verification and axiom dependencies

**Verified statements.** The main proof is in [SymmetricFive.lean](SymmetricFive.lean). The unrestricted number of factors is encoded by a free natural number `r`. Both degree functions have domain `Fin r`. The symmetric proof instantiates the labels with five labeled blocks of sizes $a,b,c,b,a$, with equal reflected sizes by definition. There is no nonemptiness or positive-exponent assumption on those blocks.

## Statement audit

| Declaration in `SymmetricFive` | Premises | Conclusion |
|---|---|---|
| `complementary_five_of_pos` | Every weight in $[s+1,s+5]$, each paired sum $C$, positive numerator degrees, integer polynomial identity | $0\le [X^k]F$ for all natural $k$ |
| `complementary_five` | Same window, common sum $C\ge2s+7$, integer polynomial identity | The same coefficient inequalities |
| `symmetric_five` | $s,m,a,b,c$ natural, $m>0$, integer polynomial identity $D_s F=D_{m+s}$ | The same coefficient inequalities |
| `semigroup_five` | The window data, complementarity, positivity and all divisibility counts | The subset inequality for every label set, with finite sums indexed by the distinct values |
| `labeled_semigroup` | Positive complementary data and the integer polynomial identity | The same subset inequality with an explicit natural coefficient for each original label |
| `eight_tests_iff` | Positive complementary data in the five positions | Counts on the test set are equivalent to the existence of a nonnegative integer polynomial satisfying the identity |
| `example_61`, `example_79` | None | Polynomiality and coefficientwise nonnegativity for the two displayed eight-label instances |

[Audit.lean](Audit.lean) rechecks the symmetric identity with ten explicit factors, the complementary expression with an explicit subtraction, and the previous four-position conclusion at $C\ge2s+6$. It prints the definitions of `product5`, `Window`, and the semigroup used by the algebraic criterion. The only counting field in `Window` is the elementary inequality on multiples. It is proved from the polynomial identity before applying the combinatorial theorem. In [Certificates.lean](Certificates.lean) the finite counts for the examples are evaluated by ordinary `decide`, whose proofs are checked in the kernel. No numerical coefficient bound is involved.

## Recorded dependencies

```text
'SymmetricFive.complementary_five_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SymmetricFive.complementary_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'SymmetricFive.symmetric_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [complete axiom log](logs/axioms.log) contains 31 printed lists from the audit and certificate files. The verification script checks that each requested declaration appears, compares the names with the expected entries, and rejects dependencies outside the three above. These are propositional extensionality, classical choice and quotient soundness. No new mathematical axiom or proof placeholder was used. In particular, the complete-intersection implication is a compiled proof, with its own dependency report for `M4C.gly_positivity`.

## Build and replay

- Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) also pins the other eight packages. The verification script checks the Git revision of each dependency.
- The [clean build](logs/build.log) records the source SHA-256 values, the package-scoped Lake clean, absence of project object files before compilation, and successful build of both targets. The test copy reused cached dependencies. It did not reuse old theorem objects.
- The [project replay](logs/kernel.log) uses Lean's bundled `leanchecker` on `SymmetricFive`, `Audit` and `Certificates`. It checks the declarations of each of the 11 local modules against that module's imports. The recorded list must agree exactly with the module names obtained from source paths. See [LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/LeanChecker.lean) and [Lean.Replay](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Replay.lean) for the checking procedure.
- The [additional fresh replay](logs/fresh.log) ran `lake env leanchecker --verbose --fresh Audit` and exited successfully after 1,687 seconds. It replayed the transitive environment of the principal proof and statement checks from an empty environment, using the bundled checker's replay rules. This run started from the first clean build of the main library. All nine local Lean sources in the `Audit` import graph have the same SHA-256 values in that build and the final clean build. Neither supplementary module is imported by `Audit`. The final clean build and the separate project replay cover those two modules as well.
- The default replay and the additional fresh-environment option use the same Lean kernel. Neither is an independent implementation of the kernel. The verification concerns the Lean statements. It does not mechanically certify the historical assessment, typesetting or Python programs.

## Reproduction

Use the pinned Lean toolchain on PATH. On a fresh checkout run `lake exe cache get` before `python scripts/verify.py`. This cleans only this package and retains the dependencies. The option `--fresh-replay` additionally runs `lake env leanchecker --verbose --fresh Audit` on the principal statements and their transitive imports. The supplementary files `Finite.lean` and `Certificates.lean` are outside the import graph of `Audit` and are checked in the project replay. The fresh option is substantially more demanding than the default replay.
