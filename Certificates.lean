import SymmetricFive
import SymmetricFive.Finite

/-!
Supplement to the main proof. The first theorem uses a separate coefficient
at every label for semigroup membership. The second produces a nonnegative
quotient from finite arithmetic data, illustrated at C = 61 and C = 79.
-/

namespace SymmetricFive

open Polynomial Finset
open scoped Polynomial Classical

/-- All subset sums in the original labeled convention, directly from the
polynomial identity. There is no need to assume any semigroup inequality. -/
theorem labeled_semigroup {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (pos : ∀ i, 0 < A i)
    (F : ℤ[X]) (hF : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i))
    (I : Finset (Fin r)) :
    I.card ≤ (univ.filter fun k => ∃ f : Fin r → ℕ, ∑ i ∈ I, f i * B i = A k).card := by
  have hb : ∀ i, 0 < B i := fun i => (Nat.succ_pos s).trans_le (bounds i).1
  have W : Window s C A B := ⟨bounds, comp, pos, counts_of_eq A B pos hb F hF⟩
  exact W.labeled_sums I

/-- A finite certificate of existence and coefficientwise positivity. -/
theorem certified_five {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (pos : ∀ i, 0 < A i)
    (counts : ∀ d, 0 < d → d ≤ s + 5 → (multiples B d).card ≤ (multiples A d).card) :
    ∃ F : ℤ[X], (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i) ∧
      ∀ k : ℕ, 0 ≤ F.coeff k := by
  obtain ⟨F, e⟩ := polynomial_of_counts bounds comp pos counts
  exact ⟨F, e, complementary_five_of_pos A B bounds comp pos F e⟩

/-- The quotient is a polynomial with nonnegative integer coefficients
exactly when the counts at the test moduli hold. There are at most eight. -/
theorem eight_tests_iff {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (pos : ∀ i, 0 < A i) :
    (∀ d ∈ testModuli s, (multiples B d).card ≤ (multiples A d).card) ↔
    ∃ F : ℤ[X], (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i) ∧
      ∀ k : ℕ, 0 ≤ F.coeff k := by
  constructor
  · exact fun tests => certified_five A B bounds comp pos fun d hd _ =>
      counts_from_tests bounds tests d hd
  · rintro ⟨F, eqn, _⟩ d hd
    have hb : ∀ i, 0 < B i := fun i => (Nat.succ_pos s).trans_le (bounds i).1
    exact counts_of_eq A B pos hb F eqn d (testModuli_pos hd)

private def denom61 : Fin 8 → ℕ := ![4, 5, 5, 6, 6, 7, 7, 8]
private def numer61 : Fin 8 → ℕ := ![57, 56, 56, 55, 55, 54, 54, 53]

/-- The first example of the paper, including polynomiality.
A kernel computation checks the eight finite counts, never a coefficient cutoff. -/
theorem example_61 :
    ∃ F : ℤ[X], product5 3 1 2 2 * F = product5 (49+3) 1 2 2 ∧
      ∀ k : ℕ, 0 ≤ F.coeff k := by
  have ok : ∀ d, 0 < d → d ≤ 3 + 5 →
      (multiples denom61 d).card ≤ (multiples numer61 d).card := by
    intro d pos le
    interval_cases d <;> decide
  obtain ⟨F, eqn, nonneg⟩ := certified_five (s := 3) (C := 61) numer61 denom61
    (by decide) (by decide) (by decide) ok
  have d : (∏ i, (1 - X ^ denom61 i) : ℤ[X]) = product5 3 1 2 2 := by
    simp [denom61, Fin.prod_univ_succ, product5, pow_two, mul_assoc]
  have n : (∏ i, (1 - X ^ numer61 i) : ℤ[X]) = product5 (49+3) 1 2 2 := by
    simp [numer61, Fin.prod_univ_succ, product5, pow_two]
    ac_rfl
  exact ⟨F, by rw [← d, ← n, eqn], nonneg⟩

private def denom79 : Fin 8 → ℕ := ![6, 7, 7, 8, 8, 9, 9, 10]
private def numer79 : Fin 8 → ℕ := ![73, 72, 72, 71, 71, 70, 70, 69]

/-- The second example of the paper, including polynomiality.
A kernel computation checks the ten finite counts, never a coefficient cutoff. -/
theorem example_79 :
    ∃ F : ℤ[X], product5 5 1 2 2 * F = product5 (63+5) 1 2 2 ∧
      ∀ k : ℕ, 0 ≤ F.coeff k := by
  have ok : ∀ d, 0 < d → d ≤ 5 + 5 →
      (multiples denom79 d).card ≤ (multiples numer79 d).card := by
    intro d pos le
    interval_cases d <;> decide
  obtain ⟨F, eqn, nonneg⟩ := certified_five (s := 5) (C := 79) numer79 denom79
    (by decide) (by decide) (by decide) ok
  have d : (∏ i, (1 - X ^ denom79 i) : ℤ[X]) = product5 5 1 2 2 := by
    simp [denom79, Fin.prod_univ_succ, product5, pow_two, mul_assoc]
  have n : (∏ i, (1 - X ^ numer79 i) : ℤ[X]) = product5 (63+5) 1 2 2 := by
    simp [numer79, Fin.prod_univ_succ, product5, pow_two]
    ac_rfl
  exact ⟨F, by rw [← d, ← n, eqn], nonneg⟩

end SymmetricFive

#print axioms SymmetricFive.Window.labeled_sums
#print axioms SymmetricFive.testModuli_card
#print axioms SymmetricFive.counts_from_tests
#print axioms SymmetricFive.polynomial_of_counts
#print axioms SymmetricFive.eight_tests_iff
#print axioms SymmetricFive.labeled_semigroup
#print axioms SymmetricFive.certified_five
#print axioms SymmetricFive.example_61
#print axioms SymmetricFive.example_79
