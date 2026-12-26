import SymmetricFive

open Polynomial Finset
open scoped Polynomial Classical

#print SymmetricFive.product5
#print SymmetricFive.Window
#print M4A.inSemigroup
#check SymmetricFive.semigroup_five
#check SymmetricFive.complementary_five_of_pos
#check SymmetricFive.complementary_five
#check SymmetricFive.symmetric_five

namespace StatementAudit

/-- All ten factors are visible in this statement. -/
theorem expanded_symmetric (s m a b c : ℕ) (hm : 0 < m) (F : ℤ[X])
    (h : (1 - X ^ (s + 1)) ^ a * (1 - X ^ (s + 2)) ^ b *
         (1 - X ^ (s + 3)) ^ c * (1 - X ^ (s + 4)) ^ b *
         (1 - X ^ (s + 5)) ^ a * F =
         (1 - X ^ (m + s + 1)) ^ a * (1 - X ^ (m + s + 2)) ^ b *
         (1 - X ^ (m + s + 3)) ^ c * (1 - X ^ (m + s + 4)) ^ b *
         (1 - X ^ (m + s + 5)) ^ a) :
    ∀ k : ℕ, 0 ≤ F.coeff k :=
  SymmetricFive.symmetric_five s m a b c hm F h

/-- Supply just the original list. Natural subtraction is exact by the bounds. -/
theorem expanded_complementary (r s C : ℕ) (large : 2*s + 7 ≤ C) (B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (F : ℤ[X]) (h : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ (C - B i))) :
    ∀ k : ℕ, 0 ≤ F.coeff k :=
  SymmetricFive.complementary_five (fun i => C - B i) B bounds
    (fun i => Nat.sub_add_cancel (by have := bounds i; omega)) large F h

/-- The older four-position conclusion follows at its original lower bound. -/
theorem four_positions (r s C : ℕ) (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 4)
    (comp : ∀ i, A i + B i = C) (large : 2*s + 6 ≤ C)
    (F : ℤ[X]) (h : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i)) :
    ∀ k : ℕ, 0 ≤ F.coeff k :=
  SymmetricFive.complementary_five_of_pos (s := s) A B
    (fun i => by have := bounds i; omega) comp
    (fun i => by have := bounds i; have := comp i; omega) F h

end StatementAudit

#print axioms SymmetricFive.counts_of_eq
#print axioms SymmetricFive.coins
#print axioms SymmetricFive.Window.obstruction
#print axioms SymmetricFive.Window.spacing
#print axioms SymmetricFive.Window.room
#print axioms SymmetricFive.Window.collision
#print axioms SymmetricFive.Window.avoids
#print axioms SymmetricFive.Window.even
#print axioms SymmetricFive.Window.three_values
#print axioms SymmetricFive.Window.reflection
#print axioms SymmetricFive.Window.disjoint_targets
#print axioms SymmetricFive.Window.missing_count
#print axioms SymmetricFive.Window.hall
#print axioms SymmetricFive.semigroup_five
#print axioms M4C.gly_positivity
#print axioms SymmetricFive.pack
#print axioms SymmetricFive.complementary_five_of_pos
#print axioms SymmetricFive.complementary_five
#print axioms SymmetricFive.symmetric_five
#print axioms StatementAudit.expanded_symmetric
#print axioms StatementAudit.expanded_complementary
#print axioms StatementAudit.four_positions
