import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
Five blocks of actual indices, following the Fin.append construction in
SymmetricFour.Pack. Reflection preserves the middle block of size c.
-/

namespace SymmetricFive

open Polynomial
open scoped Polynomial

/-- The five factors of D_s, with independent and possibly vanishing powers. -/
noncomputable def product5 (s a b c : ℕ) : ℤ[X] :=
  (1 - X ^ (s + 1)) ^ a * (1 - X ^ (s + 2)) ^ b * (1 - X ^ (s + 3)) ^ c *
    (1 - X ^ (s + 4)) ^ b * (1 - X ^ (s + 5)) ^ a

private def blocks (a b c x y z u v : ℕ) : Fin ((a+b) + (c+(b+a))) → ℕ :=
  Fin.append (Fin.append (fun _ : Fin a => x) (fun _ : Fin b => y))
    (Fin.append (fun _ : Fin c => z)
      (Fin.append (fun _ : Fin b => u) (fun _ : Fin a => v)))

private lemma blocks_prod (a b c x y z u v : ℕ) :
    (∏ i, (1 - X ^ blocks a b c x y z u v i) : ℤ[X]) =
    (1 - X ^ x) ^ a * (1 - X ^ y) ^ b * (1 - X ^ z) ^ c *
      (1 - X ^ u) ^ b * (1 - X ^ v) ^ a := by
  simp only [blocks, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- The reversed shifted numerator and the original denominator have
the same sum at every label. -/
theorem pack (s m a b c : ℕ) :
    ∃ r : ℕ, ∃ A B : Fin r → ℕ,
      (∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5) ∧
      (∀ i, A i + B i = m + 2*s + 6) ∧
      (∏ i, (1 - X ^ B i) : ℤ[X]) = product5 s a b c ∧
      (∏ i, (1 - X ^ A i) : ℤ[X]) = product5 (m+s) a b c := by
  refine ⟨(a+b) + (c+(b+a)),
    blocks a b c (m+s+5) (m+s+4) (m+s+3) (m+s+2) (m+s+1),
    blocks a b c (s+1) (s+2) (s+3) (s+4) (s+5),
    ?_, ?_, blocks_prod .., ?_⟩
  · simp only [Fin.forall_fin_add, blocks, Fin.append_left, Fin.append_right]
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩,
      fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · simp only [Fin.forall_fin_add, blocks, Fin.append_left, Fin.append_right]
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩,
      fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  · rw [blocks_prod, product5]
    ac_rfl

end SymmetricFive
