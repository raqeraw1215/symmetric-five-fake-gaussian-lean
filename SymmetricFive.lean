import SymmetricFive.Counts
import SymmetricFive.Pack
import SymmetricFive.Hall
import SymmetricFive.GLY

/-!
# Five consecutive complementary weights

The main results are `complementary_five_of_pos`, `complementary_five`
and `symmetric_five`. The counting argument uses ordinary additive
submonoids. We instantiate it with the precise finitely supported
representations in the Open Math Agents complete-intersection theorem.
The polynomial coefficient transfer follows SymmetricFour.lean.
-/

namespace SymmetricFive

open Finset Polynomial
open scoped Classical Polynomial

/-- The monoid of the finite sums in the complete-intersection criterion. -/
private def generated (S : Finset ℕ) : AddSubmonoid ℕ where
  carrier := {n | M4A.inSemigroup S n}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul ..)⟩
    intro z hz
    exact (mem_union.mp (Finsupp.support_add hz)).elim (hf z) (hg z)

private lemma generator {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ∈ generated S := by
  refine ⟨Finsupp.single x 1, ?_, by simp⟩
  intro y hy
  have e : y = x := by simpa using hy
  exact e.symm ▸ hx

/-- Divisibility counts imply the semigroup inequalities, with repetitions
on both sides and including the empty subset. -/
theorem semigroup_five {r s C : ℕ} {A B : Fin r → ℕ} (W : Window s C A B)
    (I : Finset (Fin r)) :
    I.card ≤ (univ.filter fun k => M4A.inSemigroup (I.image B) (A k)).card := by
  exact W.hall I (generated (I.image B)) fun i hi => generator (mem_image_of_mem B hi)

/-- No lower bound on the common sum beyond positivity of every A i is needed. -/
theorem complementary_five_of_pos {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (pos : ∀ i, 0 < A i)
    (F : ℤ[X]) (hF : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i)) :
    ∀ k : ℕ, 0 ≤ F.coeff k := by
  have hb : ∀ i, 0 < B i := fun i => (Nat.succ_pos s).trans_le (bounds i).1
  have W : Window s C A B := ⟨bounds, comp, pos, counts_of_eq A B pos hb F hF⟩
  have eqQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hF
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X] at eqQ
  intro k
  have hk := M4C.gly_positivity A B pos hb (fun I _ => semigroup_five W I)
    (F.map (Int.castRingHom ℚ)) ((mul_comm ..).trans eqQ) k
  rw [coeff_map] at hk
  change 0 ≤ (F.coeff k : ℚ) at hk
  exact_mod_cast hk

/-- Arbitrary lists in five consecutive positive positions, with common
sum at least 2s+7. No symmetry or bound on the list length is required. -/
theorem complementary_five {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (large : 2*s + 7 ≤ C)
    (F : ℤ[X]) (hF : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i)) :
    ∀ k : ℕ, 0 ≤ F.coeff k :=
  complementary_five_of_pos A B bounds comp
    (fun i => by have := bounds i; have := comp i; omega) F hF

/-- Gatzweiler–Krattenthaler Conjecture 3 for the vector
(0^s, a, b, c, b, a, 0^s) at any one positive shift m. -/
theorem symmetric_five (s m a b c : ℕ) (hm : 0 < m) (F : ℤ[X])
    (hF : product5 s a b c * F = product5 (m+s) a b c) :
    ∀ k : ℕ, 0 ≤ F.coeff k := by
  obtain ⟨r, A, B, bounds, comp, den, num⟩ := pack s m a b c
  apply complementary_five A B bounds comp (by omega) F
  rw [den, num, hF]

end SymmetricFive
