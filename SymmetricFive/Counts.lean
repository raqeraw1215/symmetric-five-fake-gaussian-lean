import SymmetricFive.Window
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Separable

/-!
As in SymmetricFour.Counts, evaluate at a primitive d-th root of unity.
Here separability bounds the count in one factor and the multiset of roots
of a product supplies the sum over labels.
-/

namespace SymmetricFive

open Polynomial Finset
open scoped Classical Polynomial

variable {r d n : ℕ}

private lemma nonzero_factor (hn : 0 < n) : (1 - X ^ n : ℂ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [zero_pow hn.ne'] at h0

private lemma nonzero_prod (L : Fin r → ℕ) (pos : ∀ i, 0 < L i) :
    (∏ i, (1 - X ^ L i) : ℂ[X]) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => nonzero_factor (pos i)

private lemma count_factor {z : ℂ} (hz : IsPrimitiveRoot z d) (hn : 0 < n) :
    (1 - X ^ n : ℂ[X]).roots.count z = if d ∣ n then 1 else 0 := by
  have mem : z ∈ (1 - X ^ n : ℂ[X]).roots ↔ d ∣ n := by
    rw [mem_roots (nonzero_factor hn), IsRoot, eval_sub, eval_one, eval_pow,
      eval_X, sub_eq_zero, eq_comm, hz.pow_eq_one_iff_dvd]
  split
  · next hd =>
    refine le_antisymm ?_ (Multiset.count_pos.mpr (mem.mpr hd))
    rw [← roots_neg, neg_sub]
    exact count_roots_le_one (X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn.ne')) z
  · next hd => exact Multiset.count_eq_zero_of_notMem (mt mem.mp hd)

private lemma count_product {z : ℂ} (hz : IsPrimitiveRoot z d)
    (L : Fin r → ℕ) (pos : ∀ i, 0 < L i) :
    rootMultiplicity z (∏ i, (1 - X ^ L i)) = (multiples L d).card := by
  rw [← count_roots, roots_prod _ _ (nonzero_prod L pos), Multiset.count_bind,
    multiples, card_filter]
  change (∑ i, (1 - X ^ L i : ℂ[X]).roots.count z) = _
  exact sum_congr rfl fun i _ => count_factor hz (pos i)

/-- Polynomiality at this single choice of degrees gives every count of multiples. -/
theorem counts_of_eq (A B : Fin r → ℕ) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (F : ℤ[X]) (eqn : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i))
    (d : ℕ) (hd : 0 < d) : (multiples B d).card ≤ (multiples A d).card := by
  have e := congrArg (Polynomial.map (Int.castRingHom ℂ)) eqn
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X] at e
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← count_product hz B hb, ← count_product hz A ha]
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (nonzero_prod A ha) ⟨_, e.symm⟩ _

end SymmetricFive
