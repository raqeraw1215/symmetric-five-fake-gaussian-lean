import SymmetricFive.Hall
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Explicit subset sums and a finite polynomiality test

These supplementary statements expose the labeled coefficients in a
semigroup representation and construct the polynomial from finitely many
counts. The main implication from polynomiality does not rely on this file.
-/

namespace SymmetricFive

open Finset Polynomial
open scoped Classical Polynomial

variable {r s C N : ℕ} {A B : Fin r → ℕ}

/-- An alternative statement with one natural coefficient for each label,
even if several labels carry the same weight. -/
theorem Window.labeled_sums (W : Window s C A B) (I : Finset (Fin r)) :
    I.card ≤ (univ.filter fun k => ∃ f : Fin r → ℕ, ∑ i ∈ I, f i * B i = A k).card := by
  let G : AddSubmonoid ℕ := {
    carrier := {n | ∃ f : Fin r → ℕ, ∑ i ∈ I, f i * B i = n}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨fun i => f i + g i, by simp [add_mul, sum_add_distrib]⟩ }
  have gen : ∀ i ∈ I, B i ∈ G := by
    intro i hi
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_mul, hi]
  exact W.hall I G gen

private lemma factorization (L : Fin r → ℕ) (hp : ∀ i, 0 < L i)
    (bound : ∀ i, L i ≤ N) :
    (∏ i, (1 - X ^ L i) : ℤ[X]) =
      (-1)^r * ∏ d ∈ Icc 1 N, (cyclotomic d ℤ) ^ (multiples L d).card := by
  have divs (i : Fin r) : (Icc 1 N).filter (· ∣ L i) = (L i).divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, (hp i).ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 (hp i), (Nat.le_of_dvd (hp i) h.1).trans (bound i)⟩, h.1⟩⟩
  calc
    _ = ∏ i, ((-1 : ℤ[X]) * ∏ d ∈ Icc 1 N, if d ∣ L i then cyclotomic d ℤ else 1) := by
      apply prod_congr rfl
      intro i _
      rw [← prod_filter, divs, prod_cyclotomic_eq_X_pow_sub_one (hp i), neg_one_mul, neg_sub]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_comm]
      congr 1
      refine prod_congr rfl fun d _ => ?_
      rw [← prod_filter, prod_const]
      rfl

/-- At most eight moduli, independent of the size of the parameters. -/
def testModuli (s : ℕ) : Finset ℕ := Icc 2 4 ∪ Icc (s + 1) (s + 5)

theorem testModuli_card (s : ℕ) : (testModuli s).card ≤ 8 := by
  apply (card_union_le ..).trans
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

lemma testModuli_pos {d : ℕ} (hd : d ∈ testModuli s) : 0 < d := by
  simp only [testModuli, mem_union, mem_Icc] at hd
  omega

/-- A modulus greater than the diameter divides at most one distinct
weight x. Its count follows from the count at x, including all copies. -/
theorem counts_from_tests (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (tests : ∀ d ∈ testModuli s, (multiples B d).card ≤ (multiples A d).card)
    (d : ℕ) (hd : 0 < d) : (multiples B d).card ≤ (multiples A d).card := by
  by_cases one : d = 1
  · simp [one, multiples]
  by_cases small : d ≤ 4
  · exact tests d (mem_union.mpr (Or.inl (mem_Icc.mpr ⟨by omega, small⟩)))
  rcases (multiples B d).eq_empty_or_nonempty with empty | ⟨i, hi⟩
  · simp [empty]
  have di := mem_multiples.mp hi
  have chk := tests (B i) (mem_union.mpr (Or.inr (mem_Icc.mpr (bounds i))))
  have sub : multiples B d ⊆ multiples B (B i) := by
    intro j hj
    have dj := mem_multiples.mp hj
    have := bounds i
    have := bounds j
    rcases lt_trichotomy (B i) (B j) with lt | eq | gt
    · have := multiple_gap di dj lt
      omega
    · exact mem_multiples.mpr (dvd_of_eq eq)
    · have := multiple_gap dj di gt
      omega
  exact (card_le_card sub).trans (chk.trans (card_le_card fun k hk =>
    mem_multiples.mpr (dvd_trans di (mem_multiples.mp hk))))

/-- The finite counts through the largest possible denominator suffice.
The witness is the product of the surplus cyclotomic factors. -/
theorem polynomial_of_counts (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5)
    (comp : ∀ i, A i + B i = C) (ha : ∀ i, 0 < A i)
    (counts : ∀ d, 0 < d → d ≤ s + 5 → (multiples B d).card ≤ (multiples A d).card) :
    ∃ F : ℤ[X], (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i) := by
  have hb : ∀ i, 0 < B i := fun i => (Nat.succ_pos s).trans_le (bounds i).1
  have ba : ∀ i, A i ≤ C := fun i => by have := comp i; omega
  have bb : ∀ i, B i ≤ C := fun i => by have := comp i; omega
  refine ⟨∏ d ∈ Icc 1 C,
    (cyclotomic d ℤ) ^ ((multiples A d).card - (multiples B d).card), ?_⟩
  rw [factorization B hb bb, factorization A ha ba, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun d hd => ?_
  have le : (multiples B d).card ≤ (multiples A d).card := by
    by_cases small : d ≤ s + 5
    · exact counts d (mem_Icc.mp hd).1 small
    have empty : multiples B d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact small ((Nat.le_of_dvd (hb i) (mem_multiples.mp hi)).trans (bounds i).2)
    simp [empty]
  rw [← pow_add, Nat.add_sub_of_le le]

end SymmetricFive
