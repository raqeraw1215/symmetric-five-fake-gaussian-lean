import SymmetricFive.Coins
import Mathlib.Data.Fintype.Basic

/-!
The missing-label method comes from SymmetricFour.Window. We assume only
positivity of the complements. A shared target has enough room even in
diameter four, once the case where x divides y has been separated.
-/

namespace SymmetricFive
open Finset

variable {r s C : ℕ} {A B : Fin r → ℕ}

def multiples (L : Fin r → ℕ) (d : ℕ) : Finset (Fin r) :=
  univ.filter fun i => d ∣ L i

@[simp] lemma mem_multiples {L : Fin r → ℕ} {d : ℕ} {k : Fin r} :
    k ∈ multiples L d ↔ d ∣ L k := by
  simp [multiples]

structure Window (s C : ℕ) (A B : Fin r → ℕ) : Prop where
  bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 5
  comp : ∀ i, A i + B i = C
  pos : ∀ i, 0 < A i
  counts : ∀ d, 0 < d → (multiples B d).card ≤ (multiples A d).card

/-- A missing label has a weight in G and a complement outside G. -/
structure Missing (A B : Fin r → ℕ) (G : AddSubmonoid ℕ) (i : Fin r) : Prop where
  weight : B i ∈ G
  gap : A i ∉ G

/-- Here i and j are ordered by their values. Their common target is h. -/
structure Collision (A B : Fin r → ℕ) (G : AddSubmonoid ℕ) (i j h : Fin r) : Prop where
  left : Missing A B G i
  right : Missing A B G j
  lt : B i < B j
  dx : B i ∣ A h
  dy : B j ∣ A h

namespace Window
variable (W : Window s C A B) {G : AddSubmonoid ℕ} {i j h k : Fin r}
include W

lemma posB (i : Fin r) : 0 < B i := (Nat.succ_pos s).trans_le (W.bounds i).1

lemma target (i : Fin r) : ∃ h, B i ∣ A h := by
  have hi : i ∈ multiples B (B i) := mem_multiples.mpr (dvd_refl _)
  have hp := (card_pos.mpr ⟨i, hi⟩).trans_le (W.counts _ (W.posB i))
  obtain ⟨h, hh⟩ := card_pos.mp hp
  exact ⟨h, mem_multiples.mp hh⟩

/-- Subtracting one copy of a divisor leaves another represented degree. -/
lemma remainder_mem (bi : B i ∈ G) (d : B i ∣ A h) :
    A h - B i ∈ G ∧ B i ≤ A h :=
  ⟨multiple_mem bi (Nat.dvd_sub d (dvd_refl _)), Nat.le_of_dvd (W.pos h) d⟩

/-- Each direct target contributes a represented degree at an outside weight. -/
lemma external (mi : Missing A B G i) (d : B i ∣ A h) :
    A h ∈ G ∧ B h ∉ G := by
  refine ⟨multiple_mem mi.weight d, fun bh => mi.gap ?_⟩
  obtain ⟨mem, le⟩ := W.remainder_mem mi.weight d
  have := W.comp i
  have := W.comp h
  rw [show A i = A h - B i + B h by omega]
  exact G.add_mem mem bh

lemma obstruction (p : Collision A B G i j h) : ¬ (B i).gcd (B j) ∣ C := by
  intro d
  have ci := W.comp i
  have ch := W.comp h
  rw [← ci] at d
  have di := (Nat.dvd_add_left (Nat.gcd_dvd_left (B i) (B j))).mp d
  apply p.left.gap
  exact coins (W.posB i) (W.posB j) p.left.weight p.right.weight (W.pos h)
    p.dx p.dy di (by have := W.posB j; omega)

lemma spacing (p : Collision A B G i j h) :
    2 ≤ (B i).gcd (B j) ∧ B i + (B i).gcd (B j) ≤ B j := by
  have gp := Nat.gcd_pos_of_pos_left (B j) (W.posB i)
  have gn : (B i).gcd (B j) ≠ 1 := by
    intro eq
    exact W.obstruction p (by rw [eq]; exact one_dvd C)
  exact ⟨by omega, multiple_gap (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) p.lt⟩

/-- For a proper gcd, x ≥ 2g and y ≥ 3g ≥ 6. Moreover M ≥ 2y,
since M = y would force x to divide y. These two bounds replace
the diameter-three and lower-complement assumptions. -/
lemma room (p : Collision A B G i j h) (proper : (B i).gcd (B j) ≠ B i)
    (k : Fin r) : B i ≤ A k ∧ A h < A k + B j := by
  obtain ⟨hg, space⟩ := W.spacing p
  have gl := Nat.gcd_dvd_left (B i) (B j)
  have gx := Nat.le_of_dvd (W.posB i) gl
  have twice := double_le gl (lt_of_le_of_ne gx proper)
  have le := Nat.le_of_dvd (W.pos h) p.dy
  have ne : B j ≠ A h := by
    intro eq
    exact proper (Nat.gcd_eq_left (eq.symm ▸ p.dx))
  have big := double_le p.dy (lt_of_le_of_ne le ne)
  have := W.comp h
  have := W.comp k
  have := W.bounds h
  have := W.bounds k
  omega

/-- Every numerator multiple of the collision gcd is usable. A single
application of the two-generator bound gives both halves by adding back
the appropriate weight. -/
theorem collision (p : Collision A B G i j h)
    (dk : (B i).gcd (B j) ∣ A k) : A k ∈ G ∧ B k ∉ G := by
  by_cases eq : (B i).gcd (B j) = B i
  · rw [eq] at dk
    exact W.external p.left dk
  obtain ⟨le, lt⟩ := W.room p eq k
  have t := coins (W.posB i) (W.posB j) p.left.weight p.right.weight (W.pos h)
    p.dx p.dy (Nat.dvd_sub dk (Nat.gcd_dvd_left ..)) (by omega)
  constructor
  · exact Nat.sub_add_cancel le ▸ G.add_mem t p.left.weight
  · intro bk
    apply p.left.gap
    have := W.comp i
    have := W.comp k
    rw [show A i = A k - B i + B k by omega]
    exact G.add_mem t bk

lemma avoids (p : Collision A B G i j h) (mk : Missing A B G k) :
    ¬ (B i).gcd (B j) ∣ A k :=
  fun d => mk.gap (W.collision p d).1

/-- The residue of C modulo two is excluded, so all missing weights are even. -/
lemma even (p : Collision A B G i j h) (two : (B i).gcd (B j) = 2)
    (mk : Missing A B G k) : 2 ∣ B k := by
  have hn := W.obstruction p
  have ha := W.avoids p mk
  rw [two] at hn ha
  have := W.comp k
  omega

end Window
end SymmetricFive
