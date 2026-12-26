import SymmetricFive.Window
import Mathlib.Order.Interval.Finset.Nat

/-!
At most three distinct missing values can occur. In the absence of a
collision of gcd two, the only possible overlap between two counts
would force a reflection about the third missing value.
-/

namespace SymmetricFive.Window

open Finset
open scoped Classical

variable {r s C : ℕ} {A B : Fin r → ℕ} {G : AddSubmonoid ℕ}
variable {i j h k l : Fin r} (W : Window s C A B)

/-- The parity case is handled separately. -/
def Wide (A B : Fin r → ℕ) (G : AddSubmonoid ℕ) : Prop :=
  ∀ ⦃i j h⦄, Collision A B G i j h → 3 ≤ (B i).gcd (B j)

include W in
/-- Four distinct missing values would leave at most one outside value.
All missing values would then share a degree. Consecutive integers cannot
do this, so at most one value can lie in each successive pair of positions. -/
theorem three_values (D : Finset (Fin r)) (miss : ∀ i ∈ D, Missing A B G i) :
    (D.image B).card ≤ 3 := by
  by_contra! bad
  have bound : ∀ x ∈ D.image B, s + 1 ≤ x ∧ x ≤ s + 5 := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact W.bounds j
  have outside : ∀ h, B h ∉ G → B h ∉ D.image B := by
    intro h nh hh
    obtain ⟨j, hj, e⟩ := mem_image.mp hh
    exact nh (e ▸ (miss j hj).weight)
  obtain ⟨i, hi⟩ := (image_nonempty.mp (card_pos.mp (show 0 < (D.image B).card by omega)))
  obtain ⟨h, dh⟩ := W.target i
  have oh := outside h (W.external (miss i hi) dh).2
  have all : ∀ j ∈ D, B j ∣ A h := by
    intro j hj
    obtain ⟨l, dl⟩ := W.target j
    have ol := outside l (W.external (miss j hj) dl).2
    have e : B l = B h := by
      by_contra ne
      have sub : insert (B l) (insert (B h) (D.image B)) ⊆ Icc (s+1) (s+5) := by
        intro x hx
        rw [mem_Icc]
        rcases mem_insert.mp hx with rfl | hx
        · exact W.bounds l
        rcases mem_insert.mp hx with rfl | hx
        · exact W.bounds h
        exact bound x hx
      have le := card_le_card sub
      rw [card_insert_of_notMem (by simp [ne, ol]), card_insert_of_notMem oh,
        Nat.card_Icc] at le
      omega
    rw [show A h = A l by have := W.comp h; have := W.comp l; omega]
    exact dl
  have sep : ∀ x ∈ D.image B, ∀ y ∈ D.image B, x < y → x + 2 ≤ y := by
    intro x hx y hy lt
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have p : Collision A B G j k h := ⟨miss j hj, miss k hk, lt, all j hj, all k hk⟩
    obtain ⟨ge, step⟩ := W.spacing p
    omega
  let slot := fun x : ℕ => (x - (s + 1)) / 2
  have inj : Set.InjOn slot ↑(D.image B) := by
    intro x hx y hy e
    unfold slot at e
    have := bound x hx
    have := bound y hy
    rcases lt_trichotomy x y with lt | eq | gt
    · have := sep x hx y hy lt
      omega
    · exact eq
    · have := sep y hy x hx gt
      omega
  have sub : (D.image B).image slot ⊆ range 3 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have := bound x hx
    rw [mem_range]
    unfold slot
    omega
  have := card_le_card sub
  rw [card_image_iff.mpr inj, card_range] at this
  omega

/-- Two disjoint pairs, each spanning at least three steps, exhaust
the positions other than the centre. Reflection exchanges the pairs. -/
private lemma reflect_positions {x y z w v : ℕ}
    (bx : s + 1 ≤ x ∧ x ≤ s + 5) (by' : s + 1 ≤ y ∧ y ≤ s + 5)
    (bz : s + 1 ≤ z ∧ z ≤ s + 5) (bw : s + 1 ≤ w ∧ w ≤ s + 5)
    (bv : s + 1 ≤ v ∧ v ≤ s + 5) (xy : x + 3 ≤ y)
    (wv : w + 3 ≤ v ∨ v + 3 ≤ w)
    (zx : z ≠ x) (zy : z ≠ y)
    (xw : x ≠ w) (yw : y ≠ w) (zw : z ≠ w)
    (xv : x ≠ v) (yv : y ≠ v) (zv : z ≠ v) :
    z = s + 3 ∧ (2*z = w+x ∨ 2*z = w+y) := by
  omega

include W

private lemma apart (wide : Wide A B G) (mi : Missing A B G i)
    (mj : Missing A B G j) (ne : B i ≠ B j) (di : B i ∣ A h) (dj : B j ∣ A h) :
    B i + 3 ≤ B j ∨ B j + 3 ≤ B i := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · have p : Collision A B G i j h := ⟨mi, mj, lt, di, dj⟩
    exact Or.inl ((Nat.add_le_add_left (wide p) _).trans (W.spacing p).2)
  · have p : Collision A B G j i h := ⟨mj, mi, lt, dj, di⟩
    exact Or.inr ((Nat.add_le_add_left (wide p) _).trans (W.spacing p).2)

/-- Reflecting one divisor of a target degree in a selected weight
immediately represents the complement of the latter. -/
lemma reflection (bi : B i ∈ G) (d : B i ∣ A h) (bk : B k ∈ G)
    (e : 2 * B k = B h + B i) : A k ∈ G := by
  obtain ⟨mem, le⟩ := W.remainder_mem bi d
  have := W.comp h
  have := W.comp k
  rw [show A k = B k + (A h - B i) by omega]
  exact G.add_mem bk mem

/-- The gcd count and the individual count of an uncovered missing
weight have no target label in common. This includes repeated labels
at the same outside value. -/
theorem disjoint_targets (wide : Wide A B G) (p : Collision A B G i j h)
    (mk : Missing A B G k) (off : ¬ (B i).gcd (B j) ∣ B k) :
    Disjoint (multiples A ((B i).gcd (B j))) (multiples A (B k)) := by
  have zx : B k ≠ B i := fun e => off (e.symm ▸ Nat.gcd_dvd_left (B i) (B j))
  have zy : B k ≠ B j := fun e => off (e.symm ▸ Nat.gcd_dvd_right (B i) (B j))
  have ge := wide p
  have xy : B i + 3 ≤ B j := (Nat.add_le_add_left ge _).trans (W.spacing p).2
  refine disjoint_left.mpr ?_
  intro l hl hk
  have dl := mem_multiples.mp hl
  have dz := mem_multiples.mp hk
  have dh := dvd_trans (Nat.gcd_dvd_left (B i) (B j)) p.dx
  have ch := W.comp h
  have cl := W.comp l
  have gap : B h + 3 ≤ B l ∨ B l + 3 ≤ B h := by
    rcases lt_trichotomy (A h) (A l) with lt | same | gt
    · have := multiple_gap dh dl lt
      omega
    · rw [← same] at dz
      have := W.apart wide mk p.left zx dz p.dx
      have := W.apart wide mk p.right zy dz p.dy
      have := W.bounds i
      have := W.bounds j
      have := W.bounds k
      omega
    · have := multiple_gap dl dh gt
      omega
  have oh := (W.external p.left p.dx).2
  have ol := (W.external mk dz).2
  obtain ⟨_, refl⟩ := reflect_positions (W.bounds i) (W.bounds j) (W.bounds k)
    (W.bounds h) (W.bounds l) xy gap zx zy
    (ne_of_mem_of_not_mem p.left.weight oh) (ne_of_mem_of_not_mem p.right.weight oh)
    (ne_of_mem_of_not_mem mk.weight oh) (ne_of_mem_of_not_mem p.left.weight ol)
    (ne_of_mem_of_not_mem p.right.weight ol) (ne_of_mem_of_not_mem mk.weight ol)
  apply mk.gap
  rcases refl with e | e
  · exact W.reflection p.left.weight p.dx mk.weight e
  · exact W.reflection p.right.weight p.dy mk.weight e

end SymmetricFive.Window
