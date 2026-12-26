import SymmetricFive.Geometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Count actual labels, even when their weights agree. The no-collision
argument and the final cancellation follow SymmetricFour.Hall. A collision
can now require two disjoint counts.
-/

namespace SymmetricFive.Window

open Finset
open scoped Classical

variable {r s C : ℕ} {A B : Fin r → ℕ} {G : AddSubmonoid ℕ}
variable {D T : Finset (Fin r)} {i j h : Fin r} (W : Window s C A B)
include W

private lemma separate (miss : ∀ i ∈ D, Missing A B G i)
    (use : ∀ l, A l ∈ G → B l ∉ G → l ∈ T)
    (none : ¬ ∃ i ∈ D, ∃ j ∈ D, ∃ h, Collision A B G i j h) :
    D.card ≤ T.card := by
  have dis : (↑(D.image B) : Set ℕ).PairwiseDisjoint (multiples A) := by
    intro x hx y hy ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    refine disjoint_left.mpr fun h di dj => none ?_
    have dx := mem_multiples.mp di
    have dy := mem_multiples.mp dj
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i, hi, j, hj, h, miss i hi, miss j hj, lt, dx, dy⟩
    · exact ⟨j, hj, i, hi, h, miss j hj, miss i hi, gt, dy, dx⟩
  calc
    D.card = ∑ x ∈ D.image B, (D.filter (fun i => B i = x)).card :=
      card_eq_sum_card_image B D
    _ ≤ ∑ x ∈ D.image B, (multiples A x).card := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      refine (card_le_card ?_).trans (W.counts _ (W.posB i))
      intro j hj
      exact mem_multiples.mpr (dvd_of_eq (mem_filter.mp hj).2.symm)
    _ = ((D.image B).biUnion (multiples A)).card := (card_biUnion dis).symm
    _ ≤ T.card := by
      refine card_le_card fun l hl => ?_
      obtain ⟨x, hx, dl⟩ := mem_biUnion.mp hl
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (W.external (miss i hi) (mem_multiples.mp dl)).elim (use l)

private lemma gcd_only (p : Collision A B G i j h)
    (use : ∀ l, A l ∈ G → B l ∉ G → l ∈ T)
    (all : ∀ k ∈ D, (B i).gcd (B j) ∣ B k) :
    D.card ≤ T.card := by
  have gp := Nat.gcd_pos_of_pos_left (B j) (W.posB i)
  refine (card_le_card ?_).trans ((W.counts _ gp).trans (card_le_card ?_))
  · exact fun k hk => mem_multiples.mpr (all k hk)
  · exact fun l hl => (W.collision p (mem_multiples.mp hl)).elim (use l)

/-- A third value outside the gcd class uses its own divisibility count. -/
private lemma two_counts (wide : Wide A B G) (p : Collision A B G i j h)
    (miss : ∀ i ∈ D, Missing A B G i) (use : ∀ l, A l ∈ G → B l ∉ G → l ∈ T)
    (hi : i ∈ D) (hj : j ∈ D) {k : Fin r} (hk : k ∈ D)
    (off : ¬ (B i).gcd (B j) ∣ B k) : D.card ≤ T.card := by
  let g := (B i).gcd (B j)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left (B j) (W.posB i)
  have xi : g ∣ B i := Nat.gcd_dvd_left ..
  have yj : g ∣ B j := Nat.gcd_dvd_right ..
  have xz : B i ≠ B k := fun e => off (e ▸ xi)
  have yz : B j ≠ B k := fun e => off (e ▸ yj)
  have supp : {B i, B j, B k} = D.image B := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_image_of_mem B hi, mem_image_of_mem B hj, mem_image_of_mem B hk⟩
    · have sz : ({B i, B j, B k} : Finset ℕ).card = 3 := by
        simp [p.lt.ne, xz, yz]
      rw [sz]
      exact W.three_values D miss
  have sub : D ⊆ multiples B g ∪ multiples B (B k) := by
    intro l hl
    have bl := mem_image_of_mem B hl
    rw [← supp, mem_insert, mem_insert, mem_singleton] at bl
    rw [mem_union, mem_multiples, mem_multiples]
    rcases bl with e | e | e
    · exact Or.inl (e.symm ▸ xi)
    · exact Or.inl (e.symm ▸ yj)
    · exact Or.inr (dvd_of_eq e.symm)
  calc
    D.card ≤ (multiples B g ∪ multiples B (B k)).card := card_le_card sub
    _ ≤ (multiples B g).card + (multiples B (B k)).card := card_union_le ..
    _ ≤ (multiples A g).card + (multiples A (B k)).card :=
      Nat.add_le_add (W.counts g gp) (W.counts _ (W.posB k))
    _ = (multiples A g ∪ multiples A (B k)).card :=
      (card_union_of_disjoint (W.disjoint_targets wide p (miss k hk) off)).symm
    _ ≤ T.card := by
      refine card_le_card fun l hl => ?_
      rcases mem_union.mp hl with dl | dl
      · exact (W.collision p (mem_multiples.mp dl)).elim (use l)
      · exact (W.external (miss k hk) (mem_multiples.mp dl)).elim (use l)

/-- Every missing label can be accounted for by represented external labels. -/
theorem missing_count (G : AddSubmonoid ℕ) (D T : Finset (Fin r))
    (miss : ∀ i ∈ D, Missing A B G i)
    (use : ∀ l, A l ∈ G → B l ∉ G → l ∈ T) :
    D.card ≤ T.card := by
  by_cases parity : ∃ i j h, Collision A B G i j h ∧ (B i).gcd (B j) = 2
  · obtain ⟨i, j, h, p, e⟩ := parity
    refine W.gcd_only p use fun k hk => ?_
    rw [e]
    exact W.even p e (miss k hk)
  have wide : Wide A B G := by
    intro i j h p
    have ne : (B i).gcd (B j) ≠ 2 := fun e => parity ⟨i, j, h, p, e⟩
    have := (W.spacing p).1
    omega
  by_cases pair : ∃ i ∈ D, ∃ j ∈ D, ∃ h, Collision A B G i j h
  · obtain ⟨i, hi, j, hj, h, p⟩ := pair
    by_cases all : ∀ k ∈ D, (B i).gcd (B j) ∣ B k
    · exact W.gcd_only p use all
    push Not at all
    obtain ⟨k, hk, off⟩ := all
    exact W.two_counts wide p miss use hi hj hk off
  · exact W.separate miss use pair

/-- The desired subset inequality holds for any monoid containing the
selected weights, in particular for the one they generate. -/
theorem hall (I : Finset (Fin r)) (G : AddSubmonoid ℕ) (gen : ∀ i ∈ I, B i ∈ G) :
    I.card ≤ (univ.filter fun i => A i ∈ G).card := by
  let K := univ.filter fun i => A i ∈ G
  have le : (I \ K).card ≤ (K \ I).card := by
    apply W.missing_count G
    · intro i hi
      obtain ⟨inI, outK⟩ := mem_sdiff.mp hi
      exact ⟨gen i inI, fun ai => outK (mem_filter.mpr ⟨mem_univ _, ai⟩)⟩
    · intro i ai bi
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ai⟩, fun h => bi (gen i h)⟩
  change I.card ≤ K.card
  have eq := card_sdiff_add_card_inter K I
  rw [inter_comm K I] at eq
  have := card_sdiff_add_card_inter I K
  omega

end SymmetricFive.Window
