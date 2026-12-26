import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Arithmetic for the missing-weight argument. The CRT bound follows
SymmetricFour.Coins (raqeraw1215, commit 2cdf98e4). Here the conclusion
is membership in any additive submonoid containing both generators.
-/

namespace SymmetricFive

variable {G : AddSubmonoid ℕ} {x y t M : ℕ}

lemma multiple_mem (hx : x ∈ G) (d : x ∣ t) : t ∈ G := by
  obtain ⟨a, rfl⟩ := d
  simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm a x] using G.nsmul_mem hx a

/-- The least nonnegative multiple of x congruent to t modulo y is
at most M - x. The strict bound prevents it from exceeding t. -/
theorem coins (hx : 0 < x) (hy : 0 < y) (mx : x ∈ G) (my : y ∈ G)
    (pos : 0 < M) (dx : x ∣ M) (dy : y ∣ M)
    (dt : x.gcd y ∣ t) (large : M < t + x + y) : t ∈ G := by
  have eqv : Nat.ModEq (x.gcd y) 0 t := (Nat.modEq_zero_iff_dvd.mpr dt).symm
  let u := Nat.chineseRemainder' eqv
  have small : u.val < M := (Nat.chineseRemainder'_lt_lcm eqv hx.ne' hy.ne').trans_le
    (Nat.le_of_dvd pos (Nat.lcm_dvd dx dy))
  have du := Nat.modEq_zero_iff_dvd.mp u.property.1
  have step := Nat.le_of_dvd (Nat.sub_pos_of_lt small) (Nat.dvd_sub dx du)
  have le : u.val ≤ t := u.property.2.le_of_lt_add (by omega)
  have dv := (Nat.modEq_iff_dvd' le).mp u.property.2
  exact Nat.add_sub_of_le le ▸ G.add_mem (multiple_mem mx du) (multiple_mem my dv)

/-- A positive proper multiple of d is at least twice d. -/
lemma double_le (d : x ∣ y) (lt : x < y) : x + x ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub d (dvd_refl x))
  omega

/-- Two different multiples have distance at least the modulus. -/
lemma multiple_gap {d : ℕ} (dx : d ∣ x) (dy : d ∣ y) (lt : x < y) :
    x + d ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dy dx)
  omega

end SymmetricFive
