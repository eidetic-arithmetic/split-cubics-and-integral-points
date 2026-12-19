import Mathlib

/-! Arithmetic and relative Jacobian calculations for the split family. -/

namespace IntegralCubics.Split
variable {R : Type} [CommRing R]

def h (d : R) := 6 * (d-1)

def coord (d x : R) := h d * (2*x-1)

def equation (d x y z : R) :=
  (coord d x * coord d y - 1) * z = coord d x + d * coord d y - (d+1)

theorem local_points (R : Type) [CommRing R] [IsLocalRing R] (d : R) :
    ∃ x y z : R, equation d x y z := by
  have he : 2*h d * (1-3*(d-1)) + (h d-1)*(h d-1) = 1 := by
    unfold h
    ring
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with ha | hb
  · have hu := (IsUnit.mul_iff.mp ha).1
    obtain ⟨x,hx⟩ := (hu.dvd : 2*h d ∣ h d+1)
    have hc : coord d x = 1 := by unfold coord; linear_combination -hx
    exact ⟨x,x,0,by rw [equation,hc]; ring⟩
  · have hu := (IsUnit.mul_iff.mp hb).1
    obtain ⟨z,hz⟩ := (hu.dvd : h d-1 ∣ -(d+1))
    refine ⟨0,0,z,?_⟩
    unfold equation coord
    linear_combination -(h d+1) * hz

theorem padic_points (p : ℕ) [Fact p.Prime] (d : ℤ) :
    ∃ x y z : ℤ_[p], equation (d:ℤ_[p]) x y z :=
  local_points _ _

theorem real_points (d : ℤ) : ∃ x y z : ℝ, equation (d:ℝ) x y z :=
  local_points _ _

theorem size {d : ℤ} (hd : 2 ≤ d) (x : ℤ) : d+3 ≤ |coord d x| := by
  have hh : d+3 ≤ h d := by unfold h; omega
  have he : 1 ≤ |2*x-1| := by
    rcases le_or_gt x 0 with hx|hx
    · exact le_trans (by omega : 1 ≤ -(2*x-1)) (neg_le_abs _)
    · exact le_trans (by omega : 1 ≤ 2*x-1) (le_abs_self _)
  rw [coord, abs_mul, abs_of_pos (show 0 < h d by omega)]
  exact hh.trans (le_mul_of_one_le_right (by omega) he)

theorem nonzero {d : ℤ} (hd : 2 ≤ d) (x y : ℤ) :
    coord d x + d * coord d y - (d+1) ≠ 0 := by
  intro e
  have dvd : h d ∣ d+1 := by
    refine ⟨(2*x-1)+d*(2*y-1),?_⟩
    unfold coord at e
    linear_combination -e
  have t := Int.le_of_dvd (by omega : 0 < d+1) dvd
  unfold h at t
  omega

theorem dominates {d X Y : ℤ} (hd : 2 ≤ d) (hx : d+3 ≤ |X|) (hy : d+3 ≤ |Y|) :
    |X+d*Y-(d+1)| < |X*Y-1| := by
  have hu := (abs_sub (X+d*Y) (d+1)).trans (add_le_add_left (abs_add_le X (d*Y)) _)
  rw [abs_mul, abs_of_pos (by omega : 0 < d), abs_of_pos (by omega : 0 < d+1)] at hu
  have hl := abs_add_le (X*Y-1) 1
  rw [sub_add_cancel,abs_mul,abs_one] at hl
  have gap := mul_le_mul (by omega : 3 ≤ |X|-d) (by omega : d+2 ≤ |Y|-1)
    (by omega) (by omega)
  nlinarith

theorem no_integral_points {d : ℤ} (hd : 2 ≤ d) (x y z : ℤ) : ¬ equation d x y z := by
  intro he
  exact nonzero hd x y (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr ⟨z,he.symm⟩)
    (dominates hd (size hd x) (size hd y)))

theorem transverse {K : Type} [Field K] {d X Y : K}
    (hf : X*Y = 1) (hg : X+d*Y = d+1) (hd : d ≠ 1) : X ≠ d*Y := by
  intro hx
  have hsq : (d-1)^2 = 0 := by
    calc
      _ = (d+1)^2 - 4*d := by ring
      _ = (X+d*Y)^2 - 4*d*(X*Y) := by rw [hf,hg,mul_one]
      _ = (X-d*Y)^2 := by ring
      _ = 0 := by rw [hx]; ring
  exact (pow_ne_zero 2 (sub_ne_zero.mpr hd)) hsq

theorem jacobian {K : Type} [Field K] {d x y z : K} (he : equation d x y z) :
    2*h d * (coord d y * z - 1) ≠ 0 ∨ 2*h d * (coord d x * z - d) ≠ 0 ∨
    coord d x * coord d y - 1 ≠ 0 := by
  by_contra! ha
  obtain ⟨hx,hy,hz⟩ := ha
  have hh : h d ≠ 0 := by intro e; simp [coord,e] at hz
  have hd : d ≠ 1 := by intro e; simp [h,e] at hh
  have ht : (2:K) ≠ 0 := by
    intro e
    apply hh
    rw [h,show (6:K) = 2*3 by norm_num,e,zero_mul,zero_mul]
  have ht' := mul_ne_zero ht hh
  have h₁ := (mul_eq_zero.mp hx).resolve_left ht'
  have h₂ := (mul_eq_zero.mp hy).resolve_left ht'
  rw [equation,hz,zero_mul] at he
  apply transverse (sub_eq_zero.mp hz) (sub_eq_zero.mp he.symm) hd
  linear_combination coord d y * h₂ - coord d x * h₁

end IntegralCubics.Split
