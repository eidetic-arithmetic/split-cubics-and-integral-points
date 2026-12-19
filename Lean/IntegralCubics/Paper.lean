import IntegralCubics.Split
import IntegralCubics.Circle

/-!
Arithmetic statements, intersection coordinates, and the elementary
square tests used in the two residue arguments. No Brauer group or
étale fundamental group is represented in these statements.
-/

namespace IntegralCubics

theorem split_arithmetic (d : ℤ) (hd : 2 ≤ d) :
    (∀ x y z : ℤ, ¬ Split.equation d x y z) ∧
    (∃ x y z : ℝ, Split.equation (d:ℝ) x y z) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℤ_[p], Split.equation (d:ℤ_[p]) x y z :=
  ⟨Split.no_integral_points hd, Split.real_points d, fun p _ => Split.padic_points p d⟩

theorem circle_arithmetic :
    (∀ x y z : ℤ, ¬ Circle.equation x y z) ∧ (∃ x y z : ℝ, Circle.equation x y z) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℤ_[p], Circle.equation x y z :=
  ⟨Circle.no_integral_points, Circle.real_points, fun p _ => Circle.padic_points p⟩

theorem split_intersections {K : Type} [Field K] {d X Y : K} (hd : d ≠ 0) :
    (X*Y = 1 ∧ X+d*Y = d+1) ↔ (X = 1 ∧ Y = 1) ∨ (X = d ∧ Y = d⁻¹) := by
  constructor
  · rintro ⟨hf,hg⟩
    have hp : (X-1)*(X-d) = 0 := by linear_combination X*hg - d*hf
    rcases mul_eq_zero.mp hp with e|e
    · rw [sub_eq_zero] at e
      exact Or.inl ⟨e,by simpa [e] using hf⟩
    · rw [sub_eq_zero] at e
      exact Or.inr ⟨e,mul_left_cancel₀ hd (by rw [mul_inv_cancel₀ hd]; simpa [e] using hf)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [hd,add_comm]

theorem two_nonsquare : ¬ IsSquare (2:ℚ) := by
  have hn : ¬ IsSquare (2:ℕ) := by
    rintro ⟨a,h⟩
    by_cases t : a ≤ 1
    · interval_cases a <;> norm_num at h
    · nlinarith
  simpa using (mt Rat.isSquare_natCast_iff.mp hn)

theorem split_second_fibre (d : ℤ) : (∃ a : ℚ, a^2 = d) ↔ IsSquare d := by
  rw [← Rat.isSquare_intCast_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,by rw [← h,pow_two]⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by rw [pow_two,h]⟩

theorem circle_second_fibre :
    ¬ ∃ a b : ℚ, a^2 - b^2 = 0 ∧ 2*a*b = 1 := by
  rintro ⟨a,b,hr,hi⟩
  have he : (a-b)^2 = 0 := by
    have h : (a-b)*(a+b) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp h with h|h
    · rw [h]; norm_num
    · have ha : a = -b := by linarith
      rw [ha] at hi
      nlinarith
  apply two_nonsquare
  exact ⟨2*a,by nlinarith⟩

theorem original_split_line (d z : ℤ) :
    ((1:ℤ)*1-1)*z = 1+d*1-(d+1) := by ring

theorem original_circle_line (z : ℤ) : Circle.point 1 0 z := by
  norm_num [Circle.point]

end IntegralCubics
