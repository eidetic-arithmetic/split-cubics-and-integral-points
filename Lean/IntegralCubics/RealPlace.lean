import IntegralCubics.Split

/-! The two chart points used for the real quaternion sign test. -/

namespace IntegralCubics.Split
noncomputable section

def solveCoord (d X : ℝ) := (X / h d + 1) / 2

theorem coord_solve {d : ℝ} (hd : d ≠ 1) (X : ℝ) :
    coord d (solveCoord d X) = X := by
  have hh : h d ≠ 0 := mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (sub_ne_zero.mpr hd)
  unfold coord solveCoord
  field_simp
  ring

theorem real_choices {d : ℝ} (hd : d ≠ 1) :
    (∃ x y : ℝ, equation d x y 1 ∧ coord d x = 2 ∧ coord d y = 1 ∧
      1 - coord d x * coord d y = -1) ∧
    (∃ x y : ℝ, equation d x y (-2*d-3) ∧ coord d x = -2 ∧ coord d y = -1 ∧
      1 - coord d x * coord d y = -1) := by
  constructor
  · refine ⟨solveCoord d 2, solveCoord d 1,?_⟩
    simp only [equation,coord_solve hd]
    norm_num
    ring
  · refine ⟨solveCoord d (-2),solveCoord d (-1),?_⟩
    simp only [equation,coord_solve hd]
    norm_num
    ring

end
end IntegralCubics.Split
