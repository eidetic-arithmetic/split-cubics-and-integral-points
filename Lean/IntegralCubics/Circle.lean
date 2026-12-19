import Mathlib

/-! The norm-one example. The integral points in the original plane
coordinates are exactly three lines together with nine isolated triples. -/

namespace IntegralCubics.Circle
variable {R : Type} [CommRing R]

def coord (x : R) := 4*x-2

def point (X Y z : R) := (X^2 + Y^2 - 1) * z = X+Y-1

def equation (x y z : R) := point (coord x) (coord y) z

theorem local_points (R : Type) [CommRing R] [IsLocalRing R] :
    ∃ x y z : R, equation x y z := by
  have he : (4:R)*2 + 7*(-1) = 1 := by ring
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with ha | hb
  · have hu := (IsUnit.mul_iff.mp ha).1
    obtain ⟨x,hx⟩ := (hu.dvd : (4:R) ∣ 3)
    obtain ⟨y,hy⟩ := (hu.dvd : (4:R) ∣ 2)
    refine ⟨x,y,0,?_⟩
    rw [equation,point,coord,coord,← hx,← hy]
    ring
  · have hu := (IsUnit.mul_iff.mp hb).1
    obtain ⟨z,hz⟩ := (hu.dvd : (7:R) ∣ -5)
    refine ⟨0,0,z,?_⟩
    unfold equation point coord
    linear_combination -hz

theorem padic_points (p : ℕ) [Fact p.Prime] :
    ∃ x y z : ℤ_[p], equation x y z :=
  local_points _

theorem real_points : ∃ x y z : ℝ, equation x y z := local_points _

theorem intersections {K : Type} [Field K] {X Y : K} (ht : (2:K) ≠ 0)
    (hf : X^2+Y^2-1 = 0) (hg : X+Y-1 = 0) :
    (X = 1 ∧ Y = 0) ∨ (X = 0 ∧ Y = 1) := by
  have h : 2 * (X*Y) = 0 := by linear_combination (X+Y+1) * hg - hf
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht) with hx|hy
  · exact Or.inr ⟨hx,by simpa [hx,sub_eq_zero] using hg⟩
  · exact Or.inl ⟨by simpa [hy,sub_eq_zero] using hg,hy⟩

theorem jacobian {K : Type} [Field K] {x y z : K} (he : equation x y z) :
    4*(2*coord x*z-1) ≠ 0 ∨ 4*(2*coord y*z-1) ≠ 0 ∨
      coord x^2+coord y^2-1 ≠ 0 := by
  by_contra! ha
  obtain ⟨hx,hy,hz⟩ := ha
  have ht : (2:K) ≠ 0 := by
    intro ht'
    simp [coord,show (4:K) = 2*2 by norm_num,ht'] at hz
  have hu : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero ht ht
  rw [equation,point,hz,zero_mul] at he
  rcases intersections ht hz he.symm with ⟨_,h⟩|⟨h,_⟩
  · have hv := (mul_eq_zero.mp hy).resolve_left hu
    simp [h] at hv
  · have hv := (mul_eq_zero.mp hx).resolve_left hu
    simp [h] at hv

theorem size (x : ℤ) : 2 ≤ |coord x| := by
  unfold coord
  rcases le_or_gt x 0 with hx|hx
  · exact le_trans (by omega : 2 ≤ -(4*x-2)) (neg_le_abs _)
  · exact le_trans (by omega : 2 ≤ 4*x-2) (le_abs_self _)

theorem linear_bound (X Y : ℤ) : |X+Y-1| ≤ |X| + |Y| + 1 := by
  simpa using (abs_sub (X+Y) 1).trans (add_le_add_left (abs_add_le X Y) _)

theorem gap {X : ℤ} (h : 2 ≤ |X|) : |X| + 2 ≤ X^2 := by
  have ht := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |X|+1 by positivity)
  nlinarith [sq_abs X]

theorem no_integral_points (x y z : ℤ) : ¬ equation x y z := by
  intro he
  have h : |coord x + coord y - 1| < coord x^2 + coord y^2 - 1 :=
    (linear_bound _ _).trans_lt (by linarith [gap (size x),gap (size y)])
  have hg := Int.eq_zero_of_abs_lt_dvd ⟨z,he.symm⟩ h
  unfold coord at hg
  omega

def listed (X Y z : ℤ) :=
  (X = 1 ∧ Y = 0) ∨ (X = 0 ∧ Y = 1) ∨ (X+Y = 1 ∧ z = 0) ∨
  (X = -2 ∧ Y = -1 ∧ z = -1) ∨ (X = -2 ∧ Y = 0 ∧ z = -1) ∨
  (X = -1 ∧ Y = -2 ∧ z = -1) ∨ (X = -1 ∧ Y = -1 ∧ z = -3) ∨
  (X = -1 ∧ Y = 1 ∧ z = -1) ∨ (X = 0 ∧ Y = -2 ∧ z = -1) ∨
  (X = 0 ∧ Y = 0 ∧ z = 1) ∨ (X = 1 ∧ Y = -1 ∧ z = -1) ∨
  (X = 1 ∧ Y = 1 ∧ z = 1)

theorem outside {X Y z : ℤ} (hx : 3 ≤ |X|) (h : point X Y z) :
    X+Y = 1 ∧ z = 0 := by
  have g : |X| + 6 ≤ X^2 := by
    have ht := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ |X|+2 by positivity)
    nlinarith [sq_abs X]
  have g' : |Y| ≤ Y^2 := by
    by_cases he : Y = 0
    · simp [he]
    have t : 0 < |Y| := abs_pos.mpr he
    have ha := mul_nonneg t.le (by omega : 0 ≤ |Y|-1)
    nlinarith [sq_abs Y]
  have t := (linear_bound X Y).trans_lt (by linarith : |X|+|Y|+1 < X^2+Y^2-1)
  have he := Int.eq_zero_of_abs_lt_dvd ⟨z,h.symm⟩ t
  have hn : X^2+Y^2-1 ≠ 0 := ne_of_gt ((abs_nonneg _).trans_lt t)
  exact ⟨by omega,(mul_eq_zero.mp (h.trans he)).resolve_left hn⟩

set_option maxHeartbeats 2000000 in
theorem classification (X Y z : ℤ) : point X Y z ↔ listed X Y z := by
  constructor
  · intro h
    by_cases hx : 3 ≤ |X|
    · exact Or.inr (Or.inr (Or.inl (outside hx h)))
    by_cases hy : 3 ≤ |Y|
    · have h' : point Y X z := by simpa [point,add_comm] using h
      exact Or.inr (Or.inr (Or.inl (by simpa [add_comm] using outside hy h')))
    obtain ⟨xl,xu⟩ := abs_lt.mp (lt_of_not_ge hx)
    obtain ⟨yl,yu⟩ := abs_lt.mp (lt_of_not_ge hy)
    clear hx hy
    interval_cases X <;> interval_cases Y <;> norm_num [point,listed] at * <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨he,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      norm_num [point]
    omega

end IntegralCubics.Circle
