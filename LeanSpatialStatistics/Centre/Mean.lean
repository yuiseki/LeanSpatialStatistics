import Mathlib

/-!
# The mean centre

The weighted mean of finitely many points is the point with the least weighted sum of squared
distances to them, and the only one.

* `sum_sq_dist_eq`: the sum of squared distances to any point is the sum to the mean centre plus the
  total weight times the squared distance between the two (the parallel-axis theorem).
* `meanCentre_le`, `eq_meanCentre_of_le`: so the mean centre is the unique minimiser.

The weights only have to add up to a positive number; the points lie in any real inner product space.
-/

namespace SpatialStatistics

open Finset

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weighted mean of the points `p i`, `i ∈ s`. -/
noncomputable def meanCentre (s : Finset ι) (w : ι → ℝ) (p : ι → E) : E :=
  (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • p i

variable {s : Finset ι} {w : ι → ℝ} {p : ι → E}

theorem sum_smul_sub_meanCentre (hw : ∑ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • (p i - meanCentre s w p) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  rw [meanCentre, smul_smul, mul_inv_cancel₀ hw, one_smul, sub_self]

/-- **The parallel-axis theorem.** -/
theorem sum_sq_dist_eq (hw : ∑ i ∈ s, w i ≠ 0) (x : E) :
    ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 =
      ∑ i ∈ s, w i * ‖p i - meanCentre s w p‖ ^ 2 +
        (∑ i ∈ s, w i) * ‖meanCentre s w p - x‖ ^ 2 := by
  set m := meanCentre s w p with hm
  have e : ∀ i, w i * ‖p i - x‖ ^ 2 = w i * ‖p i - m‖ ^ 2 +
      2 * inner ℝ (w i • (p i - m)) (m - x) + w i * ‖m - x‖ ^ 2 := fun i => by
    rw [show p i - x = (p i - m) + (m - x) by abel, norm_add_sq_real, real_inner_smul_left]; ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_inner, ← sum_mul]
  rw [hm, sum_smul_sub_meanCentre hw, inner_zero_left]
  ring

/-- **No point has a smaller weighted sum of squared distances.** -/
theorem meanCentre_le (hw : 0 < ∑ i ∈ s, w i) (x : E) :
    ∑ i ∈ s, w i * ‖p i - meanCentre s w p‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 := by
  rw [sum_sq_dist_eq hw.ne' x]
  exact le_add_of_nonneg_right (mul_nonneg hw.le (sq_nonneg _))

/-- **No other point is as good.** -/
theorem eq_meanCentre_of_le (hw : 0 < ∑ i ∈ s, w i) {x : E}
    (h : ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖p i - meanCentre s w p‖ ^ 2) :
    x = meanCentre s w p := by
  rw [sum_sq_dist_eq hw.ne' x] at h
  have h0 : ‖meanCentre s w p - x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖meanCentre s w p - x‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))).symm

end SpatialStatistics
