import Mathlib

/-!
# The standard deviational ellipse

In which direction are points spread most? With the deviations `(x i, y i)` from the mean centre and
weights `w i`, `spread t` is the weighted sum of the squared deviations along the direction `t`, measured
clockwise from north. The ellipse is drawn along the angle
`θ = arctan ((A + √(A² + C²)) / C)`, `A = Σ w x² - Σ w y²`, `C = 2 Σ w x y` (`ellipseAngle`).

* `spread_ellipseAngle`: **no direction has more spread than `θ`**, and
  `spread_ellipseAngle_add`: none less than the direction at a right angle to it.
* `cross_axis_le`: so of the two sums programs form with `x cos θ - y sin θ` and `x sin θ + y cos θ`, the
  first is the **shorter** axis and the second the longer.
* `spread_of_uncorrelated`: when `C = 0` the quotient is undefined, and the directions are north and east.
-/

namespace SpatialStatistics

open Finset Real

variable {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)

/-- The weighted sum of squared deviations along the direction `t`, clockwise from north. -/
noncomputable def spread (t : ℝ) : ℝ := ∑ i ∈ s, w i * (x i * sin t + y i * cos t) ^ 2

/-- `Σ w x² - Σ w y²`. -/
noncomputable def spreadDiff : ℝ := ∑ i ∈ s, w i * x i ^ 2 - ∑ i ∈ s, w i * y i ^ 2

/-- `2 Σ w x y`. -/
noncomputable def spreadCross : ℝ := 2 * ∑ i ∈ s, w i * (x i * y i)

/-- `√(A² + C²)`. -/
noncomputable def spreadRoot : ℝ := √(spreadDiff s w x y ^ 2 + spreadCross s w x y ^ 2)

/-- The angle of the ellipse, clockwise from north. -/
noncomputable def ellipseAngle : ℝ :=
  arctan ((spreadDiff s w x y + spreadRoot s w x y) / spreadCross s w x y)

/-- The sum of all squared deviations. -/
noncomputable def spreadTotal : ℝ := ∑ i ∈ s, w i * x i ^ 2 + ∑ i ∈ s, w i * y i ^ 2

theorem two_mul_spread (t : ℝ) : 2 * spread s w x y t = spreadTotal s w x y +
    (spreadDiff s w x y * (sin t ^ 2 - cos t ^ 2) + spreadCross s w x y * (2 * sin t * cos t)) := by
  have e : spread s w x y t = (∑ i ∈ s, w i * x i ^ 2) * sin t ^ 2 +
      2 * (∑ i ∈ s, w i * (x i * y i)) * (sin t * cos t) + (∑ i ∈ s, w i * y i ^ 2) * cos t ^ 2 := by
    rw [spread, mul_sum, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, spreadTotal, spreadDiff, spreadCross]
  linear_combination (∑ i ∈ s, w i * x i ^ 2 + ∑ i ∈ s, w i * y i ^ 2) * sin_sq_add_cos_sq t

theorem spreadRoot_sq : spreadRoot s w x y ^ 2 = spreadDiff s w x y ^ 2 + spreadCross s w x y ^ 2 :=
  sq_sqrt (by positivity)

/-- Every direction lies between the two extremes. -/
theorem abs_two_mul_spread_sub_le (t : ℝ) :
    |2 * spread s w x y t - spreadTotal s w x y| ≤ spreadRoot s w x y := by
  have h : (sin t ^ 2 - cos t ^ 2) ^ 2 + (2 * sin t * cos t) ^ 2 = 1 := by
    linear_combination (sin t ^ 2 + cos t ^ 2 + 1) * sin_sq_add_cos_sq t
  rw [two_mul_spread, add_sub_cancel_left]
  refine abs_le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [spreadRoot_sq]
  set A := spreadDiff s w x y
  set C := spreadCross s w x y
  nlinarith [sq_nonneg (A * (2 * sin t * cos t) - C * (sin t ^ 2 - cos t ^ 2))]

theorem two_mul_spread_ellipseAngle (hC : spreadCross s w x y ≠ 0) :
    2 * spread s w x y (ellipseAngle s w x y) = spreadTotal s w x y + spreadRoot s w x y := by
  rw [two_mul_spread]
  have hsc : sin (ellipseAngle s w x y) * spreadCross s w x y =
      (spreadDiff s w x y + spreadRoot s w x y) * cos (ellipseAngle s w x y) := by
    have h1 := tan_mul_cos (cos_arctan_pos
      ((spreadDiff s w x y + spreadRoot s w x y) / spreadCross s w x y)).ne'
    rw [tan_arctan] at h1
    change _ = sin (ellipseAngle s w x y) at h1
    rw [← h1, ellipseAngle]; field_simp
  have h1 := sin_sq_add_cos_sq (ellipseAngle s w x y)
  have hB := spreadRoot_sq s w x y
  have hB0 : 0 ≤ spreadRoot s w x y := sqrt_nonneg _
  set A := spreadDiff s w x y
  set C := spreadCross s w x y
  set B := spreadRoot s w x y
  set a := sin (ellipseAngle s w x y)
  set b := cos (ellipseAngle s w x y)
  have h2 : C * (A * (a ^ 2 - b ^ 2) + C * (2 * a * b) - B) = 0 := by
    linear_combination (a * (A - B) + C * b) * hsc - a * b * hB + C * B * h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hC
  · linarith

theorem two_mul_spread_add (t : ℝ) :
    2 * spread s w x y (t + π / 2) = 2 * spreadTotal s w x y - 2 * spread s w x y t := by
  rw [two_mul_spread, two_mul_spread, sin_add_pi_div_two, cos_add_pi_div_two]; ring

/-- **No direction has more spread than the angle of the ellipse.** -/
theorem spread_ellipseAngle (hC : spreadCross s w x y ≠ 0) (t : ℝ) :
    spread s w x y t ≤ spread s w x y (ellipseAngle s w x y) := by
  have := (abs_le.mp (abs_two_mul_spread_sub_le s w x y t)).2
  linarith [two_mul_spread_ellipseAngle s w x y hC]

/-- **None has less than the direction at a right angle to it.** -/
theorem spread_ellipseAngle_add (hC : spreadCross s w x y ≠ 0) (t : ℝ) :
    spread s w x y (ellipseAngle s w x y + π / 2) ≤ spread s w x y t := by
  have := (abs_le.mp (abs_two_mul_spread_sub_le s w x y t)).1
  linarith [two_mul_spread_ellipseAngle s w x y hC, two_mul_spread_add s w x y (ellipseAngle s w x y)]

/-- **The sum formed with `x cos θ - y sin θ` is the shorter axis**, the one formed with
`x sin θ + y cos θ` the longer. -/
theorem cross_axis_le (hC : spreadCross s w x y ≠ 0) :
    ∑ i ∈ s, w i * (x i * cos (ellipseAngle s w x y) - y i * sin (ellipseAngle s w x y)) ^ 2 ≤
      ∑ i ∈ s, w i * (x i * sin (ellipseAngle s w x y) + y i * cos (ellipseAngle s w x y)) ^ 2 := by
  have h := spread_ellipseAngle s w x y hC (ellipseAngle s w x y + π / 2)
  have e : ∀ t, spread s w x y (t + π / 2) = ∑ i ∈ s, w i * (x i * cos t - y i * sin t) ^ 2 :=
    fun t => sum_congr rfl fun i _ => by rw [sin_add_pi_div_two, cos_add_pi_div_two]; ring
  rw [e] at h
  exact h

/-- **When the deviations are uncorrelated**, every direction lies between north and east. -/
theorem spread_of_uncorrelated (hC : spreadCross s w x y = 0) (t : ℝ) :
    spread s w x y t ∈ Set.uIcc (spread s w x y 0) (spread s w x y (π / 2)) := by
  have h := two_mul_spread s w x y t
  have h0 := two_mul_spread s w x y 0
  have h1 := two_mul_spread s w x y (π / 2)
  rw [hC] at h h0 h1
  simp only [sin_zero, cos_zero, sin_pi_div_two, cos_pi_div_two] at h0 h1
  have h2 := sin_sq_add_cos_sq t
  have e : spread s w x y t =
      cos t ^ 2 * spread s w x y 0 + sin t ^ 2 * spread s w x y (π / 2) := by
    linear_combination h / 2 - cos t ^ 2 * h0 / 2 - sin t ^ 2 * h1 / 2 -
      spreadTotal s w x y / 2 * h2
  rw [e]
  have h3 := (convex_uIcc (spread s w x y 0) (spread s w x y (π / 2))) Set.left_mem_uIcc
    Set.right_mem_uIcc (sq_nonneg (cos t)) (sq_nonneg (sin t)) (cos_sq_add_sin_sq t)
  simpa only [smul_eq_mul] using h3

end SpatialStatistics
