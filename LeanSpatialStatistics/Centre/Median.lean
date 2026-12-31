import LeanSpatialStatistics.Centre.Mean

/-!
# The median centre and Weiszfeld's iteration

The median centre is a point with the least weighted sum of distances to given points (Fermat, Weber).
There is no formula for it; programs iterate `weiszfeld`, the mean with weights `w i / ‖p i - x‖`.

* `exists_medianCentre`: a median centre exists.
* `travel_weiszfeld_le`: **a step never makes the sum of distances larger**, and
  `travel_weiszfeld_lt`: it makes it smaller unless it stands still.
* `weiszfeld_eq_self_iff`: **where it stands still, away from the points, is a median centre**, and
  conversely.
* `weiszfeld_cancel`, `weights_matter`: the weights have to enter as `w i / ‖p i - x‖`. When they are
  left out of the quotient the iteration is that of equal weights, whose median centre may be another
  point.

The iteration is undefined when it hits one of the points, and that case is excluded. That the iterates
converge is not proved.
-/

namespace SpatialStatistics

open Finset

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weighted sum of the distances from `x`. -/
noncomputable def travel (s : Finset ι) (w : ι → ℝ) (p : ι → E) (x : E) : ℝ :=
  ∑ i ∈ s, w i * ‖p i - x‖

/-- One step of Weiszfeld's iteration. -/
noncomputable def weiszfeld (s : Finset ι) (w : ι → ℝ) (p : ι → E) (x : E) : E :=
  meanCentre s (fun i => w i / ‖p i - x‖) p

variable {s : Finset ι} {w : ι → ℝ} {p : ι → E}

omit [InnerProductSpace ℝ E] in
theorem continuous_travel : Continuous (travel s w p) := by unfold travel; fun_prop

/-- **A median centre exists**, for nonnegative weights, one of them positive. -/
theorem exists_medianCentre [FiniteDimensional ℝ E] (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∃ i ∈ s, 0 < w i) : ∃ m, ∀ x, travel s w p m ≤ travel s w p x := by
  obtain ⟨j, hj, hj0⟩ := h
  refine continuous_travel.exists_forall_le ?_
  have h1 : Filter.Tendsto (fun x : E => w j * (‖x‖ - ‖p j‖)) (Filter.cocompact E) Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := E))).const_mul_atTop
      hj0
  refine Filter.tendsto_atTop_mono (fun x => ?_) h1
  calc w j * (‖x‖ - ‖p j‖) ≤ w j * ‖p j - x‖ :=
        mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact norm_sub_norm_le _ _) hj0.le
    _ ≤ travel s w p x :=
        single_le_sum (f := fun i => w i * ‖p i - x‖)
          (fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)) hj

section Step

variable (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) {x : E} (hx : ∀ i ∈ s, p i ≠ x)
include hs hw hx

omit [InnerProductSpace ℝ E] in
theorem weiszfeld_weight_pos : 0 < ∑ i ∈ s, w i / ‖p i - x‖ :=
  sum_pos (fun i hi => div_pos (hw i hi) (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i hi)))) hs

omit [InnerProductSpace ℝ E] hs in
/-- Twice a distance is at most the old distance plus the square of the new one over the old. -/
theorem two_mul_travel_le (y : E) : 2 * travel s w p y ≤
    travel s w p x + ∑ i ∈ s, w i / ‖p i - x‖ * ‖p i - y‖ ^ 2 := by
  rw [travel, travel, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h0 : 0 < ‖p i - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i hi))
  have : w i * ‖p i - x‖ + w i / ‖p i - x‖ * ‖p i - y‖ ^ 2 - 2 * (w i * ‖p i - y‖) =
      w i / ‖p i - x‖ * (‖p i - x‖ - ‖p i - y‖) ^ 2 := by field_simp; ring
  have h1 := mul_nonneg (div_pos (hw i hi) h0).le (sq_nonneg (‖p i - x‖ - ‖p i - y‖))
  linarith

omit [InnerProductSpace ℝ E] hs hw in
theorem sum_sq_div : ∑ i ∈ s, w i / ‖p i - x‖ * ‖p i - x‖ ^ 2 = travel s w p x := by
  refine sum_congr rfl fun i hi => ?_
  have h0 : ‖p i - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i hi))
  field_simp

/-- The gain of a step is at least the weight times the square of its length, halved. -/
theorem travel_weiszfeld_add_le : 2 * travel s w p (weiszfeld s w p x) +
    (∑ i ∈ s, w i / ‖p i - x‖) * ‖weiszfeld s w p x - x‖ ^ 2 ≤ 2 * travel s w p x := by
  have h1 := two_mul_travel_le hw hx (weiszfeld s w p x)
  have h2 := sum_sq_dist_eq (p := p) (weiszfeld_weight_pos hs hw hx).ne' x
  rw [sum_sq_div hx] at h2
  rw [weiszfeld] at *
  linarith

/-- **A step never makes the sum of distances larger.** -/
theorem travel_weiszfeld_le : travel s w p (weiszfeld s w p x) ≤ travel s w p x := by
  have := travel_weiszfeld_add_le hs hw hx
  nlinarith [mul_nonneg (weiszfeld_weight_pos hs hw hx).le (sq_nonneg ‖weiszfeld s w p x - x‖)]

/-- **It makes it smaller unless it stands still.** -/
theorem travel_weiszfeld_lt (h : weiszfeld s w p x ≠ x) :
    travel s w p (weiszfeld s w p x) < travel s w p x := by
  have := travel_weiszfeld_add_le hs hw hx
  have := mul_pos (weiszfeld_weight_pos hs hw hx) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)
  linarith

/-- **Where the iteration stands still is a median centre, and conversely.** -/
theorem weiszfeld_eq_self_iff :
    weiszfeld s w p x = x ↔ ∀ y, travel s w p x ≤ travel s w p y := by
  constructor
  · intro h y
    have h0 := sum_smul_sub_meanCentre (p := p) (weiszfeld_weight_pos hs hw hx).ne'
    rw [weiszfeld] at h
    rw [h] at h0
    have h1 : ∑ i ∈ s, w i / ‖p i - x‖ * inner ℝ (p i - x) (p i - y) =
        ∑ i ∈ s, w i / ‖p i - x‖ * ‖p i - x‖ ^ 2 := by
      have : ∀ i, w i / ‖p i - x‖ * inner ℝ (p i - x) (p i - y) =
          w i / ‖p i - x‖ * ‖p i - x‖ ^ 2 +
            inner ℝ ((w i / ‖p i - x‖) • (p i - x)) (x - y) := fun i => by
        rw [show p i - y = (p i - x) + (x - y) by abel, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_smul_left]; ring
      simp only [this, sum_add_distrib, ← sum_inner, h0, inner_zero_left, add_zero]
    rw [sum_sq_div hx] at h1
    rw [← h1, travel]
    refine sum_le_sum fun i hi => ?_
    have hn : 0 < ‖p i - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i hi))
    calc w i / ‖p i - x‖ * inner ℝ (p i - x) (p i - y)
        ≤ w i / ‖p i - x‖ * (‖p i - x‖ * ‖p i - y‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (div_pos (hw i hi) hn).le
      _ = w i * ‖p i - y‖ := by field_simp
  · intro h
    by_contra hne
    exact absurd (h _) (not_le.mpr (travel_weiszfeld_lt hs hw hx hne))

end Step

/-! ## Leaving the weights out -/

/-- In the quotient `w i / (w i * ‖p i - x‖)` the weights cancel. A program that computes it
therefore iterates for equal weights. -/
theorem weiszfeld_cancel (hw : ∀ i ∈ s, w i ≠ 0) (x : E) :
    meanCentre s (fun i => w i / (w i * ‖p i - x‖)) p = weiszfeld s (fun _ => 1) p x := by
  have : ∀ i ∈ s, w i / (w i * ‖p i - x‖) = 1 / ‖p i - x‖ := fun i hi => by
    rw [← div_div, div_self (hw i hi)]
  rw [weiszfeld, meanCentre, meanCentre, sum_congr rfl this]
  congr 1
  exact sum_congr rfl fun i hi => by rw [this i hi]

/-- **The weights matter**: of three places on a line, at `0`, `1` and `4`, the median centre is `1`; when
the last has weight `3`, it is `4`, and `1` is worse. -/
theorem weights_matter :
    (∀ x : ℝ, travel univ (fun _ => (1 : ℝ)) ![(0 : ℝ), 1, 4] 1 ≤ travel univ (fun _ => 1) ![(0 : ℝ), 1, 4] x) ∧
    (∀ x : ℝ, travel univ ![(1 : ℝ), 1, 3] ![(0 : ℝ), 1, 4] 4 ≤ travel univ ![(1 : ℝ), 1, 3] ![(0 : ℝ), 1, 4] x) ∧
    travel univ ![(1 : ℝ), 1, 3] ![(0 : ℝ), 1, 4] 4 < travel univ ![(1 : ℝ), 1, 3] ![(0 : ℝ), 1, 4] 1 := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · simp only [travel, Fin.sum_univ_three, Real.norm_eq_abs, Matrix.cons_val]
    norm_num
    have h1 := neg_abs_le x
    have h2 := le_abs_self x
    have h3 := abs_nonneg (1 - x)
    have h4 := le_abs_self (4 - x)
    linarith
  · simp only [travel, Fin.sum_univ_three, Real.norm_eq_abs, Matrix.cons_val]
    norm_num
    have h2 := le_abs_self x
    have h3 := neg_abs_le (1 - x)
    have h4 := le_abs_self (4 - x)
    have h5 := abs_nonneg (4 - x)
    linarith
  · simp only [travel, Fin.sum_univ_three, Real.norm_eq_abs, Matrix.cons_val]
    norm_num

end SpatialStatistics
