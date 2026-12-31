import LeanSpatialStatistics.PointProcess.Poisson

/-!
# How far is the nearest point?

The nearest-neighbour index compares the mean distance to the nearest point with what complete
randomness would give, `1 / (2 √λ)` for `λ` points per unit of area.

* `count_ball_eq_zero`: for the Poisson process on a window, a disk of radius `r` inside the window is
  empty with probability `exp (-λ π r²)`.
* `mean_distance`, `mean_sq_distance`, `variance_distance`: **a distance that is larger than `r` with
  that probability has mean `1 / (2 √λ)`** and variance `(4 - π) / (4 π λ)`.
* `clark_evans_constant`: the constant `0.26136` in the standard error `0.26136 / √(n λ)` is
  `√((4 - π) / (4 π))`, rounded.

Not covered: near the edge of the window the disk leaves it and distances are larger; and the distances
of the `n` points depend on each other, so dividing the variance by `n` is an approximation.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- **A disk inside the window is empty with probability `exp (-λ π r²)`.** -/
theorem count_ball_eq_zero (lam : ℝ≥0) (W : Set (EuclideanSpace ℝ (Fin 2)))
    [Poisson.IsWindow (volume : Measure (EuclideanSpace ℝ (Fin 2))) W] {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (h : Metric.closedBall x r ⊆ W) :
    (Poisson.windowProcess lam volume W).real
      {ω | Poisson.count (Metric.closedBall x r) ω = 0} = exp (-(lam * π * r ^ 2)) := by
  have hB : MeasurableSet (Metric.closedBall x r) := measurableSet_closedBall
  have h1 := Poisson.map_count_windowProcess lam volume W hB
  have h2 : (Poisson.windowProcess lam volume W).real
      {ω | Poisson.count (Metric.closedBall x r) ω = 0} =
      ((Poisson.windowProcess lam volume W).map
        (Poisson.count (Metric.closedBall x r))).real {0} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (Poisson.measurable_count hB) (measurableSet_singleton _)]
    rfl
  have hv : ((volume (Metric.closedBall x r ∩ W)).toNNReal : ℝ) = π * r ^ 2 := by
    rw [inter_eq_left.mpr h, EuclideanSpace.volume_closedBall_fin_two, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, mul_comm]
    simp [pi_pos.le]
  rw [h2, h1, poissonMeasure_real_singleton]
  simp [hv, mul_assoc]

section Distance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℝ} {lam : ℝ}

/-- The mean of a nonnegative quantity is the integral of the probabilities to exceed a height. -/
theorem integral_eq_of_tail (hD : AEMeasurable D P) (h0 : ∀ ω, 0 ≤ D ω) {g : ℝ → ℝ}
    (hg : ∀ r, 0 < r → P {ω | r < D ω} = ENNReal.ofReal (g r)) (hg0 : ∀ r, 0 < r → 0 ≤ g r)
    (hgi : IntegrableOn g (Ioi 0)) : ∫ ω, D ω ∂P = ∫ r in Ioi 0, g r := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hD.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall h0) hD,
    setLIntegral_congr_fun measurableSet_Ioi fun r hr => hg r hr,
    integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hg0))
      hgi.aestronglyMeasurable]

variable (hl : 0 < lam) (hD : AEMeasurable D P) (h0 : ∀ ω, 0 ≤ D ω)
  (ht : ∀ r, 0 ≤ r → P {ω | r < D ω} = ENNReal.ofReal (exp (-(lam * π * r ^ 2))))
include hl hD h0 ht

/-- **The mean distance is `1 / (2 √λ)`.** -/
theorem mean_distance : ∫ ω, D ω ∂P = 1 / (2 * √lam) := by
  have hb : 0 < lam * π := mul_pos hl pi_pos
  have e : (fun r : ℝ => exp (-(lam * π * r ^ 2))) = fun r => exp (-(lam * π) * r ^ 2) := by
    funext r; rw [neg_mul]
  rw [integral_eq_of_tail hD h0 (fun r hr => ht r hr.le) (fun r _ => (exp_pos _).le)
    (by rw [e]; exact (integrable_exp_neg_mul_sq hb).integrableOn), e, integral_gaussian_Ioi,
    show π / (lam * π) = 1 / lam by field_simp, sqrt_div zero_le_one, sqrt_one]
  field_simp

/-- **The mean squared distance is `1 / (π λ)`.** -/
theorem mean_sq_distance : ∫ ω, D ω ^ 2 ∂P = 1 / (π * lam) := by
  have hb : 0 < lam * π := mul_pos hl pi_pos
  have h1 : ∀ r, 0 < r → P {ω | r < D ω ^ 2} = ENNReal.ofReal (exp (-(lam * π) * r)) := fun r hr => by
    have e : {ω | r < D ω ^ 2} = {ω | √r < D ω} := Set.ext fun ω => by
      simp only [mem_ofPred_eq]
      rw [← sqrt_lt_sqrt_iff hr.le, sqrt_sq (h0 ω)]
    rw [e, ht _ (sqrt_nonneg _), sq_sqrt hr.le, neg_mul]
  rw [integral_eq_of_tail (hD.pow_const 2) (fun ω => sq_nonneg _) h1 (fun r _ => (exp_pos _).le)
    (integrableOn_exp_mul_Ioi (by linarith) 0), integral_exp_mul_Ioi (by linarith)]
  simp; ring

/-- **Its variance is `(4 - π) / (4 π λ)`.** -/
theorem variance_distance :
    ∫ ω, D ω ^ 2 ∂P - (∫ ω, D ω ∂P) ^ 2 = (4 - π) / (4 * π * lam) := by
  rw [mean_distance hl hD h0 ht, mean_sq_distance hl hD h0 ht, div_pow, mul_pow, sq_sqrt hl.le]
  have := pi_pos
  field_simp
  ring

end Distance

/-- **The constant of Clark and Evans.** -/
theorem clark_evans_constant : |√((4 - π) / (4 * π)) - 0.26136| < 0.00001 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have h3 : (0.26135 : ℝ) < √((4 - π) / (4 * π)) := by
    apply lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have h4 : √((4 - π) / (4 * π)) < 0.26137 := by
    rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; nlinarith
  rw [abs_lt]; constructor <;> linarith

end SpatialStatistics
