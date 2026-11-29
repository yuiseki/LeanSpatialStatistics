import Mathlib

/-!
# Point patterns: random uniform points and hard-core configurations

Two foundations for placing objects (buildings, trees, obstacles) in a
window.

* **The binomial (fixed-count CSR) process**: `n` independent points uniform
  in a window `W` of finite positive measure, on the product space
  `Fin n → α` with `Measure.pi` (`uniformPoints`). The number of points in a
  set `A` (`count`) has mean `n μ(A ∩ W)/μ(W)` (`integral_count`): the intensity
  measure is `n/μ(W)` times `μ` on `W`. This is complete spatial randomness
  *conditional on the number of points*; the Poisson point process (random
  count, independent counts in disjoint sets) and Ripley's `K(r) = πr²` for
  it are not formalized here (Mathlib has the Poisson distribution on `ℕ`,
  not Poisson point processes).
* **Hard-core configurations** (minimum separation `r`, as produced by
  Poisson disk sampling): in a normed space with an additive Haar measure,
  a configuration with separation `r` inside `W` has at most
  `μ(W_{r/2}) / μ(B(0, r/2))` points, `W_{r/2}` the `r/2`-thickening
  (`card_mul_le_of_minSep`): the balls of radius `r/2` around the points are
  disjoint. A separation that is too large for the window forces few points;
  no sampler can beat this bound.
-/

namespace SpatialStatistics.PointProcess

open MeasureTheory Finset

variable {α : Type*} [MeasurableSpace α]

/-- `n` independent uniform points in `W`. -/
noncomputable def uniformPoints (μ : Measure α) (W : Set α) (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi fun _ => (μ W)⁻¹ • μ.restrict W

/-- The number of points of a configuration in `A`. -/
noncomputable def count {n : ℕ} (A : Set α) (ω : Fin n → α) : ℕ := by
  classical
  exact (univ.filter fun i => ω i ∈ A).card

omit [MeasurableSpace α] in
theorem count_eq_sum {n : ℕ} (A : Set α) (ω : Fin n → α) :
    (count A ω : ℝ) = ∑ i, A.indicator (fun _ => (1 : ℝ)) (ω i) := by
  classical
  simp [count, Set.indicator_apply, Finset.sum_boole]

/-- **The mean count is `n μ(A ∩ W)/μ(W)`.** -/
theorem integral_count (μ : Measure α) {W : Set α} (hW0 : μ W ≠ 0) (hWt : μ W ≠ ⊤) {A : Set α}
    (hA : MeasurableSet A) (n : ℕ) :
    ∫ ω, (count A ω : ℝ) ∂(uniformPoints μ W n) = n * ((μ (A ∩ W)).toReal / (μ W).toReal) := by
  have : IsProbabilityMeasure ((μ W)⁻¹ • μ.restrict W) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hW0 hWt]
  have hcoord : ∀ i : Fin n, ∫ ω, A.indicator (fun _ => (1 : ℝ)) (ω i) ∂(uniformPoints μ W n) =
      (μ (A ∩ W)).toReal / (μ W).toReal := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => ((μ W)⁻¹ • μ.restrict W : Measure α)) i
    have h1 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (ω i) ∂(uniformPoints μ W n) =
        ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂((μ W)⁻¹ • μ.restrict W) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        ((stronglyMeasurable_const.indicator hA).aestronglyMeasurable)]
      rfl
    rw [h1, integral_indicator_const _ hA, Measure.real, Measure.smul_apply, Measure.restrict_apply hA,
      smul_eq_mul, smul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  have : IsProbabilityMeasure (uniformPoints μ W n) := by unfold uniformPoints; infer_instance
  simp only [count_eq_sum]
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp [hcoord]
  · exact (integrable_const (1 : ℝ)).indicator (hA.preimage (measurable_pi_apply i))

/-! ## Hard-core configurations -/

/-- A configuration with minimum separation `r`. -/
def MinSep {E : Type*} [PseudoMetricSpace E] (r : ℝ) (P : Finset E) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r ≤ dist x y

/-- **Packing bound for hard-core configurations.** -/
theorem card_mul_le_of_minSep {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} {P : Finset E} (hP : MinSep r P) {W : Set E}
    (hPW : ∀ x ∈ P, x ∈ W) :
    P.card * μ (Metric.ball 0 (r / 2)) ≤ μ (Metric.thickening (r / 2) W) := by
  have hdisj : (P : Set E).PairwiseDisjoint fun x => Metric.ball x (r / 2) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have := hP x hx y hy hxy
    have h1 := Metric.mem_ball.mp hzx
    have h2 := Metric.mem_ball.mp hzy
    have := dist_triangle_left x y z
    linarith
  have hsub : (⋃ x ∈ P, Metric.ball x (r / 2)) ⊆ Metric.thickening (r / 2) W := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    exact Metric.mem_thickening_iff.mpr ⟨x, hPW x hx, Metric.mem_ball.mp hzx⟩
  calc (P.card : ENNReal) * μ (Metric.ball 0 (r / 2)) = ∑ x ∈ P, μ (Metric.ball x (r / 2)) := by
        rw [Finset.sum_congr rfl fun x _ => (μ.addHaar_ball_center x (r / 2)), Finset.sum_const,
          nsmul_eq_mul]
    _ = μ (⋃ x ∈ P, Metric.ball x (r / 2)) :=
        (measure_biUnion_finset hdisj fun x _ => Metric.isOpen_ball.measurableSet).symm
    _ ≤ μ (Metric.thickening (r / 2) W) := measure_mono hsub

end SpatialStatistics.PointProcess
