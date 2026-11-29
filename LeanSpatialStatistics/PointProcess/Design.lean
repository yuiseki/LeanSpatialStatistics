import LeanSpatialStatistics.PointProcess.Basic

/-!
# Space-filling designs: fill distance against separation

For a finite design `P` in a domain `D` of a normed space with an additive
Haar measure `μ`:

* `Covers h P D`: every point of `D` is within `h` of a design point (the fill
  distance, or covering radius, is at most `h`).
* **Covering lower bound** (`measure_le_card_mul_of_covers`):
  `μ(D) ≤ |P| μ(B̄(0, h))`.
* **Packing upper bound** (`card_mul_le_of_minSep`, from `Basic.lean`):
  separation `r` gives `|P| μ(B(0, r/2)) ≤ μ(D_{r/2})`.
* **Together** (`covers_minSep_bound`):
  `μ(D) μ(B(0, r/2)) ≤ μ(B̄(0, h)) μ(D_{r/2})`. A design cannot have both a
  small fill distance and a large separation; a sampler promising both
  violates this inequality. In `ℝ` with `D = [0, 1]` it reads
  `r ≤ 2h (1 + r)` (`covers_minSep_real`).

The bounds are about the geometry of the design, not about how well a
predictor built on it performs; error bounds of kernel interpolation in
terms of the fill distance need native-space theory that is not formalized.
-/

namespace SpatialStatistics.PointProcess

open MeasureTheory Finset

/-- The design `P` covers `D` at radius `h`. -/
def Covers {E : Type*} [PseudoMetricSpace E] (h : ℝ) (P : Finset E) (D : Set E) : Prop :=
  ∀ x ∈ D, ∃ p ∈ P, dist x p ≤ h

/-- **Covering bound**: `μ(D) ≤ |P| μ(B̄(0, h))`. -/
theorem measure_le_card_mul_of_covers {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {h : ℝ} {P : Finset E} {D : Set E}
    (hc : Covers h P D) : μ D ≤ P.card * μ (Metric.closedBall 0 h) := by
  have hsub : D ⊆ ⋃ p ∈ P, Metric.closedBall p h := by
    intro x hx
    obtain ⟨p, hp, hd⟩ := hc x hx
    exact Set.mem_biUnion hp (Metric.mem_closedBall.mpr hd)
  calc μ D ≤ μ (⋃ p ∈ P, Metric.closedBall p h) := measure_mono hsub
    _ ≤ ∑ p ∈ P, μ (Metric.closedBall p h) := measure_biUnion_finset_le _ _
    _ = P.card * μ (Metric.closedBall 0 h) := by
        rw [sum_congr rfl fun p _ => μ.addHaar_closedBall_center p h, sum_const, nsmul_eq_mul]

/-- **Fill distance and separation constrain each other.** -/
theorem covers_minSep_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {h r : ℝ} {P : Finset E} {D : Set E}
    (hc : Covers h P D) (hs : MinSep r P) (hPD : ∀ x ∈ P, x ∈ D) :
    μ D * μ (Metric.ball 0 (r / 2)) ≤ μ (Metric.closedBall 0 h) * μ (Metric.thickening (r / 2) D) := by
  calc μ D * μ (Metric.ball 0 (r / 2)) ≤ P.card * μ (Metric.closedBall 0 h) * μ (Metric.ball 0 (r / 2)) :=
        mul_le_mul_left (measure_le_card_mul_of_covers μ hc) _
    _ = μ (Metric.closedBall 0 h) * (P.card * μ (Metric.ball 0 (r / 2))) := by ring
    _ ≤ μ (Metric.closedBall 0 h) * μ (Metric.thickening (r / 2) D) :=
        mul_le_mul_right (card_mul_le_of_minSep μ hs hPD) _

/-- **On `[0, 1]`: `r ≤ 2h(1 + r)`.** -/
theorem covers_minSep_real {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) {P : Finset ℝ}
    (hc : Covers h P (Set.Icc 0 1)) (hs : MinSep r P) (hPD : ∀ x ∈ P, x ∈ Set.Icc (0 : ℝ) 1) :
    r ≤ 2 * h * (1 + r) := by
  have hb := covers_minSep_bound volume hc hs hPD
  have hsub : Metric.thickening (r / 2) (Set.Icc (0 : ℝ) 1) ⊆ Set.Icc (-(r / 2)) (1 + r / 2) := by
    intro x hx
    obtain ⟨y, ⟨hy0, hy1⟩, hxy⟩ := Metric.mem_thickening_iff.mp hx
    rw [Real.dist_eq, abs_lt] at hxy
    constructor <;> linarith
  have hb2 := hb.trans (mul_le_mul_right (measure_mono hsub) _)
  rw [Real.volume_Icc, Real.volume_ball, Real.volume_closedBall, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at hb2
  have := (ENNReal.ofReal_le_ofReal_iff (by
    apply mul_nonneg (by positivity); linarith)).mp hb2
  nlinarith

end SpatialStatistics.PointProcess
