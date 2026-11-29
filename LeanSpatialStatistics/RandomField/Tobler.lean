import LeanSpatialStatistics.RandomField.Kernel
import LeanSpatialStatistics.Autocorrelation.Moran

/-!
# Tobler's first law as a probabilistic assumption, and what it does not imply

"Everything is related to everything else, but near things are more related
than distant things" (Tobler 1970) is an empirical tendency, not an axiom.
One way to state it for a random field is **distance decay of the
covariance** (`DistanceDecay`): `C(s, u) ≤ C(s, t)` whenever `t` is at least as
close to `s` as `u` is. The theorems below separate it from neighbouring
notions:

* decay does not make a kernel a valid covariance (`decay_not_psd`, in
  `Kernel.lean`), and a valid covariance need not decay: `cos(s − t)` is PSD
  on `ℝ` (a periodic field) but not decaying (`cos_isPSDKernel`,
  `cos_not_distanceDecay`);
* white noise covariance decays (trivially) although nearby values are
  uncorrelated (`whiteNoise_distanceDecay`): decay is compatible with no
  spatial dependence at all;
* **Moran's I of one realization says nothing by itself about the
  covariance**: a deterministic field (every value a constant random
  variable) has zero covariance everywhere, yet its realization can have
  `I = −3/2` (`deterministic_field_cov_zero`, with `moranI_counterexample`).
  Positive autocorrelation in a sample, distance decay of a model covariance,
  and continuity of individual sample paths are different properties.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory

variable {S : Type*}

/-- Distance decay of a kernel on a (pseudo)metric space. -/
def DistanceDecay [PseudoMetricSpace S] (C : S → S → ℝ) : Prop :=
  ∀ s t u, dist s t ≤ dist s u → C s u ≤ C s t

/-- `cos(s − t) = cos s cos t + sin s sin t` is PSD on `ℝ` (feature map
`s ↦ (cos s, sin s)`). -/
theorem cos_isPSDKernel : IsPSDKernel (fun s t : ℝ => Real.cos (s - t)) := by
  have h1 := isPSDKernel_one.mul_left_right Real.cos
  have h2 := isPSDKernel_one.mul_left_right Real.sin
  have := h1.add h2
  refine ⟨fun s t => by beta_reduce; rw [← Real.cos_neg, neg_sub], fun n loc a => ?_⟩
  refine le_of_le_of_eq (this.2 n loc a) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  beta_reduce; rw [Real.cos_sub]; ring

/-- **A valid covariance need not decay with distance.** -/
theorem cos_not_distanceDecay : ¬ DistanceDecay (fun s t : ℝ => Real.cos (s - t)) := by
  intro h
  have := h 0 Real.pi (2 * Real.pi) (by
    simp [Real.dist_eq, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
  simp at this
  norm_num at this

/-- White noise decays with distance (in a metric space: distinct points at
distance zero would break it). -/
theorem whiteNoise_distanceDecay [MetricSpace S] [DecidableEq S] {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    DistanceDecay (whiteNoise σ2 : S → S → ℝ) := by
  intro s t u h
  unfold whiteNoise
  by_cases hst : s = t
  · split_ifs <;> linarith
  · by_cases hsu : s = u
    · subst hsu; simp at h
      exact absurd h hst
    · simp [hst, hsu]

/-- **A deterministic field has zero covariance everywhere**, whatever pattern
its values form. -/
theorem deterministic_field_cov_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : S → ℝ) (s t : S) :
    covFn (fun s (_ : Ω) => f s) μ s t = 0 := by
  simp [covFn, covariance]

end SpatialStatistics
