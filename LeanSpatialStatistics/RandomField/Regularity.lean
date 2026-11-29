import LeanSpatialStatistics.RandomField.Gaussian

/-!
# Regularity of random fields in the location

For a second-order field `Z` (each `Z s` square integrable) with mean `m` and
covariance `C` on a probability space:

* **Mean-square increment**:
  `E[(Z s − Z t)²] = C(s,s) + C(t,t) − 2 C(s,t) + (m s − m t)²`
  (`integral_sq_increment`). Only the first two moments enter.
* **Mean-square continuity**: if `C` is continuous on `S × S` and `m` is
  continuous, then `E[(Z s − Z t)²] → 0` as `s → t`
  (`tendsto_integral_sq_increment`).
* **Continuity in probability**: `P(|Z s − Z t| ≥ ε) ≤ E[(Z s − Z t)²] / ε²`
  (`measureReal_ge_le`), hence `P(|Z s − Z t| ≥ ε) → 0` under the same
  hypotheses (`tendsto_measureReal_ge`).
* **Kolmogorov condition** (Mathlib's `IsKolmogorovProcess`, the hypothesis
  of the Kolmogorov–Chentsov theorem): a measurable field with
  `E[(Z s − Z t)²] ≤ M d(s,t)^q` satisfies it with exponents `(2, q)`
  (`isKolmogorovProcess_two`). A centred field with the Gaussian covariance
  `exp(−d(s,t)²)` has `E[(Z s − Z t)²] ≤ 2 d(s,t)²` (`integral_sq_increment_le_gaussian`)
  and satisfies it with `(2, 2)` (`isKolmogorovProcess_gaussianKernel`).

Not proved here: the Kolmogorov–Chentsov theorem itself (a continuous, even
Hölder, modification), which Mathlib v4.34.0 states the hypothesis for but
does not yet prove; with exponents `(2, 2)` it would give continuous paths on
the line only (`q > dim` is needed), and the higher Gaussian moments that give
`(2k, 2k)` for every `k` are not formalized. All statements here concern
second moments and probabilities at finitely many locations, not sample
paths.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : RandomField S Ω}

/-- **The mean-square increment.** -/
theorem integral_sq_increment [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (s t : S) :
    ∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ =
      covFn Z μ s s + covFn Z μ t t - 2 * covFn Z μ s t + (meanFn Z μ s - meanFn Z μ t) ^ 2 := by
  have hD : MemLp (Z s - Z t) 2 μ := (hZ s).sub (hZ t)
  have h1 := variance_eq_sub hD
  have h2 := variance_sub (hZ s) (hZ t)
  have hmean : μ[Z s - Z t] = meanFn Z μ s - meanFn Z μ t :=
    integral_sub ((hZ s).integrable one_le_two) ((hZ t).integrable one_le_two)
  have hsq : μ[(Z s - Z t) ^ 2] = ∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ := rfl
  rw [covFn_self (hZ s).aemeasurable, covFn_self (hZ t).aemeasurable, covFn]
  rw [hmean, hsq] at h1
  linarith

/-- **Mean-square continuity** from continuity of the covariance and the mean. -/
theorem tendsto_integral_sq_increment [TopologicalSpace S] [IsProbabilityMeasure μ]
    (hZ : SecondOrder Z μ) (hC : Continuous fun p : S × S => covFn Z μ p.1 p.2)
    (hm : Continuous (meanFn Z μ)) (t : S) :
    Tendsto (fun s => ∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ) (𝓝 t) (𝓝 0) := by
  simp_rw [integral_sq_increment hZ]
  have h1 : Continuous fun s => covFn Z μ s s := hC.comp (continuous_id.prodMk continuous_id)
  have h2 : Continuous fun s => covFn Z μ s t := hC.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous fun s =>
      covFn Z μ s s + covFn Z μ t t - 2 * covFn Z μ s t + (meanFn Z μ s - meanFn Z μ t) ^ 2 :=
    ((h1.add continuous_const).sub (h2.const_mul 2)).add ((hm.sub continuous_const).pow 2)
  have := hg.tendsto t
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
  convert this using 2
  ring

/-- **Chebyshev bound for increments.** -/
theorem measureReal_ge_le [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (s t : S) {ε : ℝ}
    (hε : 0 < ε) :
    μ.real {ω | ε ≤ |Z s ω - Z t ω|} ≤ (∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ) / ε ^ 2 := by
  have hD : MemLp (Z s - Z t) 2 μ := (hZ s).sub (hZ t)
  have hint : Integrable (fun ω => (Z s ω - Z t ω) ^ 2) μ := hD.integrable_sq
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    fun ω => sq_nonneg (Z s ω - Z t ω)) hint (ε ^ 2)
  have hset : {ω | ε ≤ |Z s ω - Z t ω|} = {ω | ε ^ 2 ≤ (Z s ω - Z t ω) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (Z s ω - Z t ω)]
    exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm
  rw [hset, le_div_iff₀ (by positivity), mul_comm]
  exact hm

/-- **Continuity in probability.** -/
theorem tendsto_measureReal_ge [TopologicalSpace S] [IsProbabilityMeasure μ]
    (hZ : SecondOrder Z μ) (hC : Continuous fun p : S × S => covFn Z μ p.1 p.2)
    (hm : Continuous (meanFn Z μ)) (t : S) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s => μ.real {ω | ε ≤ |Z s ω - Z t ω|}) (𝓝 t) (𝓝 0) := by
  have h := (tendsto_integral_sq_increment hZ hC hm t).div_const (ε ^ 2)
  rw [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun s => measureReal_nonneg) (fun s => measureReal_ge_le hZ s t hε)

/-- **Mean-square Hölder bounds give the Kolmogorov condition with exponent 2.** -/
theorem isKolmogorovProcess_two [PseudoMetricSpace S] [IsProbabilityMeasure μ]
    (hZm : ∀ t, Measurable (Z t)) (hZ : SecondOrder Z μ) {M : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hb : ∀ s t, ∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ ≤ M * dist s t ^ q) :
    IsKolmogorovProcess Z μ 2 q M := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hZm (fun s t => ?_) two_pos hq
  have hD : MemLp (Z s - Z t) 2 μ := (hZ s).sub (hZ t)
  have hint : Integrable (fun ω => (Z s ω - Z t ω) ^ 2) μ := hD.integrable_sq
  have e1 : ∀ ω, edist (Z s ω) (Z t ω) ^ (2 : ℝ) = ENNReal.ofReal ((Z s ω - Z t ω) ^ 2) := by
    intro ω
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    congr 1
    rw [Real.rpow_two, sq_abs]
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω => sq_nonneg (Z s ω - Z t ω)), edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
  exact ENNReal.ofReal_le_ofReal (hb s t)

/-- A centred field with Gaussian covariance `exp(−d²)` has mean-square
increments at most `2 d²`. -/
theorem integral_sq_increment_le_gaussian [PseudoMetricSpace S] [IsProbabilityMeasure μ]
    (hZ : SecondOrder Z μ) (hC : ∀ s t, covFn Z μ s t = Real.exp (-dist s t ^ 2))
    (hm : ∀ s, meanFn Z μ s = 0) (s t : S) :
    ∫ ω, (Z s ω - Z t ω) ^ 2 ∂μ ≤ 2 * dist s t ^ 2 := by
  rw [integral_sq_increment hZ, hC, hC, hC, hm, hm, dist_self, dist_self]
  have := Real.add_one_le_exp (-dist s t ^ 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
    sub_self]
  linarith

/-- **A centred field with Gaussian covariance satisfies the Kolmogorov
condition with exponents `(2, 2)`.** -/
theorem isKolmogorovProcess_gaussianKernel [PseudoMetricSpace S] [IsProbabilityMeasure μ]
    (hZm : ∀ t, Measurable (Z t)) (hZ : SecondOrder Z μ)
    (hC : ∀ s t, covFn Z μ s t = Real.exp (-dist s t ^ 2)) (hm : ∀ s, meanFn Z μ s = 0) :
    IsKolmogorovProcess Z μ 2 2 2 :=
  isKolmogorovProcess_two hZm hZ two_pos fun s t => by
    have := integral_sq_increment_le_gaussian hZ hC hm s t
    simpa [Real.rpow_two] using this

end SpatialStatistics
