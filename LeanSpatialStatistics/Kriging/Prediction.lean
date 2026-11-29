import LeanSpatialStatistics.RandomField.Covariance
import LeanSpatialStatistics.Kriging.Basic

/-!
# Kriging from the probability model

For a second-order random field `Z` on a probability space, observed at
locations `sᵢ`, and a target location `s₀`:

* **Simple kriging** (known mean function `m`): the predictor
  `m(s₀) + Σᵢ wᵢ (Z(sᵢ) − m(sᵢ))` has mean-zero error (`skError_mean`), and
  its mean squared error is `krigingRisk K k c₀ w` with `K` the covariance
  matrix, `kᵢ = C(sᵢ, s₀)`, `c₀ = C(s₀, s₀)` (`skError_mse`). Hence the
  solution of `K w = k` is the best linear predictor (`sk_optimal`), its
  error is uncorrelated with every observation (`skError_orthogonal`, the
  orthogonality of an L² projection), and the kriging variance is
  nonnegative (`skError_mse_nonneg`).
* **Ordinary kriging** (unknown constant mean): for the fields
  `Z_m = m + Y`, `Y` centred, the predictor `Σᵢ wᵢ Z_m(sᵢ)` is unbiased for
  every `m` exactly when `Σ wᵢ = 1` (`ok_unbiased_iff`); then its mean squared
  error does not depend on `m` and is `krigingRisk` for `Y`
  (`ok_mse`), so `ordinaryKriging_le` gives the best linear unbiased
  predictor (`ok_optimal`).

The predicted quantity is the field value `Z(s₀)`, not a future noisy
observation of it; with observation noise `K` becomes `K + τ² I` while `k`
and `c₀` stay those of the field (`covMatrix_noisy`). Optimality is among
linear predictors and with respect to the assumed covariance; it says nothing
about whether that covariance describes the data. Gaussianity is not used:
the conditional-expectation optimality of Gaussian process regression is a
different, stronger statement, not formalized here.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Finset Matrix

variable {S Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]

/-- The covariances of the observations with the target. -/
noncomputable def covVec (Z : RandomField S Ω) (μ : Measure Ω) (loc : ι → S) (s₀ : S) : ι → ℝ :=
  fun i => covFn Z μ (loc i) s₀

/-- The error of the simple kriging predictor with weights `w`. -/
noncomputable def skError (Z : RandomField S Ω) (μ : Measure Ω) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) (ω : Ω) : ℝ :=
  meanFn Z μ s₀ + ∑ i, w i * (Z (loc i) ω - meanFn Z μ (loc i)) - Z s₀ ω

theorem skError_eq (Z : RandomField S Ω) (μ : Measure Ω) (loc : ι → S) (s₀ : S) (w : ι → ℝ) :
    skError Z μ loc s₀ w = fun ω => (∑ i, w i * Z (loc i) ω - Z s₀ ω) +
      (meanFn Z μ s₀ - ∑ i, w i * meanFn Z μ (loc i)) := by
  funext ω
  simp only [skError, mul_sub, sum_sub_distrib]
  ring

variable {Z : RandomField S Ω} {μ : Measure Ω}

theorem sum_memLp (hZ : SecondOrder Z μ) (loc : ι → S) (w : ι → ℝ) :
    MemLp (fun ω => ∑ i, w i * Z (loc i) ω) 2 μ :=
  memLp_finsetSum univ fun i _ => (hZ (loc i)).const_mul (w i)

theorem linComb_memLp (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S) (w : ι → ℝ) :
    MemLp (fun ω => ∑ i, w i * Z (loc i) ω - Z s₀ ω) 2 μ :=
  (sum_memLp hZ loc w).sub (hZ s₀)

/-- The variance of `Σ wᵢ Z(sᵢ) − Z(s₀)` is the kriging risk. -/
theorem variance_linComb_target [IsFiniteMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) :
    Var[fun ω => ∑ i, w i * Z (loc i) ω - Z s₀ ω; μ] =
      krigingRisk (covMatrix Z μ loc) (covVec Z μ loc s₀) (covFn Z μ s₀ s₀) w := by
  have h := variance_linComb hZ (ι := Option ι) (fun o => o.elim s₀ loc) (fun o => o.elim (-1) w)
  have hf : (fun ω => ∑ o : Option ι, o.elim (-1) w * Z (o.elim s₀ loc) ω) =
      fun ω => ∑ i, w i * Z (loc i) ω - Z s₀ ω := by
    funext ω; rw [Fintype.sum_option]; simp; ring
  rw [hf] at h
  rw [h, Fintype.sum_option]
  simp only [Option.elim, Fintype.sum_option]
  simp only [krigingRisk, dotProduct, mulVec, covMatrix, covVec, mul_sum]
  have hc : ∀ i, covFn Z μ s₀ (loc i) = covFn Z μ (loc i) s₀ := fun i => covFn_comm Z μ _ _
  simp only [hc]
  rw [sum_add_distrib]
  have e1 : ∑ i, w i * -1 * covFn Z μ (loc i) s₀ = -∑ i, w i * covFn Z μ (loc i) s₀ := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, -1 * w i * covFn Z μ (loc i) s₀ = -∑ i, w i * covFn Z μ (loc i) s₀ := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have e3 : ∑ i, ∑ j, w i * w j * covFn Z μ (loc i) (loc j) =
      ∑ i, ∑ j, w i * (covFn Z μ (loc i) (loc j) * w j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e3, ← mul_sum]
  ring

/-- **The simple kriging error has mean zero.** -/
theorem skError_mean [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) : μ[skError Z μ loc s₀ w] = 0 := by
  have hint : ∀ s, Integrable (Z s) μ := fun s => (hZ s).integrable one_le_two
  rw [skError_eq, integral_add ((linComb_memLp hZ loc s₀ w).integrable one_le_two)
    (integrable_const _), integral_const, integral_sub ((sum_memLp hZ loc w).integrable one_le_two)
      (hint s₀), integral_finsetSum _ fun i _ => (hint _).const_mul _]
  simp only [integral_const_mul, meanFn, probReal_univ, one_smul]
  ring

/-- **The mean squared error of simple kriging is the kriging risk.** -/
theorem skError_mse [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) :
    μ[fun ω => skError Z μ loc s₀ w ω ^ 2] =
      krigingRisk (covMatrix Z μ loc) (covVec Z μ loc s₀) (covFn Z μ s₀ s₀) w := by
  have hm := skError_mean hZ loc s₀ w
  have hmeas : AEMeasurable (skError Z μ loc s₀ w) μ := by
    rw [skError_eq]; exact (linComb_memLp hZ loc s₀ w).aemeasurable.add aemeasurable_const
  have hv := variance_eq_integral hmeas
  rw [hm] at hv
  simp only [sub_zero] at hv
  rw [← hv, skError_eq, variance_add_const (linComb_memLp hZ loc s₀ w).aestronglyMeasurable,
    variance_linComb_target hZ]

theorem skError_mse_nonneg (loc : ι → S) (s₀ : S) (w : ι → ℝ) :
    0 ≤ μ[fun ω => skError Z μ loc s₀ w ω ^ 2] :=
  integral_nonneg fun _ => sq_nonneg _

/-- **Simple kriging is the best linear predictor.** -/
theorem sk_optimal [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    {w : ι → ℝ} (hw : covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀) (v : ι → ℝ) :
    μ[fun ω => skError Z μ loc s₀ w ω ^ 2] ≤ μ[fun ω => skError Z μ loc s₀ v ω ^ 2] := by
  rw [skError_mse hZ, skError_mse hZ]
  exact simpleKriging_le (covMatrix_posSemidef hZ loc) _ hw v

/-- **Orthogonality**: the covariance of the error with each observation is
`(K w − k)ᵢ`, so it vanishes at the simple kriging weights. -/
theorem skError_orthogonal [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) (i : ι) :
    cov[skError Z μ loc s₀ w, Z (loc i); μ] = (covMatrix Z μ loc *ᵥ w - covVec Z μ loc s₀) i := by
  have hint : ∀ s, Integrable (Z s) μ := fun s => (hZ s).integrable one_le_two
  rw [skError_eq, covariance_add_const_left ((linComb_memLp hZ loc s₀ w).integrable one_le_two),
    covariance_fun_sub_left (sum_memLp hZ loc w) (hZ s₀) (hZ _)]
  rw [covariance_fun_sum_left (fun j => (hZ (loc j)).const_mul (w j)) (hZ _)]
  simp only [covariance_const_mul_left, Pi.sub_apply, mulVec, dotProduct, covMatrix, covVec]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [covariance_comm, covFn]; ring
  · rw [covFn, covariance_comm]

/-! ## Ordinary kriging -/

/-- **Unbiasedness for every constant mean** holds exactly when the weights
sum to one. `Y` is a centred second-order field and `Z_m = m + Y`. -/
theorem ok_unbiased_iff [IsProbabilityMeasure μ] {Y : RandomField S Ω} (hY : SecondOrder Y μ)
    (hc : ∀ s, μ[Y s] = 0) (loc : ι → S) (s₀ : S) (w : ι → ℝ) :
    (∀ m : ℝ, μ[fun ω => ∑ i, w i * (m + Y (loc i) ω) - (m + Y s₀ ω)] = 0) ↔ ∑ i, w i = 1 := by
  have hint : ∀ s, Integrable (Y s) μ := fun s => (hY s).integrable one_le_two
  have key : ∀ m : ℝ, μ[fun ω => ∑ i, w i * (m + Y (loc i) ω) - (m + Y s₀ ω)] =
      m * (∑ i, w i - 1) := by
    intro m
    have hm : ∀ s, Integrable (fun ω => m + Y s ω) μ := fun s => (integrable_const m).add (hint s)
    have hs : Integrable (fun ω => ∑ i, w i * (m + Y (loc i) ω)) μ :=
      integrable_finsetSum univ fun i _ => (hm _).const_mul _
    rw [integral_sub hs (hm s₀), integral_finsetSum _ fun i _ => (hm _).const_mul _]
    simp only [integral_const_mul]
    have he : ∀ s, ∫ ω, (m + Y s ω) ∂μ = m := fun s => by
      rw [integral_add (integrable_const m) (hint s), integral_const, hc]; simp
    simp only [he]
    rw [← sum_mul]; ring
  constructor
  · intro h; have := key 1; rw [h 1] at this; linarith
  · intro h m; rw [key, h, sub_self, mul_zero]

/-- **The mean squared error of an unbiased ordinary kriging predictor** does
not depend on the unknown mean and is the kriging risk of the centred field. -/
theorem ok_mse [IsProbabilityMeasure μ] {Y : RandomField S Ω} (hY : SecondOrder Y μ)
    (hc : ∀ s, μ[Y s] = 0) (loc : ι → S) (s₀ : S) {w : ι → ℝ} (hw : ∑ i, w i = 1) (m : ℝ) :
    μ[fun ω => (∑ i, w i * (m + Y (loc i) ω) - (m + Y s₀ ω)) ^ 2] =
      krigingRisk (covMatrix Y μ loc) (covVec Y μ loc s₀) (covFn Y μ s₀ s₀) w := by
  have e : (fun ω => (∑ i, w i * (m + Y (loc i) ω) - (m + Y s₀ ω)) ^ 2) =
      fun ω => skError Y μ loc s₀ w ω ^ 2 := by
    funext ω
    simp only [skError, meanFn, hc, sub_zero, zero_add, mul_add, sum_add_distrib, ← sum_mul, hw]
    ring
  rw [e, skError_mse hY]

/-- **Ordinary kriging is the best linear unbiased predictor.** -/
theorem ok_optimal [IsProbabilityMeasure μ] {Y : RandomField S Ω} (hY : SecondOrder Y μ)
    (hc : ∀ s, μ[Y s] = 0) (loc : ι → S) (s₀ : S) {w : ι → ℝ} {l : ℝ}
    (hsys : covMatrix Y μ loc *ᵥ w + l • (fun _ => 1) = covVec Y μ loc s₀) (hw : ∑ i, w i = 1)
    {v : ι → ℝ} (hv : ∑ i, v i = 1) (m : ℝ) :
    μ[fun ω => (∑ i, w i * (m + Y (loc i) ω) - (m + Y s₀ ω)) ^ 2] ≤
      μ[fun ω => (∑ i, v i * (m + Y (loc i) ω) - (m + Y s₀ ω)) ^ 2] := by
  rw [ok_mse hY hc loc s₀ hw, ok_mse hY hc loc s₀ hv]
  exact ordinaryKriging_le (covMatrix_posSemidef hY loc) _ hsys hw hv

end SpatialStatistics
