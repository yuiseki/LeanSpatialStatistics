import LeanSpatialStatistics.RandomField.Gaussian

/-!
# Conditioning a Gaussian vector on another

Random variables `X i` (`i : ι`, to be predicted) and `Y j` (`j : κ`,
observed) on a probability space, all square integrable, with covariance
blocks `Σxx`, `Σxy`, `Σyy` (`covX`, `covXY`, `covY`). For invertible `Σyy`:

* **Linear prediction**: the gain `K = Σxy Σyy⁻¹` (`gain`) and the residual
  `Rᵢ = Xᵢ − Σⱼ Kᵢⱼ Yⱼ` (`residual`). The residual is **uncorrelated** with every
  observation (`covariance_residual_obs`), for any second-order variables,
  Gaussian or not; its covariance is the **Schur complement**
  `Σxx − Σxy Σyy⁻¹ Σyx` (`covariance_residual`), which is therefore positive
  semidefinite (`schur_posSemidef`). The same follows from the block matrix
  alone: a PSD block matrix with positive definite `Σyy` has a PSD Schur
  complement (`Matrix.PosDef.fromBlocks₂₂` of Mathlib, `schur_of_block`).
* **Kriging**: each row of the gain solves the simple-kriging system
  `Σyy w = Cov(Y, Xᵢ)` (`covY_mulVec_gain`), so it equals the simple-kriging
  weights `Σyy⁻¹ Cov(Y, Xᵢ)` (`gain_eq_simpleKriging`).
* **Gaussian case**: if `(X, Y)` is jointly Gaussian then `(R, Y)` is jointly
  Gaussian (`hasGaussianLaw_residual_obs`), and uncorrelated means
  **independent** (`indepFun_residual_obs`, from Mathlib's
  `HasGaussianLaw.indepFun_of_covariance_eval`).
* **Conditional expectation** (measurable `X`, `Y`): hence
  `E[Xᵢ | σ(Y)] = E[Xᵢ] + Σⱼ Kᵢⱼ (Yⱼ − E[Yⱼ])` almost surely
  (`condExp_eq_linear`): the conditional mean is the simple-kriging /
  Gaussian-process-regression predictor, and the conditional covariance
  (the covariance of the independent residual) is the Schur complement,
  not depending on the observed values. Gaussian process regression with a
  known mean is therefore simple kriging. Universal kriging (unknown mean in
  a regression family) is a different estimator: it is the best linear
  *unbiased* predictor, not a conditional expectation under a fixed law.

For non-Gaussian second-order variables only the first part holds: the
linear predictor is the best *linear* predictor, not the conditional
expectation. A singular `Σyy` (repeated locations without noise) is not
covered; its inverse is not assumed to exist anywhere.
-/

namespace SpatialStatistics.Conditional

open MeasureTheory ProbabilityTheory Matrix Finset

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω)

/-- Covariance block of the observations. -/
noncomputable def covY : Matrix κ κ ℝ := Matrix.of fun j k => cov[Y j, Y k; P]
/-- Cross-covariance block. -/
noncomputable def covXY : Matrix ι κ ℝ := Matrix.of fun i j => cov[X i, Y j; P]
/-- Covariance block of the predicted variables. -/
noncomputable def covX : Matrix ι ι ℝ := Matrix.of fun i l => cov[X i, X l; P]

/-- The gain `Σxy Σyy⁻¹`. -/
noncomputable def gain : Matrix ι κ ℝ := covXY X Y P * (covY Y P)⁻¹

/-- The prediction residual `Xᵢ − Σⱼ Kᵢⱼ Yⱼ`. -/
noncomputable def residual (i : ι) (ω : Ω) : ℝ := X i ω - ∑ j, gain X Y P i j * Y j ω

variable {X Y P}

omit [Fintype κ] [DecidableEq κ] in
theorem covY_symm : (covY Y P)ᵀ = covY Y P := by
  ext j k; simp [covY, covariance_comm]

omit [Fintype ι] in
theorem memLp_gainSum [IsFiniteMeasure P] (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) :
    MemLp (fun ω => ∑ j, gain X Y P i j * Y j ω) 2 P := by
  have := memLp_finsetSum' (s := Finset.univ) (f := fun j ω => gain X Y P i j * Y j ω)
    (fun j _ => (hY j).const_mul _)
  convert this using 1; ext ω; simp [Finset.sum_apply]

omit [Fintype ι] in
theorem memLp_residual [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (i : ι) : MemLp (residual X Y P i) 2 P :=
  (hX i).sub (memLp_gainSum hY i)

omit [Fintype ι] in
/-- `cov(Σⱼ Kᵢⱼ Yⱼ, Z) = Σⱼ Kᵢⱼ cov(Yⱼ, Z)`. -/
theorem covariance_gainSum_left [IsFiniteMeasure P] (hY : ∀ j, MemLp (Y j) 2 P) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) (i : ι) :
    cov[fun ω => ∑ j, gain X Y P i j * Y j ω, Z; P] = ∑ j, gain X Y P i j * cov[Y j, Z; P] := by
  rw [covariance_fun_sum_left (fun j => (hY j).const_mul _) hZ]
  exact Finset.sum_congr rfl fun j _ => covariance_const_mul_left _

omit [Fintype ι] in
/-- **The residual is uncorrelated with every observation.** -/
theorem covariance_residual_obs [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) (hS : IsUnit (covY Y P).det) (i : ι) (k : κ) :
    cov[residual X Y P i, Y k; P] = 0 := by
  rw [show residual X Y P i = fun ω => X i ω - ∑ j, gain X Y P i j * Y j ω from rfl,
    covariance_fun_sub_left (hX i) (memLp_gainSum hY i) (hY k),
    covariance_gainSum_left hY (hY k)]
  have : ∑ j, gain X Y P i j * cov[Y j, Y k; P] = (gain X Y P * covY Y P) i k := by
    simp [Matrix.mul_apply, covY]
  rw [this, gain, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]
  simp [covXY]

omit [Fintype ι] in
/-- **The residual covariance is the Schur complement** `Σxx − Σxy Σyy⁻¹ Σyx`. -/
theorem covariance_residual [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) (hS : IsUnit (covY Y P).det) (i l : ι) :
    cov[residual X Y P i, residual X Y P l; P] =
      (covX X P - covXY X Y P * (covY Y P)⁻¹ * (covXY X Y P)ᵀ) i l := by
  have h1 : cov[residual X Y P i, residual X Y P l; P] =
      cov[X i, residual X Y P l; P] -
        cov[fun ω => ∑ j, gain X Y P i j * Y j ω, residual X Y P l; P] := by
    rw [show residual X Y P i = fun ω => X i ω - ∑ j, gain X Y P i j * Y j ω from rfl]
    exact covariance_fun_sub_left (hX i) (memLp_gainSum hY i) (memLp_residual hX hY l)
  rw [h1, covariance_gainSum_left hY (memLp_residual hX hY l)]
  have h2 : ∀ j, cov[Y j, residual X Y P l; P] = 0 := fun j => by
    rw [covariance_comm]; exact covariance_residual_obs hX hY hS l j
  simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [show residual X Y P l = fun ω => X l ω - ∑ j, gain X Y P l j * Y j ω from rfl,
    covariance_fun_sub_right (hX i) (hX l) (memLp_gainSum hY l),
    covariance_comm (X i) (fun ω => ∑ j, gain X Y P l j * Y j ω), covariance_gainSum_left hY (hX i)]
  simp only [Matrix.sub_apply, covX, Matrix.of_apply, Matrix.mul_apply, transpose_apply, covXY,
    gain, covariance_comm (X i) (X l)]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  have hsym : (covY Y P)⁻¹ m j = (covY Y P)⁻¹ j m := by
    have := congrFun (congrFun (transpose_nonsing_inv (covY Y P)) j) m
    rw [covY_symm] at this
    simpa [transpose_apply] using this
  rw [covariance_comm (Y m) (X i), hsym]; ring

omit [Fintype ι] in
/-- **The gain rows solve the simple-kriging system** `Σyy w = Cov(Y, Xᵢ)`. -/
theorem covY_mulVec_gain (hS : IsUnit (covY Y P).det) (i : ι) :
    covY Y P *ᵥ (fun j => gain X Y P i j) = fun k => cov[Y k, X i; P] := by
  ext k
  have h := congrFun (congrFun (show gain X Y P * covY Y P = covXY X Y P by
    rw [gain, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]) i) k
  simp only [Matrix.mul_apply] at h
  simp only [mulVec, dotProduct]
  calc ∑ j, covY Y P k j * gain X Y P i j = ∑ j, gain X Y P i j * covY Y P j k :=
        Finset.sum_congr rfl fun j _ => by rw [mul_comm]; simp [covY, covariance_comm]
    _ = covXY X Y P i k := h
    _ = cov[Y k, X i; P] := by simp [covXY, covariance_comm]

omit [Fintype ι] in
/-- **Gaussian process regression = simple kriging**: the coefficients of the
conditional mean are the simple-kriging weights `Σyy⁻¹ Cov(Y, Xᵢ)`
(`simpleKriging_solves`). -/
theorem gain_eq_simpleKriging (hS : IsUnit (covY Y P).det) (i : ι) :
    (fun j => gain X Y P i j) = (covY Y P)⁻¹ *ᵥ (fun k => cov[Y k, X i; P]) := by
  rw [← covY_mulVec_gain hS i, mulVec_mulVec, nonsing_inv_mul _ hS, one_mulVec]

/-- The residual covariance matrix is PSD, as a covariance matrix. -/
theorem schur_posSemidef [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) (hS : IsUnit (covY Y P).det) :
    (covX X P - covXY X Y P * (covY Y P)⁻¹ * (covXY X Y P)ᵀ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · ext i l
    simp only [conjTranspose_apply, star_trivial]
    rw [← covariance_residual hX hY hS, ← covariance_residual hX hY hS, covariance_comm]
  · have hq := quadForm_covFn_nonneg (Z := residual X Y P) (μ := P)
      (fun i => memLp_residual hX hY i) id a
    simp only [covFn, id] at hq
    simp only [star_trivial, dotProduct, mulVec, ← covariance_residual hX hY hS]
    convert hq using 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Schur complement from the block matrix alone.** -/
theorem schur_of_block [DecidableEq ι] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hD : D.PosDef) (h : (fromBlocks A B Bᵀ D).PosSemidef) : (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have := hD.isUnit.invertible
  have := (PosDef.fromBlocks₂₂ A B hD).mp (by simpa [conjTranspose_eq_transpose_of_trivial] using h)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-! ## Gaussian vectors -/

/-- **The residual and the observations are jointly Gaussian** when `(X, Y)` is. -/
theorem hasGaussianLaw_residual_obs
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) :
    HasGaussianLaw (fun ω => (fun i => residual X Y P i ω, fun j => Y j ω)) P := by
  let L : (ι → ℝ) × (κ → ℝ) →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _ - (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (gain X Y P))).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have h := hXY.map L
  convert h using 1
  funext ω
  ext i
  · simp [L, residual, Matrix.toLin'_apply, mulVec, dotProduct]
  · simp [L]

/-- **For jointly Gaussian vectors the residual is independent of the
observations.** -/
theorem indepFun_residual_obs
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hS : IsUnit (covY Y P).det) :
    IndepFun (fun ω i => residual X Y P i ω) (fun ω j => Y j ω) P := by
  have := hXY.isProbabilityMeasure
  exact (hasGaussianLaw_residual_obs hXY).indepFun_of_covariance_eval fun i j =>
    covariance_residual_obs (fun i => (hXY.fst.eval i).memLp_two)
      (fun j => (hXY.snd.eval j).memLp_two) hS i j

/-- **Conditional expectation of a Gaussian vector given another**: the
simple-kriging (Gaussian process regression) predictor. -/
theorem condExp_eq_linear
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j)) (hS : IsUnit (covY Y P).det)
    (i : ι) :
    P[X i | MeasurableSpace.comap (fun ω j => Y j ω) inferInstance] =ᵐ[P]
      fun ω => P[X i] + ∑ j, gain X Y P i j * (Y j ω - P[Y j]) := by
  have := hXY.isProbabilityMeasure
  have hXi : ∀ i, Integrable (X i) P := fun i => (hXY.fst.eval i).integrable
  have hYj : ∀ j, Integrable (Y j) P := fun j => (hXY.snd.eval j).integrable
  have hYvec : Measurable (fun ω j => Y j ω) := measurable_pi_iff.mpr hYm
  have hRm : ∀ i, Measurable (residual X Y P i) := fun i =>
    (hXm i).sub (Finset.measurable_sum _ fun j _ => (hYm j).const_mul _)
  have hRvec : Measurable (fun ω i => residual X Y P i ω) := measurable_pi_iff.mpr hRm
  have hle₂ : (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) ≤ ‹MeasurableSpace Ω› := hYvec.comap_le
  have hle₁ : MeasurableSpace.comap (fun ω i => residual X Y P i ω) inferInstance ≤
      ‹MeasurableSpace Ω› := hRvec.comap_le
  -- the residual part
  have hind : Indep (MeasurableSpace.comap (fun ω i => residual X Y P i ω) inferInstance) (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) P :=
    indepFun_residual_obs hXY hS
  have hR : P[residual X Y P i | (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] =ᵐ[P] fun _ => P[residual X Y P i] :=
    condExp_indep_eq hle₁ hle₂ (by
      have hm : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω i => residual X Y P i ω) inferInstance) _
          ((fun v : ι → ℝ => v i) ∘ (fun ω i => residual X Y P i ω)) :=
        (measurable_pi_apply i).comp (comap_measurable _)
      exact hm.stronglyMeasurable) hind
  -- the observed part
  have hGm : StronglyMeasurable[(MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] (fun ω => ∑ j, gain X Y P i j * Y j ω) := by
    refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
    have hm : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance) _
        ((fun v : κ → ℝ => v j) ∘ (fun ω j => Y j ω)) :=
      (measurable_pi_apply j).comp (comap_measurable _)
    exact hm
  have hGi : Integrable (fun ω => ∑ j, gain X Y P i j * Y j ω) P :=
    integrable_finsetSum _ fun j _ => (hYj j).const_mul _
  have hG : P[fun ω => ∑ j, gain X Y P i j * Y j ω | (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)] = fun ω => ∑ j, gain X Y P i j * Y j ω :=
    condExp_of_stronglyMeasurable hle₂ hGm hGi
  have hsplit : X i = fun ω => residual X Y P i ω + ∑ j, gain X Y P i j * Y j ω := by
    funext ω; simp [residual]
  have hRi : Integrable (residual X Y P i) P := (hXi i).sub hGi
  have hmean : P[residual X Y P i] = P[X i] - ∑ j, gain X Y P i j * P[Y j] := by
    rw [show residual X Y P i = fun ω => X i ω - ∑ j, gain X Y P i j * Y j ω from rfl,
      integral_sub (hXi i) hGi, integral_finsetSum _ fun j _ => (hYj j).const_mul _]
    simp [integral_const_mul]
  rw [hsplit]
  refine (condExp_add hRi hGi (MeasurableSpace.comap (fun ω j => Y j ω) inferInstance)).trans ?_
  rw [hG]
  filter_upwards [hR] with ω hω
  simp only [Pi.add_apply] at hω ⊢
  rw [hω, hmean]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hsplit]
  ring

end SpatialStatistics.Conditional
