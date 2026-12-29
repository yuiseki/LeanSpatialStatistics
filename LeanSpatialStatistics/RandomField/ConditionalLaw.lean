import LeanSpatialStatistics.RandomField.Conditional
import LeanSpatialStatistics.Kriging.Projection
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Conditional

/-!
# The conditional law of a Gaussian vector given another

`RandomField/Conditional.lean` computes the conditional expectation of a
Gaussian vector `X` given a jointly Gaussian `Y` with invertible covariance.
Here the whole **regular conditional distribution** (Mathlib's `condDistrib`)
is identified, and invertibility is dropped:

* a *gain* is any matrix `G` with `G Σyy = Σxy` (`IsGain`). It always exists
  (`exists_isGain`, by the `L²` projection), and equals `Σxy Σyy⁻¹` when `Σyy`
  is invertible (`isGain_gain`);
* `X − G Y` is independent of `Y` (`IsGain.indepFun`), with covariance
  `Σxx − G Σyx` (`IsGain.covariance_resid`);
* hence, for `P_Y`-almost every `y`, the conditional law of `X` given `Y = y` is
  `N(E X + G (y − E Y), Σxx − G Σyx)` (`IsGain.condDistrib_eq`,
  `condDistrib_eq_gaussian`). The conditional covariance does not depend on `y`;
* the predictive law of one coordinate is the corresponding real Gaussian
  (`IsGain.condDistrib_eval_eq`): the predictive distribution of Gaussian
  process regression.

The general mechanism is `condDistrib_add_eq`: if `R` is independent of `Y`,
the conditional law of `g(Y) + R` given `Y = y` is the law of `R` translated by
`g y`.
-/

namespace SpatialStatistics.Conditional

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped RealInnerProductSpace

/-! ## Translating an independent part -/

section Shift

variable {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace E]
  [AddCommGroup E] [MeasurableAdd₂ E]

/-- The kernel `y ↦ law of g y + r`, `r ~ ν`. -/
noncomputable def shiftKernel (ν : Measure E) [SFinite ν] (g : β → E) (hg : Measurable g) :
    Kernel β E :=
  (Kernel.deterministic g hg ×ₖ Kernel.const β ν).map (fun p => p.1 + p.2)

theorem shiftKernel_apply (ν : Measure E) [SFinite ν] {g : β → E} (hg : Measurable g) (y : β) :
    shiftKernel ν g hg y = ν.map (fun r => g y + r) := by
  rw [shiftKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance (ν : Measure E) [IsProbabilityMeasure ν] (g : β → E) (hg : Measurable g) :
    IsMarkovKernel (shiftKernel ν g hg) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem compProd_shiftKernel (μ : Measure β) [SFinite μ] (ν : Measure E) [IsProbabilityMeasure ν]
    {g : β → E} (hg : Measurable g) :
    μ ⊗ₘ shiftKernel ν g hg = (μ.prod ν).map (fun p => (p.1, g p.1 + p.2)) := by
  have hT : Measurable (fun p : β × E => (p.1, g p.1 + p.2)) := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun y => ?_
  rw [shiftKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {R : Ω → E} {g : β → E}

theorem map_prodMk_add (hY : AEMeasurable Y P) (hR : AEMeasurable R P) (hg : Measurable g)
    (h : IndepFun R Y P) :
    P.map (fun ω => (Y ω, g (Y ω) + R ω)) = P.map Y ⊗ₘ shiftKernel (P.map R) g hg := by
  rw [compProd_shiftKernel, ← (indepFun_iff_map_prod_eq_prod_map_map hY hR).mp h.symm,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk hR)]
  rfl

/-- **The conditional law of `g(Y) + R` given `Y`, for `R` independent of `Y`**,
is the law of `R` translated by `g y`. -/
theorem condDistrib_add_eq [StandardBorelSpace E] (hY : AEMeasurable Y P)
    (hR : AEMeasurable R P) (hg : Measurable g) (h : IndepFun R Y P) :
    condDistrib (fun ω => g (Y ω) + R ω) Y P =ᵐ[P.map Y]
      fun y => (P.map R).map (fun r => g y + r) := by
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd hY
    (Y := fun ω => g (Y ω) + R ω) ((hg.comp_aemeasurable hY).add hR) (map_prodMk_add hY hR hg h)
  filter_upwards [h1] with y hy
  rw [hy, shiftKernel_apply]

end Shift

/-! ## Gaussian vectors are determined by means and covariances -/

section Law

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}

theorem multivariateGaussian_map_add (c m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map (fun x => c + x) = multivariateGaussian (c + m) S := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [add_assoc]

/-- **A Gaussian vector has the law `N(E X, Cov X)`.** The covariance may be
singular. -/
theorem map_toLp_eq_multivariateGaussian {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) :
    P.map (fun ω => toLp 2 (fun i => X i ω)) =
      multivariateGaussian (toLp 2 fun i => P[X i]) (covX X P) := by
  have := hX.isProbabilityMeasure
  have h2 := hX.toLp_pi 2
  have hG : IsGaussian (P.map (fun ω => toLp 2 (fun i => X i ω))) := h2.isGaussian_map
  have hS : (covX X P).PosSemidef := by
    have := covMatrix_posSemidef (Z := X) (μ := P) (fun i => (hX.eval i).memLp_two) id
    exact this
  have hm := h2.aemeasurable
  refine IsGaussian.ext ?_ ?_
  · rw [integral_map hm (by fun_prop)]
    simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h2.integrable).symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hS, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hm]
    have e : ∀ i : ι, (fun u => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, u⟫) ∘
        (fun ω => toLp 2 (fun i => X i ω)) = X i := fun i => by
      funext ω; simp [PiLp.inner_apply]
    rw [e, e]
    simp [covX]

end Law

/-! ## Gains -/

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} {P : Measure Ω} {G : Matrix ι κ ℝ}

/-- `G` is a gain for predicting `X` from `Y`: `G Σyy = Σxy`. -/
def IsGain (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) (G : Matrix ι κ ℝ) : Prop :=
  G * covY Y P = covXY X Y P

/-- The residual `X − G Y`. -/
noncomputable def resid (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (G : Matrix ι κ ℝ) (i : ι) (ω : Ω) : ℝ :=
  X i ω - ∑ j, G i j * Y j ω

omit [Fintype ι] in
/-- `Σxy Σyy⁻¹` is a gain when `Σyy` is invertible. -/
theorem isGain_gain [DecidableEq κ] (hS : IsUnit (covY Y P).det) : IsGain X Y P (gain X Y P) := by
  rw [IsGain, gain, Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one]

omit [Fintype ι] in
/-- **A gain always exists**, also for a singular `Σyy`. -/
theorem exists_isGain [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hY : ∀ j, MemLp (Y j) 2 P) : ∃ G : Matrix ι κ ℝ, IsGain X Y P G := by
  have hZ : SecondOrder (Sum.elim X Y) P := fun s => by cases s <;> simp [hX, hY]
  choose G hG using fun i => exists_simpleKriging_weights hZ (Sum.inr : κ → ι ⊕ κ) (Sum.inl i)
  refine ⟨Matrix.of G, ?_⟩
  ext i k
  have h := congrFun (hG i) k
  simp only [covMatrix, covVec, covFn, mulVec, dotProduct, Sum.elim_inr, Sum.elim_inl] at h
  simp only [Matrix.mul_apply, covY, covXY, Matrix.of_apply]
  rw [covariance_comm (X i), ← h]
  exact sum_congr rfl fun j _ => by rw [covariance_comm, mul_comm]

omit [Fintype ι] in
theorem memLp_linear (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) :
    MemLp (fun ω => ∑ j, G i j * Y j ω) 2 P :=
  memLp_finsetSum univ fun j _ => (hY j).const_mul _

omit [Fintype ι] in
theorem memLp_resid (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) :
    MemLp (resid X Y G i) 2 P := (hX i).sub (memLp_linear hY i)

omit [Fintype ι] in
theorem covariance_linear_left [IsFiniteMeasure P] (hY : ∀ j, MemLp (Y j) 2 P) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) (i : ι) :
    cov[fun ω => ∑ j, G i j * Y j ω, Z; P] = ∑ j, G i j * cov[Y j, Z; P] := by
  rw [covariance_fun_sum_left (fun j => (hY j).const_mul _) hZ]
  exact sum_congr rfl fun j _ => covariance_const_mul_left _

omit [Fintype ι] in
/-- The residual of a gain is uncorrelated with the observations. -/
theorem IsGain.covariance_resid_obs [IsFiniteMeasure P] (hG : IsGain X Y P G)
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (i : ι) (k : κ) :
    cov[resid X Y G i, Y k; P] = 0 := by
  have h := congrFun (congrFun hG i) k
  simp only [Matrix.mul_apply, covY, covXY, Matrix.of_apply] at h
  rw [show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
    covariance_fun_sub_left (hX i) (memLp_linear hY i) (hY k), covariance_linear_left hY (hY k), h,
    sub_self]

omit [Fintype ι] in
/-- **The residual covariance** `Σxx − G Σyx`. -/
theorem IsGain.covariance_resid [IsFiniteMeasure P] (hG : IsGain X Y P G)
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P) :
    covX (resid X Y G) P = covX X P - G * (covXY X Y P)ᵀ := by
  ext i l
  simp only [covX, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply, covXY]
  have h0 : cov[resid X Y G i, resid X Y G l; P] = cov[resid X Y G i, X l; P] := by
    rw [show resid X Y G l = fun ω => X l ω - ∑ j, G l j * Y j ω from rfl,
      covariance_fun_sub_right (memLp_resid hX hY i) (hX l) (memLp_linear hY l),
      covariance_comm _ (fun ω => ∑ j, G l j * Y j ω),
      covariance_linear_left hY (memLp_resid hX hY i)]
    simp only [covariance_comm (Y _), hG.covariance_resid_obs hX hY, mul_zero, sum_const_zero,
      sub_zero]
  rw [h0, show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
    covariance_fun_sub_left (hX i) (memLp_linear hY i) (hX l), covariance_linear_left hY (hX l)]
  simp only [covariance_comm (Y _)]

/-- The residual and the observations are jointly Gaussian. -/
theorem hasGaussianLaw_resid_obs
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) (G : Matrix ι κ ℝ) :
    HasGaussianLaw (fun ω => (fun i => resid X Y G i ω, fun j => Y j ω)) P := by
  let L : (ι → ℝ) × (κ → ℝ) →L[ℝ] (ι → ℝ) × (κ → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _ - (LinearMap.toContinuousLinearMap
      (Matrix.mulVecLin G)).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have h := hXY.map L
  convert h using 1
  funext ω
  ext i
  · simp [L, resid, mulVec, dotProduct]
  · simp [L]

/-- **The residual of a gain is independent of the observations.** -/
theorem IsGain.indepFun (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) :
    IndepFun (fun ω i => resid X Y G i ω) (fun ω j => Y j ω) P := by
  have := hXY.isProbabilityMeasure
  exact (hasGaussianLaw_resid_obs hXY G).indepFun_of_covariance_eval fun i j =>
    hG.covariance_resid_obs (fun i => (hXY.fst.eval i).memLp_two)
      (fun j => (hXY.snd.eval j).memLp_two) i j

/-- The conditional mean `E X + G (y − E Y)`. -/
noncomputable def condMean (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (P : Measure Ω) (G : Matrix ι κ ℝ)
    (y : κ → ℝ) : EuclideanSpace ℝ ι :=
  toLp 2 fun i => P[X i] + ∑ j, G i j * (y j - P[Y j])

variable [DecidableEq ι]

/-- **The conditional law of a Gaussian vector given another**: for almost every
`y`, the regular conditional distribution of `X` given `Y = y` is
`N(E X + G (y − E Y), Σxx − G Σyx)`, for every gain `G`. No invertibility of
`Σyy` is assumed. -/
theorem IsGain.condDistrib_eq (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (fun ω => toLp 2 (fun i => X i ω)) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => multivariateGaussian (condMean X Y P G y) (covX X P - G * (covXY X Y P)ᵀ) := by
  have := hXY.isProbabilityMeasure
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i => (hXY.fst.eval i).memLp_two
  have hY2 : ∀ j, MemLp (Y j) 2 P := fun j => (hXY.snd.eval j).memLp_two
  have hR := (hasGaussianLaw_resid_obs hXY G).fst
  let g : (κ → ℝ) → EuclideanSpace ℝ ι := fun y => toLp 2 fun i => ∑ j, G i j * y j
  have hg : Measurable g := by fun_prop
  have hi : IndepFun (fun ω => toLp 2 (fun i => resid X Y G i ω)) (fun ω j => Y j ω) P :=
    (hG.indepFun hXY).comp (φ := toLp 2) (ψ := id) (by fun_prop) measurable_id
  have h := condDistrib_add_eq hXY.snd.aemeasurable (hR.toLp_pi 2).aemeasurable hg hi
  have e : (fun ω => g (fun j => Y j ω) + toLp 2 (fun i => resid X Y G i ω)) =
      fun ω => toLp 2 (fun i => X i ω) := by
    funext ω; ext i; simp [g, resid]
  rw [e] at h
  filter_upwards [h] with y hy
  rw [hy, map_toLp_eq_multivariateGaussian hR, multivariateGaussian_map_add,
    hG.covariance_resid hX2 hY2]
  congr 1
  ext i
  have hm : P[resid X Y G i] = P[X i] - ∑ j, G i j * P[Y j] := by
    rw [show resid X Y G i = fun ω => X i ω - ∑ j, G i j * Y j ω from rfl,
      integral_sub ((hX2 i).integrable one_le_two) ((memLp_linear hY2 i).integrable one_le_two),
      integral_finsetSum _ fun j _ => ((hY2 j).integrable one_le_two).const_mul _]
    simp [integral_const_mul]
  simp only [g, condMean, PiLp.add_apply, hm, mul_sub, sum_sub_distrib]
  ring

/-- **Invertible case**: `X | Y = y ~ N(E X + Σxy Σyy⁻¹ (y − E Y), Σxx − Σxy Σyy⁻¹ Σyx)`. -/
theorem condDistrib_eq_gaussian [DecidableEq κ]
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P)
    (hS : IsUnit (covY Y P).det) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (fun ω => toLp 2 (fun i => X i ω)) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => multivariateGaussian (condMean X Y P (gain X Y P) y)
        (covX X P - covXY X Y P * (covY Y P)⁻¹ * (covXY X Y P)ᵀ) :=
  (isGain_gain hS).condDistrib_eq hXY

/-- **The predictive distribution of one coordinate** (Gaussian process
regression): a real Gaussian whose variance does not depend on the data. -/
theorem IsGain.condDistrib_eval_eq (hG : IsGain X Y P G)
    (hXY : HasGaussianLaw (fun ω => (fun i => X i ω, fun j => Y j ω)) P) (i : ι) :
    haveI := hXY.isProbabilityMeasure
    condDistrib (X i) (fun ω j => Y j ω) P =ᵐ[P.map (fun ω j => Y j ω)]
      fun y => gaussianReal (P[X i] + ∑ j, G i j * (y j - P[Y j]))
        ((covX X P - G * (covXY X Y P)ᵀ) i i).toNNReal := by
  have := hXY.isProbabilityMeasure
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i => (hXY.fst.eval i).memLp_two
  have hY2 : ∀ j, MemLp (Y j) 2 P := fun j => (hXY.snd.eval j).memLp_two
  have hPSD : (covX X P - G * (covXY X Y P)ᵀ).PosSemidef := by
    rw [← hG.covariance_resid hX2 hY2]
    exact covMatrix_posSemidef (Z := resid X Y G) (μ := P) (fun i => memLp_resid hX2 hY2 i) id
  have hev : Measurable (fun x : EuclideanSpace ℝ ι => x i) := by fun_prop
  have h1 := condDistrib_comp (μ := P) hXY.snd.aemeasurable (hXY.fst.toLp_pi 2).aemeasurable hev
  filter_upwards [h1, hG.condDistrib_eq hXY] with y hy hy2
  have e : (fun x : EuclideanSpace ℝ ι => x i) ∘ (fun ω => toLp 2 (fun i => X i ω)) = X i := rfl
  rw [e] at hy
  rw [hy, Kernel.map_apply _ hev, hy2, (measurePreserving_eval_multivariateGaussian hPSD).map_eq]
  rfl

end SpatialStatistics.Conditional
