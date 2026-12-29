import LeanSpatialStatistics.RandomField.Kernel

/-!
# Gaussian random vectors and Gaussian random fields (finite-dimensional)

Built on Mathlib's `stdGaussian` and `multivariateGaussian` (the latter is
`μ + √S ε` with the continuous functional calculus square root).

* `affineGaussian μ L`: the law of `μ + L ε` for a standard Gaussian vector
  `ε` and **any** square matrix `L`. It is Gaussian, has mean `μ`
  (`integral_id_affineGaussian`) and covariance `L Lᵀ`
  (`covarianceBilin_affineGaussian`, `covariance_eval_affineGaussian`), so it
  is `multivariateGaussian μ (L Lᵀ)` (`affineGaussian_eq`): every
  factorization `K = L Lᵀ` (Cholesky, square root, any other) generates the
  same law. Degenerate (singular) `K` is allowed.
* `isPSDKernel_iff_exists_field`: a function `C` is a PSD kernel exactly when,
  for every finite family of locations, some second-order random vector has
  covariances `C(sᵢ, sⱼ)`. One direction is `covFn_isPSDKernel`, the other a
  centred Gaussian vector.
* `kernelFamily C I`: the centred Gaussian laws on `I → ℝ` for finite sets
  `I` of locations; restricting to a subset gives the law of the subset
  (`isProjectiveMeasureFamily_kernelFamily`). This is the consistency
  hypothesis of Kolmogorov's extension theorem. The projective limit (a
  measure on `S → ℝ`, i.e. a Gaussian random field on all of `S`) is
  constructed in `RandomField/GaussianProcess.lean`, without that theorem. No
  regularity of sample paths (continuous modifications) is proved.

Conditional Gaussian distributions (and with them the identification of
kriging with Gaussian process regression as a conditional expectation) are in
`RandomField/Conditional.lean` and `RandomField/ConditionalLaw.lean`.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of `μ + L ε`, `ε` standard Gaussian. -/
noncomputable def affineGaussian (μ : EuclideanSpace ℝ ι) (L : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map fun x => μ + toEuclideanCLM (𝕜 := ℝ) L x

variable {μ : EuclideanSpace ℝ ι} {L : Matrix ι ι ℝ}

instance isGaussian_affineGaussian : IsGaussian (affineGaussian μ L) := by
  have h : (fun x => μ + (toEuclideanCLM (𝕜 := ℝ) L) x) =
    (fun x => μ + x) ∘ ((toEuclideanCLM (𝕜 := ℝ) L)) := rfl
  simp only [affineGaussian]
  rw [h, ← Measure.map_map (measurable_const_add μ) (by fun_prop)]
  infer_instance

/-- **The mean of `μ + L ε` is `μ`.** -/
theorem integral_id_affineGaussian : ∫ x, x ∂(affineGaussian μ L) = μ := by
  rw [affineGaussian, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const _), integral_const]
  · simp [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
  · exact IsGaussian.integrable_id.comp_measurable (by fun_prop)

/-- **The covariance of `μ + L ε` is `L Lᵀ`.** -/
theorem covarianceBilin_affineGaussian (x y : EuclideanSpace ℝ ι) :
    covarianceBilin (affineGaussian μ L) x y = x ⬝ᵥ (L * Lᵀ) *ᵥ y := by
  have h : (fun x => μ + x) ∘ ((toEuclideanCLM (𝕜 := ℝ) L)) =
    (fun x => μ + (toEuclideanCLM (𝕜 := ℝ) L) x) := rfl
  simp only [affineGaussian]
  rw [← h, ← Measure.map_map (measurable_const_add μ) (by fun_prop), covarianceBilin_map_const_add,
    covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← ContinuousLinearMap.mul_def, ← map_mul,
    inner_toEuclideanCLM, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem covariance_eval_affineGaussian (i j : ι) :
    cov[fun x => x i, fun x => x j; affineGaussian μ L] = (L * Lᵀ) i j := by
  have (i : ι) : (fun x : EuclideanSpace ℝ ι => x i) =
      fun x => ⟪EuclideanSpace.basisFun ι ℝ i, x⟫ := by ext; simp [PiLp.inner_apply]
  rw [this, this, ← covarianceBilin_apply_eq_cov, covarianceBilin_affineGaussian]
  · simp
  · exact IsGaussian.memLp_two_id

/-- **Every factorization gives the same law**: `μ + L ε` is distributed as
`multivariateGaussian μ (L Lᵀ)`. -/
theorem affineGaussian_eq : affineGaussian μ L = multivariateGaussian μ (L * Lᵀ) := by
  have hpsd : (L * Lᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L
  apply IsGaussian.ext
  · simp [integral_id_affineGaussian]
  · ext x y
    rw [covarianceBilin_affineGaussian, covarianceBilin_multivariateGaussian hpsd]

/-! ## PSD kernels are exactly the covariances of finite families -/

omit [DecidableEq ι] in
/-- A PSD kernel gives a PSD matrix on any finite family of locations. -/
theorem IsPSDKernel.posSemidef {S : Type*} {C : S → S → ℝ} (hC : IsPSDKernel C) (loc : ι → S) :
    (Matrix.of fun i j => C (loc i) (loc j)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [hC.1], fun a => ?_⟩
  set e := Fintype.equivFin ι
  have := hC.2 _ (loc ∘ e.symm) (a ∘ e.symm)
  simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum]
  refine le_of_le_of_eq this ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by simp [Function.comp]; ring

/-- **Characterisation of PSD kernels.** `C` is a PSD kernel iff for every
finite family of locations some second-order random vector on a probability
space has exactly the covariances `C(sᵢ, sⱼ)` (a centred Gaussian one
suffices). -/
theorem isPSDKernel_iff_exists_field {S : Type*} (C : S → S → ℝ) :
    IsPSDKernel C ↔ ∀ (n : ℕ) (loc : Fin n → S), ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure ν ∧ SecondOrder (fun i (x : EuclideanSpace ℝ (Fin n)) => x i) ν ∧
        ∀ i j, covFn (fun i (x : EuclideanSpace ℝ (Fin n)) => x i) ν i j = C (loc i) (loc j) := by
  constructor
  · intro hC n loc
    have hK := hC.posSemidef loc
    refine ⟨multivariateGaussian 0 (Matrix.of fun i j => C (loc i) (loc j)), inferInstance,
      fun i => ?_, fun i j => ?_⟩
    · have := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (Matrix.of fun i j => C (loc i) (loc j))))
      simpa using this
    · rw [covFn, covariance_eval_multivariateGaussian hK]; rfl
  · intro h
    refine ⟨fun s t => ?_, fun n loc a => ?_⟩
    · obtain ⟨ν, hν, -, hc⟩ := h 2 ![s, t]
      have h1 := hc 0 1
      have h2 := hc 1 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      rw [← h1, ← h2, covFn_comm]
    · obtain ⟨ν, hν, h2, hc⟩ := h n loc
      have := quadForm_covFn_nonneg h2 id a
      simpa [hc] using this

/-! ## The projective family of a Gaussian random field -/

section Projective

variable {S : Type*} [DecidableEq S]

/-- The kernel matrix on a finite set of locations. -/
def kernelMatrix (C : S → S → ℝ) (I : Finset S) : Matrix I I ℝ := Matrix.of fun s t => C s t

/-- The centred Gaussian law with covariance `C` on the coordinates `I → ℝ`. -/
noncomputable def kernelFamily (C : S → S → ℝ) (I : Finset S) : Measure (I → ℝ) :=
  multivariateGaussian 0 (kernelMatrix C I) |>.map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

theorem measurePreserving_ofLp_kernelFamily (C : S → S → ℝ) (I : Finset S) :
    MeasurePreserving ofLp (multivariateGaussian 0 (kernelMatrix C I)) (kernelFamily C I) where
  measurable := by fun_prop
  map_eq := rfl

omit [DecidableEq S] in
theorem kernelMatrix_posSemidef {C : S → S → ℝ} (hC : IsPSDKernel C) (I : Finset S) :
    (kernelMatrix C I).PosSemidef := hC.posSemidef (fun s : I => (s : S))

/-- **Consistency of the finite-dimensional laws**: restricting the law on `J`
to `I ⊆ J` gives the law on `I`. -/
theorem isProjectiveMeasureFamily_kernelFamily {C : S → S → ℝ} (hC : IsPSDKernel C) :
    IsProjectiveMeasureFamily (α := fun _ : S => ℝ) (kernelFamily C) := by
  intro I J hJI
  nth_rw 2 [kernelFamily]
  rw [Measure.map_map]
  · have : (Finset.restrict₂ (π := fun _ => ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by ext; simp
    rw [this, ((measurePreserving_ofLp_kernelFamily C J).comp
        (measurePreserving_restrict₂_multivariateGaussian (kernelMatrix_posSemidef hC I) hJI)).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- The covariances of the finite-dimensional laws are the kernel. -/
theorem covariance_kernelFamily {C : S → S → ℝ} (hC : IsPSDKernel C) (I : Finset S) (s t : I) :
    cov[fun x => x s, fun x => x t; kernelFamily C I] = C s t := by
  rw [kernelFamily, covariance_map_equiv]
  exact covariance_eval_multivariateGaussian (kernelMatrix_posSemidef hC I) s t

end Projective

end SpatialStatistics
