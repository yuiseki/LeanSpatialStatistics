import LeanSpatialStatistics.RandomField.ConditionalLaw
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Existence of a Gaussian process with a given covariance kernel

For every positive semidefinite kernel `C` on **any** set `S` of locations
(countable or not) and every mean function, a Gaussian process with that mean
and covariance exists (`exists_isGaussianProcess`), so PSD kernels are exactly
the covariance functions of Gaussian processes on all of `S`
(`isPSDKernel_iff_exists_isGaussianProcess`). Its law on `S → ℝ` is the
projective limit of the finite-dimensional laws `kernelFamily C`
(`exists_isProjectiveLimit_kernelFamily`), and is the only one
(Mathlib's `IsProjectiveLimit.unique`).

Kolmogorov's extension theorem, absent from Mathlib v4.35.0, is not needed. The
construction is the **isonormal process**:

1. `C` is a Gram kernel `C s t = ⟪φ s, φ t⟫` in its reproducing kernel Hilbert
   space `H` (`IsPSDKernel.exists_feature_map`, from Mathlib's `RKHS.OfKernel`);
2. on the product space `I → ℝ` with independent standard normal coordinates
   (Mathlib's `Measure.infinitePi`, which exists for every index set), the
   coordinates are orthonormal in `L²`, so a Hilbert basis of `H` indexed by `I`
   gives a linear isometry `W : H → L²` (`exists_isonormal`);
3. every `W h` is an `L²` limit of finite Gaussian sums, hence has the law
   `N(0, ‖h‖²)` (`map_eq_gaussianReal_of_mem_closure`), and since `W` is linear,
   all finite families `W h₁, …, W hₙ` are jointly Gaussian;
4. `Z s = m s + W (φ s)`.

Sample path properties are not claimed: the process is a family of random
variables, one for each location.
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Matrix Finset WithLp Filter Topology
open scoped RealInnerProductSpace NNReal

universe u

/-! ## A feature map -/

/-- **Every PSD kernel is a Gram kernel**: `C s t = ⟪φ s, φ t⟫` for a map `φ`
into a Hilbert space (the converse is `isPSDKernel_inner`). -/
theorem IsPSDKernel.exists_feature_map {S : Type u} {C : S → S → ℝ} (hC : IsPSDKernel C) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (φ : S → H), ∀ s t, ⟪φ s, φ t⟫ = C s t := by
  classical
  let K : Matrix S S (ℝ →L[ℝ] ℝ) := Matrix.of fun s t => C s t • (1 : ℝ →L[ℝ] ℝ)
  have hK : K.PosSemidef := by
    rw [RKHS.posSemidef_iff_re_sum_kernel']
    refine ⟨?_, fun v => ?_⟩
    · ext s t
      simp [K, Matrix.conjTranspose_apply, star_smul, hC.1 s t]
    · have h := (hC.posSemidef (fun s : v.support => (s : S))).dotProduct_mulVec_nonneg
        (fun s => v s)
      simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply] at h
      have e : (v.sum fun x w => v.sum fun x' w' => ⟪K x' x w, w'⟫) =
          ∑ i : v.support, v i * ∑ j : v.support, C i j * v j := by
        simp only [Finsupp.sum]
        rw [← Finset.sum_coe_sort v.support]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_coe_sort v.support, mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [K, hC.1 j i]
        ring
      rw [e]
      exact h
  have : Fact K.PosSemidef := ⟨hK⟩
  refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
    fun s => RKHS.kerFun (RKHS.OfKernel K) s 1, fun s t => ?_⟩
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
  simp [K, hC.1 t s]

/-! ## Gaussian laws in `L²` -/

section Closure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_abs_le_norm (f : Lp ℝ 2 μ) : ∫ ω, |f ω| ∂μ ≤ ‖f‖ := by
  have h2 := Lp.memLp f
  have h : ∫ ω, |f ω| ∂μ = (eLpNorm f 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm h2.aestronglyMeasurable]
    · rfl
    · exact h2.aestronglyMeasurable
  rw [h, Lp.norm_def]
  exact ENNReal.toReal_mono h2.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

omit [IsProbabilityMeasure μ] in
theorem charFun_map_Lp (f : Lp ℝ 2 μ) (t : ℝ) :
    charFun (μ.map f) t = ∫ ω, Complex.exp (Complex.I * (t * f ω : ℝ)) ∂μ := by
  rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable f).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  push_cast
  ring

theorem integrable_exp_Lp (f : Lp ℝ 2 μ) (t : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * (t * f ω : ℝ))) μ := by
  have hf := (Lp.aestronglyMeasurable f).aemeasurable
  refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The characteristic function of the law is continuous for the `L²` norm. -/
theorem continuous_charFun_map_Lp (t : ℝ) :
    Continuous fun f : Lp ℝ 2 μ => charFun (μ.map f) t := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖t‖₊) fun f g => ?_).continuous
  rw [dist_eq_norm, charFun_map_Lp, charFun_map_Lp,
    ← integral_sub (integrable_exp_Lp f t) (integrable_exp_Lp g t), dist_eq_norm]
  have hi : Integrable (fun ω => |(f - g : Lp ℝ 2 μ) ω|) μ :=
    ((Lp.memLp (f - g)).integrable one_le_two).abs
  calc ‖∫ ω, (Complex.exp (Complex.I * (t * f ω : ℝ)) - Complex.exp (Complex.I * (t * g ω : ℝ))) ∂μ‖
      ≤ ∫ ω, |t| * |(f - g : Lp ℝ 2 μ) ω| ∂μ := by
        refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
        filter_upwards [Lp.coeFn_sub f g] with ω hω
        have e : Complex.exp (Complex.I * (t * f ω : ℝ)) - Complex.exp (Complex.I * (t * g ω : ℝ)) =
            Complex.exp ((t * g ω : ℝ) * Complex.I) *
              (Complex.exp (Complex.I * (t * (f ω - g ω) : ℝ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2 <;> (push_cast; ring)
        rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hω, Pi.sub_apply, ← abs_mul]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |t| * ∫ ω, |(f - g : Lp ℝ 2 μ) ω| ∂μ := integral_const_mul _ _
    _ ≤ ‖t‖₊ * ‖f - g‖ := by
        rw [coe_nnnorm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (integral_abs_le_norm _) (abs_nonneg _)

/-- **`L²` limits of centred Gaussian variables are Gaussian**: if every element
`f` of `D` has the law `N(0, ‖f‖²)`, so does every element of its closure. -/
theorem map_eq_gaussianReal_of_mem_closure {D : Set (Lp ℝ 2 μ)}
    (hD : ∀ f ∈ D, μ.map f = gaussianReal 0 (‖f‖₊ ^ 2)) {f : Lp ℝ 2 μ} (hf : f ∈ closure D) :
    μ.map f = gaussianReal 0 (‖f‖₊ ^ 2) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable f).aemeasurable).mpr ‹_›
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hcl : IsClosed {f : Lp ℝ 2 μ | charFun (μ.map f) t = charFun (gaussianReal 0 (‖f‖₊ ^ 2)) t} := by
    refine isClosed_eq (continuous_charFun_map_Lp t) ?_
    simp only [charFun_gaussianReal, NNReal.coe_pow, coe_nnnorm]
    fun_prop
  exact closure_minimal (fun g hg => by rw [Set.mem_ofPred_eq, hD g hg]) hcl hf

end Closure

/-! ## The isonormal process -/

section Isonormal

variable (I : Type*)

/-- Independent standard normal coordinates indexed by `I`. -/
noncomputable def noiseMeasure : Measure (I → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noiseMeasure I) := by unfold noiseMeasure; infer_instance

variable {I}

theorem map_eval_noiseMeasure (i : I) : (noiseMeasure I).map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ i

theorem iIndepFun_noiseMeasure : iIndepFun (fun (i : I) (ω : I → ℝ) => ω i) (noiseMeasure I) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

theorem hasGaussianLaw_noiseMeasure (i : I) :
    HasGaussianLaw (fun ω : I → ℝ => ω i) (noiseMeasure I) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  isGaussian_map := by rw [map_eval_noiseMeasure]; infer_instance

theorem integral_noiseMeasure (i : I) : ∫ ω, ω i ∂(noiseMeasure I) = 0 := by
  have h := integral_map (μ := noiseMeasure I) (φ := fun ω => ω i) (f := fun x : ℝ => x)
    (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← h, map_eval_noiseMeasure]
  exact integral_id_gaussianReal

/-- A coordinate as an element of `L²`. -/
noncomputable def noiseLp (i : I) : Lp ℝ 2 (noiseMeasure I) :=
  (hasGaussianLaw_noiseMeasure i).memLp_two.toLp _

/-- **Independent standard normal variables are orthonormal in `L²`.** -/
theorem orthonormal_noiseLp : Orthonormal ℝ (noiseLp (I := I)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have e : ⟪noiseLp i, noiseLp j⟫ = ∫ ω, ω i * ω j ∂(noiseMeasure I) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hasGaussianLaw_noiseMeasure i).memLp_two.coeFn_toLp,
      (hasGaussianLaw_noiseMeasure j).memLp_two.coeFn_toLp] with ω hi hj
    rw [noiseLp, noiseLp, hi, hj]
    simp [mul_comm]
  rw [e]
  split_ifs with h
  · subst h
    have hv := variance_of_integral_eq_zero (X := fun ω : I → ℝ => ω i) (μ := noiseMeasure I)
      (measurable_pi_apply i).aemeasurable (integral_noiseMeasure i)
    have hv2 : Var[fun ω : I → ℝ => ω i; noiseMeasure I] = 1 := by
      have := variance_map (μ := noiseMeasure I) (X := id) (Y := fun ω : I → ℝ => ω i)
        (by fun_prop) (measurable_pi_apply i).aemeasurable
      rw [map_eval_noiseMeasure, variance_id_gaussianReal] at this
      simpa using this.symm
    rw [← hv2, hv]
    exact integral_congr_ae (Eventually.of_forall fun ω => (sq (ω i)).symm)
  · have := (iIndepFun_noiseMeasure.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    rw [this, integral_noiseMeasure, zero_mul]

/-- Finite combinations of the coordinates are centred Gaussian. -/
theorem map_eq_gaussianReal_of_mem_span {f : Lp ℝ 2 (noiseMeasure I)}
    (hf : f ∈ Submodule.span ℝ (Set.range (noiseLp (I := I)))) :
    (noiseMeasure I).map f = gaussianReal 0 (‖f‖₊ ^ 2) := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  set f : Lp ℝ 2 (noiseMeasure I) := c.sum fun i a => a • noiseLp i with hfdef
  have hae : f =ᵐ[noiseMeasure I] fun ω => ∑ i : c.support, c i * ω i := by
    have h1 : ∀ᵐ ω ∂(noiseMeasure I), ∀ i : c.support, (c i • noiseLp (i : I) : Lp ℝ 2 _) ω = c i * ω i := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (noiseLp (i : I)),
        (hasGaussianLaw_noiseMeasure (i : I)).memLp_two.coeFn_toLp] with ω h2 h3
      rw [h2, Pi.smul_apply, noiseLp, h3, smul_eq_mul]
    have h2 : f = ∑ i : c.support, c i • noiseLp (i : I) := by
      rw [hfdef, Finsupp.sum, ← Finset.sum_coe_sort]
    rw [h2]
    filter_upwards [Lp.coeFn_finsetSum univ fun i : c.support => c i • noiseLp (i : I), h1]
      with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h4 i
  have hvec : HasGaussianLaw (fun (ω : I → ℝ) (i : c.support) => ω i) (noiseMeasure I) :=
    iIndepFun.hasGaussianLaw (fun i => hasGaussianLaw_noiseMeasure (i : I))
      (iIndepFun_noiseMeasure.precomp Subtype.val_injective)
  have hG : HasGaussianLaw f (noiseMeasure I) := by
    refine HasGaussianLaw.congr ?_ hae.symm
    convert hvec.map (∑ i : c.support, c i • ContinuousLinearMap.proj (R := ℝ) i) using 1
    funext ω
    simp
  have hmean : (noiseMeasure I)[f] = 0 := by
    have hi : ∀ i ∈ (univ : Finset c.support),
        Integrable (fun ω : I → ℝ => c i * ω i) (noiseMeasure I) := fun i _ =>
      ((hasGaussianLaw_noiseMeasure (i : I)).integrable).const_mul _
    rw [integral_congr_ae hae, integral_finsetSum _ hi]
    simp [integral_const_mul, integral_noiseMeasure]
  have hvar : Var[f; noiseMeasure I] = ‖f‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable f).aemeasurable hmean,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [sq]
  rw [hG.map_eq_gaussianReal, hmean, hvar]
  congr 1
  ext
  simp

/-- **The isonormal process of a Hilbert space**: a linear isometry into the
`L²` space of independent standard normal variables, all of whose values are
centred Gaussian. -/
theorem exists_isonormal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∃ (I : Set H) (W : H →ₗᵢ[ℝ] Lp ℝ 2 (noiseMeasure I)),
      ∀ h, (noiseMeasure I).map (W h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℝ H
  have hV := (orthonormal_noiseLp (I := I)).orthogonalFamily
  let W : H →ₗᵢ[ℝ] Lp ℝ 2 (noiseMeasure I) := hV.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨I, W, fun h => ?_⟩
  have hmem : W h ∈ closure (Submodule.span ℝ (Set.range (noiseLp (I := I))) : Set _) := by
    refine mem_closure_of_tendsto (hV.hasSum_linearIsometry (b.repr h)) (Eventually.of_forall ?_)
    intro s
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearIsometry.toSpanSingleton_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := map_eq_gaussianReal_of_mem_closure
    (fun f hf => map_eq_gaussianReal_of_mem_span hf) hmem
  rw [h1]
  congr 2
  ext
  exact W.norm_map h

end Isonormal

/-! ## Gaussian processes -/

section Process

variable {S : Type u}

/-- **A Gaussian process with any given mean and any PSD covariance kernel
exists**, on any index set. -/
theorem exists_isGaussianProcess {C : S → S → ℝ} (hC : IsPSDKernel C) (m : S → ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : RandomField S Ω),
      (∀ s, Measurable (Z s)) ∧ IsGaussianProcess Z P ∧ (∀ s, meanFn Z P s = m s) ∧
        ∀ s t, covFn Z P s t = C s t := by
  classical
  obtain ⟨H, _, _, _, φ, hφ⟩ := hC.exists_feature_map
  obtain ⟨I, W, hW⟩ := exists_isonormal H
  let P : Measure (I → ℝ) := noiseMeasure I
  let V : H → (I → ℝ) → ℝ := fun h => W h
  have hVm : ∀ h, Measurable (V h) := fun h => (Lp.stronglyMeasurable (W h)).measurable
  have hVint : ∀ h, Integrable (V h) P := fun h => (Lp.memLp (W h)).integrable one_le_two
  have hVlaw : ∀ h, P.map (V h) = gaussianReal 0 (‖h‖₊ ^ 2) := hW
  have hV0 : ∀ h, P[V h] = 0 := fun h => by
    have := integral_map (μ := P) (φ := V h) (f := fun x : ℝ => x) (hVm h).aemeasurable (by fun_prop)
    rw [← this, hVlaw]
    exact integral_id_gaussianReal
  have hVcov : ∀ h k, cov[V h, V k; P] = ⟪h, k⟫ := fun h k => by
    rw [covariance, hV0, hV0, ← W.inner_map_map, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [V, mul_comm]
  -- finite families are jointly Gaussian
  have hVG : ∀ J : Finset S, HasGaussianLaw (fun ω (s : J) => V (φ s) ω) P := fun J => by
    have hm : Measurable (fun ω (s : J) => V (φ s) ω) := measurable_pi_iff.mpr fun s => hVm _
    refine { aemeasurable := hm.aemeasurable, isGaussian_map := ⟨fun L => ?_⟩ }
    have hlin : (L ∘ fun ω (s : J) => V (φ s) ω) =ᵐ[P] W (∑ s : J, L (Pi.single s 1) • φ s) := by
      rw [map_sum]
      have h1 : ∀ᵐ ω ∂P, ∀ s : J, (W (L (Pi.single s 1) • φ s) : Lp ℝ 2 P) ω =
          L (Pi.single s 1) * V (φ s) ω := by
        rw [ae_all_iff]
        intro s
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (L (Pi.single s 1)) (W (φ s))] with ω h
        rw [h]; rfl
      filter_upwards [h1, Lp.coeFn_finsetSum univ fun s : J => W (L (Pi.single s 1) • φ s)]
        with ω h2 h3
      rw [h3, Finset.sum_apply, Finset.sum_congr rfl fun s _ => h2 s, Function.comp_apply]
      conv_lhs => rw [← Finset.univ_sum_single (fun s : J => V (φ s) ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : (Pi.single s (V (φ s) ω) : J → ℝ) = V (φ s) ω • Pi.single s 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    rw [Measure.map_map (by fun_prop) hm]
    have hG : HasGaussianLaw (L ∘ fun ω (s : J) => V (φ s) ω) P :=
      HasGaussianLaw.congr { aemeasurable := (hVm _).aemeasurable
                             isGaussian_map := by rw [hVlaw]; infer_instance } hlin.symm
    rw [hG.map_eq_gaussianReal, integral_map hm.aemeasurable (by fun_prop),
      variance_map (by fun_prop) hm.aemeasurable]
    rfl
  let Z : RandomField S (I → ℝ) := fun s ω => m s + V (φ s) ω
  refine ⟨I → ℝ, inferInstance, P, Z, fun s => (hVm _).const_add _, ⟨fun J => ?_⟩, fun s => ?_,
    fun s t => ?_⟩
  · have h := hVG J
    have hG := h.isGaussian_map
    refine { aemeasurable := (measurable_pi_iff.mpr fun s => (hVm _).const_add _).aemeasurable
             isGaussian_map := ?_ }
    have e : (fun ω => J.restrict (fun s => Z s ω)) =
        (fun x : J → ℝ => (fun s : J => m s) + x) ∘ fun ω (s : J) => V (φ s) ω := rfl
    rw [e, ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr fun s => hVm _)]
    infer_instance
  · simp only [meanFn, Z]
    rw [integral_add (integrable_const _) (hVint _), hV0, add_zero]
    simp
  · simp only [covFn, Z]
    rw [covariance_const_add_left (hVint _), covariance_const_add_right (hVint _), hVcov, hφ]

/-- **PSD kernels are exactly the covariance functions of Gaussian processes**
on the whole index set. -/
theorem isPSDKernel_iff_exists_isGaussianProcess (C : S → S → ℝ) :
    IsPSDKernel C ↔ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : RandomField S Ω),
      IsGaussianProcess Z P ∧ ∀ s t, covFn Z P s t = C s t := by
  constructor
  · intro hC
    obtain ⟨Ω, _, P, Z, -, hG, -, hc⟩ := exists_isGaussianProcess hC 0
    exact ⟨Ω, _, P, Z, hG, hc⟩
  · rintro ⟨Ω, _, P, Z, hG, hc⟩
    have := hG.isProbabilityMeasure
    have h := covFn_isPSDKernel (Z := Z) (μ := P) fun s => (hG.hasGaussianLaw_eval s).memLp_two
    rwa [show covFn Z P = C from funext fun s => funext (hc s)] at h

/-- **The projective limit of the finite-dimensional laws exists**: a
probability measure on all functions `S → ℝ` whose finite-dimensional
marginals are the centred Gaussian laws with covariance `C`. -/
theorem exists_isProjectiveLimit_kernelFamily [DecidableEq S] {C : S → S → ℝ}
    (hC : IsPSDKernel C) :
    ∃ ν : Measure (S → ℝ), IsProbabilityMeasure ν ∧
      IsProjectiveLimit (α := fun _ : S => ℝ) ν (kernelFamily C) := by
  obtain ⟨Ω, _, P, Z, hm, hG, h0, hc⟩ := exists_isGaussianProcess hC 0
  have := hG.isProbabilityMeasure
  have hZ : Measurable (fun ω s => Z s ω) := measurable_pi_iff.mpr hm
  refine ⟨P.map (fun ω s => Z s ω),
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›, fun J => ?_⟩
  have hJ : HasGaussianLaw (fun ω (s : J) => Z s ω) P := hG.hasGaussianLaw J
  have h := Conditional.map_toLp_eq_multivariateGaussian (X := fun s : J => Z s) hJ
  rw [Measure.map_map (Finset.measurable_restrict J) hZ, kernelFamily]
  have e1 : (toLp 2 fun s : J => P[Z s]) = 0 := by
    ext s; exact h0 s
  have e2 : Conditional.covX (fun s : J => Z s) P = kernelMatrix C J := by
    ext s t; exact hc s t
  rw [e1, e2] at h
  have hT : Measurable fun ω => toLp 2 fun s : J => Z s ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun s : J => hm s)
  rw [← h, Measure.map_map (MeasurableEquiv.measurable _) hT]
  rfl

end Process

end SpatialStatistics
