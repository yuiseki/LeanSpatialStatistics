import LeanSpatialStatistics.Kriging.Prediction
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Simple kriging as an orthogonal projection in `L²`

The centred values `Z(s) − E Z(s)` of a second-order field are elements of the
Hilbert space `L²(μ)` (`centredLp`), and their inner products are the
covariances (`inner_centredLp`). The span of finitely many centred
observations is finite-dimensional, so the orthogonal projection of the
centred target onto it exists, **whether or not the covariance matrix is
invertible**. Hence:

* the simple-kriging system `K w = k` always has a solution
  (`exists_simpleKriging_weights`), also for a singular `K` (repeated
  locations, linearly dependent observations);
* `Σ wᵢ (Z(sᵢ) − E Z(sᵢ))` is the orthogonal projection exactly when `w` solves
  the system (`starProjection_eq_iff`), and the squared distance to the span
  is the minimal mean squared error (`norm_sub_starProjection_sq`);
* weights are optimal **iff** they solve the system (`sk_optimal_iff`), so the
  normal equations are necessary as well as sufficient;
* for a singular `K` the optimal weights are not unique, but the optimal
  predictor is, almost surely (`skError_ae_unique`).
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace

variable {S Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {Z : RandomField S Ω} {μ : Measure Ω}

theorem memLp_centred [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (s : S) :
    MemLp (fun ω => Z s ω - meanFn Z μ s) 2 μ :=
  (hZ s).sub (memLp_const _)

/-- The centred value `Z(s) − E Z(s)` as an element of `L²(μ)`. -/
noncomputable def centredLp [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (s : S) : Lp ℝ 2 μ :=
  (memLp_centred hZ s).toLp _

/-- **Inner products of centred values are covariances.** -/
theorem inner_centredLp [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (s t : S) :
    ⟪centredLp hZ s, centredLp hZ t⟫ = covFn Z μ s t := by
  rw [L2.inner_def, covFn, covariance]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_centred hZ s).coeFn_toLp, (memLp_centred hZ t).coeFn_toLp] with ω hs ht
  rw [centredLp, centredLp, hs, ht]
  simp only [meanFn, RCLike.inner_apply, conj_trivial]
  ring

/-- The span of the centred observations. -/
noncomputable def obsSpan [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) :
    Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range fun i => centredLp hZ (loc i))

instance [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) :
    FiniteDimensional ℝ (obsSpan hZ loc) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- **The projection is the simple-kriging predictor**: `Σ wᵢ (Z(sᵢ) − E Z(sᵢ))`
is the orthogonal projection of the centred target onto the span of the centred
observations iff `w` solves `K w = k`. -/
theorem starProjection_eq_iff [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S)
    (s₀ : S) (w : ι → ℝ) :
    (obsSpan hZ loc).starProjection (centredLp hZ s₀) = ∑ i, w i • centredLp hZ (loc i) ↔
      covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀ := by
  have key : ∀ i, ⟪centredLp hZ (loc i), centredLp hZ s₀ - ∑ j, w j • centredLp hZ (loc j)⟫ =
      covVec Z μ loc s₀ i - (covMatrix Z μ loc *ᵥ w) i := fun i => by
    rw [inner_sub_right, inner_sum, inner_centredLp]
    simp only [inner_smul_right, inner_centredLp, covVec, mulVec, dotProduct, covMatrix]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro h
    funext i
    have h0 := Submodule.starProjection_inner_eq_zero (K := obsSpan hZ loc) (centredLp hZ s₀)
      (centredLp hZ (loc i)) (Submodule.subset_span ⟨i, rfl⟩)
    rw [h, real_inner_comm, key] at h0
    linarith
  · intro h
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [real_inner_comm, key, h, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- **The simple-kriging system always has a solution**, for every second-order
field, also when the covariance matrix of the observations is singular. -/
theorem exists_simpleKriging_weights [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S)
    (s₀ : S) : ∃ w : ι → ℝ, covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀ := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((obsSpan hZ loc).starProjection_apply_mem (centredLp hZ s₀))
  exact ⟨w, (starProjection_eq_iff hZ loc s₀ w).mp hw.symm⟩

/-- **A best linear predictor exists**, without any invertibility. -/
theorem exists_sk_optimal [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S) :
    ∃ w : ι → ℝ, ∀ v : ι → ℝ,
      μ[fun ω => skError Z μ loc s₀ w ω ^ 2] ≤ μ[fun ω => skError Z μ loc s₀ v ω ^ 2] :=
  let ⟨w, hw⟩ := exists_simpleKriging_weights hZ loc s₀
  ⟨w, sk_optimal hZ loc s₀ hw⟩

/-- **The normal equations are necessary and sufficient**: weights minimise the
mean squared error iff they solve `K w = k`. -/
theorem sk_optimal_iff [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    (w : ι → ℝ) :
    (∀ v : ι → ℝ, μ[fun ω => skError Z μ loc s₀ w ω ^ 2] ≤ μ[fun ω => skError Z μ loc s₀ v ω ^ 2]) ↔
      covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀ := by
  refine ⟨fun h => ?_, fun h => sk_optimal hZ loc s₀ h⟩
  obtain ⟨u, hu⟩ := exists_simpleKriging_weights hZ loc s₀
  have hK := covMatrix_posSemidef hZ loc
  have hsym : (covMatrix Z μ loc).IsSymm := by
    ext i j; exact covFn_comm Z μ _ _
  have h1 := h u
  rw [skError_mse hZ, skError_mse hZ, simpleKriging_decomp hsym _ hu w] at h1
  have h2 := hK.dotProduct_mulVec_nonneg (w - u)
  simp only [star_trivial] at h2
  have h3 : covMatrix Z μ loc *ᵥ (w - u) = 0 :=
    hK.dotProduct_mulVec_zero_iff.mp (by simp only [star_trivial]; linarith)
  rw [mulVec_sub, hu, sub_eq_zero] at h3
  exact h3

/-- **The optimal predictor is unique almost surely**, although for a singular
covariance matrix the optimal weights are not. -/
theorem skError_ae_unique [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S) (s₀ : S)
    {w v : ι → ℝ} (hw : covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀)
    (hv : covMatrix Z μ loc *ᵥ v = covVec Z μ loc s₀) :
    skError Z μ loc s₀ w =ᵐ[μ] skError Z μ loc s₀ v := by
  have h : ∑ i, w i • centredLp hZ (loc i) = ∑ i, v i • centredLp hZ (loc i) :=
    ((starProjection_eq_iff hZ loc s₀ w).mpr hw).symm.trans
      ((starProjection_eq_iff hZ loc s₀ v).mpr hv)
  have hc : ∀ u : ι → ℝ, (∑ i, u i • centredLp hZ (loc i) : Lp ℝ 2 μ) =ᵐ[μ]
      fun ω => ∑ i, u i * (Z (loc i) ω - meanFn Z μ (loc i)) := fun u => by
    have h1 : ∀ᵐ ω ∂μ, ∀ i, (u i • centredLp hZ (loc i) : Lp ℝ 2 μ) ω =
        u i * (Z (loc i) ω - meanFn Z μ (loc i)) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (u i) (centredLp hZ (loc i)),
        (memLp_centred hZ (loc i)).coeFn_toLp] with ω h2 h3
      rw [h2, Pi.smul_apply, centredLp, h3, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum univ fun i => u i • centredLp hZ (loc i), h1] with ω h2 h3
    rw [h2, Finset.sum_apply]
    exact sum_congr rfl fun i _ => h3 i
  filter_upwards [hc w, hc v] with ω h1 h2
  simp only [skError, ← h1, ← h2, h]

/-- **The squared distance from the target to the observations is the kriging
variance.** -/
theorem norm_sub_starProjection_sq [IsProbabilityMeasure μ] (hZ : SecondOrder Z μ) (loc : ι → S)
    (s₀ : S) {w : ι → ℝ} (hw : covMatrix Z μ loc *ᵥ w = covVec Z μ loc s₀) :
    ‖centredLp hZ s₀ - (obsSpan hZ loc).starProjection (centredLp hZ s₀)‖ ^ 2 =
      μ[fun ω => skError Z μ loc s₀ w ω ^ 2] := by
  have hp := (starProjection_eq_iff hZ loc s₀ w).mpr hw
  rw [skError_mse hZ, simpleKriging_risk _ hw, ← real_inner_self_eq_norm_sq, inner_sub_right,
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _), sub_zero,
    hp, inner_sub_left, inner_centredLp, sum_inner]
  simp only [inner_smul_left, inner_centredLp, dotProduct, covVec, conj_trivial]

end SpatialStatistics
