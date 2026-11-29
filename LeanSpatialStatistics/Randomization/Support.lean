import LeanSpatialStatistics.Randomization.Diversity

/-!
# Full support of nondegenerate Gaussian laws

* The standard real Gaussian and the standard Gaussian on `ℝⁿ` charge every
  nonempty open set (`gaussianReal_isOpenPosMeasure`,
  `stdGaussian_isOpenPosMeasure`).
* A Gaussian vector `N(m, S)` with **positive definite** `S` does too
  (`multivariateGaussian_isOpenPosMeasure`): it is the image of the standard
  Gaussian under the affine bijection `x ↦ m + S^{1/2} x`. Hence its support is
  the whole space (`support_multivariateGaussian`): every vector is a
  possible outcome in the sense of the support, though each single vector
  has probability zero.
* For a singular `S` the support is a proper affine subspace; that case is
  not covered (see `Randomization.valid_but_not_covering` for coverage
  failures in general).
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gaussianReal_isOpenPosMeasure : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

omit [DecidableEq ι] in
theorem stdGaussian_isOpenPosMeasure : (stdGaussian (EuclideanSpace ℝ ι)).IsOpenPosMeasure := by
  have := gaussianReal_isOpenPosMeasure
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (fun y => ⟨ofLp y, toLp_ofLp 2 y⟩)

theorem multivariateGaussian_isOpenPosMeasure (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : (multivariateGaussian m S).IsOpenPosMeasure := by
  have := stdGaussian_isOpenPosMeasure (ι := ι)
  rw [multivariateGaussian]
  refine Continuous.isOpenPosMeasure_map (by fun_prop) ?_
  have hsq : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hU : IsUnit (toEuclideanCLM (𝕜 := ℝ) S) := hS.isUnit.map _
  have hsurj : Function.Surjective (toEuclideanCLM (𝕜 := ℝ) S) := by
    obtain ⟨u, hu⟩ := hU
    intro y
    refine ⟨u.inv y, ?_⟩
    rw [← hu]
    change (u.val * u.inv) y = y
    rw [u.val_inv]; rfl
  have hT : Function.Surjective (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := by
    have : toEuclideanCLM (𝕜 := ℝ) S =
        toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) * toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) := by
      rw [← map_mul, hsq]
    rw [this] at hsurj
    exact Function.Surjective.of_comp (g := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) hsurj
  intro y
  obtain ⟨x, hx⟩ := hT (y - m)
  refine ⟨x, ?_⟩
  show m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x = y
  rw [hx]; abel

/-- **A nondegenerate Gaussian vector has full support.** -/
theorem support_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multivariateGaussian m S).support = Set.univ := by
  have := multivariateGaussian_isOpenPosMeasure m hS
  exact Measure.support_eq_univ

end SpatialStatistics
