import LeanSpatialStatistics.Autocorrelation.Geary
import LeanSpatialStatistics.RandomField.Gaussian

/-!
# Spatial autoregressive models and precision matrices

On finitely many units with weights `W`:

* **CAR / GMRF precision**: for symmetric `W` whose absolute row and column
  sums are at most `B`, the matrix `I − ρ W` is positive definite whenever
  `|ρ| B < 1` (`precision_posDef`), from the quadratic-form bound
  `|xᵀ W x| ≤ B xᵀx` (`abs_quadForm_le`). It is then invertible, and its
  inverse is a valid covariance (`covariance_of_precision`): a Gaussian Markov
  random field with that precision exists in every finite dimension
  (`exists_gmrf`).
* **SAR**: with `I − ρ W` invertible, `Y = ρ W Y + ε` has the unique solution
  `Y = (I − ρ W)⁻¹ ε` (`sar_solution`), so the SAR covariance is
  `(I − ρ W)⁻¹ Σ_ε (I − ρ W)⁻ᵀ`, positive semidefinite for any PSD `Σ_ε`
  (`sar_covariance_posSemidef`).
* **Graph Laplacian precision**: `L + τ² I` is positive definite for
  nonnegative symmetric weights and `τ² > 0` (`laplacian_add_nugget_posDef`);
  `L` alone is only PSD (constants are in its kernel, `laplacian_mulVec_const`):
  the intrinsic CAR model has an improper (singular) precision.

The link between zero off-diagonal precision entries and conditional
independence of Gaussian components needs conditional distributions of
Gaussian vectors, which are not in Mathlib; it is not formalized here.
-/

namespace SpatialStatistics

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **CAR precision is positive definite** for `|ρ| B < 1`. -/
theorem precision_posDef {W : Matrix ι ι ℝ} (hW : W.IsSymm) {B : ℝ} (hr : ∀ i, ∑ j, |W i j| ≤ B)
    (hc : ∀ j, ∑ i, |W i j| ≤ B) {ρ : ℝ} (hρ : |ρ| * B < 1) : (1 - ρ • W).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, hW.eq]
  · simp only [star_trivial]
    have hq := abs_quadForm_le W hr hc x
    have hxx : 0 < x ⬝ᵥ x := by
      rcases Function.ne_iff.mp hx with ⟨i, hi⟩
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) (single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (mem_univ i))
    rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : ρ * (x ⬝ᵥ (W *ᵥ x)) ≤ |ρ| * (B * (x ⬝ᵥ x)) := by
      calc ρ * (x ⬝ᵥ (W *ᵥ x)) ≤ |ρ * (x ⬝ᵥ (W *ᵥ x))| := le_abs_self _
        _ = |ρ| * |x ⬝ᵥ (W *ᵥ x)| := abs_mul _ _
        _ ≤ |ρ| * (B * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    nlinarith

/-- An invertible precision gives a valid (positive definite) covariance. -/
theorem covariance_of_precision {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) : Q⁻¹.PosDef := hQ.inv

/-- **A GMRF with a given positive definite precision exists**: a Gaussian
vector whose coordinates have covariance `Q⁻¹`. -/
theorem exists_gmrf {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∃ ν : MeasureTheory.Measure (EuclideanSpace ℝ ι), ProbabilityTheory.IsGaussian ν ∧
      ∀ i j, ProbabilityTheory.covariance (fun x => x i) (fun x => x j) ν = Q⁻¹ i j :=
  ⟨ProbabilityTheory.multivariateGaussian 0 Q⁻¹, inferInstance, fun i j =>
    ProbabilityTheory.covariance_eval_multivariateGaussian hQ.inv.posSemidef i j⟩

/-- **The SAR equation has a unique solution** when `I − ρ W` is invertible. -/
theorem sar_solution {W : Matrix ι ι ℝ} {ρ : ℝ} (h : IsUnit (1 - ρ • W).det) (ε Y : ι → ℝ) :
    Y = ρ • (W *ᵥ Y) + ε ↔ Y = (1 - ρ • W)⁻¹ *ᵥ ε := by
  constructor
  · intro hY
    have : (1 - ρ • W) *ᵥ Y = ε := by
      rw [sub_mulVec, one_mulVec, smul_mulVec]; nth_rw 1 [hY]; abel
    rw [← this, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  · intro hY
    have : (1 - ρ • W) *ᵥ Y = ε := by rw [hY, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
    rw [sub_mulVec, one_mulVec, smul_mulVec] at this
    rw [← this]; abel

omit [DecidableEq ι] in
/-- **The SAR covariance is PSD**: `A Σ Aᵀ` for any PSD `Σ`. -/
theorem sar_covariance_posSemidef (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (A * S * Aᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A

/-- **Laplacian plus nugget is a proper precision.** -/
theorem laplacian_add_nugget_posDef {W : Matrix ι ι ℝ} (hn : WNonneg W) (hW : W.IsSymm) {τ2 : ℝ}
    (hτ : 0 < τ2) : (laplacian W + τ2 • (1 : Matrix ι ι ℝ)).PosDef :=
  posDef_add_nugget (laplacian_posSemidef hn hW) hτ

end SpatialStatistics
