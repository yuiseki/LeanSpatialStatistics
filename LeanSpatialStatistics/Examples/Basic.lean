import LeanSpatialStatistics

/-!
# Worked examples

Small exact computations checking the definitions against hand calculation.

* Moran's I on a path of four units: clustered data `(1, 1, 0, 0)` give
  `I = 1/3`, alternating data `(1, 0, 1, 0)` give `I = −1`; on the 2×2 rook
  lattice (a 4-cycle) the checkerboard gives `I = −1`.
* IDW with power 1 from distances `(1, 2)` and data `(0, 3)` gives `1`.
* A positive definite covariance matrix whose simple kriging weights include a
  negative one: kriging weights are not convex weights.
* Ordinary kriging with and without a nugget: the weights `(3/4, 1/4)` become
  `(5/8, 3/8)` when `τ² = 1` is added to the diagonal.
-/

namespace SpatialStatistics.Examples

open SpatialStatistics Matrix

/-- The path `0 – 1 – 2 – 3`. -/
def pathW : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0]

set_option linter.unusedSimpArgs false in
example : moranI pathW ![1, 1, 0, 0] = 1 / 3 := by
  norm_num [moranI, moranCross, sumSq, centered, mean, totalWeight, pathW, Fin.sum_univ_four]

set_option linter.unusedSimpArgs false in
example : moranI pathW ![1, 0, 1, 0] = -1 := by
  norm_num [moranI, moranCross, sumSq, centered, mean, totalWeight, pathW, Fin.sum_univ_four]

/-- The 2×2 rook lattice: cells `0 1 / 2 3`. -/
def rookW : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 1, 0; 1, 0, 0, 1; 1, 0, 0, 1; 0, 1, 1, 0]

set_option linter.unusedSimpArgs false in
example : moranI rookW ![1, 0, 0, 1] = -1 := by
  norm_num [moranI, moranCross, sumSq, centered, mean, totalWeight, rookW, Fin.sum_univ_four]

set_option linter.unusedSimpArgs false in
example : idwOf 1 ![1, 2] ![0, 3] = 1 := by
  norm_num [idwOf, idwLambda, idwWeight, Fin.sum_univ_two, Real.rpow_neg_one]

/-- A positive definite covariance matrix. -/
noncomputable def K2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

theorem K2_posDef : K2.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [K2], fun x hx => ?_⟩
  simp only [star_trivial, dotProduct, mulVec, K2, Fin.sum_univ_two]
  simp
  have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases this with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0)]

set_option linter.unusedSimpArgs false in
/-- **A negative simple kriging weight.** With `K = [[1, 1/2], [1/2, 1]]`
(positive definite) and target covariances `k = (1/4, 1)`, the unique simple
kriging weights are `(−1/3, 7/6)`. -/
theorem simpleKriging_negative_weight :
    K2 *ᵥ ![-1 / 3, 7 / 6] = ![1 / 4, 1] ∧ (![-1 / 3, 7 / 6] : Fin 2 → ℝ) 0 < 0 := by
  refine ⟨?_, by norm_num⟩
  ext i; fin_cases i <;> norm_num [K2, mulVec, dotProduct, Fin.sum_univ_two]

/-- A second covariance matrix for ordinary kriging. -/
def K3 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

set_option linter.unusedSimpArgs false in
/-- **Ordinary kriging without noise**: weights `(3/4, 1/4)`, `λ = −3/4`. -/
theorem ordinaryKriging_example :
    K3 *ᵥ ![3 / 4, 1 / 4] + (-3 / 4 : ℝ) • (fun _ => 1) = ![1, 1 / 2] := by
  ext i; fin_cases i <;> norm_num [K3, mulVec, dotProduct, Fin.sum_univ_two]

set_option linter.unusedSimpArgs false in
/-- **With a nugget `τ² = 1`**: weights `(5/8, 3/8)`, `λ = −5/4`. -/
theorem ordinaryKriging_nugget_example :
    (K3 + (1 : ℝ) • 1) *ᵥ ![5 / 8, 3 / 8] + (-5 / 4 : ℝ) • (fun _ => 1) = ![1, 1 / 2] := by
  ext i; fin_cases i <;> norm_num [K3, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

end SpatialStatistics.Examples
