import LeanSpatialStatistics.Weights.Basic
import LeanSpatialStatistics.Foundations.Permutation

/-!
# Global Moran's I

For values `z` on `n` spatial units with weights `W`, `S₀ = Σᵢⱼ wᵢⱼ` and
deviations `cᵢ = zᵢ − z̄`,

  `I = (n / S₀) · (Σᵢⱼ wᵢⱼ cᵢ cⱼ) / (Σᵢ cᵢ²)`.

The formula is a statistic only when `S₀ ≠ 0` and the data are not constant
(`MoranDefined`). Lean's `x / 0 = 0` gives `moranI` a value in the other cases,
`0`; that value is not Moran's I and no theorem below treats it as one.

Proved here:

* invariance under adding a constant (`moranI_add_const`), under a nonzero
  rescaling of the data (`moranI_smul`), under relabelling the units
  (`moranI_perm`) and under a nonzero rescaling of all weights
  (`moranI_weight_smul`);
* the quadratic form: the cross sum is `cᵀ W c` and `c = M z` for the centring
  matrix `M = 1 − J/n` (`moranCross_eq_dotProduct`, `centered_eq_mulVec`);
* bounds by the Rayleigh quotient of `W` on centred vectors
  (`moranI_le_of_rayleigh`, `le_moranI_of_rayleigh`), and an explicit one by
  the largest absolute row and column sums (`abs_moranI_le`);
* **`I` is not confined to `[−1, 1]`**: a symmetric 0/1 weight matrix with
  zero diagonal and data on three units give `I = −3/2`
  (`moranI_counterexample`);
* under the random permutation model (all `n!` relabellings of the data
  equally likely) and zero diagonal, the mean of `I` is `−1/(n − 1)`
  (`moranI_perm_mean`).
-/

namespace SpatialStatistics

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- The cross-product sum `Σᵢⱼ wᵢⱼ cᵢ cⱼ`. -/
noncomputable def moranCross (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * centered z i * centered z j

/-- Moran's I, as a formula (see `MoranDefined` for when it is the statistic). -/
noncomputable def moranI (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  (Fintype.card ι / totalWeight W) * (moranCross W z / sumSq z)

/-- The formula is Moran's I when the weights do not sum to zero and the data
are not constant. -/
def MoranDefined (W : Matrix ι ι ℝ) (z : ι → ℝ) : Prop := totalWeight W ≠ 0 ∧ sumSq z ≠ 0

theorem moranI_add_const [Nonempty ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) (a : ℝ) :
    moranI W (fun i => z i + a) = moranI W z := by
  simp only [moranI, moranCross, sumSq_add_const, centered_add_const]

theorem moranI_smul (W : Matrix ι ι ℝ) (z : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    moranI W (fun i => c * z i) = moranI W z := by
  have hx : moranCross W (fun i => c * z i) = c ^ 2 * moranCross W z := by
    simp only [moranCross, centered_smul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [moranI, hx, sumSq_smul]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem totalWeight_perm (W : Matrix ι ι ℝ) (σ : ι ≃ ι) :
    totalWeight (W.submatrix σ σ) = totalWeight W := by
  simp only [totalWeight, submatrix_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j, W i (σ j))]
  exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => W i j)

theorem moranCross_perm (W : Matrix ι ι ℝ) (z : ι → ℝ) (σ : ι ≃ ι) :
    moranCross (W.submatrix σ σ) (z ∘ σ) = moranCross W z := by
  simp only [moranCross, submatrix_apply, centered_comp_equiv, Function.comp]
  rw [Equiv.sum_comp σ (fun i => ∑ j, W i (σ j) * centered z i * centered z (σ j))]
  exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => W i j * centered z i * centered z j)

/-- **Relabelling the units** (data and weights together) leaves `I` unchanged. -/
theorem moranI_perm (W : Matrix ι ι ℝ) (z : ι → ℝ) (σ : ι ≃ ι) :
    moranI (W.submatrix σ σ) (z ∘ σ) = moranI W z := by
  simp only [moranI, totalWeight_perm, moranCross_perm, sumSq_comp_equiv]

/-- **Rescaling all weights** by a nonzero factor leaves `I` unchanged. -/
theorem moranI_weight_smul (W : Matrix ι ι ℝ) (z : ι → ℝ) {a : ℝ} (ha : a ≠ 0) :
    moranI (a • W) z = moranI W z := by
  have h1 : totalWeight (a • W) = a * totalWeight W := by
    simp only [totalWeight, Matrix.smul_apply, smul_eq_mul, mul_sum]
  have h2 : moranCross (a • W) z = a * moranCross W z := by
    simp only [moranCross, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [moranI, h1, h2]
  by_cases hS : totalWeight W = 0
  · simp [hS]
  by_cases hD : sumSq z = 0
  · simp [hD]
  field_simp

/-! ## The quadratic form -/

/-- The cross sum is the quadratic form `cᵀ W c` of the centred data. -/
theorem moranCross_eq_dotProduct (W : Matrix ι ι ℝ) (z : ι → ℝ) :
    moranCross W z = centered z ⬝ᵥ (W *ᵥ centered z) := by
  simp only [moranCross, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem sumSq_eq_dotProduct (z : ι → ℝ) : sumSq z = centered z ⬝ᵥ centered z := by
  simp only [sumSq, dotProduct, sq]

/-- The centring matrix `M = 1 − J/n`. -/
noncomputable def centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ => 1

theorem centered_eq_mulVec [DecidableEq ι] (z : ι → ℝ) :
    centered z = centeringMatrix ι *ᵥ z := by
  funext i
  simp only [centered, mean, centeringMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, of_apply, smul_eq_mul, mul_one, sub_mul, sum_sub_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]
  ring

/-- **Moran's I as a ratio of quadratic forms** in the data:
`I = (n/S₀) · zᵀ Mᵀ W M z / zᵀ Mᵀ M z`. -/
theorem moranI_eq_quadForm [DecidableEq ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) :
    moranI W z = (Fintype.card ι / totalWeight W) *
      ((centeringMatrix ι *ᵥ z) ⬝ᵥ (W *ᵥ (centeringMatrix ι *ᵥ z)) /
        ((centeringMatrix ι *ᵥ z) ⬝ᵥ (centeringMatrix ι *ᵥ z))) := by
  rw [moranI, moranCross_eq_dotProduct, sumSq_eq_dotProduct, centered_eq_mulVec]

/-- **Upper bound by a Rayleigh quotient.** If `xᵀ W x ≤ λ xᵀ x` for every
centred vector `x` (for symmetric `W`, the best `λ` is the largest eigenvalue
of `M W M` on centred vectors), then `I ≤ (n/S₀) λ`. -/
theorem moranI_le_of_rayleigh [Nonempty ι] {W : Matrix ι ι ℝ} {z : ι → ℝ}
    (hS : 0 < totalWeight W) (hz : sumSq z ≠ 0) {l : ℝ}
    (hl : ∀ x : ι → ℝ, ∑ i, x i = 0 → x ⬝ᵥ (W *ᵥ x) ≤ l * (x ⬝ᵥ x)) :
    moranI W z ≤ Fintype.card ι / totalWeight W * l := by
  have hpos : 0 < sumSq z := lt_of_le_of_ne (sumSq_nonneg z) (Ne.symm hz)
  have h := hl (centered z) (sum_centered z)
  rw [← moranCross_eq_dotProduct, ← sumSq_eq_dotProduct] at h
  rw [moranI]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hS.le)
  rw [div_le_iff₀ hpos]; exact h

theorem le_moranI_of_rayleigh [Nonempty ι] {W : Matrix ι ι ℝ} {z : ι → ℝ}
    (hS : 0 < totalWeight W) (hz : sumSq z ≠ 0) {l : ℝ}
    (hl : ∀ x : ι → ℝ, ∑ i, x i = 0 → l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x)) :
    Fintype.card ι / totalWeight W * l ≤ moranI W z := by
  have hpos : 0 < sumSq z := lt_of_le_of_ne (sumSq_nonneg z) (Ne.symm hz)
  have h := hl (centered z) (sum_centered z)
  rw [← moranCross_eq_dotProduct, ← sumSq_eq_dotProduct] at h
  rw [moranI]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hS.le)
  rw [le_div_iff₀ hpos]; exact h

/-- A quadratic form is bounded by the largest absolute row and column sums. -/
theorem abs_quadForm_le (W : Matrix ι ι ℝ) {B : ℝ} (hr : ∀ i, ∑ j, |W i j| ≤ B)
    (hc : ∀ j, ∑ i, |W i j| ≤ B) (x : ι → ℝ) : |x ⬝ᵥ (W *ᵥ x)| ≤ B * (x ⬝ᵥ x) := by
  have key : ∀ i j, |x i * (W i j * x j)| ≤ |W i j| * (x i ^ 2 + x j ^ 2) / 2 := by
    intro i j
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (W i j), sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j),
      abs_nonneg (x i), abs_nonneg (x j), mul_nonneg (abs_nonneg (W i j)) (sq_nonneg (|x i| - |x j|))]
  calc |x ⬝ᵥ (W *ᵥ x)| = |∑ i, ∑ j, x i * (W i j * x j)| := by
        simp only [dotProduct, mulVec, mul_sum]
    _ ≤ ∑ i, ∑ j, |x i * (W i j * x j)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |W i j| * (x i ^ 2 + x j ^ 2) / 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => key i j
    _ = (∑ i, (∑ j, |W i j|) * x i ^ 2 + ∑ j, (∑ i, |W i j|) * x j ^ 2) / 2 := by
        have e : ∀ i j, |W i j| * (x i ^ 2 + x j ^ 2) / 2 =
            (|W i j| * x i ^ 2 + |W i j| * x j ^ 2) / 2 := fun i j => by ring
        simp only [e, ← sum_div, sum_add_distrib, sum_mul]
        rw [sum_comm (f := fun i j => |W i j| * x j ^ 2)]
    _ ≤ (∑ i, B * x i ^ 2 + ∑ j, B * x j ^ 2) / 2 := by
        gcongr with i _ j _
        · exact hr i
        · exact hc j
    _ = B * (x ⬝ᵥ x) := by simp only [dotProduct, ← mul_sum, sq]; ring

/-- **An explicit bound.** `|I| ≤ (n/S₀) B` when every absolute row sum and
column sum of `W` is at most `B`. For row-standardised weights `S₀ = n` and the
bound is the largest column sum, which can exceed `1`. -/
theorem abs_moranI_le [Nonempty ι] {W : Matrix ι ι ℝ} (z : ι → ℝ) (hS : 0 < totalWeight W) {B : ℝ}
    (hr : ∀ i, ∑ j, |W i j| ≤ B) (hc : ∀ j, ∑ i, |W i j| ≤ B) :
    |moranI W z| ≤ Fintype.card ι / totalWeight W * B := by
  rw [moranI, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hS.le)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hS.le)
  rcases eq_or_lt_of_le (sumSq_nonneg z) with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    exact (sum_nonneg fun j _ => abs_nonneg _).trans (hr (Classical.arbitrary ι))
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, moranCross_eq_dotProduct, sumSq_eq_dotProduct]
    exact abs_quadForm_le W hr hc _

/-- **Moran's I is not confined to `[−1, 1]`.** Three units, one symmetric
0/1 link between the second and third, zero diagonal, data `(1, 0, 2)`:
`I = −3/2`. -/
theorem moranI_counterexample :
    moranI (!![0, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 2] = -3 / 2 := by
  simp [moranI, moranCross, sumSq, centered, mean, totalWeight, Fin.sum_univ_three]
  norm_num

/-! ## The random permutation model -/

/-- The pair sums of centred data over all relabellings: for `i ≠ j`,
`n (n − 1) Σ_σ c_{σ i} c_{σ j} = −n! Σ c²`. -/
theorem card_mul_sum_perm_centered [DecidableEq ι] [Nonempty ι] (z : ι → ℝ) {i j : ι} (h : i ≠ j) :
    (Fintype.card ι : ℝ) * (Fintype.card ι - 1) *
        ∑ σ : Equiv.Perm ι, centered z (σ i) * centered z (σ j) =
      -((Fintype.card ι).factorial * sumSq z) := by
  rw [card_mul_sum_perm_pair (fun a b => centered z a * centered z b) h, sum_offDiag_centered]
  ring

/-- **The mean of Moran's I under the random permutation model is
`−1/(n − 1)`.** All `n!` assignments of the observed values to the units are
averaged; the weights have zero diagonal, `S₀ ≠ 0`, the data are not constant
and `n ≥ 2`. -/
theorem moranI_perm_mean [DecidableEq ι] {W : Matrix ι ι ℝ} (z : ι → ℝ) (hn : 2 ≤ Fintype.card ι)
    (hW : ZeroDiag W) (hS : totalWeight W ≠ 0) (hz : sumSq z ≠ 0) :
    (∑ σ : Equiv.Perm ι, moranI W (z ∘ σ)) / (Fintype.card ι).factorial =
      -1 / (Fintype.card ι - 1) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card ι : ℝ)
  have h2 : (2 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hf : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  -- every off-diagonal pair sum is the same constant
  set K : ℝ := -((Fintype.card ι).factorial * sumSq z) / (n * (n - 1))
  have hT : ∀ i j, W i j * ∑ σ : Equiv.Perm ι, centered z (σ i) * centered z (σ j) = W i j * K := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hW i, zero_mul, zero_mul]
    · congr 1
      have := card_mul_sum_perm_centered z hij
      simp only [K]
      field_simp
      linarith
  have hsum : ∑ σ : Equiv.Perm ι, moranCross W (z ∘ σ) = totalWeight W * K := by
    simp only [moranCross, centered_comp_equiv, Function.comp]
    calc ∑ σ : Equiv.Perm ι, ∑ i, ∑ j, W i j * centered z (σ i) * centered z (σ j)
        = ∑ i, ∑ j, ∑ σ : Equiv.Perm ι, W i j * centered z (σ i) * centered z (σ j) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ j, W i j * ∑ σ : Equiv.Perm ι, centered z (σ i) * centered z (σ j) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
      _ = ∑ i, ∑ j, W i j * K := sum_congr rfl fun i _ => sum_congr rfl fun j _ => hT i j
      _ = totalWeight W * K := by simp only [totalWeight, sum_mul]
  have hI : ∀ σ : Equiv.Perm ι, moranI W (z ∘ σ) = n / totalWeight W * (moranCross W (z ∘ σ) / sumSq z) := by
    intro σ; simp only [moranI, sumSq_comp_equiv, n]
  simp only [hI, ← mul_sum, ← sum_div, hsum]
  simp only [K]
  field_simp

end SpatialStatistics
