import LeanSpatialStatistics.Autocorrelation.Moran

/-!
# Geary's C and the graph Laplacian

`C = (n − 1) Σᵢⱼ wᵢⱼ (zᵢ − zⱼ)² / (2 S₀ Σᵢ cᵢ²)`, defined as a statistic under
the same conditions as Moran's I (`MoranDefined`).

* `gearyC_nonneg`: nonnegative for nonnegative weights.
* Invariance under adding a constant, nonzero rescaling, relabelling and
  nonzero rescaling of the weights.
* The Laplacian `L = diag(row sums) − W`: for symmetric `W`,
  `Σᵢⱼ wᵢⱼ (zᵢ − zⱼ)² = 2 zᵀ L z` (`gearyNum_eq_laplacian`); `L` is positive
  semidefinite for nonnegative symmetric weights (`laplacian_posSemidef`),
  kills constants (`laplacian_mulVec_const`), and on a connected weight graph
  `zᵀ L z = 0` forces `z` constant (`eq_of_laplacian_quadForm_eq_zero`):
  the kernel is exactly the constants.
* Under the random permutation model with zero diagonal, the mean of `C` is
  `1` (`gearyC_perm_mean`).
* `gearyC_eq_moranI`: for symmetric weights with all row sums equal to
  `r ≠ 0`, `C = ((n − 1)/n) (1 − I)`. Without equal row sums the two statistics
  are not related by any such formula.
-/

namespace SpatialStatistics

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- `Σᵢⱼ wᵢⱼ (zᵢ − zⱼ)²`. -/
def gearyNum (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := ∑ i, ∑ j, W i j * (z i - z j) ^ 2

/-- Geary's C, as a formula (a statistic under `MoranDefined`). -/
noncomputable def gearyC (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - 1) * gearyNum W z / (2 * totalWeight W * sumSq z)

theorem gearyNum_nonneg {W : Matrix ι ι ℝ} (hW : WNonneg W) (z : ι → ℝ) : 0 ≤ gearyNum W z :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hW i j) (sq_nonneg _)

theorem gearyC_nonneg [Nonempty ι] {W : Matrix ι ι ℝ} (hW : WNonneg W) (z : ι → ℝ) :
    0 ≤ gearyC W z := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : 0 ≤ totalWeight W := sum_nonneg fun i _ => sum_nonneg fun j _ => hW i j
  exact div_nonneg (mul_nonneg (by linarith) (gearyNum_nonneg hW z))
    (mul_nonneg (mul_nonneg (by norm_num) hS) (sumSq_nonneg z))

theorem gearyNum_add_const (W : Matrix ι ι ℝ) (z : ι → ℝ) (a : ℝ) :
    gearyNum W (fun i => z i + a) = gearyNum W z := by
  simp only [gearyNum, add_sub_add_right_eq_sub]

theorem gearyC_add_const [Nonempty ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) (a : ℝ) :
    gearyC W (fun i => z i + a) = gearyC W z := by
  simp only [gearyC, gearyNum_add_const, sumSq_add_const]

theorem gearyC_smul (W : Matrix ι ι ℝ) (z : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    gearyC W (fun i => c * z i) = gearyC W z := by
  have h : gearyNum W (fun i => c * z i) = c ^ 2 * gearyNum W z := by
    simp only [gearyNum, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [gearyC, h, sumSq_smul]
  have : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  by_cases hS : totalWeight W = 0
  · simp [hS]
  by_cases hD : sumSq z = 0
  · simp [hD]
  field_simp

theorem gearyC_perm (W : Matrix ι ι ℝ) (z : ι → ℝ) (σ : ι ≃ ι) :
    gearyC (W.submatrix σ σ) (z ∘ σ) = gearyC W z := by
  have h : gearyNum (W.submatrix σ σ) (z ∘ σ) = gearyNum W z := by
    simp only [gearyNum, submatrix_apply, Function.comp]
    rw [Equiv.sum_comp σ (fun i => ∑ j, W i (σ j) * (z i - z (σ j)) ^ 2)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => W i j * (z i - z j) ^ 2)
  simp only [gearyC, h, totalWeight_perm, sumSq_comp_equiv]

theorem gearyC_weight_smul (W : Matrix ι ι ℝ) (z : ι → ℝ) {a : ℝ} (ha : a ≠ 0) :
    gearyC (a • W) z = gearyC W z := by
  have h1 : totalWeight (a • W) = a * totalWeight W := by
    simp only [totalWeight, Matrix.smul_apply, smul_eq_mul, mul_sum]
  have h2 : gearyNum (a • W) z = a * gearyNum W z := by
    simp only [gearyNum, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [gearyC, h1, h2]
  by_cases hS : totalWeight W = 0
  · simp [hS]
  by_cases hD : sumSq z = 0
  · simp [hD]
  field_simp

/-! ## The graph Laplacian -/

/-- The Laplacian `L = diag(row sums) − W`. -/
noncomputable def laplacian [DecidableEq ι] (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (rowSum W) - W

theorem laplacian_mulVec_const [DecidableEq ι] (W : Matrix ι ι ℝ) (a : ℝ) :
    laplacian W *ᵥ (fun _ => a) = 0 := by
  funext i
  rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [mulVec, dotProduct, rowSum, sum_mul, Pi.zero_apply, sub_self]

theorem quadForm_laplacian [DecidableEq ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (laplacian W *ᵥ z) = ∑ i, rowSum W i * z i ^ 2 - ∑ i, ∑ j, W i j * z i * z j := by
  rw [laplacian, sub_mulVec, dotProduct_sub]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun i _ => by ring
  · simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Geary's numerator is twice the Laplacian quadratic form** (symmetric
weights). -/
theorem gearyNum_eq_laplacian [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm) (z : ι → ℝ) :
    gearyNum W z = 2 * (z ⬝ᵥ (laplacian W *ᵥ z)) := by
  have hs : ∀ i j, W j i = W i j := fun i j => by
    have := congrFun (congrFun hW i) j; simpa [Matrix.transpose_apply] using this
  rw [quadForm_laplacian]
  have e : ∀ i j, W i j * (z i - z j) ^ 2 =
      W i j * z i ^ 2 + W i j * z j ^ 2 - 2 * (W i j * z i * z j) := fun i j => by ring
  simp only [gearyNum, e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have h2 : ∑ i, ∑ j, W i j * z j ^ 2 = ∑ i, rowSum W i * z i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      simp only [rowSum, sum_mul]; exact sum_congr rfl fun i _ => by rw [hs j i]
  rw [h2]
  simp only [rowSum, sum_mul]
  ring

/-- **The Laplacian is positive semidefinite** for nonnegative symmetric
weights (not positive definite: constants are in its kernel). -/
theorem laplacian_posSemidef [DecidableEq ι] {W : Matrix ι ι ℝ} (hn : WNonneg W) (hW : W.IsSymm) :
    (laplacian W).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simp only [laplacian, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      diagonal_transpose]
    rw [hW.eq]
  · simp only [star_trivial]
    have := gearyNum_eq_laplacian hW x
    have := gearyNum_nonneg hn x
    linarith

/-- **The kernel of the Laplacian of a connected weight graph is the
constants.** With nonnegative symmetric weights, `zᵀ L z = 0` forces `z` to be
constant when the graph of nonzero weights is connected. -/
theorem eq_of_laplacian_quadForm_eq_zero [DecidableEq ι] {W : Matrix ι ι ℝ} (hn : WNonneg W)
    (hW : W.IsSymm) (hc : (weightGraph W).Connected) {z : ι → ℝ}
    (h : z ⬝ᵥ (laplacian W *ᵥ z) = 0) (i j : ι) : z i = z j := by
  have hs : ∀ i j, W j i = W i j := fun i j => by
    have := congrFun (congrFun hW i) j; simpa [Matrix.transpose_apply] using this
  have h0 : gearyNum W z = 0 := by rw [gearyNum_eq_laplacian hW, h, mul_zero]
  have hterm : ∀ a b, W a b * (z a - z b) ^ 2 = 0 := by
    intro a b
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg (z i - z j))).mp h0 a (mem_univ a)
    exact (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hn a j) (sq_nonneg _)).mp h1 b (mem_univ b)
  have hadj : ∀ a b, (weightGraph W).Adj a b → z a = z b := by
    intro a b hab
    rw [weightGraph_adj_iff] at hab
    have hw : W a b ≠ 0 := hab.2.elim id fun h' => by rwa [hs] at h'
    have := hterm a b
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hw
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h')
  obtain ⟨p⟩ := hc.preconnected i j
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hadj _ _ hab).trans ih

/-! ## The random permutation model -/

/-- **The mean of Geary's C under the random permutation model is `1`**
(zero diagonal, `S₀ ≠ 0`, nonconstant data, `n ≥ 2`). -/
theorem gearyC_perm_mean [DecidableEq ι] {W : Matrix ι ι ℝ} (z : ι → ℝ) (hn : 2 ≤ Fintype.card ι)
    (hW : ZeroDiag W) (hS : totalWeight W ≠ 0) (hz : sumSq z ≠ 0) :
    (∑ σ : Equiv.Perm ι, gearyC W (z ∘ σ)) / (Fintype.card ι).factorial = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card ι : ℝ)
  have h2 : (2 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  have hf : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  set c := centered z
  -- `(zᵢ − zⱼ)² = (cᵢ − cⱼ)²`, and the permutation sums of `cₐ²` and `cₐ c_b`
  have hsq : ∀ i, n * ∑ σ : Equiv.Perm ι, c (σ i) ^ 2 = (Fintype.card ι).factorial * sumSq z := by
    intro i; rw [card_mul_sum_perm_single (fun a => c a ^ 2) i]; rfl
  set K : ℝ := 2 * (Fintype.card ι).factorial * sumSq z / (n - 1)
  have hT : ∀ i j, W i j * ∑ σ : Equiv.Perm ι, (z (σ i) - z (σ j)) ^ 2 = W i j * K := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hW i, zero_mul, zero_mul]
    · congr 1
      have e : ∀ σ : Equiv.Perm ι, (z (σ i) - z (σ j)) ^ 2 =
          c (σ i) ^ 2 + c (σ j) ^ 2 - 2 * (c (σ i) * c (σ j)) := fun σ => by
        simp only [c, centered]; ring
      simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      have p := card_mul_sum_perm_centered z hij
      have q1 := hsq i
      have q2 := hsq j
      simp only [K]
      have hn0 : n ≠ 0 := by linarith
      have hn1 : n - 1 ≠ 0 := by linarith
      field_simp
      field_simp at p q1 q2
      nlinarith [p, q1, q2]
  have hsum : ∑ σ : Equiv.Perm ι, gearyNum W (z ∘ σ) = totalWeight W * K := by
    simp only [gearyNum, Function.comp]
    calc ∑ σ : Equiv.Perm ι, ∑ i, ∑ j, W i j * (z (σ i) - z (σ j)) ^ 2
        = ∑ i, ∑ j, ∑ σ : Equiv.Perm ι, W i j * (z (σ i) - z (σ j)) ^ 2 := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ j, W i j * ∑ σ : Equiv.Perm ι, (z (σ i) - z (σ j)) ^ 2 :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      _ = ∑ i, ∑ j, W i j * K := sum_congr rfl fun i _ => sum_congr rfl fun j _ => hT i j
      _ = totalWeight W * K := by simp only [totalWeight, sum_mul]
  have hC : ∀ σ : Equiv.Perm ι, gearyC W (z ∘ σ) =
      (n - 1) * gearyNum W (z ∘ σ) / (2 * totalWeight W * sumSq z) := by
    intro σ; simp only [gearyC, sumSq_comp_equiv, n]
  simp only [hC, ← sum_div, ← mul_sum, hsum, K]
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp

/-! ## Geary and Moran -/

/-- **Geary's C and Moran's I.** For symmetric weights whose row sums all
equal `r ≠ 0`, `C = ((n − 1)/n) (1 − I)`. -/
theorem gearyC_eq_moranI [Nonempty ι] {W : Matrix ι ι ℝ} (hW : W.IsSymm) {r : ℝ} (hr : r ≠ 0)
    (hrow : ∀ i, rowSum W i = r) (z : ι → ℝ) (hz : sumSq z ≠ 0) :
    gearyC W z = ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * (1 - moranI W z) := by
  classical
  have hs : ∀ i j, W j i = W i j := fun i j => by
    have := congrFun (congrFun hW i) j; simpa [Matrix.transpose_apply] using this
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : n ≠ 0 := by simp only [n]; exact_mod_cast Fintype.card_ne_zero
  have hS : totalWeight W = n * r := by
    calc totalWeight W = ∑ _i : ι, r := sum_congr rfl fun i _ => hrow i
      _ = n * r := by simp [n]
  -- the numerator in centred form
  have hnum : gearyNum W z = 2 * r * sumSq z - 2 * moranCross W z := by
    have e : ∀ i j, W i j * (z i - z j) ^ 2 = W i j * centered z i ^ 2 + W i j * centered z j ^ 2 -
        2 * (W i j * centered z i * centered z j) := fun i j => by simp only [centered]; ring
    simp only [gearyNum, e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have h1 : ∑ i, ∑ j, W i j * centered z i ^ 2 = r * sumSq z := by
      simp only [← sum_mul, sumSq, mul_sum]
      exact sum_congr rfl fun i _ => by rw [show ∑ j, W i j = r from hrow i]
    have h2 : ∑ i, ∑ j, W i j * centered z j ^ 2 = r * sumSq z := by
      rw [sum_comm]
      simp only [sumSq, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, show ∑ i, W i j = r from by
        rw [← hrow j]; simp only [rowSum]; exact sum_congr rfl fun i _ => hs j i]
    rw [h1, h2, moranCross]
    ring
  rw [gearyC, moranI, hnum, hS]
  field_simp
  ring

end SpatialStatistics
