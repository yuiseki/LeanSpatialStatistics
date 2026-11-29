import Mathlib

/-!
# Kriging as quadratic optimization

The mean squared error of a linear predictor `Σᵢ wᵢ Z(sᵢ)` of `Z(s₀)` is, for
a centred field, `c₀ − 2 wᵀ k + wᵀ K w` (`krigingRisk`), where `K` is the
covariance matrix of the observations, `k` their covariances with the target
and `c₀` its variance (`Kriging/Prediction.lean` proves this from the
probability model). This file solves the two optimization problems.

* `krigingRisk_expand`: `R(v) = R(w) + dᵀ K d + 2 dᵀ (K w − k)`, `d = v − w`,
  for symmetric `K`.
* **Simple kriging**: if `K w = k` then `R(v) = R(w) + dᵀ K d`
  (`simpleKriging_decomp`), so `w` minimizes the risk when `K` is positive
  semidefinite (`simpleKriging_le`), with minimum `c₀ − wᵀ k`
  (`simpleKriging_risk`). For positive definite `K` the system has the
  solution `K⁻¹ k` (`simpleKriging_solves`), it is the only solution and the
  only minimizer (`simpleKriging_unique`). For a singular `K` (repeated
  locations without noise) the minimizer need not be unique.
* **Ordinary kriging**: among weights with `Σ wᵢ = 1`, a solution of
  `K w + λ 𝟙 = k` minimizes the risk (`ordinaryKriging_decomp`,
  `ordinaryKriging_le`), uniquely for positive definite `K`
  (`ordinaryKriging_unique`); the system has a solution for positive definite
  `K` (`ordinaryKriging_exists`). In the variogram form `Γ w − λ 𝟙 = γ₀`
  (`ordinaryKriging_variogram_iff`) when `K = C₀ − Γ`, `k = C₀ − γ₀`.
* **Exactness**: at an observed location without noise the weights are the
  indicator of that observation and the risk is `0`
  (`simpleKriging_exact`, `ordinaryKriging_exact`); with a nugget `τ² ≠ 0` the
  indicator is no longer a solution (`ordinaryKriging_not_exact_of_nugget`).

Kriging weights are not assumed nonnegative, and they need not be.
-/

namespace SpatialStatistics

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- The quadratic risk `c₀ − 2 wᵀ k + wᵀ K w` of the weights `w`. -/
def krigingRisk (K : Matrix ι ι ℝ) (k : ι → ℝ) (c₀ : ℝ) (w : ι → ℝ) : ℝ :=
  c₀ - 2 * (w ⬝ᵥ k) + w ⬝ᵥ (K *ᵥ w)

theorem dotProduct_mulVec_symm {K : Matrix ι ι ℝ} (hK : K.IsSymm) (v w : ι → ℝ) :
    w ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hK.eq, dotProduct_comm]

/-- **The risk around a point.** -/
theorem krigingRisk_expand {K : Matrix ι ι ℝ} (hK : K.IsSymm) (k : ι → ℝ) (c₀ : ℝ) (v w : ι → ℝ) :
    krigingRisk K k c₀ v = krigingRisk K k c₀ w + (v - w) ⬝ᵥ (K *ᵥ (v - w)) +
      2 * ((v - w) ⬝ᵥ (K *ᵥ w - k)) := by
  have hs := dotProduct_mulVec_symm hK v w
  simp only [krigingRisk, mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hs]
  ring

/-! ## Simple kriging -/

theorem simpleKriging_decomp {K : Matrix ι ι ℝ} (hK : K.IsSymm) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    (hw : K *ᵥ w = k) (v : ι → ℝ) :
    krigingRisk K k c₀ v = krigingRisk K k c₀ w + (v - w) ⬝ᵥ (K *ᵥ (v - w)) := by
  rw [krigingRisk_expand hK, hw, sub_self, dotProduct_zero, mul_zero, add_zero]

/-- **Simple kriging minimizes the risk** (positive semidefinite `K`). -/
theorem simpleKriging_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    (hw : K *ᵥ w = k) (v : ι → ℝ) : krigingRisk K k c₀ w ≤ krigingRisk K k c₀ v := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [simpleKriging_decomp hs c₀ hw v]
  have := (posSemidef_iff_dotProduct_mulVec.mp hK).2 (v - w)
  simp only [star_trivial] at this
  linarith

/-- The minimum risk (the simple kriging variance) is `c₀ − wᵀ k`. -/
theorem simpleKriging_risk {K : Matrix ι ι ℝ} {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ} (hw : K *ᵥ w = k) :
    krigingRisk K k c₀ w = c₀ - w ⬝ᵥ k := by
  rw [krigingRisk, hw]; ring

/-- For positive definite `K`, `K⁻¹ k` solves the simple kriging system. -/
theorem simpleKriging_solves [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosDef) (k : ι → ℝ) :
    K *ᵥ (K⁻¹ *ᵥ k) = k := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).mp hK.isUnit), one_mulVec]

/-- **Uniqueness.** For positive definite `K`, a weight vector with the same
risk as the solution is the solution. -/
theorem simpleKriging_unique {K : Matrix ι ι ℝ} (hK : K.PosDef) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    (hw : K *ᵥ w = k) {v : ι → ℝ} (hv : krigingRisk K k c₀ v = krigingRisk K k c₀ w) : v = w := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [simpleKriging_decomp hs c₀ hw v] at hv
  by_contra hne
  have := (posDef_iff_dotProduct_mulVec.mp hK).2 (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- **Exactness.** If the target is the `j`-th observation (no noise:
`kᵢ = K i j`, `c₀ = K j j`), the indicator of `j` solves the system and has
risk `0`. -/
theorem simpleKriging_exact [DecidableEq ι] {K : Matrix ι ι ℝ} {k : ι → ℝ} {j : ι}
    (hk : ∀ i, k i = K i j) :
    K *ᵥ Pi.single j 1 = k ∧ krigingRisk K k (K j j) (Pi.single j 1) = 0 := by
  have h : K *ᵥ Pi.single j 1 = k := by
    funext i; rw [hk, mulVec_single_one, col_apply]
  refine ⟨h, ?_⟩
  rw [simpleKriging_risk _ h, dotProduct_comm, dotProduct_single, mul_one, hk, sub_self]

/-! ## Ordinary kriging -/

theorem ordinaryKriging_decomp {K : Matrix ι ι ℝ} (hK : K.IsSymm) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    {l : ℝ} (hw : K *ᵥ w + l • (fun _ => 1) = k) (hsum : ∑ i, w i = 1) {v : ι → ℝ}
    (hv : ∑ i, v i = 1) :
    krigingRisk K k c₀ v = krigingRisk K k c₀ w + (v - w) ⬝ᵥ (K *ᵥ (v - w)) := by
  rw [krigingRisk_expand hK]
  have : K *ᵥ w - k = -(l • fun _ => (1 : ℝ)) := by rw [← hw]; abel
  rw [this]
  have hd : (v - w) ⬝ᵥ -(l • fun _ => (1 : ℝ)) = 0 := by
    simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply,
      mul_neg, sum_neg_distrib]
    rw [← sum_mul, sum_sub_distrib, hv, hsum]; ring
  rw [hd]; ring

/-- **Ordinary kriging minimizes the risk among weights summing to one.** -/
theorem ordinaryKriging_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    {l : ℝ} (hw : K *ᵥ w + l • (fun _ => 1) = k) (hsum : ∑ i, w i = 1) {v : ι → ℝ}
    (hv : ∑ i, v i = 1) : krigingRisk K k c₀ w ≤ krigingRisk K k c₀ v := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [ordinaryKriging_decomp hs c₀ hw hsum hv]
  have := (posSemidef_iff_dotProduct_mulVec.mp hK).2 (v - w)
  simp only [star_trivial] at this
  linarith

theorem ordinaryKriging_unique {K : Matrix ι ι ℝ} (hK : K.PosDef) {k : ι → ℝ} (c₀ : ℝ) {w : ι → ℝ}
    {l : ℝ} (hw : K *ᵥ w + l • (fun _ => 1) = k) (hsum : ∑ i, w i = 1) {v : ι → ℝ}
    (hv : ∑ i, v i = 1) (heq : krigingRisk K k c₀ v = krigingRisk K k c₀ w) : v = w := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [ordinaryKriging_decomp hs c₀ hw hsum hv] at heq
  by_contra hne
  have := (posDef_iff_dotProduct_mulVec.mp hK).2 (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- The solution of the ordinary kriging system (weights and multiplier) is
unique for positive definite `K`. -/
theorem ordinaryKriging_solution_unique [Nonempty ι] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {k : ι → ℝ} {w v : ι → ℝ} {l l' : ℝ} (hw : K *ᵥ w + l • (fun _ => 1) = k)
    (hsum : ∑ i, w i = 1) (hv : K *ᵥ v + l' • (fun _ => 1) = k) (hvs : ∑ i, v i = 1) :
    v = w ∧ l' = l := by
  have h1 := ordinaryKriging_le hK.posSemidef 0 hw hsum hvs
  have h2 := ordinaryKriging_le hK.posSemidef 0 hv hvs hsum
  have hvw := ordinaryKriging_unique hK 0 hw hsum hvs (le_antisymm h2 h1)
  refine ⟨hvw, ?_⟩
  subst hvw
  have := congrFun (hw.trans hv.symm) (Classical.arbitrary ι)
  simpa using this.symm

/-- **The ordinary kriging system has a solution** for positive definite `K`:
`λ = (𝟙ᵀ K⁻¹ k − 1)/(𝟙ᵀ K⁻¹ 𝟙)`, `w = K⁻¹ (k − λ 𝟙)`. -/
theorem ordinaryKriging_exists [DecidableEq ι] [Nonempty ι] {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (k : ι → ℝ) : ∃ w : ι → ℝ, ∃ l : ℝ, K *ᵥ w + l • (fun _ => 1) = k ∧ ∑ i, w i = 1 := by
  set one : ι → ℝ := fun _ => 1
  have hpos : 0 < one ⬝ᵥ (K⁻¹ *ᵥ one) := by
    have := (posDef_iff_dotProduct_mulVec.mp hK.inv).2 (x := one) (by
      intro h; have := congrFun h (Classical.arbitrary ι); simp [one] at this)
    simpa using this
  set l := (one ⬝ᵥ (K⁻¹ *ᵥ k) - 1) / (one ⬝ᵥ (K⁻¹ *ᵥ one))
  refine ⟨K⁻¹ *ᵥ (k - l • one), l, ?_, ?_⟩
  · rw [simpleKriging_solves hK]; abel
  · have : ∑ i, (K⁻¹ *ᵥ (k - l • one)) i = one ⬝ᵥ (K⁻¹ *ᵥ (k - l • one)) := by
      simp [dotProduct, one]
    rw [this, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [l]
    field_simp
    ring

/-- **Variogram form.** With `K i j = C₀ − Γ i j` and `kᵢ = C₀ − γᵢ`, and
weights summing to one, `K w + λ 𝟙 = k` iff `Γ w − λ 𝟙 = γ`. -/
theorem ordinaryKriging_variogram_iff {K Γ : Matrix ι ι ℝ} {k g : ι → ℝ} {C₀ : ℝ}
    (hK : ∀ i j, K i j = C₀ - Γ i j) (hk : ∀ i, k i = C₀ - g i) {w : ι → ℝ} (hsum : ∑ i, w i = 1)
    (l : ℝ) : K *ᵥ w + l • (fun _ => 1) = k ↔ Γ *ᵥ w - l • (fun _ => 1) = g := by
  have hKw : ∀ i, (K *ᵥ w) i = C₀ - (Γ *ᵥ w) i := fun i => by
    simp only [mulVec, dotProduct, hK, sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_one]
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hKw, hk] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]; linarith
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hKw, hk]; linarith

/-- **Exactness of ordinary kriging** at an observed location without noise:
the solution is the indicator of that observation with `λ = 0`, and the risk
is `0`. -/
theorem ordinaryKriging_exact [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosDef) {k : ι → ℝ} {j : ι}
    (hk : ∀ i, k i = K i j) {w : ι → ℝ} {l : ℝ} (hw : K *ᵥ w + l • (fun _ => 1) = k)
    (hsum : ∑ i, w i = 1) : w = Pi.single j 1 ∧ l = 0 ∧ krigingRisk K k (K j j) w = 0 := by
  have : Nonempty ι := ⟨j⟩
  obtain ⟨h1, h2⟩ := simpleKriging_exact (K := K) hk
  have hs : K *ᵥ Pi.single j 1 + (0 : ℝ) • (fun _ => (1 : ℝ)) = k := by rw [zero_smul, add_zero, h1]
  obtain ⟨e1, e2⟩ := ordinaryKriging_solution_unique hK hs (by simp) hw hsum
  exact ⟨e1, e2, e1 ▸ h2⟩

/-- **A nugget breaks exactness.** With observation covariance `K + τ² I`,
`τ² ≠ 0` and at least two observations, the indicator of the observation at
the target does not solve the ordinary kriging system for any `λ`. -/
theorem ordinaryKriging_not_exact_of_nugget [DecidableEq ι] {K : Matrix ι ι ℝ} {k : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hk : ∀ i, k i = K i j) {τ2 : ℝ} (hτ : τ2 ≠ 0) (l : ℝ) :
    (K + τ2 • 1) *ᵥ Pi.single j 1 + l • (fun _ => 1) ≠ k := by
  intro h
  have key : ∀ m, ((K + τ2 • 1) *ᵥ Pi.single j 1) m = K m j + τ2 * (if m = j then 1 else 0) := by
    intro m; rw [mulVec_single_one]; simp [Matrix.one_apply]
  have hj := congrFun h j
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, key, hk,
    hij, ↓reduceIte] at hi hj
  apply hτ; linarith

end SpatialStatistics
