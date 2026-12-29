import LeanSpatialStatistics.Kriging.Basic

/-!
# Universal kriging

The mean is `m(s) = Σₖ βₖ fₖ(s)` with known basis functions and unknown
coefficients `β`. With the design matrix `F` (`F i k = fₖ(sᵢ)`) and the basis at
the target `f₀`:

* **Unbiasedness for every `β`** holds exactly when `Fᵀ w = f₀`
  (`universal_unbiased_iff`): the weights reproduce every basis function at
  the target.
* **Optimality**: a solution of `K w + F λ = k`, `Fᵀ w = f₀` minimizes the
  kriging risk among unbiased weights (`universalKriging_decomp`,
  `universalKriging_le`), uniquely for positive definite `K`
  (`universalKriging_unique`).
* Ordinary kriging is the case of one constant basis function.

* **Existence** (`exists_universalKriging`): for positive definite `K` and `F` of
  full column rank (`F *ᵥ β = 0` only for `β = 0`: the basis functions are
  linearly independent on the observed locations) the system has a solution for
  every right-hand side, and only one (`universalKriging_system_unique`).
  Full column rank is also necessary for solvability at every target
  (`exists_universalKriging_iff`).
-/

namespace SpatialStatistics

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Unbiasedness for every coefficient vector.** -/
theorem universal_unbiased_iff [DecidableEq κ] (F : Matrix ι κ ℝ) (f₀ : κ → ℝ) (w' : ι → ℝ) :
    (∀ β : κ → ℝ, w' ⬝ᵥ (F *ᵥ β) = f₀ ⬝ᵥ β) ↔ w' ᵥ* F = f₀ := by
  constructor
  · intro h
    funext k
    have := h (Pi.single k 1)
    rw [dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
    exact this
  · intro h β
    rw [dotProduct_mulVec, h]

theorem universalKriging_decomp {K : Matrix ι ι ℝ} (hK : K.IsSymm) {k : ι → ℝ} (c₀ : ℝ)
    (F : Matrix ι κ ℝ) {f₀ : κ → ℝ} {w : ι → ℝ} {l : κ → ℝ} (hw : K *ᵥ w + F *ᵥ l = k)
    (hsum : w ᵥ* F = f₀) {v : ι → ℝ} (hv : v ᵥ* F = f₀) :
    krigingRisk K k c₀ v = krigingRisk K k c₀ w + (v - w) ⬝ᵥ (K *ᵥ (v - w)) := by
  rw [krigingRisk_expand hK]
  have : K *ᵥ w - k = -(F *ᵥ l) := by rw [← hw]; abel
  have hz : (v - w) ⬝ᵥ (F *ᵥ l) = 0 := by
    rw [dotProduct_mulVec, sub_vecMul, hv, hsum, sub_self, zero_dotProduct]
  rw [this, dotProduct_neg, hz]
  ring

theorem universalKriging_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {k : ι → ℝ} (c₀ : ℝ)
    (F : Matrix ι κ ℝ) {f₀ : κ → ℝ} {w : ι → ℝ} {l : κ → ℝ} (hw : K *ᵥ w + F *ᵥ l = k)
    (hsum : w ᵥ* F = f₀) {v : ι → ℝ} (hv : v ᵥ* F = f₀) :
    krigingRisk K k c₀ w ≤ krigingRisk K k c₀ v := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [universalKriging_decomp hs c₀ F hw hsum hv]
  have := (posSemidef_iff_dotProduct_mulVec.mp hK).2 (v - w)
  simp only [star_trivial] at this
  linarith

theorem universalKriging_unique {K : Matrix ι ι ℝ} (hK : K.PosDef) {k : ι → ℝ} (c₀ : ℝ)
    (F : Matrix ι κ ℝ) {f₀ : κ → ℝ} {w : ι → ℝ} {l : κ → ℝ} (hw : K *ᵥ w + F *ᵥ l = k)
    (hsum : w ᵥ* F = f₀) {v : ι → ℝ} (hv : v ᵥ* F = f₀)
    (heq : krigingRisk K k c₀ v = krigingRisk K k c₀ w) : v = w := by
  have hs : K.IsSymm := by
    have := hK.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [universalKriging_decomp hs c₀ F hw hsum hv] at heq
  by_contra hne
  have := (posDef_iff_dotProduct_mulVec.mp hK).2 (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-! ## Existence -/

/-- The information matrix `Fᵀ K⁻¹ F` of the trend coefficients is positive
definite when the design has full column rank. -/
theorem posDef_information [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ}
    (hF : Function.Injective F.mulVec) : (Fᵀ * K⁻¹ * F).PosDef := by
  have h := hK.inv.conjTranspose_mul_mul_same (B := F) hF
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **The universal-kriging system is solvable** for positive definite `K` and a
design of full column rank. -/
theorem exists_universalKriging {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ}
    (hF : Function.Injective F.mulVec) (k : ι → ℝ) (f₀ : κ → ℝ) :
    ∃ (w : ι → ℝ) (l : κ → ℝ), K *ᵥ w + F *ᵥ l = k ∧ w ᵥ* F = f₀ := by
  classical
  have hS := posDef_information hK hF
  have uK : IsUnit K.det := (isUnit_iff_isUnit_det _).mp hK.isUnit
  have uS : IsUnit (Fᵀ * K⁻¹ * F).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  let l := (Fᵀ * K⁻¹ * F)⁻¹ *ᵥ (Fᵀ *ᵥ (K⁻¹ *ᵥ k) - f₀)
  refine ⟨K⁻¹ *ᵥ (k - F *ᵥ l), l, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ uK, one_mulVec, sub_add_cancel]
  · have h : Fᵀ *ᵥ (K⁻¹ *ᵥ (F *ᵥ l)) = Fᵀ *ᵥ (K⁻¹ *ᵥ k) - f₀ := by
      rw [mulVec_mulVec, mulVec_mulVec]
      simp only [l]
      rw [mulVec_mulVec, mul_nonsing_inv _ uS, one_mulVec]
    rw [← mulVec_transpose, mulVec_sub, mulVec_sub, h, sub_sub_cancel]

/-- Weights and multipliers are determined by the system. -/
theorem universalKriging_system_unique {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ}
    (hF : Function.Injective F.mulVec) {k : ι → ℝ} {f₀ : κ → ℝ} {w w' : ι → ℝ} {l l' : κ → ℝ}
    (h : K *ᵥ w + F *ᵥ l = k ∧ w ᵥ* F = f₀) (h' : K *ᵥ w' + F *ᵥ l' = k ∧ w' ᵥ* F = f₀) :
    w = w' ∧ l = l' := by
  have h1 : K *ᵥ (w - w') = F *ᵥ (l' - l) := by
    rw [mulVec_sub, mulVec_sub, sub_eq_sub_iff_add_eq_add, h.1, add_comm, h'.1]
  have h2 : (w - w') ⬝ᵥ (K *ᵥ (w - w')) = 0 := by
    rw [h1, dotProduct_mulVec, sub_vecMul, h.2, h'.2, sub_self, zero_dotProduct]
  have hw : w = w' := by
    by_contra hne
    have := (posDef_iff_dotProduct_mulVec.mp hK).2 (sub_ne_zero.mpr hne)
    simp only [star_trivial] at this
    linarith
  subst hw
  exact ⟨rfl, hF (add_left_cancel (h.1.trans h'.1.symm))⟩

/-- **Full column rank is exactly what makes the system solvable at every
target.** -/
theorem exists_universalKriging_iff {K : Matrix ι ι ℝ} (hK : K.PosDef) (F : Matrix ι κ ℝ) :
    (∀ (k : ι → ℝ) (f₀ : κ → ℝ), ∃ (w : ι → ℝ) (l : κ → ℝ), K *ᵥ w + F *ᵥ l = k ∧ w ᵥ* F = f₀) ↔
      Function.Injective F.mulVec := by
  refine ⟨fun h => ?_, fun hF k f₀ => exists_universalKriging hK hF k f₀⟩
  intro a b hab
  obtain ⟨w, -, -, hw⟩ := h 0 (a - b)
  have : (a - b) ⬝ᵥ (a - b) = 0 := by
    nth_rewrite 1 [← hw]
    rw [← dotProduct_mulVec, mulVec_sub, show F *ᵥ a = F *ᵥ b from hab, sub_self, dotProduct_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp this)

end SpatialStatistics
