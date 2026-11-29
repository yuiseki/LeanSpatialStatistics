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

Existence of a solution needs `F` of full column rank (and `K` positive
definite); that is not proved here.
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

end SpatialStatistics
