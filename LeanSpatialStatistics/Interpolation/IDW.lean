import Mathlib

/-!
# Inverse distance weighting

A deterministic interpolator, not a statistical estimator: nothing here
claims it is optimal in any probabilistic sense.

From distances `dᵢ > 0` to the observation locations and a power `p`, the
weights are `dᵢ^(−p) / Σⱼ dⱼ^(−p)` (`idwOf`). On a metric space,
`idw p loc z s` uses `dᵢ = dist s (loc i)`; it is the IDW value only where `s`
is not an observation location (`∀ i, loc i ≠ s`). At an observation location
the formula would divide by zero distance; the interpolant is defined there
by the data instead, which is a separate convention, not a consequence of the
formula (`idwExt`).

* `idwWeight_pos`, `sum_idwLambda`: positive weights summing to one;
* `idwOf_mem_Icc`: the value lies between any bounds of the data, in
  particular between the minimum and maximum; `idwOf_const`: constants are
  reproduced; `idwOf_add`, `idwOf_smul`: linear in the data;
* `idwOf_scale`: a uniform scaling of all distances does not change it,
  hence invariance under isometries (`idw_isometry`), translations
  (`idw_translate`) and dilations of a normed space (`idw_dilate`);
* `abs_idw_sub_le`: for an `L`-Lipschitz true function, the error is at most
  `L` times the weighted mean distance, hence at most `L` times the largest
  distance to an observation.
-/

namespace SpatialStatistics

open Finset

variable {ι : Type*} [Fintype ι]

/-- The unnormalised weights `dᵢ^(−p)`. -/
noncomputable def idwWeight (p : ℝ) (d : ι → ℝ) (i : ι) : ℝ := d i ^ (-p)

/-- The normalised weights. -/
noncomputable def idwLambda (p : ℝ) (d : ι → ℝ) (i : ι) : ℝ :=
  idwWeight p d i / ∑ j, idwWeight p d j

/-- IDW from a vector of distances. -/
noncomputable def idwOf (p : ℝ) (d : ι → ℝ) (z : ι → ℝ) : ℝ := ∑ i, idwLambda p d i * z i

omit [Fintype ι] in
theorem idwWeight_pos (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (i : ι) : 0 < idwWeight p d i :=
  Real.rpow_pos_of_pos (hd i) _

theorem sum_idwWeight_pos [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    0 < ∑ j, idwWeight p d j :=
  sum_pos (fun j _ => idwWeight_pos p hd j) univ_nonempty

theorem idwLambda_nonneg [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (i : ι) :
    0 ≤ idwLambda p d i :=
  div_nonneg (idwWeight_pos p hd i).le (sum_idwWeight_pos p hd).le

theorem sum_idwLambda [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ∑ i, idwLambda p d i = 1 := by
  simp only [idwLambda, ← sum_div]
  exact div_self (sum_idwWeight_pos p hd).ne'

/-- **Between the extremes.** -/
theorem idwOf_mem_Icc [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) {z : ι → ℝ}
    {lo hi : ℝ} (hz : ∀ i, lo ≤ z i ∧ z i ≤ hi) : lo ≤ idwOf p d z ∧ idwOf p d z ≤ hi := by
  have hs := sum_idwLambda p hd
  constructor
  · calc lo = ∑ i, idwLambda p d i * lo := by rw [← sum_mul, hs, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).1 (idwLambda_nonneg p hd i)
  · calc idwOf p d z ≤ ∑ i, idwLambda p d i * hi :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).2 (idwLambda_nonneg p hd i)
      _ = hi := by rw [← sum_mul, hs, one_mul]

theorem idwOf_const [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (a : ℝ) :
    idwOf p d (fun _ => a) = a := by
  rw [idwOf, ← sum_mul, sum_idwLambda p hd, one_mul]

theorem idwOf_add (p : ℝ) (d z y : ι → ℝ) : idwOf p d (z + y) = idwOf p d z + idwOf p d y := by
  simp only [idwOf, Pi.add_apply, mul_add, sum_add_distrib]

theorem idwOf_smul (p : ℝ) (d z : ι → ℝ) (c : ℝ) : idwOf p d (c • z) = c * idwOf p d z := by
  simp only [idwOf, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **Scaling all distances** by `c > 0` does not change the weights. -/
theorem idwOf_scale (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 < c) (z : ι → ℝ) :
    idwOf p (fun i => c * d i) z = idwOf p d z := by
  have hw : ∀ i, idwWeight p (fun i => c * d i) i = c ^ (-p) * idwWeight p d i := fun i => by
    simp only [idwWeight]; rw [Real.mul_rpow hc.le (hd i).le]
  have hcp : 0 < c ^ (-p) := Real.rpow_pos_of_pos hc _
  simp only [idwOf, idwLambda, hw, ← mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_div_mul_left _ _ hcp.ne']

/-- **Lipschitz error bound.** If the data are values of an `L`-Lipschitz
function `f` (`|f(loc i) − f(s)| ≤ L dᵢ`), the IDW value differs from `f(s)` by
at most `L Σ λᵢ dᵢ`, and so by at most `L D` when every `dᵢ ≤ D`. -/
theorem abs_idwOf_sub_le [Nonempty ι] (p : ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) {z : ι → ℝ}
    {v L : ℝ} (hL : ∀ i, |z i - v| ≤ L * d i) {D : ℝ} (hD : ∀ i, d i ≤ D) (hL0 : 0 ≤ L) :
    |idwOf p d z - v| ≤ L * ∑ i, idwLambda p d i * d i ∧ |idwOf p d z - v| ≤ L * D := by
  have hs := sum_idwLambda p hd
  have e : idwOf p d z - v = ∑ i, idwLambda p d i * (z i - v) := by
    simp only [idwOf, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
  have h1 : |idwOf p d z - v| ≤ L * ∑ i, idwLambda p d i * d i := by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (idwLambda_nonneg p hd i)]
    nlinarith [hL i, idwLambda_nonneg p hd i]
  refine ⟨h1, h1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hL0
  calc ∑ i, idwLambda p d i * d i ≤ ∑ i, idwLambda p d i * D :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD i) (idwLambda_nonneg p hd i)
    _ = D := by rw [← sum_mul, hs, one_mul]

/-! ## On a metric space -/

variable {S : Type*} [PseudoMetricSpace S]

/-- IDW at `s` from observations at `loc` (meaningful where `s` is no
observation location). -/
noncomputable def idw (p : ℝ) (loc : ι → S) (z : ι → ℝ) (s : S) : ℝ :=
  idwOf p (fun i => dist s (loc i)) z

/-- The interpolant extended by the data at observation locations (a
convention; consistent only if repeated locations carry equal values). -/
noncomputable def idwExt [DecidableEq S] (p : ℝ) (loc : ι → S) (z : ι → ℝ) (s : S) : ℝ := by
  classical
  exact if h : ∃ i, loc i = s then z h.choose else idw p loc z s

theorem idwExt_at [DecidableEq S] (p : ℝ) {loc : ι → S} {z : ι → ℝ}
    (hz : ∀ i j, loc i = loc j → z i = z j) (i : ι) : idwExt p loc z (loc i) = z i := by
  have h : ∃ j, loc j = loc i := ⟨i, rfl⟩
  simp only [idwExt, h, ↓reduceDIte]
  exact hz _ _ h.choose_spec

/-- **Isometries.** A distance-preserving map of locations and target leaves
the value unchanged. -/
theorem idw_isometry {S' : Type*} [PseudoMetricSpace S'] {φ : S → S'}
    (hφ : ∀ x y, dist (φ x) (φ y) = dist x y) (p : ℝ) (loc : ι → S) (z : ι → ℝ) (s : S) :
    idw p (φ ∘ loc) z (φ s) = idw p loc z s := by
  simp only [idw, Function.comp, hφ]

theorem idw_translate {E : Type*} [SeminormedAddCommGroup E] (p : ℝ) (loc : ι → E) (z : ι → ℝ)
    (s v : E) : idw p (fun i => loc i + v) z (s + v) = idw p loc z s := by
  simp only [idw, dist_add_right]

/-- **Dilations** of a normed space by `c > 0`. -/
theorem idw_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) {loc : ι → E}
    (z : ι → ℝ) {s : E} (hs : ∀ i, loc i ≠ s) {c : ℝ} (hc : 0 < c) :
    idw p (fun i => c • loc i) z (c • s) = idw p loc z s := by
  have : ∀ i, dist (c • s) (c • loc i) = c * dist s (loc i) := fun i => by
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
  simp only [idw, this]
  exact idwOf_scale p (fun i => dist_pos.mpr (hs i).symm) hc z

/-- **Error of IDW for a Lipschitz function on a metric space.** -/
theorem abs_idw_sub_le [Nonempty ι] (p : ℝ) {loc : ι → S} {s : S} (hs : ∀ i, 0 < dist s (loc i))
    {f : S → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * dist x y) {D : ℝ}
    (hD : ∀ i, dist s (loc i) ≤ D) :
    |idw p loc (f ∘ loc) s - f s| ≤ L * D :=
  (abs_idwOf_sub_le p hs (fun i => by rw [dist_comm]; exact hf (loc i) s) hD hL0).2

end SpatialStatistics
