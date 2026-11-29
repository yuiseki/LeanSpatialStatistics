import LeanSpatialStatistics.Autocorrelation.Moran

/-!
# Local indicators of spatial association

* Local Moran `Iᵢ = (cᵢ / m₂) Σⱼ wᵢⱼ cⱼ` with `m₂ = Σ c² / n`
  (Anselin 1995). With this normalisation `Σᵢ Iᵢ = S₀ · I`
  (`sum_localMoran`); software that uses `m₂ = Σ c² / (n − 1)` gets
  `Σᵢ Iᵢ = S₀ (n − 1)/n · I` instead, so the "local statistics sum to the
  global one" claim depends on the normalisation, and holds up to `S₀` even
  then.
* Getis–Ord `Gᵢ` (excluding `i`) and `Gᵢ*` (including it), for positive
  data: `Gᵢ = Σⱼ wᵢⱼ zⱼ / Σ_{j≠i} zⱼ`. They are invariant under positive
  rescaling of the data but not under translation (unlike Moran's I), which
  is why they are defined for positive variables.

These are descriptive values. A large local value is not by itself
statistically significant: significance needs a null model (randomisation or
a distributional assumption) and, with `n` simultaneous local tests, a
multiple-testing correction. Neither is formalized here.
-/

namespace SpatialStatistics

open Finset

variable {ι : Type*} [Fintype ι]

/-- Local Moran's `Iᵢ` with `m₂ = Σ c² / n`. -/
noncomputable def localMoran (W : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  centered z i / (sumSq z / Fintype.card ι) * ∑ j, W i j * centered z j

/-- **The local statistics add up to `S₀ · I`** (nonconstant data, `S₀ ≠ 0`). -/
theorem sum_localMoran [Nonempty ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) (hz : sumSq z ≠ 0)
    (hS : totalWeight W ≠ 0) : ∑ i, localMoran W z i = totalWeight W * moranI W z := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [localMoran, moranI, moranCross]
  have : ∀ i, centered z i / (sumSq z / Fintype.card ι) * ∑ j, W i j * centered z j =
      Fintype.card ι / sumSq z * ∑ j, W i j * centered z i * centered z j := fun i => by
    rw [mul_sum, mul_sum]; field_simp
  rw [sum_congr rfl fun i _ => this i, ← mul_sum]
  field_simp

/-- Getis–Ord `Gᵢ`: the weighted share of the other units' total. -/
noncomputable def getisOrdG [DecidableEq ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ univ.erase i, W i j * z j) / ∑ j ∈ univ.erase i, z j

/-- Getis–Ord `Gᵢ*`: the same, including unit `i` itself. -/
noncomputable def getisOrdGStar (W : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, W i j * z j) / ∑ j, z j

theorem getisOrdG_smul [DecidableEq ι] (W : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) {c : ℝ} (hc : c ≠ 0) :
    getisOrdG W (fun j => c * z j) i = getisOrdG W z i := by
  simp only [getisOrdG]
  have h1 : ∑ j ∈ univ.erase i, W i j * (c * z j) = c * ∑ j ∈ univ.erase i, W i j * z j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, ← mul_sum, mul_div_mul_left _ _ hc]

theorem getisOrdGStar_smul (W : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) {c : ℝ} (hc : c ≠ 0) :
    getisOrdGStar W (fun j => c * z j) i = getisOrdGStar W z i := by
  simp only [getisOrdGStar]
  have h1 : ∑ j, W i j * (c * z j) = c * ∑ j, W i j * z j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, ← mul_sum, mul_div_mul_left _ _ hc]

/-- **`Gᵢ*` is not translation invariant**: with weight row `(1, 0)`, the data
`(1, 2)` give `G₀* = 1/3`, the shifted data `(2, 3)` give `2/5`. -/
theorem getisOrdGStar_not_translation_invariant :
    getisOrdGStar (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] 0 = 1 / 3 ∧
      getisOrdGStar (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![2, 3] 0 = 2 / 5 := by
  constructor <;> simp [getisOrdGStar, Fin.sum_univ_two] <;> norm_num

end SpatialStatistics
