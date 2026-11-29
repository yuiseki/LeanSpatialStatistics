import Mathlib

/-!
# Spatial data: the three kinds of objects

Spatial statistics deals with three different kinds of data, kept apart here.

* **Geostatistical data** (`GeoData`): a value observed at each of finitely many
  locations `loc i` of a space `S`. `S` is the index set of a spatial
  phenomenon (a metric space, the plane, the sphere, …), never the sample space
  of a probability model; random fields (`RandomField`) live on a separate
  probability space `Ω`.
* **Areal or lattice data**: a value for each of finitely many spatial units
  `ι` (regions, cells, graph vertices), related by a weight matrix
  (`Weights/Basic.lean`). Only the finite index type and the values are
  needed; areas or populations enter as separate weights.
* **Point patterns**: a finite configuration of points. A *simple* pattern is a
  `Finset S` (no repeated points); a pattern with multiplicities is a
  `Multiset S`. A deterministic finite pattern is data; a random point process
  is a different object (a random counting measure) and is not defined here.

The vector operations below (`mean`, `centered`, `sumSq`) are the finite
sample quantities used by every statistic of areal data.
-/

namespace SpatialStatistics

open Finset

/-- Geostatistical observations: locations in a space `S`, indexed by a type
`ι` of observations, and the observed values. Distinct observations may share
a location (repeated measurements); nothing here forbids it. -/
structure GeoData (S ι : Type*) where
  /-- Where observation `i` was made. -/
  loc : ι → S
  /-- The value observed there. -/
  val : ι → ℝ

/-- A simple point pattern: a finite set of points, no repetitions. -/
abbrev SimplePattern (S : Type*) := Finset S

/-- A point pattern with multiplicities (repeated points allowed). -/
abbrev Pattern (S : Type*) := Multiset S

/-- A marked point pattern: points with marks in `M`, multiplicities allowed. -/
abbrev MarkedPattern (S M : Type*) := Multiset (S × M)

/-- The number of points of a pattern in a window `A`. -/
def countIn {S : Type*} (P : Pattern S) (A : Set S) [DecidablePred (· ∈ A)] : ℕ :=
  (P.filter (· ∈ A)).card

variable {ι : Type*} [Fintype ι]

/-- The sample mean of values on a finite index type (`0` for an empty type). -/
noncomputable def mean (z : ι → ℝ) : ℝ := (∑ i, z i) / Fintype.card ι

/-- Deviations from the sample mean. -/
noncomputable def centered (z : ι → ℝ) (i : ι) : ℝ := z i - mean z

/-- The sum of squared deviations. It is `0` exactly when the data are constant
(`sumSq_eq_zero_iff`), and then every statistic normalised by it is undefined. -/
noncomputable def sumSq (z : ι → ℝ) : ℝ := ∑ i, centered z i ^ 2

theorem sum_centered [Nonempty ι] (z : ι → ℝ) : ∑ i, centered z i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean]
  field_simp
  ring

theorem centered_add_const (z : ι → ℝ) (a : ℝ) [Nonempty ι] :
    centered (fun i => z i + a) = centered z := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext i
  simp only [centered, mean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem centered_smul (z : ι → ℝ) (c : ℝ) : centered (fun i => c * z i) = fun i => c * centered z i := by
  funext i
  simp only [centered, mean, ← mul_sum]
  ring

theorem mean_comp_equiv (z : ι → ℝ) (σ : ι ≃ ι) : mean (z ∘ σ) = mean z := by
  simp only [mean, Function.comp]
  rw [Equiv.sum_comp σ z]

theorem centered_comp_equiv (z : ι → ℝ) (σ : ι ≃ ι) : centered (z ∘ σ) = centered z ∘ σ := by
  funext i; simp [centered, mean_comp_equiv]

theorem sumSq_nonneg (z : ι → ℝ) : 0 ≤ sumSq z := sum_nonneg fun _ _ => sq_nonneg _

theorem sumSq_comp_equiv (z : ι → ℝ) (σ : ι ≃ ι) : sumSq (z ∘ σ) = sumSq z := by
  simp only [sumSq, centered_comp_equiv, Function.comp]
  exact Equiv.sum_comp σ (fun i => centered z i ^ 2)

theorem sumSq_add_const [Nonempty ι] (z : ι → ℝ) (a : ℝ) : sumSq (fun i => z i + a) = sumSq z := by
  simp only [sumSq, centered_add_const]

theorem sumSq_smul (z : ι → ℝ) (c : ℝ) : sumSq (fun i => c * z i) = c ^ 2 * sumSq z := by
  simp only [sumSq, centered_smul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **Constant data have no variation.** -/
theorem sumSq_eq_zero_iff (z : ι → ℝ) : sumSq z = 0 ↔ ∀ i, z i = mean z := by
  rw [sumSq, sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  simp [centered, sub_eq_zero]

end SpatialStatistics
