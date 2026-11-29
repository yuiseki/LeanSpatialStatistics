import LeanSpatialStatistics.Foundations.Basic

/-!
# Aggregation, the modifiable areal unit problem and the ecological fallacy

Individuals `ι` are assigned to zones `κ` by `g : ι → κ` (a partition of the
individuals).

* **Totals are preserved** by any partition (`sum_zoneTotal`), and the grand
  mean is the mean of the zone means **weighted by zone sizes**
  (`weighted_zoneMean`); an unweighted mean of zone means is in general a
  different number. Additive quantities (counts, totals) re-aggregate by
  addition; ratios and means need the weights of their denominators.
* **MAUP**: the same individual data, aggregated by two different
  partitions, give different zone-level variance and regression slope
  (`maup_variance`, `maup_slope`).
* **Ecological fallacy**: two individual-level data sets with identical zone
  means have different individual-level regression slopes
  (`ecological_fallacy`): the aggregates do not determine the individual
  relationship.

The sample statistics here (`sampleCov`, `slope`) are descriptive formulas on
finite data; the slope is undefined (the formula returns `0`) when the
predictor is constant.
-/

namespace SpatialStatistics

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The total of a zone. -/
def zoneTotal (g : ι → κ) (x : ι → ℝ) (k : κ) : ℝ := ∑ i ∈ univ.filter (g · = k), x i

/-- The number of individuals in a zone. -/
def zoneSize (g : ι → κ) (k : κ) : ℕ := (univ.filter (g · = k)).card

/-- The mean of a zone (undefined for an empty zone). -/
noncomputable def zoneMean (g : ι → κ) (x : ι → ℝ) (k : κ) : ℝ := zoneTotal g x k / zoneSize g k

/-- **Totals are preserved under aggregation.** -/
theorem sum_zoneTotal [Fintype κ] (g : ι → κ) (x : ι → ℝ) : ∑ k, zoneTotal g x k = ∑ i, x i := by
  simp only [zoneTotal]
  exact sum_fiberwise univ g x

/-- **The grand mean is the size-weighted mean of the zone means.** -/
theorem weighted_zoneMean [Fintype κ] (g : ι → κ) (x : ι → ℝ) :
    ∑ k, (zoneSize g k : ℝ) * zoneMean g x k = ∑ i, x i := by
  rw [← sum_zoneTotal g x]
  refine sum_congr rfl fun k _ => ?_
  simp only [zoneMean]
  by_cases h : (zoneSize g k : ℝ) = 0
  · have h' : zoneSize g k = 0 := by exact_mod_cast h
    have : univ.filter (g · = k) = ∅ := card_eq_zero.mp h'
    simp [h, zoneTotal, this]
  · field_simp

/-- The sample covariance `Σ (xᵢ − x̄)(yᵢ − ȳ) / n`. -/
noncomputable def sampleCov (x y : ι → ℝ) : ℝ := (∑ i, centered x i * centered y i) / Fintype.card ι

/-- The least-squares slope of `y` on `x`. -/
noncomputable def slope (x y : ι → ℝ) : ℝ := sampleCov x y / sampleCov x x

set_option linter.unusedSimpArgs false in
/-- **MAUP, variance.** Data `(0, 0, 1, 1)`; zoning `{1,2},{3,4}` gives zone means
`(0, 1)` with variance `1/4`, zoning `{1,3},{2,4}` gives `(1/2, 1/2)` with
variance `0`. -/
theorem maup_variance :
    let z : Fin 4 → ℝ := ![0, 0, 1, 1]
    let gA : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let gB : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    sampleCov (zoneMean gA z) (zoneMean gA z) = 1 / 4 ∧
      sampleCov (zoneMean gB z) (zoneMean gB z) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    · norm_num [sampleCov, zoneMean, zoneTotal, zoneSize, centered, mean, slope, Finset.filter,
        Finset.univ, Fintype.elems, List.finRange]

set_option linter.unusedSimpArgs false in
/-- **MAUP, regression slope.** Individuals `x = (0, 2, 4, 6)`, `y = (2, 0, 6, 4)`;
zoning `{1,2},{3,4}` gives zone-level slope `1`, zoning `{1,3},{2,4}` gives `−1`. -/
theorem maup_slope :
    let x : Fin 4 → ℝ := ![0, 2, 4, 6]
    let y : Fin 4 → ℝ := ![2, 0, 6, 4]
    let gA : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let gB : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    slope (zoneMean gA x) (zoneMean gA y) = 1 ∧ slope (zoneMean gB x) (zoneMean gB y) = -1 := by
  refine ⟨?_, ?_⟩ <;>
    · norm_num [sampleCov, zoneMean, zoneTotal, zoneSize, centered, mean, slope, Finset.filter,
        Finset.univ, Fintype.elems, List.finRange]

set_option linter.unusedSimpArgs false in
/-- **Ecological fallacy.** Two individual-level data sets, `y = x` and
`y' = (2, 0, 6, 4)` for `x = (0, 2, 4, 6)`, have the same zone means under the
zoning `{1,2},{3,4}`, but individual-level slopes `1` and `3/5`. -/
theorem ecological_fallacy :
    let x : Fin 4 → ℝ := ![0, 2, 4, 6]
    let y : Fin 4 → ℝ := ![0, 2, 4, 6]
    let y' : Fin 4 → ℝ := ![2, 0, 6, 4]
    let g : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    zoneMean g y = zoneMean g y' ∧ slope x y = 1 ∧ slope x y' = 3 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · funext k; fin_cases k <;>
    · norm_num [sampleCov, zoneMean, zoneTotal, zoneSize, centered, mean, slope, Finset.filter,
        Finset.univ, Fintype.elems, List.finRange]
  all_goals
    · norm_num [sampleCov, zoneMean, zoneTotal, zoneSize, centered, mean, slope, Finset.filter,
        Finset.univ, Fintype.elems, List.finRange]

end SpatialStatistics
