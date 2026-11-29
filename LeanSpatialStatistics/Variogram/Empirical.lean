import LeanSpatialStatistics.Variogram.Basic

/-!
# The empirical semivariogram

For observations `z` and a *bin*, a symmetric relation `B` on pairs of
observations (a distance class `a ≤ dist < b`, possibly restricted to a
direction class), the classical (Matheron) estimator is

  `γ̂(B) = Σ_{(i,j) ∈ N(B)} (zᵢ − zⱼ)² / (2 |N(B)|)`

over the ordered pairs `N(B)` of distinct observations in the bin
(`binPairs`, `empVariogram`). Counting unordered pairs instead gives the same
value (`empVariogram_eq_unordered`): each pair is counted twice in both the
sum and the count. An empty bin has no estimate; the formula then returns
`0` by Lean's convention (`empVariogram_empty`), which is not an estimate.

* `empVariogram_nonneg`, `empVariogram_perm` (relabelling observations).
* `integral_empVariogram`: for a random field with square-integrable,
  mean-zero increments, the expected estimate is the average of the
  theoretical semivariogram over the pairs in the bin; it equals `γ(h)` only
  when all those pairs have the same theoretical value (exact lag under
  intrinsic stationarity), which binning by distance classes does not ensure.

The empirical semivariogram is data; it need not be conditionally negative
definite, so it is not itself a valid variogram model.
-/

namespace SpatialStatistics

open Finset MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordered pairs of distinct observations in the bin. -/
def binPairs (B : ι → ι → Prop) [DecidableRel B] : Finset (ι × ι) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ B p.1 p.2

/-- The classical empirical semivariogram of a bin. -/
noncomputable def empVariogram (B : ι → ι → Prop) [DecidableRel B] (z : ι → ℝ) : ℝ :=
  (∑ p ∈ binPairs B, (z p.1 - z p.2) ^ 2) / (2 * (binPairs B).card)

theorem empVariogram_nonneg (B : ι → ι → Prop) [DecidableRel B] (z : ι → ℝ) :
    0 ≤ empVariogram B z :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem empVariogram_empty (B : ι → ι → Prop) [DecidableRel B] (z : ι → ℝ)
    (h : binPairs B = ∅) : empVariogram B z = 0 := by
  simp [empVariogram, h]

/-- **Ordered and unordered pairs give the same estimate** (symmetric bins). -/
theorem empVariogram_eq_unordered [LinearOrder ι] (B : ι → ι → Prop) [DecidableRel B]
    (hB : ∀ i j, B i j → B j i) (z : ι → ℝ) :
    empVariogram B z = (∑ p ∈ univ.filter (fun p : ι × ι => p.1 < p.2 ∧ B p.1 p.2),
      (z p.1 - z p.2) ^ 2) / (2 * (univ.filter (fun p : ι × ι => p.1 < p.2 ∧ B p.1 p.2)).card) := by
  set U := univ.filter (fun p : ι × ι => p.1 < p.2 ∧ B p.1 p.2)
  have hsplit : binPairs B = U ∪ U.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [binPairs, U, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hb⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hb⟩
      · exact Or.inr ⟨j, i, ⟨h, hB _ _ hb⟩, rfl, rfl⟩
    · rintro (⟨h, hb⟩ | ⟨a, b, ⟨h, hb⟩, rfl, rfl⟩)
      · exact ⟨h.ne, hb⟩
      · exact ⟨h.ne', hB _ _ hb⟩
  have hdisj : Disjoint U (U.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp'
    simp only [U, mem_filter] at hp hq
    exact absurd (hp.2.1.trans hq.2.1) (lt_irrefl _)
  have hsum : ∑ p ∈ U.image Prod.swap, (z p.1 - z p.2) ^ 2 = ∑ p ∈ U, (z p.1 - z p.2) ^ 2 := by
    rw [sum_image fun a _ b _ h => Prod.swap_injective h]
    exact sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [empVariogram, hsplit, sum_union hdisj, card_union_of_disjoint hdisj, hsum,
    card_image_of_injective _ Prod.swap_injective]
  by_cases h0 : U.card = 0
  · rw [card_eq_zero.mp h0]; simp
  push_cast
  field_simp

/-- **Relabelling the observations** (data and bin together). -/
theorem empVariogram_perm (B : ι → ι → Prop) [DecidableRel B] (z : ι → ℝ) (σ : ι ≃ ι) :
    empVariogram (fun i j => B (σ i) (σ j)) (z ∘ σ) = empVariogram B z := by
  have hmap : binPairs (fun i j => B (σ i) (σ j)) =
      (binPairs B).map (Equiv.prodCongr σ.symm σ.symm).toEmbedding := by
    ext ⟨i, j⟩
    simp only [binPairs, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.prodCongr_symm,
      Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_apply]
    simp [σ.injective.ne_iff]
  rw [empVariogram, empVariogram, hmap, card_map, sum_map]
  simp [Function.comp]

/-! ## Expectation under a random field -/

/-- **The expected estimate** is the average theoretical semivariogram over
the pairs in the bin, for a random field with square-integrable mean-zero
increments and a nonempty bin. -/
theorem integral_empVariogram {S Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : RandomField S Ω} (hZ : IncrementsL2 Z μ) (loc : ι → S)
    (hm : ∀ i j, μ[fun ω => Z (loc i) ω - Z (loc j) ω] = 0)
    (B : ι → ι → Prop) [DecidableRel B] (hne : (binPairs B).Nonempty) :
    μ[fun ω => empVariogram B (fun i => Z (loc i) ω)] =
      (∑ p ∈ binPairs B, semivariogram Z μ (loc p.1) (loc p.2)) / (binPairs B).card := by
  have hc : (0 : ℝ) < (binPairs B).card := by exact_mod_cast hne.card_pos
  have hsq : ∀ p ∈ binPairs B, Integrable (fun ω => (Z (loc p.1) ω - Z (loc p.2) ω) ^ 2) μ :=
    fun p _ => (hZ _ _).integrable_sq
  simp only [empVariogram]
  rw [integral_div, integral_finsetSum _ hsq]
  have : ∀ p ∈ binPairs B, ∫ ω, (Z (loc p.1) ω - Z (loc p.2) ω) ^ 2 ∂μ =
      2 * semivariogram Z μ (loc p.1) (loc p.2) := fun p _ => by
    rw [semivariogram_eq_half_mean_sq (hZ _ _).aemeasurable (hm _ _)]; ring
  rw [sum_congr rfl this, ← mul_sum]
  field_simp

end SpatialStatistics
