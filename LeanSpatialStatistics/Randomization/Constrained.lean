import LeanSpatialStatistics.Randomization.Diversity

/-!
# Constrained sampling: rejection, truncation, projection, chance constraints

How a generator is made to respect a constraint set `A` changes the law it
produces. Kept apart here:

* **Unbounded laws**: a Gaussian of nonzero variance gives positive
  probability to `|x| > M` for every `M` (`gaussianReal_unbounded`). A Gaussian
  height or displacement therefore never satisfies a fixed range bound with
  probability one; some constraint mechanism is required.
* **Truncation (conditioning)**: the conditional law `μ[|A]` is supported in
  `A` (`cond_ae_mem`); it differs from `μ` as soon as `A` misses mass
  (`cond_ne_self`): validity is bought with a change of distribution.
* **Rejection sampling**: with `n` independent proposals the probability that
  all are rejected is `(1 − μ A)ⁿ` (`rejection_all_fail`), which tends to zero
  iff `μ A > 0` (`tendsto_rejection_all_fail`); with `μ A = 0` rejection never
  terminates successfully. Accepted proposals have the conditional law
  (this is the definition of `cond`; not restated as an algorithm).
* **Projection (clamping)**: clamping a standard Gaussian to `[−1, 1]` creates
  an atom at the boundary point `1` (`clamp_atom`), whereas the truncated law
  has no atoms there: projection and conditioning give different laws.
* **Chance constraints**: for finitely many constraints, the probability that
  some constraint fails is at most the sum of the failure probabilities
  (`union_bound`), so all hold with probability at least `1 − Σ pᵢ`
  (`all_hold_ge`). This is a high-probability guarantee, not an almost-sure
  one; no independence is assumed.
-/

namespace SpatialStatistics.Randomization

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- **Gaussian laws are unbounded.** -/
theorem gaussianReal_unbounded (m : ℝ) {v : NNReal} (hv : v ≠ 0) (M : ℝ) :
    0 < gaussianReal m v {x | M < |x|} := by
  have hsub : Ioi (max M 0) ⊆ {x : ℝ | M < |x|} := fun x hx => by
    simp only [mem_Ioi, max_lt_iff] at hx
    simp only [mem_ofPred_eq]
    rw [abs_of_pos hx.2]; exact hx.1
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  by_contra h
  rw [not_lt, nonpos_iff_eq_zero] at h
  have := gaussianReal_absolutelyContinuous' m hv h
  simp at this

/-- **The truncated law is supported in the constraint set.** -/
theorem cond_ae_mem {α : Type*} [MeasurableSpace α] (μ : Measure α) {A : Set α}
    (hA : MeasurableSet A) : ∀ᵐ x ∂μ[|A], x ∈ A :=
  ae_cond_mem hA

/-- **Truncation changes the law** whenever the constraint set misses mass. -/
theorem cond_ne_self {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hAc : 0 < μ Aᶜ) : μ[|A] ≠ μ := by
  intro h
  have h1 : μ[|A] Aᶜ = 0 := by
    rw [cond_apply hA, inter_compl_self, measure_empty, mul_zero]
  rw [h] at h1
  exact hAc.ne' h1

/-- **Rejection sampling**: all `n` independent proposals rejected. -/
theorem rejection_all_fail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) (univ.pi fun _ => Aᶜ) = (1 - μ A) ^ n := by
  rw [Measure.pi_pi, prob_compl_eq_one_sub hA]
  simp

/-- **Rejection terminates with probability tending to one iff `μ A > 0`.** -/
theorem tendsto_rejection_all_fail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => μ) (univ.pi fun _ => Aᶜ)) atTop (𝓝 0) ↔
      0 < μ A := by
  simp_rw [rejection_all_fail μ hA]
  constructor
  · intro h
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    simp only [h0, tsub_zero, one_pow] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · intro h
    apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h.ne'

/-- **Projection creates boundary atoms**: clamping a standard Gaussian to
`[−1, 1]` puts positive mass on the point `1`. -/
theorem clamp_atom :
    0 < (gaussianReal 0 1).map (fun x : ℝ => max (-1) (min x 1)) {1} := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
  have hsub : Ici (1 : ℝ) ⊆ (fun x : ℝ => max (-1) (min x 1)) ⁻¹' {1} := fun x hx => by
    simp only [mem_Ici] at hx
    simp [min_eq_right hx]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have := gaussianReal_unbounded 0 one_ne_zero 1
  have hsub2 : {x : ℝ | 1 < |x|} ⊆ Ici 1 ∪ Iic (-1) := fun x hx => by
    simp only [mem_ofPred_eq] at hx
    rcases le_or_gt 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; exact le_of_lt hx
    · right; rw [abs_of_neg h] at hx; simp only [mem_Iic]; linarith
  have hsym : gaussianReal 0 1 (Iic (-1)) = gaussianReal 0 1 (Ici 1) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    simp only [neg_zero] at this
    rw [← this, Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1; ext x; simp [le_neg]
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have := measure_mono (μ := gaussianReal 0 1) hsub2
  rw [show gaussianReal 0 1 (Ici 1 ∪ Iic (-1)) = 0 from
    measure_union_null h0 (hsym ▸ h0)] at this
  exact (gaussianReal_unbounded 0 one_ne_zero 1).ne' (le_antisymm this bot_le)

/-- **Union bound for chance constraints.** -/
theorem union_bound {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (V : ι → Set α) : μ (⋃ i ∈ s, V i) ≤ ∑ i ∈ s, μ (V i) :=
  measure_biUnion_finset_le s V

/-- **All chance constraints hold with probability at least `1 − Σ pᵢ`.** -/
theorem all_hold_ge {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset ι) (V : ι → Set α) (hV : ∀ i ∈ s, MeasurableSet (V i)) :
    1 - ∑ i ∈ s, μ (V i) ≤ μ (⋂ i ∈ s, (V i)ᶜ) := by
  have hm : MeasurableSet (⋃ i ∈ s, V i) := Finset.measurableSet_biUnion s hV
  have hc : (⋂ i ∈ s, (V i)ᶜ) = (⋃ i ∈ s, V i)ᶜ := by simp [compl_iUnion]
  rw [hc, prob_compl_eq_one_sub hm]
  exact tsub_le_tsub_left (union_bound μ s V) 1

end SpatialStatistics.Randomization
