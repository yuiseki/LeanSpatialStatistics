import LeanSpatialStatistics.Randomization.Basic

/-!
# Diversity of a world generator: nonconstant map, nondegenerate law, support

A generator is a map `g : Ω → W` from a sample space with a probability
measure `μ` to world states. Four properties that are often conflated are
kept apart here:

1. **Nonconstant map** (`Nonconstant g`): two samples give different worlds.
   This says nothing about probabilities.
2. **Nondegenerate law** (`Nondegenerate μ g`): no single world is produced
   almost surely; equivalently, for measurable `g` and measurable
   singletons, the law `μ.map g` is not a Dirac measure
   (`map_ne_dirac`, `nondegenerate_iff_map_ne_dirac`).
3. **Support of the law**: the closed set `(μ.map g).support` of worlds every
   neighbourhood of which has positive probability.
4. **Coverage**: a target set of worlds is contained in that support.

Facts:

* a nondegenerate law forces a nonconstant map (`Nondegenerate.nonconstant`),
  but **not conversely**: the identity of `ℝ` under a Dirac law is a
  nonconstant generator with a degenerate law (`nonconstant_but_degenerate`);
  the jitter generator's `jitter_nontrivial` of the joint library is a
  statement of the first kind only;
* nondegeneracy can be read off one real statistic: if `s ∘ g` is
  nondegenerate then so is `g` (`Nondegenerate.of_comp`), and a real random
  variable with a Gaussian law of nonzero variance is nondegenerate
  (`nondegenerate_of_hasGaussianLaw`), since that law has no atoms;
* the image of the support of the input law under a continuous generator lies
  in the support of the output law (`image_support_subset`), so a continuous
  generator whose input law has full support covers its whole range
  (`range_subset_support_map`).

Nothing here concerns the realism of the generated worlds.
-/

namespace SpatialStatistics.Randomization

open MeasureTheory ProbabilityTheory Set

variable {Ω W : Type*} [MeasurableSpace Ω]

/-- Two samples give different worlds. -/
def Nonconstant (g : Ω → W) : Prop := ∃ a b, g a ≠ g b

/-- No single world is produced almost surely. -/
def Nondegenerate (μ : Measure Ω) (g : Ω → W) : Prop := ∀ w, ¬ ∀ᵐ ω ∂μ, g ω = w

/-- **A nondegenerate law forces a nonconstant generator.** -/
theorem Nondegenerate.nonconstant {μ : Measure Ω} [NeZero μ] {g : Ω → W}
    (h : Nondegenerate μ g) : Nonconstant g := by
  by_contra hc
  simp only [Nonconstant, not_exists, not_not] at hc
  obtain ⟨a⟩ : Nonempty Ω := by
    by_contra he
    rw [not_nonempty_iff] at he
    exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
  exact h (g a) (Filter.Eventually.of_forall fun ω => hc ω a)

/-- **A nonconstant generator can have a degenerate law**: the identity of `ℝ`
under the Dirac measure at `0`. -/
theorem nonconstant_but_degenerate :
    Nonconstant (id : ℝ → ℝ) ∧ ¬ Nondegenerate (Measure.dirac (0 : ℝ)) (id : ℝ → ℝ) := by
  refine ⟨⟨0, 1, by norm_num⟩, fun h => h 0 ?_⟩
  exact (ae_dirac_iff (p := fun ω : ℝ => id ω = 0) (measurableSet_singleton (0 : ℝ))).mpr rfl

/-- **Nondegeneracy can be read off a statistic.** -/
theorem Nondegenerate.of_comp {V : Type*} {μ : Measure Ω} {g : Ω → W} {s : W → V}
    (h : Nondegenerate μ (s ∘ g)) : Nondegenerate μ g := fun w hw =>
  h (s w) (hw.mono fun ω hω => by simp [hω])

/-- **A Gaussian real variable of nonzero variance is nondegenerate.** -/
theorem nondegenerate_of_hasGaussianLaw {μ : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (hv : Var[X; μ] ≠ 0) : Nondegenerate μ X := by
  intro c hc
  have hP := hX.isProbabilityMeasure
  have hmap := hX.map_eq_gaussianReal
  have hv' : Var[X; μ].toNNReal ≠ 0 := by
    have := variance_nonneg X μ
    intro h0
    apply hv
    rw [Real.toNNReal_eq_zero] at h0
    linarith
  have hconst : μ.map X = Measure.dirac c := by
    rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul]
  have h1 : gaussianReal (∫ x, X x ∂μ) Var[X; μ].toNNReal {c} = 0 :=
    gaussianReal_absolutelyContinuous _ hv' (Real.volume_singleton)
  rw [← hmap, hconst, Measure.dirac_apply_of_mem (mem_singleton c)] at h1
  exact one_ne_zero h1

variable [MeasurableSpace W]

/-- **A nondegenerate measurable generator has a non-Dirac law.** -/
theorem map_ne_dirac {μ : Measure Ω} {g : Ω → W} (hg : Measurable g) (h : Nondegenerate μ g)
    (w : W) [MeasurableSingletonClass W] : μ.map g ≠ Measure.dirac w := by
  intro he
  apply h w
  have : μ.map g {w}ᶜ = 0 := by
    rw [he, Measure.dirac_apply' _ (measurableSet_singleton w).compl]
    simp
  rw [Measure.map_apply hg (measurableSet_singleton w).compl] at this
  rw [ae_iff]
  convert this using 2
  ext a; simp

/-- For a probability measure, a measurable generator, and measurable
singletons: **nondegenerate exactly when the law is not Dirac.** -/
theorem nondegenerate_iff_map_ne_dirac {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → W}
    (hg : Measurable g) [MeasurableSingletonClass W] :
    Nondegenerate μ g ↔ ∀ w, μ.map g ≠ Measure.dirac w := by
  refine ⟨fun h w => map_ne_dirac hg h w, fun h w hw => h w ?_⟩
  rw [Measure.map_congr hw, Measure.map_const, measure_univ, one_smul]

/-! ## Support -/

variable [TopologicalSpace Ω] [TopologicalSpace W]

/-- **A continuous generator maps the input support into the output
support.** -/
theorem image_support_subset {μ : Measure Ω} {g : Ω → W} (hg : Continuous g)
    (hgm : AEMeasurable g μ) : g '' μ.support ⊆ (μ.map g).support := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  exact lt_of_lt_of_le (hx _ (hg.continuousAt.preimage_mem_nhds hU)) (Measure.le_map_apply hgm U)

/-- **Coverage**: a continuous generator whose input law charges every open set
has every generated world in the support of its law. -/
theorem range_subset_support_map {μ : Measure Ω} [μ.IsOpenPosMeasure] {g : Ω → W}
    (hg : Continuous g) (hgm : AEMeasurable g μ) : range g ⊆ (μ.map g).support := by
  rw [← image_univ, ← Measure.support_eq_univ (μ := μ)]
  exact image_support_subset hg hgm

end SpatialStatistics.Randomization
