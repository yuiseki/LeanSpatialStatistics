import Mathlib

/-!
# Constrained domain randomization: the general theory

A *world state* is an element of a type `W`; validity is membership in a set
`valid : Set W` given explicitly by the constraints one wants to keep (not a
claim about the real world). A *world transformation* is `T : P → W → W`,
indexed by parameters `p : P`, of which the *admissible* ones form `adm`.

* `PreservesValidity valid adm T`: admissible transformations map valid
  worlds to valid worlds. **Deterministic preservation** is its definition
  unfolded (`valid_of_preserves`).
* **Composition**: a finite sequence of validity-preserving steps preserves
  validity (`valid_foldr`), and so does the composition of two randomizers
  with admissible parameter pairs (`PreservesValidity.comp`).
* **Probabilistic preservation**: if admissible parameters have probability
  one, the randomized world is valid almost surely (`ae_valid`), and the law
  of the randomized world (the pushforward measure) gives the invalid worlds
  measure zero (`map_invalid_eq_zero`), also when the initial world is itself
  random and almost surely valid (`ae_valid_random`). Only measurability of
  the generator is needed, and only for the pushforward statement.
* **Validity and diversity are independent**: a generator can be valid with
  probability one and degenerate (a Dirac law, `valid_but_degenerate`), or
  diverse and invalid; and a valid generator need not cover the valid set: it
  can give probability zero to a nonempty open part of it
  (`valid_but_not_covering`). Nontriviality and coverage must be proved for
  each generator; `nontrivial_example` does it for a uniform translation.

Nothing here says anything about the realism of the generated worlds or about
transfer to the real world.
-/

namespace SpatialStatistics.Randomization

open MeasureTheory Set

variable {W P : Type*}

/-- Admissible parameters map valid worlds to valid worlds. -/
def PreservesValidity (valid : Set W) (adm : Set P) (T : P → W → W) : Prop :=
  ∀ p ∈ adm, ∀ w ∈ valid, T p w ∈ valid

/-- **Deterministic validity preservation.** -/
theorem valid_of_preserves {valid : Set W} {adm : Set P} {T : P → W → W}
    (h : PreservesValidity valid adm T) {p : P} (hp : p ∈ adm) {w : W} (hw : w ∈ valid) :
    T p w ∈ valid := h p hp w hw

/-- **Compositional preservation**: applying a list of admissible steps, each
from a validity-preserving family, keeps a valid world valid. -/
theorem valid_foldr {valid : Set W} {adm : Set P} {T : P → W → W}
    (h : PreservesValidity valid adm T) (ps : List P) (hps : ∀ p ∈ ps, p ∈ adm) {w : W}
    (hw : w ∈ valid) : ps.foldr T w ∈ valid := by
  induction ps with
  | nil => exact hw
  | cons p ps ih =>
    exact h p (hps p List.mem_cons_self) _ (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))

/-- Two validity-preserving randomizers compose, with admissible pairs. -/
theorem PreservesValidity.comp {Q : Type*} {valid : Set W} {adm : Set P} {adm' : Set Q}
    {T : P → W → W} {T' : Q → W → W} (h : PreservesValidity valid adm T)
    (h' : PreservesValidity valid adm' T') :
    PreservesValidity valid (adm ×ˢ adm') (fun pq w => T' pq.2 (T pq.1 w)) :=
  fun _ hpq _ hw => h' _ hpq.2 _ (h _ hpq.1 _ hw)

variable [MeasurableSpace P]

/-- **Probabilistic preservation**: with admissible parameters almost surely,
the randomized world is valid almost surely. -/
theorem ae_valid {valid : Set W} {adm : Set P} {T : P → W → W} (h : PreservesValidity valid adm T)
    (μ : Measure P) (hadm : ∀ᵐ p ∂μ, p ∈ adm) {w : W} (hw : w ∈ valid) :
    ∀ᵐ p ∂μ, T p w ∈ valid :=
  hadm.mono fun p hp => h p hp w hw

/-- **The law of the randomized world** gives the invalid worlds measure zero. -/
theorem map_invalid_eq_zero [MeasurableSpace W] {valid : Set W} (hvalid : MeasurableSet valid)
    {adm : Set P} {T : P → W → W} (h : PreservesValidity valid adm T) (μ : Measure P)
    (hadm : ∀ᵐ p ∂μ, p ∈ adm) {w : W} (hw : w ∈ valid) (hT : AEMeasurable (fun p => T p w) μ) :
    μ.map (fun p => T p w) validᶜ = 0 := by
  rw [Measure.map_apply_of_aemeasurable hT hvalid.compl]
  exact ae_iff.mp ((ae_valid h μ hadm hw).mono fun p hp => by simpa using hp)

omit [MeasurableSpace P] in
/-- **Random initial worlds**: if the initial world is almost surely valid and
the parameters almost surely admissible (jointly), the result is almost
surely valid. -/
theorem ae_valid_random {Ω : Type*} [MeasurableSpace Ω] {valid : Set W} {adm : Set P}
    {T : P → W → W} (h : PreservesValidity valid adm T) (ν : Measure Ω) (G : Ω → W) (R : Ω → P)
    (hG : ∀ᵐ ω ∂ν, G ω ∈ valid) (hR : ∀ᵐ ω ∂ν, R ω ∈ adm) :
    ∀ᵐ ω ∂ν, T (R ω) (G ω) ∈ valid := by
  filter_upwards [hG, hR] with ω h1 h2 using h _ h2 _ h1

/-! ## Validity, diversity and coverage are different properties -/

/-- **Valid but degenerate**: the constant generator at a valid world is valid
with probability one and produces a single world. -/
theorem valid_but_degenerate [MeasurableSpace W] [MeasurableSingletonClass W] {valid : Set W}
    (hvalid : MeasurableSet valid) {w : W} (hw : w ∈ valid) :
    (Measure.dirac w) validᶜ = 0 ∧ (Measure.dirac w) {w} = 1 := by
  refine ⟨?_, by simp⟩
  rw [Measure.dirac_apply' _ hvalid.compl]
  simp [hw]

/-- **Valid but not covering**: on `W = ℝ` with `valid = [0, 1]`, the uniform
law on `[1/2, 1]` is valid with probability one but gives `[0, 1/4]` (a part
of the valid set with positive length) probability zero. -/
theorem valid_but_not_covering :
    let μ := (volume.restrict (Icc (1 / 2 : ℝ) 1))
    μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧ μ (Icc (0 : ℝ) (1 / 4)) = 0 ∧ 0 < volume (Icc (0 : ℝ) (1 / 4)) := by
  refine ⟨?_, ?_, by simp⟩
  · rw [Measure.restrict_apply measurableSet_Icc.compl]
    have : (Icc (0 : ℝ) 1)ᶜ ∩ Icc (1 / 2) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, h3⟩; exact h1 ⟨by linarith, h3⟩
    rw [this, measure_empty]
  · rw [Measure.restrict_apply measurableSet_Icc]
    have : Icc (0 : ℝ) (1 / 4) ∩ Icc (1 / 2) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨⟨_, h2⟩, h3, _⟩; linarith
    rw [this, measure_empty]

/-- **Nontriviality for a concrete generator**: translating the world `0 ∈ ℝ`
by a parameter uniform on `[0, 1]` gives probability `1/2` to each of the
disjoint sets `[0, 1/2)` and `[1/2, 1]`: the generated law is not a single
world. -/
theorem nontrivial_example :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).map (fun p : ℝ => p + 0)
    μ (Ico 0 (1 / 2)) = 1 / 2 ∧ μ (Icc (1 / 2) 1) = 1 / 2 := by
  simp only [add_zero, Measure.map_id']
  have half : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]; simp
  constructor
  · rw [Measure.restrict_apply measurableSet_Ico]
    have : Ico (0 : ℝ) (1 / 2) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext x; simp only [mem_inter_iff, mem_Ico, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, h.1, by linarith [h.2]⟩
    rw [this, Real.volume_Ico, sub_zero, half]
  · rw [Measure.restrict_apply measurableSet_Icc]
    have : Icc (1 / 2 : ℝ) 1 ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext x; simp only [mem_inter_iff, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by linarith [h.1], h.2⟩
    rw [this, Real.volume_Icc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half]

end SpatialStatistics.Randomization
