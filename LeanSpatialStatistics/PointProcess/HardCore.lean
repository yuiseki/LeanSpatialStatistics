import LeanSpatialStatistics.PointProcess.Basic

/-!
# A generator of hard-core point configurations

`PointProcess/Basic.lean` bounds how many points a configuration with
minimum separation `r` can have; this file constructs such configurations.

`thin r l` scans a list of candidate points (for instance the samples of
`uniformPoints`) and keeps a candidate when it is at distance at least `r`
from every point kept so far (sequential inhibition, as in random
sequential adsorption or Matérn-type thinning).

* **Soundness**: the kept points are pairwise at distance at least `r`
  (`pairwise_thin`), so they form a hard-core configuration (`minSep_thin`)
  and obey the packing bound (`card_mul_le_thin`).
* **Subset**: every kept point is a candidate (`thin_subset`), so a window
  containing the candidates contains the configuration.
* **Maximality**: every rejected candidate is within `r` of a kept point
  (`thin_maximal`): the kept points `r`-cover the candidates.
* These hold **for every sample**: applied to random candidates the
  generator is valid surely, not only almost surely (`thin_valid_every_sample`).

The law of the kept configuration (its intensity, pair correlation) is not
computed here, and the decision `r ≤ dist` is classical: for real
coordinates it is a mathematical construction, not an exact algorithm.
-/

namespace SpatialStatistics.PointProcess

open Classical in
/-- Sequential inhibition: keep a candidate if it is `r`-separated from the
points kept from the rest of the list. -/
noncomputable def thin {E : Type*} [PseudoMetricSpace E] (r : ℝ) : List E → List E
  | [] => []
  | x :: xs => if ∀ y ∈ thin r xs, r ≤ dist x y then x :: thin r xs else thin r xs

variable {E : Type*} [PseudoMetricSpace E] (r : ℝ)

theorem thin_sublist : ∀ l : List E, (thin r l).Sublist l
  | [] => by simp [thin]
  | x :: xs => by
    unfold thin
    split_ifs
    · exact (thin_sublist xs).cons_cons x
    · exact (thin_sublist xs).cons x

theorem thin_subset (l : List E) {x : E} (hx : x ∈ thin r l) : x ∈ l :=
  (thin_sublist r l).subset hx

/-- **Soundness**: kept points are pairwise `r`-separated. -/
theorem pairwise_thin : ∀ l : List E, (thin r l).Pairwise fun x y => r ≤ dist x y
  | [] => by simp [thin]
  | x :: xs => by
    unfold thin
    split_ifs with h
    · exact List.Pairwise.cons h (pairwise_thin xs)
    · exact pairwise_thin xs

/-- **Maximality**: a rejected candidate is within `r` of a kept point. -/
theorem thin_maximal : ∀ l : List E, ∀ x ∈ l, x ∈ thin r l ∨ ∃ y ∈ thin r l, dist x y < r
  | [], x, hx => by simp at hx
  | z :: zs, x, hx => by
    unfold thin
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases thin_maximal zs x hx with h1 | ⟨y, hy, hd⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hd⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · push Not at h
        obtain ⟨y, hy, hd⟩ := h
        exact Or.inr ⟨y, hy, hd⟩
      · exact thin_maximal zs x hx

omit [PseudoMetricSpace E] in
/-- A pairwise relation holds between any two distinct members. -/
theorem rel_of_pairwise {R : E → E → Prop} (hs : ∀ a b, R a b → R b a) {l : List E}
    (h : l.Pairwise R) {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons c cs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact h.1 b hb'
    · exact hs _ _ (h.1 a ha')
    · exact ih h.2 ha' hb'

/-- The kept points as a finite set form a hard-core configuration. -/
theorem minSep_thin [DecidableEq E] (l : List E) : MinSep r (thin r l).toFinset := by
  intro x hx y hy hxy
  rw [List.mem_toFinset] at hx hy
  exact rel_of_pairwise (fun a b h => by rw [dist_comm]; exact h) (pairwise_thin r l) hx hy hxy

/-- **Packing bound for the generated configuration.** -/
theorem card_mul_le_thin {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [DecidableEq F] (μ : MeasureTheory.Measure F) [μ.IsAddHaarMeasure] (r : ℝ) (l : List F)
    {W : Set F} (hW : ∀ x ∈ l, x ∈ W) :
    (thin r l).toFinset.card * μ (Metric.ball 0 (r / 2)) ≤ μ (Metric.thickening (r / 2) W) :=
  card_mul_le_of_minSep μ (minSep_thin r l) fun x hx =>
    hW x (thin_subset r l (List.mem_toFinset.mp hx))

/-- **Valid for every sample**: applied to any candidate configuration in `W`
(for instance a sample of `uniformPoints`), the kept points lie in `W` and are
`r`-separated. -/
theorem thin_valid_every_sample [DecidableEq E] {n : ℕ} (W : Set E) (ω : Fin n → E)
    (hω : ∀ i, ω i ∈ W) :
    (∀ x ∈ (thin r (List.ofFn ω)).toFinset, x ∈ W) ∧ MinSep r (thin r (List.ofFn ω)).toFinset := by
  refine ⟨fun x hx => ?_, minSep_thin r _⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (thin_subset r _ (List.mem_toFinset.mp hx))
  exact hω i

end SpatialStatistics.PointProcess
