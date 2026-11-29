import Mathlib

/-!
# What finitely many observations determine

Observing an unknown function `f : S → ℝ` at finitely many locations does not
determine it anywhere else, unless further assumptions are made.

* `not_identifiable`: any function can be changed at an unobserved point
  without changing the observations.
* `not_identifiable_continuous`: on a metric space, continuity does not help:
  adding a bump `max(0, r − dist(·, s₀))`, zero at every observation, keeps the
  function continuous (even Lipschitz, with constant one more) and changes it
  at `s₀`. So a Lipschitz assumption with an *unknown* constant does not
  identify `f` either.
* With a *known* Lipschitz constant `L` the possible values at `s` form
  exactly the interval `[maxᵢ (zᵢ − L dᵢ), minᵢ (zᵢ + L dᵢ)]`, `dᵢ = dist(s, sᵢ)`:
  every admissible `f` lies in it (`lipschitz_bounds`), and every value in it
  is attained by an admissible `f` when the data are `L`-consistent
  (`exists_lipschitz_extension`, by the McShane envelopes
  `upperEnv`, `lowerEnv`, which are `L`-Lipschitz and interpolate).
* The interval has width at most `2 L minᵢ dᵢ` (`envelope_width_le`): the
  sampling density controls the uncertainty, and the fill distance `h`
  (every point of the region within `h` of an observation) bounds the
  worst-case error of the midpoint estimate by `L h`.
-/

namespace SpatialStatistics

open Finset

variable {ι S : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **Finitely many observations do not determine a function.** -/
theorem not_identifiable [DecidableEq S] (loc : ι → S) (f : S → ℝ) {s₀ : S} (hs₀ : ∀ i, loc i ≠ s₀) :
    ∃ g : S → ℝ, (∀ i, g (loc i) = f (loc i)) ∧ g s₀ ≠ f s₀ :=
  ⟨fun s => if s = s₀ then f s + 1 else f s, fun i => by simp [hs₀ i], by simp⟩

/-- **Continuity does not determine it either.** On a metric space, a
continuous `f` and an unobserved point `s₀`: some continuous `g` agrees with
`f` at every observation and differs at `s₀`. -/
theorem not_identifiable_continuous [Nonempty ι] [MetricSpace S] (loc : ι → S) {f : S → ℝ}
    (hf : Continuous f) {s₀ : S} (hs₀ : ∀ i, loc i ≠ s₀) :
    ∃ g : S → ℝ, Continuous g ∧ (∀ i, g (loc i) = f (loc i)) ∧ g s₀ ≠ f s₀ := by
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => dist (loc i) s₀) univ_nonempty
  set r := dist (loc i₀) s₀
  have hr : 0 < r := dist_pos.mpr (hs₀ i₀)
  refine ⟨fun s => f s + max 0 (r - dist s s₀), hf.add (continuous_const.max
    (continuous_const.sub (continuous_id.dist continuous_const))), fun i => ?_, ?_⟩
  · have : r ≤ dist (loc i) s₀ := hi₀ i (mem_univ i)
    simp [max_eq_left (sub_nonpos.mpr this)]
  · simp [hr.ne', max_eq_right hr.le]

variable [PseudoMetricSpace S]

/-- The McShane upper envelope `minᵢ (zᵢ + L dist(s, sᵢ))`. -/
noncomputable def upperEnv [Nonempty ι] (loc : ι → S) (z : ι → ℝ) (L : ℝ) (s : S) : ℝ :=
  univ.inf' univ_nonempty fun i => z i + L * dist s (loc i)

/-- The lower envelope `maxᵢ (zᵢ − L dist(s, sᵢ))`. -/
noncomputable def lowerEnv [Nonempty ι] (loc : ι → S) (z : ι → ℝ) (L : ℝ) (s : S) : ℝ :=
  univ.sup' univ_nonempty fun i => z i - L * dist s (loc i)

/-- **Every admissible function lies between the envelopes.** -/
theorem lipschitz_bounds [Nonempty ι] {loc : ι → S} {f : S → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (s : S) :
    lowerEnv loc (f ∘ loc) L s ≤ f s ∧ f s ≤ upperEnv loc (f ∘ loc) L s := by
  constructor
  · refine sup'_le _ _ fun i _ => ?_
    have := hf s (loc i); rw [abs_le] at this
    simp only [Function.comp]; linarith [this.1]
  · refine le_inf' _ _ fun i _ => ?_
    have := hf s (loc i); rw [abs_le] at this
    simp only [Function.comp]; linarith [this.2]

theorem upperEnv_lipschitz [Nonempty ι] (loc : ι → S) (z : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (x y : S) :
    upperEnv loc z L x ≤ upperEnv loc z L y + L * dist x y := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => z i + L * dist y (loc i)
  have h1 : upperEnv loc z L x ≤ z i + L * dist x (loc i) := inf'_le _ (mem_univ i)
  have h2 : dist x (loc i) ≤ dist x y + dist y (loc i) := dist_triangle _ _ _
  have hy : upperEnv loc z L y = z i + L * dist y (loc i) := hi
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

theorem lowerEnv_lipschitz [Nonempty ι] (loc : ι → S) (z : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (x y : S) :
    lowerEnv loc z L y ≤ lowerEnv loc z L x + L * dist x y := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => z i - L * dist y (loc i)
  have h1 : z i - L * dist x (loc i) ≤ lowerEnv loc z L x := le_sup' (fun i => z i - L * dist x (loc i)) (mem_univ i)
  have h2 : dist x (loc i) ≤ dist x y + dist y (loc i) := dist_triangle _ _ _
  have hy : lowerEnv loc z L y = z i - L * dist y (loc i) := hi
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

/-- The envelopes interpolate `L`-consistent data. -/
theorem envelopes_at [Nonempty ι] {loc : ι → S} {z : ι → ℝ} {L : ℝ}
    (hz : ∀ i j, |z i - z j| ≤ L * dist (loc i) (loc j)) (j : ι) :
    upperEnv loc z L (loc j) = z j ∧ lowerEnv loc z L (loc j) = z j := by
  constructor
  · apply le_antisymm
    · have := inf'_le (fun i => z i + L * dist (loc j) (loc i)) (mem_univ j)
      simp only [dist_self, mul_zero, add_zero] at this
      exact this
    · refine le_inf' _ _ fun i _ => ?_
      have := hz j i; rw [abs_le] at this; linarith [this.2]
  · apply le_antisymm
    · refine sup'_le _ _ fun i _ => ?_
      have := hz i j; rw [abs_le, dist_comm] at this; linarith [this.1]
    · have := le_sup' (fun i => z i - L * dist (loc j) (loc i)) (mem_univ j)
      simp only [dist_self, mul_zero, sub_zero] at this
      exact this

/-- **Every value between the envelopes is possible**: for `L`-consistent data
and `v ∈ [lowerEnv s, upperEnv s]` some `L`-Lipschitz function interpolates
the data and takes the value `v` at `s`. -/
theorem exists_lipschitz_extension [Nonempty ι] {loc : ι → S} {z : ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i j, |z i - z j| ≤ L * dist (loc i) (loc j)) {s : S} {v : ℝ}
    (hv : lowerEnv loc z L s ≤ v ∧ v ≤ upperEnv loc z L s) :
    ∃ f : S → ℝ, (∀ x y, |f x - f y| ≤ L * dist x y) ∧ (∀ i, f (loc i) = z i) ∧ f s = v := by
  set U := upperEnv loc z L s
  set D := lowerEnv loc z L s
  by_cases hUD : U = D
  · refine ⟨upperEnv loc z L, fun x y => ?_, fun i => (envelopes_at hz i).1, ?_⟩
    · rw [abs_le]; constructor
      · have := upperEnv_lipschitz loc z hL y x; rw [dist_comm] at this; linarith
      · have := upperEnv_lipschitz loc z hL x y; linarith
    · linarith [hv.1, hv.2]
  · -- a convex combination of the two envelopes
    have hDU : D ≤ U := hv.1.trans hv.2
    have hlt : D < U := lt_of_le_of_ne hDU (Ne.symm hUD)
    set t := (v - D) / (U - D)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hv.1]) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hv.2])
    refine ⟨fun x => t * upperEnv loc z L x + (1 - t) * lowerEnv loc z L x, fun x y => ?_,
      fun i => ?_, ?_⟩
    · rw [abs_le]
      have a1 := upperEnv_lipschitz loc z hL x y
      have a2 := upperEnv_lipschitz loc z hL y x
      have b1 := lowerEnv_lipschitz loc z hL x y
      have b2 := lowerEnv_lipschitz loc z hL y x
      rw [dist_comm] at a2 b2
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 ht0, mul_le_mul_of_nonneg_left a2 ht0,
        mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr ht1)]
    · show t * upperEnv loc z L (loc i) + (1 - t) * lowerEnv loc z L (loc i) = z i
      rw [(envelopes_at hz i).1, (envelopes_at hz i).2]; ring
    · show t * U + (1 - t) * D = v
      simp only [t]; field_simp; ring

/-- **The uncertainty is controlled by the distance to the data**: the
envelopes at `s` are at most `2 L dist(s, sⱼ)` apart, for every `j`. -/
theorem envelope_width_le [Nonempty ι] (loc : ι → S) (z : ι → ℝ) (L : ℝ) (s : S) (j : ι) :
    upperEnv loc z L s - lowerEnv loc z L s ≤ 2 * L * dist s (loc j) := by
  have h1 : upperEnv loc z L s ≤ z j + L * dist s (loc j) := inf'_le _ (mem_univ j)
  have h2 : z j - L * dist s (loc j) ≤ lowerEnv loc z L s :=
    le_sup' (fun i => z i - L * dist s (loc i)) (mem_univ j)
  linarith

/-- **Fill distance**: if every point of a region `A` is within `h` of an
observation, then for every admissible `f` the midpoint of the envelopes
estimates `f` within `L h` on `A`. -/
theorem midpoint_error_le [Nonempty ι] {loc : ι → S} {f : S → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) {A : Set S} {h : ℝ}
    (hfill : ∀ s ∈ A, ∃ i, dist s (loc i) ≤ h) (hL : 0 ≤ L) {s : S} (hs : s ∈ A) :
    |(upperEnv loc (f ∘ loc) L s + lowerEnv loc (f ∘ loc) L s) / 2 - f s| ≤ L * h := by
  obtain ⟨j, hj⟩ := hfill s hs
  have hb := lipschitz_bounds (loc := loc) hf s
  have hw := envelope_width_le loc (f ∘ loc) L s j
  have : 2 * L * dist s (loc j) ≤ 2 * L * h := by nlinarith
  rw [abs_le]; constructor <;> linarith [hb.1, hb.2]

end SpatialStatistics
