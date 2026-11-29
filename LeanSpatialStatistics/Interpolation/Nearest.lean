import Mathlib

/-!
# Nearest-neighbour interpolation

On a (pseudo)metric space with finitely many, at least one, observation
locations, a nearest observation exists (`exists_nearest`). Several may be
equally near: `nearest` makes one choice, and every theorem below holds for
any nearest index (`IsNearest`), not only for the choice.

* `voronoiCell`: the closed metric Voronoi cell of an observation; `s` is in
  the cell of `i` exactly when `i` is nearest to `s` (`mem_voronoiCell_iff`),
  and the cells cover the space (`mem_voronoiCell_nearest`). The planar
  Voronoi diagrams of LeanComputationalGeometry are the special case of the
  Euclidean plane; this library does not depend on them.
* `nnInterp_at`: at an observation location the interpolant returns the
  observed value, provided repeated locations carry equal values.
* `abs_nnInterp_sub_le`: for an `L`-Lipschitz true function the error at `s`
  is at most `L` times the distance to the nearest observation, hence at most
  `L h` when every point is within `h` of an observation (the fill distance,
  `Sampling/Identifiability.lean`).
-/

namespace SpatialStatistics

variable {ι S : Type*} [Fintype ι] [PseudoMetricSpace S]

/-- `i` is a nearest observation to `s`. -/
def IsNearest (loc : ι → S) (s : S) (i : ι) : Prop := ∀ j, dist s (loc i) ≤ dist s (loc j)

theorem exists_nearest [Nonempty ι] (loc : ι → S) (s : S) : ∃ i, IsNearest loc s i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => dist s (loc j))
    Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- A chosen nearest observation. -/
noncomputable def nearest [Nonempty ι] (loc : ι → S) (s : S) : ι := (exists_nearest loc s).choose

theorem nearest_isNearest [Nonempty ι] (loc : ι → S) (s : S) : IsNearest loc s (nearest loc s) :=
  (exists_nearest loc s).choose_spec

/-- Nearest-neighbour interpolation. -/
noncomputable def nnInterp [Nonempty ι] (loc : ι → S) (z : ι → ℝ) (s : S) : ℝ := z (nearest loc s)

/-- The (closed) Voronoi cell of observation `i`. -/
def voronoiCell (loc : ι → S) (i : ι) : Set S := {s | IsNearest loc s i}

omit [Fintype ι] in
theorem mem_voronoiCell_iff (loc : ι → S) (s : S) (i : ι) :
    s ∈ voronoiCell loc i ↔ IsNearest loc s i := Iff.rfl

theorem mem_voronoiCell_nearest [Nonempty ι] (loc : ι → S) (s : S) :
    s ∈ voronoiCell loc (nearest loc s) := nearest_isNearest loc s

/-- **Reproduction at observation locations** (in a metric space, with equal
values at repeated locations). -/
theorem nnInterp_at {S : Type*} [MetricSpace S] [Nonempty ι] {loc : ι → S} {z : ι → ℝ}
    (hz : ∀ i j, loc i = loc j → z i = z j) (i : ι) : nnInterp loc z (loc i) = z i := by
  have h := nearest_isNearest loc (loc i) i
  rw [dist_self] at h
  exact hz _ _ (dist_le_zero.mp h).symm

/-- **Error bound.** Any nearest observation is within the stated distance
and the interpolation error is at most `L` times it. -/
theorem abs_nnInterp_sub_le [Nonempty ι] {loc : ι → S} {f : S → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (s : S) {h : ℝ} (hs : ∃ i, dist s (loc i) ≤ h)
    (hL : 0 ≤ L) : |nnInterp loc (f ∘ loc) s - f s| ≤ L * h := by
  obtain ⟨i, hi⟩ := hs
  have hn := nearest_isNearest loc s i
  calc |nnInterp loc (f ∘ loc) s - f s| = |f (loc (nearest loc s)) - f s| := rfl
    _ ≤ L * dist (loc (nearest loc s)) s := hf _ _
    _ ≤ L * h := by
        apply mul_le_mul_of_nonneg_left _ hL
        rw [dist_comm]; exact hn.trans hi

end SpatialStatistics
