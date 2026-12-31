import Mathlib

/-!
# Density-based clusters (DBSCAN)

A point with at least `m` points near it, itself included, is a core point. A cluster starts from a core
point and grows: whatever is near a core point of the cluster joins it. Nearness is any reflexive and
symmetric relation, such as "at most `ε` apart".

* `linked_equivalence`: being linked by a chain of near core points is an equivalence, so **the core
  points fall into groups in one way only**.
* `cluster_eq_of_linked`, `disjoint_core_of_not_linked`: linked core points have the same cluster, and
  clusters of core points that are not linked have no core point in common.
* `cluster_subset_of_closed`, `cluster_closed`: **the cluster is the smallest set that contains the core
  point and has finished growing**, so it does not matter in which order a program lets it grow.
* `border_in_two_clusters`: a point that is not a core point may belong to two clusters. Programs give
  it to the one they find first, so there the order of the input decides.
-/

namespace SpatialStatistics

open Finset

variable {ι : Type*} [Fintype ι] (near : ι → ι → Prop) [DecidableRel near] (m : ℕ)

/-- At least `m` points are near. -/
def IsCore (i : ι) : Prop := m ≤ #{j | near i j}

instance : DecidablePred (IsCore near m) := fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- One link of a chain: two core points near each other. -/
def Link (i j : ι) : Prop := IsCore near m i ∧ IsCore near m j ∧ near i j

/-- Linked by a chain of near core points. -/
def Linked : ι → ι → Prop := Relation.ReflTransGen (Link near m)

/-- The cluster of `i`: all that is near a core point linked to `i`. -/
def cluster (i : ι) : Set ι := {j | ∃ k, IsCore near m k ∧ Linked near m i k ∧ near k j}

/-- A set has finished growing. -/
def Closed (A : Set ι) : Prop := ∀ k ∈ A, IsCore near m k → ∀ j, near k j → j ∈ A

variable {near m}

/-- **The core points fall into groups in one way only.** -/
theorem linked_equivalence (hs : ∀ i j, near i j → near j i) : Equivalence (Linked near m) :=
  ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, hs _ _ h.2.2⟩, fun h h' => h.trans h'⟩

theorem mem_cluster_self (hr : ∀ i, near i i) {i : ι} (hi : IsCore near m i) : i ∈ cluster near m i :=
  ⟨i, hi, .refl, hr i⟩

/-- The core points of a cluster are the core points linked to its start. -/
theorem core_mem_cluster_iff (hr : ∀ i, near i i) {i j : ι} (hj : IsCore near m j) :
    j ∈ cluster near m i ↔ Linked near m i j :=
  ⟨fun ⟨_, hk, h, hn⟩ => h.tail ⟨hk, hj, hn⟩, fun h => ⟨j, hj, h, hr j⟩⟩

/-- **Linked core points have the same cluster.** -/
theorem cluster_eq_of_linked (hs : ∀ i j, near i j → near j i) {i j : ι} (h : Linked near m i j) :
    cluster near m i = cluster near m j :=
  Set.ext fun _ => ⟨fun ⟨k, hk, h', hn⟩ => ⟨k, hk, ((linked_equivalence hs).symm h).trans h', hn⟩,
    fun ⟨k, hk, h', hn⟩ => ⟨k, hk, h.trans h', hn⟩⟩

/-- **Clusters that are not linked have no core point in common.** -/
theorem disjoint_core_of_not_linked (hr : ∀ i, near i i) (hs : ∀ i j, near i j → near j i) {i j : ι}
    (h : ¬Linked near m i j) :
    Disjoint {k ∈ cluster near m i | IsCore near m k} {k ∈ cluster near m j | IsCore near m k} :=
  Set.disjoint_left.mpr fun _ ⟨h1, hk⟩ ⟨h2, _⟩ => h (((core_mem_cluster_iff hr hk).mp h1).trans
    ((linked_equivalence hs).symm ((core_mem_cluster_iff hr hk).mp h2)))

/-- A cluster has finished growing. -/
theorem cluster_closed (i : ι) : Closed near m (cluster near m i) :=
  fun k ⟨_, hl, h, hn⟩ hk _ hj => ⟨k, hk, h.tail ⟨hl, hk, hn⟩, hj⟩

/-- **It lies in every set that contains its start and has finished growing.** -/
theorem cluster_subset_of_closed {i : ι} {A : Set ι} (hi : i ∈ A) (hA : Closed near m A) :
    cluster near m i ⊆ A := by
  rintro j ⟨k, hk, h, hn⟩
  have : k ∈ A := by
    clear hk hn
    induction h with
    | refl => exact hi
    | tail _ h ih => exact hA _ ih h.1 _ h.2.2
  exact hA k this hk j hn

/-- **A point may belong to two clusters.** Seven places on a line, "near" is at most `2` apart, and a
core point needs four: the place `0` is near the core points `-2` and `2`, which are not linked. -/
theorem border_in_two_clusters :
    let x : Fin 7 → ℤ := ![-4, -3, -2, 0, 2, 3, 4]
    let near : Fin 7 → Fin 7 → Prop := fun i j => |x i - x j| ≤ 2
    IsCore near 4 2 ∧ IsCore near 4 4 ∧ ¬Linked near 4 2 4 ∧
      3 ∈ cluster near 4 2 ∧ 3 ∈ cluster near 4 4 := by
  intro x near
  have h2 : IsCore near 4 2 := by decide
  have h4 : IsCore near 4 4 := by decide
  have hl : ∀ j, Link near 4 2 j → j = 2 := by unfold Link; decide
  refine ⟨h2, h4, fun h => ?_, ⟨2, h2, .refl, by decide⟩, ⟨4, h4, .refl, by decide⟩⟩
  have : ∀ j, Linked near 4 2 j → j = 2 := fun j hj => by
    induction hj with
    | refl => rfl
    | tail _ h ih => subst ih; exact hl _ h
  exact absurd (this 4 h) (by decide)

end SpatialStatistics
