import LeanSpatialStatistics.Centre.Mean

/-!
# k-means: Lloyd's iteration

Points are divided among `k` centres so that the sum of squared distances to the centres is small
(`inertia`). A round gives every point to a nearest centre and moves every centre to the mean of its
points.

* `inertia_assign_le`: giving points to nearest centres does not make the sum larger, and no other
  division does better for the same centres.
* `inertia_recentre_le`: moving to the means does not either, and no other centres do better for the
  same division.
* `inertia_lloyd_le`: so a round never makes it larger.
* `exists_inertia_stable`: **after finitely many rounds the sum stays the same for ever**, since there
  are only finitely many divisions.
* `kmeans_local`: it may stay above the smallest possible value: the answer depends on the start.

A centre without points stays where it is.
-/

namespace SpatialStatistics

open Finset

variable {ι κ : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of squared distances from the points to the centres they are given to. -/
noncomputable def inertia (p : ι → E) (a : ι → κ) (c : κ → E) : ℝ := ∑ i, ‖p i - c (a i)‖ ^ 2

/-- Every point is given to a nearest centre. -/
def IsNearestCentre (p : ι → E) (a : ι → κ) (c : κ → E) : Prop := ∀ i k, ‖p i - c (a i)‖ ≤ ‖p i - c k‖

/-- Every centre moves to the mean of its points, if it has any. -/
noncomputable def recentre [DecidableEq κ] (p : ι → E) (a : ι → κ) (c : κ → E) (k : κ) : E :=
  if (univ.filter fun i => a i = k).Nonempty then
    meanCentre (univ.filter fun i => a i = k) (fun _ => 1) p
  else c k

omit [Fintype ι] [InnerProductSpace ℝ E] in
theorem exists_isNearestCentre [Finite κ] [Nonempty κ] (p : ι → E) (c : κ → E) :
    ∃ a : ι → κ, IsNearestCentre p a c := by
  choose a ha using fun i => Finite.exists_min fun k => ‖p i - c k‖
  exact ⟨a, ha⟩

omit [InnerProductSpace ℝ E] in
/-- **For given centres, no division is better than the one by nearest centres.** -/
theorem inertia_assign_le {p : ι → E} {a : ι → κ} {c : κ → E} (h : IsNearestCentre p a c) (b : ι → κ) :
    inertia p a c ≤ inertia p b c :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i (b i)) 2

omit [InnerProductSpace ℝ E] in
theorem inertia_eq_sum [Fintype κ] [DecidableEq κ] (p : ι → E) (a : ι → κ) (c : κ → E) :
    inertia p a c = ∑ k, ∑ i ∈ univ.filter (fun i => a i = k), ‖p i - c k‖ ^ 2 := by
  rw [inertia, ← sum_fiberwise univ a]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- **For a given division, no centres are better than the means.** -/
theorem inertia_recentre_le [Fintype κ] [DecidableEq κ] (p : ι → E) (a : ι → κ) (c d : κ → E) :
    inertia p a (recentre p a c) ≤ inertia p a d := by
  rw [inertia_eq_sum, inertia_eq_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases h : (univ.filter fun i => a i = k).Nonempty
  · have h0 : 0 < ∑ _i ∈ univ.filter (fun i => a i = k), (1 : ℝ) := by
      rw [sum_const, nsmul_one]; exact_mod_cast h.card_pos
    simpa [recentre, h] using meanCentre_le (p := p) h0 (d k)
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

/-- **A round never makes the sum larger.** -/
theorem inertia_lloyd_le [Fintype κ] [DecidableEq κ] {p : ι → E} {a b : ι → κ} {c : κ → E}
    (hb : IsNearestCentre p b (recentre p a c)) :
    inertia p b (recentre p b (recentre p a c)) ≤ inertia p a (recentre p a c) :=
  (inertia_recentre_le p b _ (recentre p a c)).trans (inertia_assign_le hb a)

/-- **After finitely many rounds the sum stays the same for ever.** `a n` is the division of round `n` and
`c n` are the centres it is made with. -/
theorem exists_inertia_stable [Fintype κ] [DecidableEq κ] {p : ι → E} {a : ℕ → ι → κ} {c : ℕ → κ → E}
    (ha : ∀ n, IsNearestCentre p (a n) (c n)) (hc : ∀ n, c (n + 1) = recentre p (a n) (c n)) :
    ∃ N, ∀ n ≥ N, inertia p (a n) (c (n + 1)) = inertia p (a N) (c (N + 1)) := by
  classical
  set f : ℕ → ℝ := fun n => inertia p (a n) (c (n + 1)) with hf
  have hanti : Antitone f := antitone_nat_of_succ_le fun n => by
    have h1 := ha (n + 1)
    simp only [hf]
    rw [hc (n + 1)]
    rw [hc n] at h1 ⊢
    exact inertia_lloyd_le h1
  -- the sum after moving the centres depends on the division alone
  have hdep : ∀ m n, a m = a n → f m = f n := fun m n h => by
    simp only [hf]
    rw [hc m, hc n, h]
    exact le_antisymm (inertia_recentre_le _ _ _ _) (inertia_recentre_le _ _ _ _)
  have hfin : (Set.range f).Finite := by
    refine (Set.finite_range fun b : ι → κ => if h : ∃ n, a n = b then f h.choose else 0).subset ?_
    rintro _ ⟨n, rfl⟩
    have h : ∃ m, a m = a n := ⟨n, rfl⟩
    exact ⟨a n, by simp only [h, dite_true]; exact hdep _ _ h.choose_spec⟩
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hfin.exists_minimal (Set.range_nonempty f)
  exact ⟨N, fun n hn => le_antisymm (hanti hn) (hN ⟨n, rfl⟩ (hanti hn))⟩

/-- **The answer depends on the start.** Four corners of a rectangle, two centres: divided into the two
long sides, points are at nearest centres and centres at the means, but the sum is four times that of
the two short sides. -/
theorem kmeans_local : ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (a b : Fin 4 → Fin 2)
    (c d : Fin 2 → EuclideanSpace ℝ (Fin 2)),
    IsNearestCentre p a c ∧ recentre p a c = c ∧ IsNearestCentre p b d ∧ recentre p b d = d ∧
      inertia p a c = 4 * inertia p b d := by
  have hf0 : ∀ a : Fin 4 → Fin 2, ∀ k, a = ![0, 0, 1, 1] →
      univ.filter (fun i => a i = k) = if k = 0 then {0, 1} else {2, 3} := by
    rintro a k rfl; fin_cases k <;> decide
  have hf1 : ∀ a : Fin 4 → Fin 2, ∀ k, a = ![0, 1, 0, 1] →
      univ.filter (fun i => a i = k) = if k = 0 then {0, 2} else {1, 3} := by
    rintro a k rfl; fin_cases k <;> decide
  refine ⟨![!₂[-2, -1], !₂[2, -1], !₂[-2, 1], !₂[2, 1]], ![0, 0, 1, 1], ![0, 1, 0, 1],
    ![!₂[0, -1], !₂[0, 1]], ![!₂[-2, 0], !₂[2, 0]], ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num <;>
      exact Real.le_sqrt_of_sq_le (by norm_num)
  · funext k
    rw [recentre, hf0 _ _ rfl]
    ext j
    fin_cases k <;> fin_cases j <;> simp [meanCentre] <;> norm_num
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num
  · funext k
    rw [recentre, hf1 _ _ rfl]
    ext j
    fin_cases k <;> fin_cases j <;> simp [meanCentre] <;> norm_num
  · simp [inertia, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num

end SpatialStatistics
