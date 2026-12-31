import Mathlib

/-!
# The mean of directions

Directions cannot be averaged as numbers: the mean of 350° and 10° is 0°, not 180°. The mean direction
is that of the sum of the unit vectors, and the length of this sum tells how well they agree.

* `sum_cos_sub_le`, `sum_cos_sub_meanDirection`: **the mean direction agrees best with all of them**:
  it has the largest sum of cosines of the differences, `resultant`.
* `sum_cos_sub_opposite`: the opposite direction agrees worst. The two-argument arctangent already knows
  the quadrant, so a program must not add half a turn to it.
* `circularVariance_mem`: the circular variance lies between zero and one;
  `circularVariance_eq_zero_iff`: it is zero exactly when all directions are the same.
* `resultant_add_const`: turning everything turns the mean and leaves the variance.
-/

namespace SpatialStatistics

open Finset Real

variable {ι : Type*} (s : Finset ι) (θ : ι → ℝ)

/-- The sum of the unit vectors. -/
noncomputable def resultantVec : ℂ := ⟨∑ i ∈ s, cos (θ i), ∑ i ∈ s, sin (θ i)⟩

/-- Its length. -/
noncomputable def resultant : ℝ := ‖resultantVec s θ‖

/-- Its direction. -/
noncomputable def meanDirection : ℝ := (resultantVec s θ).arg

/-- One minus the mean length. -/
noncomputable def circularVariance : ℝ := 1 - resultant s θ / #s

theorem sum_cos_sub (α : ℝ) :
    ∑ i ∈ s, cos (θ i - α) = (∑ i ∈ s, cos (θ i)) * cos α + (∑ i ∈ s, sin (θ i)) * sin α := by
  simp only [cos_sub, sum_add_distrib, sum_mul]

theorem resultant_sq :
    resultant s θ ^ 2 = (∑ i ∈ s, cos (θ i)) ^ 2 + (∑ i ∈ s, sin (θ i)) ^ 2 := by
  rw [resultant, Complex.sq_norm, Complex.normSq_apply, resultantVec]; ring

/-- **The mean direction agrees with the directions by the length of their sum.** -/
theorem sum_cos_sub_meanDirection : ∑ i ∈ s, cos (θ i - meanDirection s θ) = resultant s θ := by
  have h1 := Complex.norm_mul_cos_arg (resultantVec s θ)
  have h2 := Complex.norm_mul_sin_arg (resultantVec s θ)
  change resultant s θ * cos (meanDirection s θ) = ∑ i ∈ s, cos (θ i) at h1
  change resultant s θ * sin (meanDirection s θ) = ∑ i ∈ s, sin (θ i) at h2
  rw [sum_cos_sub, ← h1, ← h2]
  linear_combination resultant s θ * sin_sq_add_cos_sq (meanDirection s θ)

/-- **No direction agrees better.** -/
theorem sum_cos_sub_le (α : ℝ) : ∑ i ∈ s, cos (θ i - α) ≤ resultant s θ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [resultant_sq, sum_cos_sub]
  nlinarith [sq_nonneg ((∑ i ∈ s, cos (θ i)) * sin α - (∑ i ∈ s, sin (θ i)) * cos α),
    sin_sq_add_cos_sq α]

/-- **The opposite direction agrees worst.** -/
theorem sum_cos_sub_opposite (α : ℝ) :
    ∑ i ∈ s, cos (θ i - (meanDirection s θ + π)) ≤ ∑ i ∈ s, cos (θ i - α) := by
  have e : ∀ β, ∑ i ∈ s, cos (θ i - (β + π)) = -∑ i ∈ s, cos (θ i - β) := fun β => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [← sub_sub, cos_sub_pi]
  have h := sum_cos_sub_le s θ (α + π)
  rw [e] at h
  rw [e, sum_cos_sub_meanDirection]
  linarith

theorem resultant_le_card : resultant s θ ≤ #s := by
  rw [← sum_cos_sub_meanDirection]
  calc ∑ i ∈ s, cos (θ i - meanDirection s θ) ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => cos_le_one _
    _ = #s := by simp

/-- **The circular variance lies between zero and one.** -/
theorem circularVariance_mem : circularVariance s θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (div_le_one_of_le₀ (resultant_le_card s θ) (Nat.cast_nonneg _)),
    sub_le_self _ (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))⟩

/-- **It is zero exactly when all directions are the same.** -/
theorem circularVariance_eq_zero_iff (hs : s.Nonempty) :
    circularVariance s θ = 0 ↔ ∀ i ∈ s, (θ i : Real.Angle) = meanDirection s θ := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h1 : circularVariance s θ = 0 ↔ ∑ i ∈ s, cos (θ i - meanDirection s θ) = ∑ _i ∈ s, (1 : ℝ) := by
    rw [sum_cos_sub_meanDirection, circularVariance, sub_eq_zero, eq_comm, div_eq_one_iff_eq hc.ne']
    simp
  rw [h1, sum_eq_sum_iff_of_le fun i _ => cos_le_one _]
  refine forall₂_congr fun i _ => ?_
  rw [cos_eq_one_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, by linarith⟩, fun ⟨n, hn⟩ => ⟨n, by linarith⟩⟩

/-- **Turning everything leaves the length of the sum.** -/
theorem resultant_add_const (β : ℝ) : resultant s (fun i => θ i + β) = resultant s θ := by
  have h1 := sum_cos_sub_le s θ (meanDirection s (fun i => θ i + β) - β)
  have h2 := sum_cos_sub_le s (fun i => θ i + β) (meanDirection s θ + β)
  have h3 := sum_cos_sub_meanDirection s (fun i => θ i + β)
  have h4 := sum_cos_sub_meanDirection s θ
  simp only [add_sub_add_right_eq_sub] at h2
  have e : ∀ i, θ i - (meanDirection s (fun i => θ i + β) - β) =
      θ i + β - meanDirection s (fun i => θ i + β) := fun i => by ring
  simp only [e] at h1
  exact le_antisymm (by linarith) (by linarith)

end SpatialStatistics
