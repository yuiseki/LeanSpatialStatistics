import LeanSpatialStatistics.RandomField.Kernel

/-!
# Valid variograms: conditional negative definiteness

`IsCNDKernel γ`: `γ` is symmetric and `Σᵢⱼ aᵢ aⱼ γ(sᵢ, sⱼ) ≤ 0` whenever
`Σᵢ aᵢ = 0`. Semivariograms of random fields with square-integrable increments
are CND (`semivariogram_cnd`); here the analytic side:

* `IsPSDKernel.cnd`: a PSD kernel `C` gives the CND kernel
  `(C(s,s) + C(t,t))/2 − C(s,t)`.
* **The linear variogram** `|s − t|` is CND on `ℝ` (`isCNDKernel_abs`): it is
  the variogram form of `min` after a shift, and `min` is the measure of an
  intersection of intervals.
* It is **not a covariance** (`abs_not_psd`), and **no stationary covariance
  has it as variogram**: a stationary covariance has a bounded variogram,
  `C(0) − C(h) ≤ 2 C(0)` (`variogram_le_of_stationary`), while `|h|` is unbounded
  (`linear_variogram_not_stationary`). So conditional negative definiteness
  does not turn a variogram into a stationary covariance.

The exponential model with the Euclidean norm is in
`Variogram/Schoenberg.lean`. The spherical and Matérn models are not
formalized; their validity conditions are recorded in
`docs/COVERAGE.md` from the literature.
-/

namespace SpatialStatistics

open Finset MeasureTheory

variable {S : Type*}

/-- Conditionally negative definite kernels. -/
def IsCNDKernel (γ : S → S → ℝ) : Prop :=
  (∀ s t, γ s t = γ t s) ∧ ∀ (n : ℕ) (loc : Fin n → S) (a : Fin n → ℝ), ∑ i, a i = 0 →
    ∑ i, ∑ j, a i * a j * γ (loc i) (loc j) ≤ 0

/-- The variogram form `D(s,s) + D(t,t) − 2 D(s,t)` of a PSD kernel is CND,
on families where it agrees with `γ`. -/
theorem cnd_form {D : S → S → ℝ} (hD : IsPSDKernel D) {n : ℕ} (loc : Fin n → S) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * (D (loc i) (loc i) + D (loc j) (loc j) - 2 * D (loc i) (loc j)) ≤ 0 := by
  have h1 : ∑ i, ∑ j, a i * a j * D (loc i) (loc i) = 0 := by
    rw [Finset.sum_eq_zero]; intro i _
    rw [show ∑ j, a i * a j * D (loc i) (loc i) = a i * D (loc i) (loc i) * ∑ j, a j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, ha, mul_zero]
  have h2 : ∑ i, ∑ j, a i * a j * D (loc j) (loc j) = 0 := by
    rw [show ∑ i, ∑ j, a i * a j * D (loc j) (loc j) = (∑ i, a i) * ∑ j, a j * D (loc j) (loc j) by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring,
      ha, zero_mul]
  have h3 := hD.2 n loc a
  have e : ∑ i, ∑ j, a i * a j * (D (loc i) (loc i) + D (loc j) (loc j) - 2 * D (loc i) (loc j)) =
      ∑ i, ∑ j, a i * a j * D (loc i) (loc i) + ∑ i, ∑ j, a i * a j * D (loc j) (loc j) -
        2 * ∑ i, ∑ j, a i * a j * D (loc i) (loc j) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e, h1, h2]; linarith

/-- **PSD kernels give CND kernels.** -/
theorem IsPSDKernel.cnd {C : S → S → ℝ} (hC : IsPSDKernel C) :
    IsCNDKernel (fun s t => (C s s + C t t) / 2 - C s t) := by
  refine ⟨fun s t => by beta_reduce; rw [hC.1 s t]; ring, fun n loc a ha => ?_⟩
  have := cnd_form hC loc a ha
  have e : ∑ i, ∑ j, a i * a j * ((C (loc i) (loc i) + C (loc j) (loc j)) / 2 - C (loc i) (loc j)) =
      (∑ i, ∑ j, a i * a j * (C (loc i) (loc i) + C (loc j) (loc j) - 2 * C (loc i) (loc j))) / 2 := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by rw [sum_div]; exact sum_congr rfl fun j _ => by ring
  beta_reduce
  rw [e]; linarith

/-- **The linear variogram is CND on `ℝ`.** -/
theorem isCNDKernel_abs : IsCNDKernel (fun s t : ℝ => |s - t|) := by
  refine ⟨fun s t => abs_sub_comm s t, fun n loc a ha => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- shift below every location: `|s − t| = D(s,s) + D(t,t) − 2D(s,t)` with
  -- `D(s,t) = vol((c, s] ∩ (c, t])`
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set c := Finset.univ.inf' hne loc
  have hc : ∀ i, c ≤ loc i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hD := isPSDKernel_measure_inter volume (fun s : ℝ => Set.Ioc c s) (fun _ => measurableSet_Ioc)
    (fun s => by simp)
  have key : ∀ i j, |loc i - loc j| = volume.real (Set.Ioc c (loc i) ∩ Set.Ioc c (loc i)) +
      volume.real (Set.Ioc c (loc j) ∩ Set.Ioc c (loc j)) -
        2 * volume.real (Set.Ioc c (loc i) ∩ Set.Ioc c (loc j)) := by
    intro i j
    simp only [Set.inter_self, Set.Ioc_inter_Ioc, sup_idem, Real.volume_real_Ioc]
    have hi := hc i; have hj := hc j
    rcases le_total (loc i) (loc j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      simp only [max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr hj)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr hj)]; ring
  simp only [key]
  exact cnd_form hD loc a ha

/-- **The linear variogram is not a covariance.** -/
theorem abs_not_psd : ¬ IsPSDKernel (fun s t : ℝ => |s - t|) := by
  rintro ⟨-, h⟩
  have := h 2 ![0, 1] ![1, -1]
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- **Stationary covariances have bounded variograms**: for a PSD kernel of
the form `C(s,t) = c(s − t)`, `c(0) − c(h) ≤ 2 c(0)`. -/
theorem variogram_le_of_stationary {c : ℝ → ℝ} (hc : IsPSDKernel (fun s t : ℝ => c (s - t)))
    (h : ℝ) : c 0 - c h ≤ 2 * c 0 := by
  have := hc.2 2 ![h, 0] ![1, 1]
  have h0 := hc.2 1 ![0] ![1]
  have hs := hc.1 h 0
  simp [Fin.sum_univ_two] at this h0 hs
  linarith

/-- **No stationary covariance has the linear variogram.** -/
theorem linear_variogram_not_stationary :
    ¬ ∃ c : ℝ → ℝ, IsPSDKernel (fun s t : ℝ => c (s - t)) ∧ ∀ h, c 0 - c h = |h| := by
  rintro ⟨c, hc, hγ⟩
  have := variogram_le_of_stationary hc (2 * c 0 + 1)
  rw [hγ] at this
  have hpos : 0 ≤ c 0 := by
    have := hc.2 1 ![0] ![1]; simpa using this
  rw [abs_of_nonneg (by linarith)] at this
  linarith

end SpatialStatistics
