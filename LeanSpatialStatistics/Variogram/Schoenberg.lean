import LeanSpatialStatistics.Variogram.Models
import LeanSpatialStatistics.RandomField.Kernel

/-!
# Schoenberg's theorem and the Euclidean covariance models

* `isCNDKernel_iff_exp_psd` (**Schoenberg**): `γ` is a (conditionally negative
  definite) variogram exactly when `exp(−t γ)` is a covariance for every
  `t ≥ 0`.
* `IsCNDKernel.rpow` (**Bernstein**): if `γ ≥ 0` is a variogram, so is `γ^α` for
  `0 < α ≤ 1`, by `γ^α ∝ ∫₀^∞ (1 − e^{−tγ}) t^{−1−α} dt`.
* Hence in every real inner product space, in particular in every `ℝⁿ` with the
  Euclidean norm: `‖x − y‖^β` is a variogram for `0 < β ≤ 2`
  (`isCNDKernel_norm_rpow`, the power model and the variogram of fractional
  Brownian fields), the **powered exponential** `exp(−a ‖x − y‖^β)` is a
  covariance (`isPSDKernel_exp_norm_rpow`), with `β = 1` the **exponential
  model** (`isPSDKernel_exp_norm`).
* `IsCNDKernel.cauchy`: `(1 + γ)^{−p}` is a covariance for `p > 0`, a mixture of
  the kernels `e^{−tγ}`; for `γ = ‖x − y‖^β` this is the generalized Cauchy
  model, for `β = 2` the **rational quadratic** (`isPSDKernel_cauchy_norm`).

The exponent `β = 2` cannot be exceeded; that is not proved here.
-/

namespace SpatialStatistics

open MeasureTheory Set
open Finset (univ sum_congr sum_mul mul_sum sum_mul_sum sum_add_distrib sum_sub_distrib)
open scoped RealInnerProductSpace

variable {S : Type*}

/-! ## Schoenberg's theorem -/

/-- Centring a CND kernel at a base point gives a PSD kernel. -/
theorem IsCNDKernel.psd_base {γ : S → S → ℝ} (h : IsCNDKernel γ) (o : S) :
    IsPSDKernel fun s t => γ s o + γ o t - γ s t - γ o o := by
  refine ⟨fun s t => by beta_reduce; rw [h.1 s o, h.1 o t, h.1 s t]; ring, fun n loc a => ?_⟩
  have h1 := h.2 (n + 1) (Fin.cons o loc) (Fin.cons (-∑ i, a i) a) (by simp [Fin.sum_univ_succ])
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib] at h1
  set A := ∑ i, a i with hA
  have e1 : ∑ i, ∑ j, a i * a j * (γ (loc i) o + γ o (loc j) - γ (loc i) (loc j) - γ o o) =
      (∑ i, a i * γ (loc i) o) * A + A * (∑ i, a i * γ o (loc i)) -
        ∑ i, ∑ j, a i * a j * γ (loc i) (loc j) - A * A * γ o o := by
    have f1 : (∑ i, a i * γ (loc i) o) * A = ∑ i, ∑ j, a i * γ (loc i) o * a j := sum_mul_sum ..
    have f2 : A * (∑ i, a i * γ o (loc i)) = ∑ i, ∑ j, a i * (a j * γ o (loc j)) := sum_mul_sum ..
    have f3 : A * A * γ o o = ∑ i, ∑ j, a i * a j * γ o o := by
      rw [hA, sum_mul_sum]; simp only [sum_mul]
    rw [f1, f2, f3]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, -A * a i * γ o (loc i) = -(A * ∑ i, a i * γ o (loc i)) := by
    rw [mul_sum, ← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  have e3 : ∑ i, a i * -A * γ (loc i) o = -((∑ i, a i * γ (loc i) o) * A) := by
    rw [sum_mul, ← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  rw [e1]
  rw [e2, e3] at h1
  linarith

theorem IsCNDKernel.exp_psd {γ : S → S → ℝ} (h : IsCNDKernel γ) {t : ℝ} (ht : 0 ≤ t) :
    IsPSDKernel fun x y => Real.exp (-(t * γ x y)) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨o⟩⟩
  · refine ⟨fun s => (hS.false s).elim, fun n loc a => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (hS.false (loc ⟨0, hn⟩)).elim
  have h1 := (((h.psd_base o).smul ht).exp).mul_left_right
    fun s => Real.exp (-(t * (γ s o - γ o o / 2)))
  convert h1 using 3 with x y
  rw [← Real.exp_add, ← Real.exp_add, h.1 y o]
  congr 1
  ring

/-- **Schoenberg's theorem.** -/
theorem isCNDKernel_iff_exp_psd (γ : S → S → ℝ) :
    IsCNDKernel γ ↔ ∀ t : ℝ, 0 ≤ t → IsPSDKernel fun x y => Real.exp (-(t * γ x y)) := by
  refine ⟨fun h t ht => h.exp_psd ht, fun h => ⟨fun x y => ?_, fun n loc a ha => ?_⟩⟩
  · have := (h 1 zero_le_one).1 x y
    simpa using this
  · have hlim : ∀ c : ℝ, Filter.Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-(t * c))))
        (nhdsWithin 0 (Ioi 0)) (nhds c) := fun c => by
      have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(t * c))) c 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -(t * c)) (-(1 * c)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).mul_const c).neg
        have := (h1.exp).const_sub 1
        simpa using this
      have := hd.tendsto_slope_zero_right
      simpa using this
    have hq : Filter.Tendsto (fun t : ℝ => ∑ i, ∑ j, a i * a j *
        (t⁻¹ * (1 - Real.exp (-(t * γ (loc i) (loc j)))))) (nhdsWithin 0 (Ioi 0))
        (nhds (∑ i, ∑ j, a i * a j * γ (loc i) (loc j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim _).const_mul _
    refine le_of_tendsto hq ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hp := (h t ht0.le).2 n loc a
    have e : ∑ i, ∑ j, a i * a j * (t⁻¹ * (1 - Real.exp (-(t * γ (loc i) (loc j))))) =
        t⁻¹ * ((∑ i, a i) * (∑ i, a i) -
          ∑ i, ∑ j, a i * a j * Real.exp (-(t * γ (loc i) (loc j)))) := by
      rw [sum_mul_sum]
      simp only [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, ha]
    have := inv_pos.mpr ht0
    nlinarith

/-! ## Mixtures -/

/-- **Mixtures of covariances are covariances.** -/
theorem isPSDKernel_integral {T : Type*} [MeasurableSpace T] {ν : Measure T} {C : T → S → S → ℝ}
    (hC : ∀ᵐ t ∂ν, IsPSDKernel (C t)) (hi : ∀ x y, Integrable (fun t => C t x y) ν) :
    IsPSDKernel fun x y => ∫ t, C t x y ∂ν := by
  refine ⟨fun x y => integral_congr_ae (hC.mono fun t ht => ht.1 x y), fun n loc a => ?_⟩
  have e : ∑ i, ∑ j, a i * a j * ∫ t, C t (loc i) (loc j) ∂ν =
      ∫ t, ∑ i, ∑ j, a i * a j * C t (loc i) (loc j) ∂ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi _ _).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hi _ _).const_mul _]
    exact sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [e]
  exact integral_nonneg_of_ae (hC.mono fun t ht => ht.2 n loc a)

/-- Mixtures of variograms are variograms. -/
theorem isCNDKernel_integral {T : Type*} [MeasurableSpace T] {ν : Measure T} {C : T → S → S → ℝ}
    (hC : ∀ᵐ t ∂ν, IsCNDKernel (C t)) (hi : ∀ x y, Integrable (fun t => C t x y) ν) :
    IsCNDKernel fun x y => ∫ t, C t x y ∂ν := by
  refine ⟨fun x y => integral_congr_ae (hC.mono fun t ht => ht.1 x y), fun n loc a ha => ?_⟩
  have e : ∑ i, ∑ j, a i * a j * ∫ t, C t (loc i) (loc j) ∂ν =
      ∫ t, ∑ i, ∑ j, a i * a j * C t (loc i) (loc j) ∂ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi _ _).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hi _ _).const_mul _]
    exact sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [e]
  exact integral_nonpos_of_ae (hC.mono fun t ht => ht.2 n loc a ha)

/-! ## Powers of a variogram -/

/-- The integrand of the Bernstein representation of `u^α`. -/
noncomputable def bernsteinFn (α u t : ℝ) : ℝ := (1 - Real.exp (-(t * u))) * t ^ (-1 - α)

theorem bernsteinFn_nonneg {α u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) : 0 ≤ bernsteinFn α u t := by
  refine mul_nonneg ?_ (Real.rpow_nonneg ht.le _)
  have : Real.exp (-(t * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht.le hu])
  linarith

theorem integrableOn_bernsteinFn {α u : ℝ} (h0 : 0 < α) (h1 : α < 1) (hu : 0 ≤ u) :
    IntegrableOn (bernsteinFn α u) (Ioi 0) := by
  have hm : Measurable (bernsteinFn α u) := by unfold bernsteinFn; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun t : ℝ => u * t ^ (-α)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul u
    refine Integrable.mono' hg hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (bernsteinFn_nonneg hu ht.1), bernsteinFn]
    have hb : 1 - Real.exp (-(t * u)) ≤ t * u := by
      have := Real.add_one_le_exp (-(t * u)); linarith
    have e : t ^ (-α) = t * t ^ (-1 - α) := by
      rw [← Real.rpow_one_add' ht.1.le (by linarith)]; congr 1; ring
    rw [e]
    calc _ ≤ (t * u) * t ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.1.le _)
      _ = _ := by ring
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith) one_pos)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (bernsteinFn_nonneg hu ht0), bernsteinFn]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (by linarith [Real.exp_pos (-(t * u))])

/-- The normalising constant `∫₀^∞ (1 − e^{−t}) t^{−1−α} dt`. -/
noncomputable def bernsteinConst (α : ℝ) : ℝ := ∫ t in Ioi 0, bernsteinFn α 1 t

theorem bernsteinConst_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < bernsteinConst α := by
  rw [bernsteinConst, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => bernsteinFn_nonneg zero_le_one ht)
    (integrableOn_bernsteinFn h0 h1 zero_le_one)]
  have : Function.support (bernsteinFn α 1) ∩ Ioi 0 = Ioi 0 := by
    refine inter_eq_right.mpr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have h2 : Real.exp (-(t * 1)) < 1 := by
      simpa using Real.exp_lt_exp.mpr (show -(t * 1) < 0 by linarith)
    exact (mul_pos (by linarith) (Real.rpow_pos_of_pos ht0 _)).ne'
  rw [this]
  simp

/-- **`u^α = c⁻¹ ∫₀^∞ (1 − e^{−tu}) t^{−1−α} dt`** for `u ≥ 0`, `0 < α < 1`. -/
theorem integral_bernsteinFn {α u : ℝ} (h0 : 0 < α) (hu : 0 ≤ u) :
    ∫ t in Ioi 0, bernsteinFn α u t = u ^ α * bernsteinConst α := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [bernsteinFn, Real.zero_rpow h0.ne']
  have h := integral_comp_mul_left_Ioi (bernsteinFn α 1) 0 hu
  rw [mul_zero, smul_eq_mul] at h
  have e : ∀ t ∈ Ioi (0 : ℝ), bernsteinFn α 1 (u * t) = u ^ (-1 - α) * bernsteinFn α u t := by
    intro t ht
    rw [bernsteinFn, bernsteinFn, Real.mul_rpow hu.le (le_of_lt ht), mul_one, mul_comm u t]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul] at h
  have h2 : u ^ (-1 - α) * (u * u ^ α) = 1 := by
    rw [← Real.rpow_one_add' hu.le (by linarith), ← Real.rpow_add hu]
    simp
  have h3 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
  change _ = u⁻¹ * bernsteinConst α at h
  linear_combination (u * u ^ α) * h - (∫ t in Ioi 0, bernsteinFn α u t) * h2 +
    u ^ α * bernsteinConst α * h3

/-- **Powers of a nonnegative variogram are variograms**, for exponents in
`(0, 1]`. -/
theorem IsCNDKernel.rpow {γ : S → S → ℝ} (h : IsCNDKernel γ) (hγ : ∀ x y, 0 ≤ γ x y) {α : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) : IsCNDKernel fun x y => γ x y ^ α := by
  rcases h1.eq_or_lt with rfl | h1
  · simpa using h
  have hc := bernsteinConst_pos h0 h1
  have hmix : IsCNDKernel fun x y => ∫ t in Ioi 0, bernsteinFn α (γ x y) t := by
    refine isCNDKernel_integral ?_ fun x y => integrableOn_bernsteinFn h0 h1 (hγ x y)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hp := h.exp_psd ht0.le
    refine ⟨fun x y => by beta_reduce; rw [h.1], fun n loc a ha => ?_⟩
    have e : ∑ i, ∑ j, a i * a j * bernsteinFn α (γ (loc i) (loc j)) t =
        t ^ (-1 - α) * ((∑ i, a i) * (∑ i, a i) -
          ∑ i, ∑ j, a i * a j * Real.exp (-(t * γ (loc i) (loc j)))) := by
      rw [sum_mul_sum]
      simp only [← sum_sub_distrib, mul_sum, bernsteinFn]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, ha]
    have := Real.rpow_nonneg ht0.le (-1 - α)
    have := hp.2 n loc a
    nlinarith
  simp only [integral_bernsteinFn h0 (hγ _ _)] at hmix
  refine ⟨fun x y => by beta_reduce; rw [h.1], fun n loc a ha => ?_⟩
  have h2 := hmix.2 n loc a ha
  have e : ∑ i, ∑ j, a i * a j * (γ (loc i) (loc j) ^ α * bernsteinConst α) =
      (∑ i, ∑ j, a i * a j * γ (loc i) (loc j) ^ α) * bernsteinConst α := by
    simp only [sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e] at h2
  exact nonpos_of_mul_nonpos_left h2 hc

/-- **`(1 + γ)^{−p}` is a covariance** for a nonnegative variogram `γ`, `p > 0`. -/
theorem IsCNDKernel.cauchy {γ : S → S → ℝ} (h : IsCNDKernel γ) (hγ : ∀ x y, 0 ≤ γ x y) {p : ℝ}
    (hp : 0 < p) : IsPSDKernel fun x y => (1 + γ x y) ^ (-p) := by
  have hpos : ∀ x y, 0 < 1 + γ x y := fun x y => by linarith [hγ x y]
  have hG := Real.Gamma_pos_of_pos hp
  have hval : ∀ x y, ∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-((1 + γ x y) * t)) =
      (1 + γ x y) ^ (-p) * Real.Gamma p := fun x y => by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp (hpos x y), one_div,
      Real.inv_rpow (hpos x y).le, Real.rpow_neg (hpos x y).le]
  have hmix : IsPSDKernel fun x y =>
      ∫ t in Ioi 0, t ^ (p - 1) * Real.exp (-((1 + γ x y) * t)) := by
    refine isPSDKernel_integral ?_ fun x y => ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have := (h.exp_psd ht0.le).smul
        (mul_nonneg (Real.rpow_nonneg ht0.le (p - 1)) (Real.exp_pos (-t)).le)
      convert this using 3 with x y
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · refine not_imp_comm.mp integral_undef ?_
      rw [hval]
      exact (mul_pos (Real.rpow_pos_of_pos (hpos x y) _) hG).ne'
  simp only [hval] at hmix
  convert hmix.smul (inv_pos.mpr hG).le using 3 with x y
  field_simp

/-! ## Euclidean models -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared distance is a variogram. -/
theorem isCNDKernel_norm_sq : IsCNDKernel fun x y : E => ‖x - y‖ ^ 2 := by
  have h := ((isPSDKernel_inner (id : E → E)).smul (c := 2) zero_le_two).cnd
  convert h using 3 with x y
  simp only [id, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real]
  ring

/-- **The power variogram** `‖x − y‖^β`, `0 < β ≤ 2`. -/
theorem isCNDKernel_norm_rpow {β : ℝ} (h0 : 0 < β) (h2 : β ≤ 2) :
    IsCNDKernel fun x y : E => ‖x - y‖ ^ β := by
  have h := isCNDKernel_norm_sq (E := E).rpow (fun x y => by positivity) (α := β / 2)
    (by linarith) (by linarith)
  convert h using 3 with x y
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- **The powered exponential covariance** `exp(−a ‖x − y‖^β)`, `0 < β ≤ 2`. -/
theorem isPSDKernel_exp_norm_rpow {a β : ℝ} (ha : 0 ≤ a) (h0 : 0 < β) (h2 : β ≤ 2) :
    IsPSDKernel fun x y : E => Real.exp (-(a * ‖x - y‖ ^ β)) :=
  (isCNDKernel_norm_rpow h0 h2).exp_psd ha

/-- **The exponential covariance with the Euclidean norm**, in every dimension. -/
theorem isPSDKernel_exp_norm {a : ℝ} (ha : 0 ≤ a) :
    IsPSDKernel fun x y : E => Real.exp (-(a * ‖x - y‖)) := by
  simpa using isPSDKernel_exp_norm_rpow (E := E) ha one_pos one_le_two

/-- **The generalized Cauchy covariance** `(1 + a ‖x − y‖^β)^{−p}`; `β = 2` is the
rational quadratic model. -/
theorem isPSDKernel_cauchy_norm {a β p : ℝ} (ha : 0 ≤ a) (h0 : 0 < β) (h2 : β ≤ 2) (hp : 0 < p) :
    IsPSDKernel fun x y : E => (1 + a * ‖x - y‖ ^ β) ^ (-p) := by
  have h := isCNDKernel_norm_rpow (E := E) h0 h2
  refine IsCNDKernel.cauchy (γ := fun x y : E => a * ‖x - y‖ ^ β) ⟨fun x y => ?_, ?_⟩
    (fun x y => by positivity) hp
  · beta_reduce; rw [norm_sub_rev]
  · intro n loc c hc
    have := mul_nonpos_of_nonneg_of_nonpos ha (h.2 n loc c hc)
    simp only [mul_sum] at this
    exact le_of_eq_of_le (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring) this

end Norm

end SpatialStatistics
