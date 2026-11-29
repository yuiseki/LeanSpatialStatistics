import LeanSpatialStatistics.RandomField.Covariance

/-!
# Semivariogram and stationarity

`γ(s, t) = Var(Z(s) − Z(t)) / 2` (`semivariogram`). It needs only square
integrable increments (`IncrementsL2`), not square integrable values.

* `semivariogram_nonneg`, `semivariogram_comm`, `semivariogram_self`.
* `semivariogram_eq_half_mean_sq`: when the increment has mean zero,
  `γ = E[(Z(s) − Z(t))²]/2`.
* `semivariogram_eq_covFn`: for a second-order field,
  `γ(s, t) = (C(s,s) + C(t,t))/2 − C(s,t)`.
* `semivariogram_cnd`: **conditional negative definiteness**:
  `Σᵢⱼ aᵢ aⱼ γ(sᵢ, sⱼ) ≤ 0` whenever `Σ aᵢ = 0`, from increments alone.

Stationarity on an additive group of locations:

* `StrictlyStationary`: every finite-dimensional law is shift invariant;
* `SecondOrderStationary`: square integrable, constant mean,
  shift-invariant covariance;
* `IntrinsicStationary`: square-integrable increments with mean zero and a
  semivariogram depending only on the lag;
* `IsotropicCov`: the covariance is a function of the distance.

`strict_imp_secondOrder`: strict stationarity plus square integrability gives
second-order stationarity. `secondOrder_imp_intrinsic`, and then
`γ(s + h, s) = C(0, 0) − C(h, 0)` (`semivariogram_stationary`). The converse
fails: `intrinsic_not_secondOrder` (the field `Z(s) = s ξ`, `ξ` standard
Gaussian, has stationary increments but variance `s²`). That second-order
stationarity does not imply strict stationarity is standard but not
formalized here. Translation invariance on a group (the plane) and rotation
invariance on the sphere are different notions; only the former is defined
here, and conditional negative definiteness alone does not turn a variogram
into a stationary covariance (an unbounded variogram such as `|h|` has no
covariance at all).
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Finset

variable {S Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The semivariogram `γ(s, t) = Var(Z(s) − Z(t)) / 2`. -/
noncomputable def semivariogram (Z : RandomField S Ω) (μ : Measure Ω) (s t : S) : ℝ :=
  Var[fun ω => Z s ω - Z t ω; μ] / 2

/-- Square-integrable increments. -/
def IncrementsL2 (Z : RandomField S Ω) (μ : Measure Ω) : Prop :=
  ∀ s t, MemLp (fun ω => Z s ω - Z t ω) 2 μ

theorem SecondOrder.incrementsL2 {Z : RandomField S Ω} {μ : Measure Ω} (h : SecondOrder Z μ) :
    IncrementsL2 Z μ := fun s t => (h s).sub (h t)

theorem semivariogram_nonneg (Z : RandomField S Ω) (μ : Measure Ω) (s t : S) :
    0 ≤ semivariogram Z μ s t := div_nonneg (variance_nonneg _ _) (by norm_num)

theorem semivariogram_comm (Z : RandomField S Ω) (μ : Measure Ω) (s t : S) :
    semivariogram Z μ s t = semivariogram Z μ t s := by
  unfold semivariogram
  rw [← variance_fun_neg]
  congr 2; funext ω; ring

theorem semivariogram_self (Z : RandomField S Ω) (μ : Measure Ω) (s : S) :
    semivariogram Z μ s s = 0 := by
  unfold semivariogram
  have : (fun ω => Z s ω - Z s ω) = fun ω => 0 * Z s ω := by funext ω; ring
  rw [this, variance_const_mul]; simp

/-- **Mean-zero increments**: `γ = E[(Z(s) − Z(t))²] / 2`. -/
theorem semivariogram_eq_half_mean_sq {Z : RandomField S Ω} {μ : Measure Ω} {s t : S}
    (h : AEMeasurable (fun ω => Z s ω - Z t ω) μ) (hm : μ[fun ω => Z s ω - Z t ω] = 0) :
    semivariogram Z μ s t = μ[fun ω => (Z s ω - Z t ω) ^ 2] / 2 := by
  unfold semivariogram
  rw [variance_eq_integral h, hm]
  simp

/-- **Semivariogram and covariance.** -/
theorem semivariogram_eq_covFn {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) (s t : S) :
    semivariogram Z μ s t = (covFn Z μ s s + covFn Z μ t t) / 2 - covFn Z μ s t := by
  unfold semivariogram
  rw [variance_fun_sub (hZ s) (hZ t), covFn_self (hZ s).aemeasurable,
    covFn_self (hZ t).aemeasurable, covFn]
  ring

/-- **Conditional negative definiteness**, from square-integrable increments
alone: `Σᵢⱼ aᵢ aⱼ γ(sᵢ, sⱼ) ≤ 0` when `Σᵢ aᵢ = 0`. -/
theorem semivariogram_cnd {ι : Type*} [Fintype ι] {Z : RandomField S Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hZ : IncrementsL2 Z μ) (loc : ι → S) (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * semivariogram Z μ (loc i) (loc j) ≤ 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  -- increments from a reference location form a second-order family
  set Y : RandomField ι Ω := fun i ω => Z (loc i) ω - Z (loc i₀) ω
  have hY : SecondOrder Y μ := fun i => hZ _ _
  have hγ : ∀ i j, semivariogram Z μ (loc i) (loc j) =
      (covFn Y μ i i + covFn Y μ j j) / 2 - covFn Y μ i j := by
    intro i j
    have e : (fun ω => Z (loc i) ω - Z (loc j) ω) = fun ω => Y i ω - Y j ω := by
      funext ω; simp only [Y]; ring
    unfold semivariogram
    rw [e, variance_fun_sub (hY i) (hY j), covFn_self (hY i).aemeasurable,
      covFn_self (hY j).aemeasurable, covFn]
    ring
  have hv := quadForm_covFn_nonneg hY id a
  simp only [id] at hv
  have h1 : ∑ i, ∑ j, a i * a j * (covFn Y μ i i / 2) = 0 := by
    rw [sum_eq_zero]; intro i _
    rw [show ∑ j, a i * a j * (covFn Y μ i i / 2) = a i * (covFn Y μ i i / 2) * ∑ j, a j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, ha, mul_zero]
  have h2 : ∑ i, ∑ j, a i * a j * (covFn Y μ j j / 2) = 0 := by
    rw [show ∑ i, ∑ j, a i * a j * (covFn Y μ j j / 2) =
        (∑ i, a i) * ∑ j, a j * (covFn Y μ j j / 2) by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, ha, zero_mul]
  have expand : ∑ i, ∑ j, a i * a j * semivariogram Z μ (loc i) (loc j) =
      ∑ i, ∑ j, a i * a j * (covFn Y μ i i / 2) + ∑ i, ∑ j, a i * a j * (covFn Y μ j j / 2) -
        ∑ i, ∑ j, a i * a j * covFn Y μ i j := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [hγ]; ring
  rw [expand, h1, h2]
  linarith

/-! ## Stationarity -/

/-- Strict stationarity: every finite-dimensional law is invariant under a
common shift of the locations. -/
def StrictlyStationary [Add S] (Z : RandomField S Ω) (μ : Measure Ω) : Prop :=
  ∀ (n : ℕ) (loc : Fin n → S) (h : S),
    μ.map (fun ω i => Z (loc i + h) ω) = μ.map (fun ω i => Z (loc i) ω)

/-- Second-order (weak) stationarity. -/
def SecondOrderStationary [Add S] (Z : RandomField S Ω) (μ : Measure Ω) : Prop :=
  SecondOrder Z μ ∧ (∀ s h, meanFn Z μ (s + h) = meanFn Z μ s) ∧
    ∀ s t h, covFn Z μ (s + h) (t + h) = covFn Z μ s t

/-- Intrinsic stationarity. -/
def IntrinsicStationary [Add S] (Z : RandomField S Ω) (μ : Measure Ω) : Prop :=
  IncrementsL2 Z μ ∧ (∀ s h, μ[fun ω => Z (s + h) ω - Z s ω] = 0) ∧
    ∀ s t h, semivariogram Z μ (s + h) s = semivariogram Z μ (t + h) t

/-- An isotropic covariance: a function of the distance only. -/
def IsotropicCov [Dist S] (Z : RandomField S Ω) (μ : Measure Ω) : Prop :=
  ∃ f : ℝ → ℝ, ∀ s t, covFn Z μ s t = f (dist s t)

/-- `γ(s + h, s) = C(0, 0) − C(h, 0)` under second-order stationarity. -/
theorem semivariogram_stationary [AddCommGroup S] {Z : RandomField S Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hZ : SecondOrderStationary Z μ) (s h : S) :
    semivariogram Z μ (s + h) s = covFn Z μ 0 0 - covFn Z μ h 0 := by
  obtain ⟨h2, -, hc⟩ := hZ
  rw [semivariogram_eq_covFn h2]
  have e1 : covFn Z μ (s + h) (s + h) = covFn Z μ 0 0 := by
    rw [show s + h = 0 + (s + h) by abel]; exact hc 0 0 (s + h)
  have e2 : covFn Z μ s s = covFn Z μ 0 0 := by
    rw [show s = 0 + s by abel]; exact hc 0 0 s
  have e3 : covFn Z μ (s + h) s = covFn Z μ h 0 := by
    rw [show s + h = h + s by abel, show s = 0 + s by abel, ← hc h 0 s]; simp
  rw [e1, e2, e3]; ring

/-- **Second-order stationarity implies intrinsic stationarity.** -/
theorem secondOrder_imp_intrinsic [AddCommGroup S] {Z : RandomField S Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : SecondOrderStationary Z μ) : IntrinsicStationary Z μ := by
  refine ⟨hZ.1.incrementsL2, fun s h => ?_, fun s t h => ?_⟩
  · rw [integral_sub ((hZ.1 _).integrable one_le_two) ((hZ.1 _).integrable one_le_two)]
    have := hZ.2.1 s h
    simp only [meanFn] at this
    rw [this, sub_self]
  · rw [semivariogram_stationary hZ, semivariogram_stationary hZ]

/-- **Strict stationarity and square integrability give second-order
stationarity** (with measurable values). -/
theorem strict_imp_secondOrder [AddCommGroup S] {Z : RandomField S Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : ∀ s, Measurable (Z s)) (h2 : SecondOrder Z μ)
    (hs : StrictlyStationary Z μ) : SecondOrderStationary Z μ := by
  refine ⟨h2, fun s h => ?_, fun s t h => ?_⟩
  · have hmap := hs 1 ![s] h
    have hg : ∀ (l : Fin 1 → S), AEMeasurable (fun ω i => Z (l i) ω) μ := fun l =>
      (measurable_pi_iff.mpr fun i => hm (l i)).aemeasurable
    have key : ∀ (l : Fin 1 → S), μ[Z (l 0)] =
        ∫ x, x 0 ∂(μ.map fun ω i => Z (l i) ω) := fun l => by
      rw [integral_map (hg l) (continuous_apply 0).aestronglyMeasurable]
    have k1 := key (fun i => ![s] i + h)
    rw [hmap, ← key ![s]] at k1
    simpa [meanFn] using k1
  · have hmap := hs 2 ![s, t] h
    have hg : ∀ (l : Fin 2 → S), AEMeasurable (fun ω i => Z (l i) ω) μ := fun l =>
      (measurable_pi_iff.mpr fun i => hm (l i)).aemeasurable
    have key : ∀ (l : Fin 2 → S), cov[Z (l 0), Z (l 1); μ] =
        cov[fun x : Fin 2 → ℝ => x 0, fun x => x 1; μ.map fun ω i => Z (l i) ω] := fun l => by
      rw [covariance_map (continuous_apply 0).aestronglyMeasurable
        (continuous_apply 1).aestronglyMeasurable (hg l)]
      rfl
    have k1 := key (fun i => ![s, t] i + h)
    rw [hmap, ← key ![s, t]] at k1
    simpa [covFn] using k1

/-- **Intrinsic does not imply second-order stationarity.** On the line, with
`ξ` standard Gaussian (`Ω = ℝ`, `μ = N(0, 1)`), the field `Z(s) = s ξ` has
stationary mean-zero increments but variance `s²`. -/
theorem intrinsic_not_secondOrder :
    IntrinsicStationary (fun (s : ℝ) (ω : ℝ) => s * ω) (gaussianReal 0 1) ∧
      ¬ SecondOrderStationary (fun (s : ℝ) (ω : ℝ) => s * ω) (gaussianReal 0 1) := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hvar : ∀ c : ℝ, Var[fun ω : ℝ => c * ω; gaussianReal 0 1] = c ^ 2 := fun c => by
    have := variance_const_mul c (id : ℝ → ℝ) (gaussianReal 0 1)
    rw [variance_id_gaussianReal] at this
    simpa using this
  have hinc : ∀ s t : ℝ, (fun ω : ℝ => s * ω - t * ω) = fun ω => (s - t) * ω := fun s t => by
    funext ω; ring
  refine ⟨⟨fun s t => ?_, fun s h => ?_, fun s t h => ?_⟩, fun hZ => ?_⟩
  · rw [hinc]; exact hid.const_mul _
  · rw [hinc, integral_const_mul]
    have : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
    simp [this]
  · simp only [semivariogram, hinc, hvar]; ring_nf
  · have := hZ.2.2 0 0 1
    simp only [covFn, zero_add] at this
    have c : ∀ c : ℝ, cov[fun ω : ℝ => c * ω, fun ω => c * ω; gaussianReal 0 1] = c ^ 2 := by
      intro c
      rw [covariance_self (by fun_prop), hvar]
    rw [c, c] at this
    norm_num at this

end SpatialStatistics
