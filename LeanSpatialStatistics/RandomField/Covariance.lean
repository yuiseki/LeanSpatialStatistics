import LeanSpatialStatistics.Foundations.Basic

/-!
# Random fields and covariance

A real random field on a set `S` of locations is a family `Z : S → Ω → ℝ` of
random variables on one probability space `(Ω, μ)` (`RandomField`). `S` is the
index set of the field; `Ω` is the sample space. No topology or measurability
on `S` and no path regularity are assumed: the finite-dimensional theory
below needs none.

With `Z s ∈ L²(μ)` for every `s` (`SecondOrder`), the mean, variance and
covariance functions are Mathlib's integral, `variance` and `covariance`.

* `covFn_comm`, `covFn_self_nonneg`: symmetry and nonnegative diagonal.
* `variance_linComb`: the variance of `Σ aᵢ Z(sᵢ)` is `Σᵢⱼ aᵢ aⱼ C(sᵢ, sⱼ)`.
* `covFn_isPSDKernel`, `covMatrix_posSemidef`: for every finite family of
  locations (repetitions allowed) and real coefficients the quadratic form is
  nonnegative; the covariance matrix is positive semidefinite.
* `sq_covariance_le`: Cauchy–Schwarz, `cov(X, Y)² ≤ Var X · Var Y`, from the
  nonnegativity of `Var(X + tY)` in `t` (Mathlib has no such lemma).
* Positive *semi*definite is not positive definite: the constant kernel is
  PSD but not strictly positive definite on two distinct points
  (`constKernel_isPSDKernel`, `constKernel_not_strictPD`); white noise is PSD
  for every family, repetitions included (`whiteNoise_isPSDKernel`).
* Observation noise: if `Yᵢ = Z(sᵢ) + εᵢ` with noise uncorrelated with the
  field and homoscedastic uncorrelated noise of variance `τ²`, the covariance
  matrix of the observations is `K + τ² I` (`covMatrix_noisy`), positive
  definite when `τ² > 0` (`posDef_add_nugget`), whatever `K`.

A kernel being PSD does not by itself produce a random field with that
covariance; that needs a construction, which is given in
`RandomField/GaussianProcess.lean` (a Gaussian process on any index set).
-/

namespace SpatialStatistics

open MeasureTheory ProbabilityTheory Finset Matrix

variable {S Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real random field: a random variable on `Ω` for each location in `S`. -/
abbrev RandomField (S Ω : Type*) := S → Ω → ℝ

/-- Every value of the field is square integrable. -/
def SecondOrder (Z : RandomField S Ω) (μ : Measure Ω) : Prop := ∀ s, MemLp (Z s) 2 μ

/-- The mean function. -/
noncomputable def meanFn (Z : RandomField S Ω) (μ : Measure Ω) (s : S) : ℝ := μ[Z s]

/-- The covariance function. -/
noncomputable def covFn (Z : RandomField S Ω) (μ : Measure Ω) (s t : S) : ℝ := cov[Z s, Z t; μ]

/-- The covariance matrix at finitely many locations. -/
noncomputable def covMatrix {ι : Type*} (Z : RandomField S Ω) (μ : Measure Ω) (loc : ι → S) :
    Matrix ι ι ℝ := fun i j => covFn Z μ (loc i) (loc j)

theorem covFn_comm (Z : RandomField S Ω) (μ : Measure Ω) (s t : S) :
    covFn Z μ s t = covFn Z μ t s := covariance_comm _ _

theorem covFn_self {Z : RandomField S Ω} {μ : Measure Ω} {s : S} (h : AEMeasurable (Z s) μ) :
    covFn Z μ s s = Var[Z s; μ] := covariance_self h

theorem covFn_self_nonneg {Z : RandomField S Ω} {μ : Measure Ω} {s : S} (h : AEMeasurable (Z s) μ) :
    0 ≤ covFn Z μ s s := by
  rw [covFn_self h]; exact variance_nonneg _ _

variable {ι : Type*} [Fintype ι]

/-- **The variance of a linear combination is the covariance quadratic form.** -/
theorem variance_linComb {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) (loc : ι → S) (a : ι → ℝ) :
    Var[fun ω => ∑ i, a i * Z (loc i) ω; μ] =
      ∑ i, ∑ j, a i * a j * covFn Z μ (loc i) (loc j) := by
  rw [variance_fun_sum (X := fun i ω => a i * Z (loc i) ω) fun i => (hZ (loc i)).const_mul (a i)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covFn]
  ring

/-- A symmetric function is a positive semidefinite kernel when every finite
quadratic form is nonnegative (locations may repeat). -/
def IsPSDKernel (C : S → S → ℝ) : Prop :=
  (∀ s t, C s t = C t s) ∧ ∀ (n : ℕ) (loc : Fin n → S) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * C (loc i) (loc j)

/-- Strictly positive definite: positive quadratic forms on distinct locations
with nonzero coefficients. -/
def IsStrictPDKernel (C : S → S → ℝ) : Prop :=
  (∀ s t, C s t = C t s) ∧ ∀ (n : ℕ) (loc : Fin n → S), Function.Injective loc →
    ∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, ∑ j, a i * a j * C (loc i) (loc j)

/-- **Covariance quadratic forms are nonnegative**: `Σᵢⱼ aᵢ aⱼ C(sᵢ, sⱼ) ≥ 0`. -/
theorem quadForm_covFn_nonneg {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) (loc : ι → S) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * covFn Z μ (loc i) (loc j) := by
  rw [← variance_linComb hZ loc a]; exact variance_nonneg _ _

/-- **The covariance function of a second-order field is a PSD kernel.** -/
theorem covFn_isPSDKernel {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) : IsPSDKernel (covFn Z μ) :=
  ⟨covFn_comm Z μ, fun _ loc a => quadForm_covFn_nonneg hZ loc a⟩

/-- **Covariance matrices are positive semidefinite.** -/
theorem covMatrix_posSemidef {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) (loc : ι → S) : (covMatrix Z μ loc).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a => ?_⟩
  · ext i j; simp [covMatrix, covFn_comm Z μ (loc i)]
  · have := quadForm_covFn_nonneg hZ loc a
    simp only [star_trivial, dotProduct, mulVec, covMatrix, mul_sum]
    exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- **Cauchy–Schwarz for covariance.** -/
theorem sq_covariance_le {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have h : ∀ t : ℝ, 0 ≤ Var[Y; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[X; μ] := by
    intro t
    have e := variance_add hX (hY.const_mul t)
    rw [covariance_const_mul_right, variance_const_mul] at e
    have := variance_nonneg (X + fun ω => t * Y ω) μ
    rw [e] at this
    nlinarith [this]
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith [this]

/-! ## PSD is not PD -/

/-- The constant covariance `C ≡ σ²` (a field equal to one random variable). -/
def constKernel (σ2 : ℝ) : S → S → ℝ := fun _ _ => σ2

theorem constKernel_isPSDKernel {σ2 : ℝ} (h : 0 ≤ σ2) : IsPSDKernel (constKernel σ2 : S → S → ℝ) := by
  refine ⟨fun _ _ => rfl, fun n loc a => ?_⟩
  have : ∑ i, ∑ j, a i * a j * constKernel σ2 (loc i) (loc j) = (∑ i, a i) ^ 2 * σ2 := by
    simp only [constKernel, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]; positivity

/-- **The constant kernel is not strictly positive definite** on two distinct
points: the coefficients `(1, −1)` give `0`. -/
theorem constKernel_not_strictPD {σ2 : ℝ} {s t : S} (hst : s ≠ t) :
    ¬ IsStrictPDKernel (constKernel σ2 : S → S → ℝ) := by
  rintro ⟨-, h⟩
  have hinj : Function.Injective ![s, t] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hst]
  have := h 2 ![s, t] hinj ![1, -1] (by intro e; have := congrFun e 0; simp at this)
  simp [constKernel, Fin.sum_univ_two] at this

/-- White noise covariance: `σ²` on the diagonal, `0` elsewhere. -/
def whiteNoise [DecidableEq S] (σ2 : ℝ) : S → S → ℝ := fun s t => if s = t then σ2 else 0

/-- **White noise is a PSD kernel**, also for families with repeated
locations: the form is `σ² Σₛ (Σ_{sᵢ = s} aᵢ)²`. -/
theorem whiteNoise_isPSDKernel [DecidableEq S] {σ2 : ℝ} (h : 0 ≤ σ2) :
    IsPSDKernel (whiteNoise σ2 : S → S → ℝ) := by
  refine ⟨fun s t => by simp [whiteNoise, eq_comm], fun n loc a => ?_⟩
  set T := univ.image loc
  have e : ∀ i j, (if loc i = loc j then σ2 else 0) =
      σ2 * ∑ s ∈ T, (if loc i = s then 1 else 0) * (if loc j = s then 1 else 0) := by
    intro i j
    rw [sum_eq_single (loc i)]
    · by_cases hij : loc i = loc j <;> simp [hij, eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi; exact absurd (mem_image_of_mem loc (mem_univ i)) hi
  have : ∑ i, ∑ j, a i * a j * whiteNoise σ2 (loc i) (loc j) =
      σ2 * ∑ s ∈ T, (∑ i, a i * if loc i = s then 1 else 0) ^ 2 := by
    symm
    calc σ2 * ∑ s ∈ T, (∑ i, a i * if loc i = s then 1 else 0) ^ 2
        = ∑ s ∈ T, ∑ i, ∑ j, σ2 * ((a i * if loc i = s then 1 else 0) *
            (a j * if loc j = s then 1 else 0)) := by
          rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
          rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ = ∑ i, ∑ j, ∑ s ∈ T, σ2 * ((a i * if loc i = s then 1 else 0) *
            (a j * if loc j = s then 1 else 0)) := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          simp only [whiteNoise]; rw [e i j, mul_sum, mul_sum]
          exact sum_congr rfl fun s _ => by ring
  rw [this]; exact mul_nonneg h (sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Observation error -/

omit [Fintype ι] in
/-- **Noisy observations.** If `Yᵢ = Z(sᵢ) + εᵢ`, the noise is uncorrelated
with the field, and the noise variables are uncorrelated with common variance
`τ²`, then the covariance matrix of the observations is `K + τ² I`. -/
theorem covMatrix_noisy [DecidableEq ι] {Z : RandomField S Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : SecondOrder Z μ) (loc : ι → S) {ε : ι → Ω → ℝ} (hε : ∀ i, MemLp (ε i) 2 μ)
    (hcross : ∀ s i, cov[Z s, ε i; μ] = 0) {τ2 : ℝ}
    (hnoise : ∀ i j, cov[ε i, ε j; μ] = if i = j then τ2 else 0) :
    (fun i j => cov[Z (loc i) + ε i, Z (loc j) + ε j; μ]) = covMatrix Z μ loc + τ2 • (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [covariance_add_left (hZ _) (hε i) ((hZ _).add (hε j)), covariance_add_right (hZ _) (hZ _) (hε j),
    covariance_add_right (hε i) (hZ _) (hε j), hcross, covariance_comm (ε i), hcross, hnoise]
  simp [covMatrix, covFn, Matrix.one_apply]

/-- Independent noise is uncorrelated with the field (Mathlib's
`IndepFun.covariance_eq_zero`). -/
theorem cov_eq_zero_of_indep {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} (h : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : cov[X, Y; μ] = 0 := h.covariance_eq_zero hX hY

/-- **A nugget makes the covariance matrix positive definite.** -/
theorem posDef_add_nugget [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {τ2 : ℝ}
    (hτ : 0 < τ2) : (K + τ2 • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  rw [posSemidef_iff_dotProduct_mulVec] at hK
  refine ⟨hK.1.add (by simp [IsHermitian, transpose_smul]), fun x hx => ?_⟩
  have h1 := hK.2 x
  simp only [star_trivial] at h1 ⊢
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have : 0 < x ⬝ᵥ x := by
    rcases Function.ne_iff.mp hx with ⟨i, hi⟩
    have : 0 < x i * x i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le this (single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (mem_univ i))
  nlinarith

end SpatialStatistics
