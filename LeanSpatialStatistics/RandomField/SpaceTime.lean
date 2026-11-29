import LeanSpatialStatistics.RandomField.Kernel

/-!
# Space–time covariance

Covariances on `S × T` (space × time).

* **Separable** models `C((s,t),(s',t')) = C_S(s,s') C_T(t,t')` are PSD when
  both factors are (`separable_psd`, the Schur product theorem through
  pullbacks), and so are sums of separable models (`IsPSDKernel.add`).
* **Non-separable** valid models exist: the anisotropic Gaussian
  `exp(−(h² + 2ρ h u + u²))` in space lag `h` and time lag `u` is PSD for
  every `ρ` with `|ρ| < 1` (`nonseparable_gaussian_psd`, a Gaussian kernel
  after a linear change of coordinates), and for `ρ ≠ 0` it is not a product
  of a function of `h` and a function of `u` (`nonseparable_gaussian_not_separable`).
  Validity does not require separability.
-/

namespace SpatialStatistics

open Real

variable {S T : Type*}

/-- **Separable space–time kernels are PSD.** -/
theorem separable_psd {CS : S → S → ℝ} {CT : T → T → ℝ} (hS : IsPSDKernel CS) (hT : IsPSDKernel CT) :
    IsPSDKernel (fun p q : S × T => CS p.1 q.1 * CT p.2 q.2) :=
  (hS.comp Prod.fst).mul (hT.comp Prod.snd)

/-- The linear map `(h, u) ↦ (h + ρ u, √(1 − ρ²) u)`. -/
noncomputable def stMap (ρ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1 + ρ * p.2, √(1 - ρ ^ 2) * p.2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

theorem norm_stMap_sq {ρ : ℝ} (hρ : |ρ| < 1) (p : ℝ × ℝ) :
    ‖stMap ρ p‖ ^ 2 = p.1 ^ 2 + 2 * ρ * p.1 * p.2 + p.2 ^ 2 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ, sq_abs ρ]
  rw [EuclideanSpace.norm_sq_eq]
  simp [stMap, Fin.sum_univ_two, mul_pow, Real.sq_sqrt h1]
  ring

/-- **A non-separable valid model**: `exp(−(h² + 2ρ h u + u²))`. -/
theorem nonseparable_gaussian_psd {ρ : ℝ} (hρ : |ρ| < 1) :
    IsPSDKernel (fun p q : ℝ × ℝ =>
      exp (-((p.1 - q.1) ^ 2 + 2 * ρ * (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2))) := by
  have h := isPSDKernel_gaussian_comp (stMap ρ)
  refine ⟨fun p q => by beta_reduce; congr 2; ring, fun n loc a => ?_⟩
  refine le_of_le_of_eq (h.2 n loc a) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => ?_)
  beta_reduce
  rw [norm_stMap_sq hρ]
  rfl

/-- **It is not separable** for `ρ ≠ 0`: no `f, g` with
`exp(−(h² + 2ρhu + u²)) = f(h) g(u)` for all lags. -/
theorem nonseparable_gaussian_not_separable {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ f g : ℝ → ℝ, ∀ h u, exp (-(h ^ 2 + 2 * ρ * h * u + u ^ 2)) = f h * g u := by
  rintro ⟨f, g, hfg⟩
  -- k(1,1) k(0,0) = k(1,0) k(0,1) for a product; here it fails
  have e : exp (-(1 ^ 2 + 2 * ρ * 1 * 1 + 1 ^ 2)) * exp (-(0 ^ 2 + 2 * ρ * 0 * 0 + 0 ^ 2)) =
      exp (-(1 ^ 2 + 2 * ρ * 1 * 0 + 0 ^ 2)) * exp (-(0 ^ 2 + 2 * ρ * 0 * 1 + 1 ^ 2)) := by
    rw [hfg, hfg, hfg, hfg]; ring
  rw [← exp_add, ← exp_add] at e
  have := exp_injective e
  apply hρ; nlinarith

end SpatialStatistics
