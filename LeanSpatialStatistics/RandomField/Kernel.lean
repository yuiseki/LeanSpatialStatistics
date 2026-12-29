import LeanSpatialStatistics.RandomField.Covariance

/-!
# The algebra of positive semidefinite kernels

`IsPSDKernel C` (from `Covariance.lean`): `C` is symmetric and every finite
quadratic form `Σᵢⱼ aᵢ aⱼ C(sᵢ, sⱼ)` is nonnegative. Equivalently, every matrix
`[C(sᵢ, sⱼ)]` is positive semidefinite (`isPSDKernel_iff_posSemidef`).

Closure properties, the tools for building valid covariance models:

* sums, nonnegative multiples (`IsPSDKernel.add`, `IsPSDKernel.smul`);
* pullback along any map (`IsPSDKernel.comp`): a valid kernel stays valid
  after a change of coordinates, an anisotropic linear deformation, or
  restriction to a subset (for instance the unit sphere inside `ℝ³` with the
  chordal distance);
* rescaling `f(x) C(x, y) f(y)` (`IsPSDKernel.mul_left_right`);
* feature maps into a real inner product space (`isPSDKernel_inner`);
* pointwise products (Schur product theorem, Mathlib's
  `Matrix.PosSemidef.hadamard`), hence powers;
* pointwise limits (`isPSDKernel_of_tendsto`), hence `exp ∘ C`
  (`IsPSDKernel.exp`);
* measures of intersections (`isPSDKernel_measure_inter`).

Consequences: the **Gaussian (squared exponential) kernel**
`exp(−‖x − y‖²)` is PSD on every real inner product space, in particular on
`ℝⁿ` for every `n` (`isPSDKernel_gaussian`), and so is any anisotropic version
`exp(−‖A(x − y)‖²)` (`isPSDKernel_gaussian_comp`); the **exponential kernel**
`exp(−|x − y|)` is PSD on `ℝ` (`isPSDKernel_exp_abs`), and its product form
`exp(−Σₖ|xₖ − yₖ|)` on `ℝⁿ` (`isPSDKernel_exp_l1`).

**Decay with distance does not make a kernel valid**
(`decay_not_psd`): `1` at distance `0`, `9/10` up to distance `1`, `0`
beyond, is nonincreasing in the distance but not PSD on three points of the
line. Validity is a global algebraic condition, not a monotonicity condition.
-/

namespace SpatialStatistics

open Finset Matrix MeasureTheory

variable {S : Type*}

/-- A kernel is PSD iff every finite matrix of its values is positive
semidefinite. -/
theorem isPSDKernel_iff_posSemidef (C : S → S → ℝ) :
    IsPSDKernel C ↔ ∀ (n : ℕ) (loc : Fin n → S), (Matrix.of fun i j => C (loc i) (loc j)).PosSemidef := by
  constructor
  · rintro ⟨hs, hq⟩ n loc
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [hs], fun a => ?_⟩
    have := hq n loc a
    simp only [star_trivial, dotProduct, mulVec, of_apply, mul_sum]
    exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  · intro h
    refine ⟨fun s t => ?_, fun n loc a => ?_⟩
    · have := (h 2 ![s, t]).isHermitian
      have := congrFun (congrFun this 0) 1
      simpa [Matrix.conjTranspose_apply] using this.symm
    · have := (posSemidef_iff_dotProduct_mulVec.mp (h n loc)).2 a
      simp only [star_trivial, dotProduct, mulVec, of_apply, mul_sum] at this
      exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem IsPSDKernel.add {C D : S → S → ℝ} (hC : IsPSDKernel C) (hD : IsPSDKernel D) :
    IsPSDKernel (fun s t => C s t + D s t) := by
  refine ⟨fun s t => by beta_reduce; rw [hC.1, hD.1], fun n loc a => ?_⟩
  have := add_nonneg (hC.2 n loc a) (hD.2 n loc a)
  simp only [mul_add, sum_add_distrib]; exact this

theorem IsPSDKernel.smul {C : S → S → ℝ} (hC : IsPSDKernel C) {c : ℝ} (hc : 0 ≤ c) :
    IsPSDKernel (fun s t => c * C s t) := by
  refine ⟨fun s t => by beta_reduce; rw [hC.1], fun n loc a => ?_⟩
  have := mul_nonneg hc (hC.2 n loc a)
  simp only [mul_sum] at this
  exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- **Pullback**: `C(φ x, φ y)` is PSD whenever `C` is. -/
theorem IsPSDKernel.comp {T : Type*} {C : S → S → ℝ} (hC : IsPSDKernel C) (φ : T → S) :
    IsPSDKernel (fun x y => C (φ x) (φ y)) :=
  ⟨fun _ _ => hC.1 _ _, fun n loc a => hC.2 n (φ ∘ loc) a⟩

/-- **Rescaling** `f(x) C(x, y) f(y)`. -/
theorem IsPSDKernel.mul_left_right {C : S → S → ℝ} (hC : IsPSDKernel C) (f : S → ℝ) :
    IsPSDKernel (fun s t => f s * C s t * f t) := by
  refine ⟨fun s t => by beta_reduce; rw [hC.1]; ring, fun n loc a => ?_⟩
  have := hC.2 n loc (fun i => a i * f (loc i))
  exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- The constant kernel `1`. -/
theorem isPSDKernel_one : IsPSDKernel (fun (_ _ : S) => (1 : ℝ)) := constKernel_isPSDKernel zero_le_one

/-- **Feature maps**: `⟪φ x, φ y⟫` is PSD. -/
theorem isPSDKernel_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : S → E) :
    IsPSDKernel (fun x y => @inner ℝ E _ (φ x) (φ y)) := by
  rw [isPSDKernel_iff_posSemidef]
  intro n loc
  exact posSemidef_gram ℝ (φ ∘ loc)

/-- **Schur product**: pointwise products of PSD kernels are PSD. -/
theorem IsPSDKernel.mul {C D : S → S → ℝ} (hC : IsPSDKernel C) (hD : IsPSDKernel D) :
    IsPSDKernel (fun s t => C s t * D s t) := by
  rw [isPSDKernel_iff_posSemidef] at hC hD ⊢
  intro n loc
  exact (hC n loc).hadamard (hD n loc)

theorem IsPSDKernel.pow {C : S → S → ℝ} (hC : IsPSDKernel C) (k : ℕ) :
    IsPSDKernel (fun s t => C s t ^ k) := by
  induction k with
  | zero => simpa using (isPSDKernel_one : IsPSDKernel (fun (_ _ : S) => (1 : ℝ)))
  | succ k ih => simpa [pow_succ] using ih.mul hC

/-- **Pointwise limits** of PSD kernels are PSD. -/
theorem isPSDKernel_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {C : ι → S → S → ℝ}
    (hC : ∀ k, IsPSDKernel (C k)) {D : S → S → ℝ}
    (hlim : ∀ s t, Filter.Tendsto (fun k => C k s t) l (nhds (D s t))) : IsPSDKernel D := by
  refine ⟨fun s t => tendsto_nhds_unique (hlim s t) ?_, fun n loc a => ?_⟩
  · simpa [(hC _).1 t s] using hlim t s
  · have ht : Filter.Tendsto (fun k => ∑ i, ∑ j, a i * a j * C k (loc i) (loc j)) l
        (nhds (∑ i, ∑ j, a i * a j * D (loc i) (loc j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hlim _ _).const_mul _
    exact ge_of_tendsto' ht fun k => (hC k).2 n loc a

/-- **The exponential of a PSD kernel is PSD**: `exp C = Σₖ Cᵏ/k!`. -/
theorem IsPSDKernel.exp {C : S → S → ℝ} (hC : IsPSDKernel C) :
    IsPSDKernel (fun s t => Real.exp (C s t)) := by
  refine ⟨fun s t => by beta_reduce; rw [hC.1], fun n loc a => ?_⟩
  have hs : ∀ x : ℝ, HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := fun x => by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hsum : HasSum (fun k : ℕ => ∑ i, ∑ j, a i * a j * (C (loc i) (loc j) ^ k / k.factorial))
      (∑ i, ∑ j, a i * a j * Real.exp (C (loc i) (loc j))) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hs _).mul_left _
  refine hsum.nonneg fun k => ?_
  have := ((hC.pow k).smul (c := 1 / k.factorial) (by positivity)).2 n loc a
  exact le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- **Measures of intersections** are PSD (the covariance of indicator
functions). -/
theorem isPSDKernel_measure_inter {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : S → Set α)
    (hA : ∀ s, MeasurableSet (A s)) (hfin : ∀ s, μ (A s) ≠ ⊤) :
    IsPSDKernel (fun s t => μ.real (A s ∩ A t)) := by
  rw [isPSDKernel_iff_posSemidef]
  intro n loc
  exact posSemidef_matrix_measure_inter (fun j => hA (loc j)) (fun j => hfin (loc j))

/-! ## Gaussian and exponential kernels -/

/-- **The Gaussian kernel is PSD on every real inner product space**:
`exp(−‖x − y‖²) = exp(−‖x‖²) exp(2⟪x, y⟫) exp(−‖y‖²)`. -/
theorem isPSDKernel_gaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsPSDKernel (fun x y : E => Real.exp (-‖x - y‖ ^ 2)) := by
  have h := (((isPSDKernel_inner (id : E → E)).smul (c := 2) (by norm_num)).exp).mul_left_right
    (fun x => Real.exp (-‖x‖ ^ 2))
  refine ⟨fun x y => by beta_reduce; rw [norm_sub_rev], fun n loc a => ?_⟩
  have := h.2 n loc a
  refine le_of_le_of_eq this (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  congr 1
  beta_reduce
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1; simp; ring

/-- **Anisotropic Gaussian kernels** `exp(−‖A(x − y)‖²)` for a linear map `A`
(scales, rotations, stretchings, projections), PSD on any real vector space
mapped linearly into an inner product space. -/
theorem isPSDKernel_gaussian_comp {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : V →ₗ[ℝ] E) :
    IsPSDKernel (fun x y : V => Real.exp (-‖A (x - y)‖ ^ 2)) := by
  have := (isPSDKernel_gaussian E).comp A
  simpa [map_sub] using this

/-- The kernel `exp(2 min(s, t))` on `ℝ`: the measure of `(−∞, min(s,t)]`
under the density `2 exp(2u)`. -/
theorem isPSDKernel_exp_two_min : IsPSDKernel (fun s t : ℝ => Real.exp (2 * min s t)) := by
  set ν : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (2 * Real.exp (2 * u))
  have hint : ∀ c : ℝ, IntegrableOn (fun u => 2 * Real.exp (2 * u)) (Set.Iic c) volume := fun c =>
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) c).const_mul 2
  have hν : ∀ c : ℝ, ν.real (Set.Iic c) = Real.exp (2 * c) := fun c => by
    simp only [ν, measureReal_def]
    rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal (hint c)
      (Filter.Eventually.of_forall fun u => by positivity), integral_const_mul,
      integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2)]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  have hfin : ∀ c : ℝ, ν (Set.Iic c) ≠ ⊤ := fun c => by
    simp only [ν]
    rw [withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal (hint c)
      (Filter.Eventually.of_forall fun u => by positivity)]
    exact ENNReal.ofReal_ne_top
  have := isPSDKernel_measure_inter ν (fun s => Set.Iic s) (fun _ => measurableSet_Iic) hfin
  refine ⟨fun s t => by beta_reduce; rw [min_comm], fun n loc a => ?_⟩
  refine le_of_le_of_eq (this.2 n loc a) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  beta_reduce
  rw [Set.Iic_inter_Iic, hν]

/-- **The exponential kernel is PSD on `ℝ`**: `exp(−|s − t|) =
exp(−s) exp(2 min(s, t)) exp(−t)`. -/
theorem isPSDKernel_exp_abs : IsPSDKernel (fun s t : ℝ => Real.exp (-|s - t|)) := by
  have h := isPSDKernel_exp_two_min.mul_left_right (fun s => Real.exp (-s))
  refine ⟨fun s t => by beta_reduce; rw [abs_sub_comm], fun n loc a => ?_⟩
  refine le_of_le_of_eq (h.2 n loc a) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  congr 1
  beta_reduce
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rcases le_total (loc i) (loc j) with hij | hij
  · rw [min_eq_left hij, abs_of_nonpos (sub_nonpos.mpr hij)]; ring
  · rw [min_eq_right hij, abs_of_nonneg (sub_nonneg.mpr hij)]; ring

/-- **The `ℓ¹` exponential kernel on `ℝⁿ`**, `exp(−Σₖ |xₖ − yₖ|)`, a product of
one-dimensional exponential kernels. (For the Euclidean
`exp(−‖x − y‖)` see `isPSDKernel_exp_norm` in `Variogram/Schoenberg.lean`.) -/
theorem isPSDKernel_exp_l1 (n : ℕ) :
    IsPSDKernel (fun x y : Fin n → ℝ => Real.exp (-∑ k, |x k - y k|)) := by
  induction n with
  | zero => simpa using (isPSDKernel_one : IsPSDKernel (fun (_ _ : Fin 0 → ℝ) => (1 : ℝ)))
  | succ n ih =>
    have h1 := isPSDKernel_exp_abs.comp (fun x : Fin (n + 1) → ℝ => x 0)
    have h2 := ih.comp (fun x : Fin (n + 1) → ℝ => Fin.tail x)
    have := h1.mul h2
    refine ⟨fun x y => by simp only [abs_sub_comm], fun m loc a => ?_⟩
    refine le_of_le_of_eq (this.2 m loc a) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    congr 1
    beta_reduce
    rw [← Real.exp_add, Fin.sum_univ_succ]
    simp [Fin.tail]
    ring

/-! ## Decay does not imply validity -/

/-- A step function of the distance on `ℝ`: nonincreasing, but not PSD. -/
noncomputable def stepKernel (s t : ℝ) : ℝ := if s = t then 1 else if |s - t| ≤ 1 then 9 / 10 else 0

theorem stepKernel_antitone : ∀ s t u : ℝ, |s - t| ≤ |s - u| → stepKernel s u ≤ stepKernel s t := by
  intro s t u h
  unfold stepKernel
  by_cases hst : s = t
  · subst hst; split_ifs <;> (simp_all; try norm_num)
  · have ht : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hsu : s ≠ u := fun e => by
      have : |s - u| = 0 := by rw [e, sub_self, abs_zero]
      linarith
    simp only [hst, hsu, ↓reduceIte]
    split_ifs with h1 h2 <;> first | exact absurd (h.trans h1) h2 | norm_num

/-- **Distance decay does not imply positive semidefiniteness.** -/
theorem decay_not_psd : ¬ IsPSDKernel stepKernel := by
  rintro ⟨-, h⟩
  have := h 3 ![0, 1, 2] ![2, -3, 2]
  simp [Fin.sum_univ_three, stepKernel] at this
  norm_num at this

end SpatialStatistics
