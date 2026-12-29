import LeanSpatialStatistics.PointProcess.Basic

/-!
# The Poisson point process on a window

A Poisson number `N ~ Po(r)` of independent points with common law `Q`, on the
sample space `ℕ × (ℕ → α)` (`poissonProcess r Q`): the realised pattern is the
first `N` terms of the sequence. The intensity measure is `r • Q`.
`windowProcess lam μ W` is the homogeneous case, `r = lam μ(W)` and `Q` uniform
in a window `W` with `0 < μ(W) < ∞`.

* `integral_exp_sum`: the characteristic functional
  `E exp(i ∑ g(Xᵢ)) = exp(r (∫ exp(i g) dQ − 1))`.
* **Counts in disjoint sets are independent** (`iIndepFun_count`) **and
  Poisson** with mean `r Q(A)` (`map_count`), so complete spatial randomness is
  not only a statement conditional on the number of points.
* `lintegral_mul_poissonMeasure`: `E[N g(N)] = r E[g(N + 1)]`, whence the first
  two factorial moments of the Poisson law.
* **Campbell's formula** (`lintegral_sum`) and its second-order version
  (`lintegral_pairSum`): sums over points and over ordered pairs of distinct
  points have expectations `r ∫ f dQ` and `r² ∬ f dQ dQ`.
* **Ripley's K-function** (`ripleyK`, `ripleyK_windowProcess`): with reference
  points in `B` whose `s`-neighbourhoods stay in the window (minus sampling, so
  no edge correction is needed), `K(s)` is the volume of a ball of radius `s`,
  i.e. `K(s) = π s²` in the plane (`ripleyK_plane`).

These are statements about the model, not about estimators from one pattern.
-/

namespace SpatialStatistics.Poisson

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ## The Poisson law on `ℕ` -/

theorem lintegral_poissonMeasure (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂(poissonMeasure r) =
      ∑' n, ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) * g n := by
  rw [poissonMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- **`E[N g(N)] = r E[g(N + 1)]`** for `N ~ Po(r)`. -/
theorem lintegral_mul_poissonMeasure (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * g n ∂(poissonMeasure r) = r * ∫⁻ n, g (n + 1) ∂(poissonMeasure r) := by
  rw [lintegral_poissonMeasure, lintegral_poissonMeasure, tsum_eq_zero_add' ENNReal.summable,
    ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  have h : ENNReal.ofReal (Real.exp (-r) * r ^ (n + 1) / (n + 1).factorial) * ((n + 1 : ℕ) : ℝ≥0∞) =
      r * ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) := by
    rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_coe_nnreal (p := r),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [← mul_assoc, h, mul_assoc]

/-- The mean of the Poisson law. -/
theorem lintegral_id_poissonMeasure (r : ℝ≥0) : ∫⁻ n, (n : ℝ≥0∞) ∂(poissonMeasure r) = r := by
  have := lintegral_mul_poissonMeasure r fun _ => 1
  simpa using this

/-- The second factorial moment of the Poisson law. -/
theorem lintegral_descFactorial_two_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n, (n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞) ∂(poissonMeasure r) = r ^ 2 := by
  rw [lintegral_mul_poissonMeasure r fun n => ((n - 1 : ℕ) : ℝ≥0∞)]
  simp only [Nat.add_sub_cancel]
  rw [lintegral_id_poissonMeasure, sq]

/-! ## The process -/

variable {α : Type*} [MeasurableSpace α]

/-- A Poisson number of independent points with law `Q`. -/
noncomputable def poissonProcess (r : ℝ≥0) (Q : Measure α) [IsProbabilityMeasure Q] :
    Measure (ℕ × (ℕ → α)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ => Q)

instance (r : ℝ≥0) (Q : Measure α) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (poissonProcess r Q) := by
  unfold poissonProcess; infer_instance

/-- The number of points of the pattern in `A`. -/
noncomputable def count (A : Set α) (ω : ℕ × (ℕ → α)) : ℕ := by
  classical
  exact ((range ω.1).filter fun i => ω.2 i ∈ A).card

omit [MeasurableSpace α] in
theorem count_eq_sum (A : Set α) (ω : ℕ × (ℕ → α)) :
    (count A ω : ℝ) = ∑ i ∈ range ω.1, A.indicator (fun _ => (1 : ℝ)) (ω.2 i) := by
  classical
  simp [count, Set.indicator_apply, Finset.sum_boole]

/-- A sum over the points of the pattern is measurable. -/
theorem measurable_sum_points {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] {f : α → M} (hf : Measurable f) :
    Measurable fun ω : ℕ × (ℕ → α) => ∑ i ∈ range ω.1, f (ω.2 i) :=
  measurable_from_prod_countable_right fun n =>
    Finset.measurable_fun_sum (range n) fun i _ => hf.comp (measurable_pi_apply i)

theorem measurable_count {A : Set α} (hA : MeasurableSet A) :
    Measurable (count A) := by
  have h : Measurable fun ω => (count A ω : ℝ) := by
    simp only [count_eq_sum]
    exact measurable_sum_points (measurable_const.indicator hA)
  have h2 := Nat.measurable_floor.comp h
  simpa [Function.comp_def] using h2

section Law

variable (r : ℝ≥0) (Q : Measure α) [IsProbabilityMeasure Q]

/-- **The characteristic functional of the Poisson process.** -/
theorem integral_exp_sum {g : α → ℝ} (hg : Measurable g) :
    ∫ ω, Complex.exp ((∑ i ∈ range ω.1, g (ω.2 i) : ℝ) * Complex.I) ∂(poissonProcess r Q) =
      Complex.exp (r * (∫ x, Complex.exp (g x * Complex.I) ∂Q - 1)) := by
  set z : ℂ := ∫ x, Complex.exp (g x * Complex.I) ∂Q with hz
  have hm : Measurable fun ω : ℕ × (ℕ → α) =>
      Complex.exp ((∑ i ∈ range ω.1, g (ω.2 i) : ℝ) * Complex.I) := by
    have := measurable_sum_points hg
    fun_prop
  have hint : Integrable (fun ω : ℕ × (ℕ → α) =>
      Complex.exp ((∑ i ∈ range ω.1, g (ω.2 i) : ℝ) * Complex.I)) (poissonProcess r Q) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [poissonProcess, integral_prod _ hint]
  have hinner : ∀ n : ℕ, ∫ x : ℕ → α, Complex.exp ((∑ i ∈ range n, g (x i) : ℝ) * Complex.I)
      ∂(Measure.infinitePi fun _ => Q) = z ^ n := by
    intro n
    have hind : iIndepFun (fun (i : Fin n) (x : ℕ → α) => Complex.exp (g (x i) * Complex.I))
        (Measure.infinitePi fun _ => Q) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => Q)
        (X := fun _ x => Complex.exp (g x * Complex.I)) fun _ => by fun_prop).precomp
          Fin.val_injective
    have h1 : ∀ x : ℕ → α, Complex.exp ((∑ i ∈ range n, g (x i) : ℝ) * Complex.I) =
        ∏ i : Fin n, Complex.exp (g (x i) * Complex.I) := fun x => by
      rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum, Finset.sum_range]
    simp only [h1]
    rw [hind.integral_fun_prod_eq_prod_integral fun i => by
      have : Measurable fun x : ℕ → α => g (x i) := hg.comp (measurable_pi_apply _)
      exact Measurable.aestronglyMeasurable (by fun_prop)]
    have h2 : ∀ i : Fin n, ∫ x : ℕ → α, Complex.exp (g (x i) * Complex.I)
        ∂(Measure.infinitePi fun _ => Q) = z := fun i => by
      have := integral_map (μ := Measure.infinitePi fun _ : ℕ => Q) (φ := fun x => x (i : ℕ))
        (f := fun x => Complex.exp (g x * Complex.I)) (measurable_pi_apply _).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))
      rw [← this, Measure.infinitePi_map_eval]
    simp [h2]
  simp only [hinner]
  rw [integral_poissonMeasure]
  have h3 : ∀ n : ℕ, (Real.exp (-r) * r ^ n / n.factorial : ℝ) • z ^ n =
      Complex.exp (-r) * ((r * z) ^ n / n.factorial) := fun n => by
    rw [Complex.real_smul]
    push_cast
    rw [mul_pow]
    ring
  simp only [h3]
  rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div (r * z), ← Complex.exp_eq_exp_ℂ,
    ← Complex.exp_add]
  congr 1
  ring

/-- The joint characteristic function of the counts in disjoint sets. -/
theorem integral_exp_count {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) (t : ι → ℝ) :
    ∫ ω, Complex.exp ((∑ j, count (A j) ω * t j : ℝ) * Complex.I) ∂(poissonProcess r Q) =
      ∏ j, Complex.exp (r * Q.real (A j) * (Complex.exp (t j * Complex.I) - 1)) := by
  classical
  let g : α → ℝ := fun x => ∑ j, (A j).indicator (fun _ => t j) x
  have hg : Measurable g := Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hA j)
  have h1 : ∀ ω : ℕ × (ℕ → α), (∑ j, count (A j) ω * t j : ℝ) = ∑ i ∈ range ω.1, g (ω.2 i) := by
    intro ω
    simp only [g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [count_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ω.2 i ∈ A j <;> simp [h]
  have h2 : ∀ x, Complex.exp (g x * Complex.I) =
      1 + ∑ j, (A j).indicator (fun _ => Complex.exp (t j * Complex.I) - 1) x := by
    intro x
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      have hne : ∀ k, k ≠ j → x ∉ A k := fun k hk hx =>
        Set.disjoint_left.mp (hd hk) hx hj
      have e1 : g x = t j := by
        simp only [g]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hne k hk]) (by simp)]
        simp [hj]
      rw [e1, Finset.sum_eq_single j (fun k _ hk => by simp [hne k hk]) (by simp)]
      simp [hj]
    · push Not at h
      simp [g, h]
  simp only [h1]
  rw [integral_exp_sum r Q hg, ← Complex.exp_sum]
  congr 1
  have hi : ∀ j ∈ (univ : Finset ι), Integrable
      ((A j).indicator fun _ => Complex.exp (t j * Complex.I) - 1) Q := fun j _ =>
    (integrable_const _).indicator (hA j)
  simp only [h2]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp only [integral_indicator_const _ (hA _), integral_const, probReal_univ, one_smul,
    add_sub_cancel_left, Complex.real_smul, mul_sum, mul_assoc]

/-- **The number of points in `A` is Poisson with mean `r Q(A)`.** -/
theorem map_count {A : Set α} (hA : MeasurableSet A) :
    (poissonProcess r Q).map (count A) = poissonMeasure (r * (Q A).toNNReal) := by
  have hm := measurable_count hA
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  have : IsProbabilityMeasure ((poissonProcess r Q).map (count A)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hc : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have : IsProbabilityMeasure (((poissonProcess r Q).map (count A)).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h := integral_exp_count r Q (ι := Unit) (A := fun _ => A) (fun _ => hA)
    (fun i j hij => (hij rfl).elim) fun _ => t
  rw [charFun_map_cast_poissonMeasure, Measure.map_map hc hm, charFun_apply_real,
    integral_map (hc.comp hm).aemeasurable (by fun_prop)]
  simp only [univ_unique, sum_singleton, prod_singleton] at h
  have e : ((r * (Q A).toNNReal : ℝ≥0) : ℂ) = r * Q.real A := by
    push_cast; rfl
  rw [e, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

/-- **The numbers of points in disjoint sets are independent.** -/
theorem iIndepFun_count {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepFun (fun j => count (A j)) (poissonProcess r Q) := by
  have hc : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have hm : ∀ j, Measurable fun ω => (count (A j) ω : ℝ) := fun j => hc.comp (measurable_count (hA j))
  have hR : iIndepFun (fun j ω => (count (A j) ω : ℝ)) (poissonProcess r Q) := by
    rw [iIndepFun_iff_charFun_pi fun j => (hm j).aemeasurable]
    intro t
    have hv : Measurable fun ω => WithLp.toLp 2 fun j => (count (A j) ω : ℝ) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hm)
    have h := integral_exp_count r Q hA hd t.ofLp
    rw [charFun_apply, integral_map hv.aemeasurable (by fun_prop)]
    have hj : ∀ j, charFun ((poissonProcess r Q).map fun ω => (count (A j) ω : ℝ)) (t j) =
        Complex.exp (r * Q.real (A j) * (Complex.exp (t j * Complex.I) - 1)) := fun j => by
      have := Measure.map_map (μ := poissonProcess r Q) hc (measurable_count (hA j))
      rw [show (fun ω => (count (A j) ω : ℝ)) = Nat.cast ∘ count (A j) from rfl, ← this,
        map_count r Q (hA j), charFun_map_cast_poissonMeasure]
      push_cast
      rfl
    simp only [hj]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [PiLp.inner_apply, mul_comm]
  have h2 := hR.comp (fun _ => (Nat.floor : ℝ → ℕ)) fun _ => Nat.measurable_floor
  simpa [Function.comp_def] using h2

/-! ## Campbell's formulas -/

/-- **Campbell's formula.** -/
theorem lintegral_sum {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∑ i ∈ range ω.1, f (ω.2 i) ∂(poissonProcess r Q) = r * ∫⁻ x, f x ∂Q := by
  rw [poissonProcess, lintegral_prod _ (measurable_sum_points hf).aemeasurable]
  have h : ∀ n : ℕ, ∫⁻ x : ℕ → α, ∑ i ∈ range n, f (x i) ∂(Measure.infinitePi fun _ => Q) =
      n * ∫⁻ x, f x ∂Q := fun n => by
    have hfi : ∀ i ∈ range n, Measurable fun x : ℕ → α => f (x i) := fun i _ =>
      hf.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum _ hfi]
    have h2 : ∀ i : ℕ, ∫⁻ x : ℕ → α, f (x i) ∂(Measure.infinitePi fun _ => Q) = ∫⁻ x, f x ∂Q :=
      fun i => by
        rw [← lintegral_map (g := fun x : ℕ → α => x i) hf (measurable_pi_apply i),
          Measure.infinitePi_map_eval]
    simp [h2]
  simp only [h]
  rw [lintegral_mul_const _ .of_discrete, lintegral_id_poissonMeasure]

/-- The sum of `f` over ordered pairs of distinct points of the pattern. -/
noncomputable def pairSum (f : α × α → ℝ≥0∞) (ω : ℕ × (ℕ → α)) : ℝ≥0∞ :=
  ∑ i ∈ range ω.1, ∑ j ∈ (range ω.1).erase i, f (ω.2 i, ω.2 j)

/-- **The second-order Campbell formula**: the second factorial moment measure
is `r² Q ⊗ Q`. -/
theorem lintegral_pairSum {f : α × α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, pairSum f ω ∂(poissonProcess r Q) = r ^ 2 * ∫⁻ p, f p ∂(Q.prod Q) := by
  have hfm : ∀ i j : ℕ, Measurable fun x : ℕ → α => f (x i, x j) := fun i j =>
    hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hm : Measurable (pairSum f) := measurable_from_prod_countable_right fun n =>
    Finset.measurable_fun_sum (range n) fun i _ =>
      Finset.measurable_fun_sum ((range n).erase i) fun j _ => hfm i j
  rw [poissonProcess, lintegral_prod _ hm.aemeasurable]
  have h : ∀ n : ℕ, ∫⁻ x : ℕ → α, pairSum f (n, x) ∂(Measure.infinitePi fun _ => Q) =
      n * ((n - 1 : ℕ) : ℝ≥0∞) * ∫⁻ p, f p ∂(Q.prod Q) := fun n => by
    simp only [pairSum]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hfm i j]
    have h2 : ∀ i ∈ range n, ∫⁻ x : ℕ → α, ∑ j ∈ (range n).erase i, f (x i, x j)
        ∂(Measure.infinitePi fun _ => Q) = ((n - 1 : ℕ) : ℝ≥0∞) * ∫⁻ p, f p ∂(Q.prod Q) := by
      intro i hi
      rw [lintegral_finsetSum _ fun j _ => hfm i j]
      have h3 : ∀ j ∈ (range n).erase i, ∫⁻ x : ℕ → α, f (x i, x j)
          ∂(Measure.infinitePi fun _ => Q) = ∫⁻ p, f p ∂(Q.prod Q) := fun j hj => by
        rw [← Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => Q) (Finset.ne_of_mem_erase hj).symm,
          lintegral_map hf ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_erase_of_mem hi, card_range,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, card_range, nsmul_eq_mul, mul_assoc]
  simp only [h]
  rw [lintegral_mul_const _ .of_discrete, lintegral_descFactorial_two_poissonMeasure]

end Law

/-! ## The homogeneous process on a window -/

section Window

variable (lam : ℝ≥0) (μ : Measure α) (W : Set α)

/-- The uniform law on a window. -/
noncomputable def uniformOn : Measure α := (μ W)⁻¹ • μ.restrict W

/-- A window of finite positive measure. -/
class IsWindow : Prop where
  ne_zero : μ W ≠ 0
  ne_top : μ W ≠ ∞

variable [hW : IsWindow μ W]

instance : IsProbabilityMeasure (uniformOn μ W) := by
  constructor
  rw [uniformOn, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hW.ne_zero hW.ne_top]

/-- **The homogeneous Poisson process of intensity `lam` on the window `W`.** -/
noncomputable def windowProcess : Measure (ℕ × (ℕ → α)) :=
  poissonProcess (lam * (μ W).toNNReal) (uniformOn μ W)

theorem mul_uniformOn (c : ℝ≥0∞) :
    ((lam * (μ W).toNNReal : ℝ≥0) : ℝ≥0∞) * ((μ W)⁻¹ * c) = lam * c := by
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hW.ne_top, mul_assoc, ← mul_assoc (μ W),
    ENNReal.mul_inv_cancel hW.ne_zero hW.ne_top, one_mul]

/-- The number of points in `A` is Poisson with mean `lam μ(A ∩ W)`. -/
theorem map_count_windowProcess {A : Set α} (hA : MeasurableSet A) :
    (windowProcess lam μ W).map (count A) = poissonMeasure (lam * (μ (A ∩ W)).toNNReal) := by
  rw [windowProcess, map_count _ _ hA]
  congr 1
  have hfin : μ (A ∩ W) ≠ ∞ := measure_ne_top_of_subset Set.inter_subset_right hW.ne_top
  rw [← ENNReal.coe_inj, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top _ _), uniformOn,
    Measure.smul_apply, smul_eq_mul, mul_uniformOn, Measure.restrict_apply hA, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hfin]

/-- **Campbell's formula for the homogeneous process.** -/
theorem lintegral_sum_windowProcess {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∑ i ∈ range ω.1, f (ω.2 i) ∂(windowProcess lam μ W) = lam * ∫⁻ x in W, f x ∂μ := by
  rw [windowProcess, lintegral_sum _ _ hf, uniformOn, lintegral_smul_measure, smul_eq_mul,
    mul_uniformOn]

/-- The second-order Campbell formula for the homogeneous process. -/
theorem lintegral_pairSum_windowProcess {f : α × α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, pairSum f ω ∂(windowProcess lam μ W) =
      lam ^ 2 * ∫⁻ x in W, ∫⁻ y in W, f (x, y) ∂μ ∂μ := by
  rw [windowProcess, lintegral_pairSum _ _ hf, lintegral_prod _ hf.aemeasurable]
  simp only [uniformOn, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hW.ne_zero), sq, sq, mul_assoc,
    mul_uniformOn, mul_left_comm, mul_uniformOn, mul_assoc]

end Window

/-! ## Ripley's K-function -/

section Ripley

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The indicator of the ordered pairs with first point in `B` at distance at
most `s`. -/
noncomputable def closePair (B : Set E) (s : ℝ) : E × E → ℝ≥0∞ :=
  {p : E × E | p.1 ∈ B ∧ dist p.2 p.1 ≤ s}.indicator fun _ => 1

/-- **Ripley's K-function by minus sampling**: the expected number of further
points within `s` of a point of the pattern lying in `B`, summed over these
points and normalised by their expected number `lam μ(B)` and by the
intensity. -/
noncomputable def ripleyK (lam : ℝ≥0) (μ : Measure E) (P : Measure (ℕ × (ℕ → E))) (B : Set E)
    (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, pairSum (closePair B s) ω ∂P) / (lam * (lam * μ B))

theorem measurable_closePair {B : Set E} (hB : MeasurableSet B) (s : ℝ) :
    Measurable (closePair B s) := by
  refine measurable_const.indicator ((measurable_fst hB).inter ?_)
  exact measurableSet_le (measurable_snd.dist measurable_fst) measurable_const

/-- **Under complete spatial randomness `K(s)` is the volume of a ball of radius
`s`**, for reference points at distance at least `s` from the outside of the
window. -/
theorem ripleyK_windowProcess {lam : ℝ≥0} (hlam : lam ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    {W B : Set E} [hW : IsWindow μ W] (hB : MeasurableSet B) (hB0 : μ B ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (hBW : ∀ x ∈ B, Metric.closedBall x s ⊆ W) :
    ripleyK lam μ (windowProcess lam μ W) B s = μ (Metric.closedBall 0 s) := by
  have hBsub : B ⊆ W := fun x hx => hBW x hx (Metric.mem_closedBall_self hs)
  have hBt : μ B ≠ ∞ := measure_ne_top_of_subset hBsub hW.ne_top
  have hinner : ∀ x, ∫⁻ y in W, closePair B s (x, y) ∂μ =
      B.indicator (fun _ => μ (Metric.closedBall 0 s)) x := by
    intro x
    by_cases hx : x ∈ B
    · have e : (fun y => closePair B s (x, y)) = (Metric.closedBall x s).indicator fun _ => 1 := by
        funext y
        by_cases hy : dist y x ≤ s <;> simp [closePair, hx, hy]
      rw [e, lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_restrict_of_subset (hBW x hx)]
      simp [hx, Measure.addHaar_closedBall_center]
    · simp [closePair, hx]
  rw [ripleyK, lintegral_pairSum_windowProcess _ _ _ (measurable_closePair hB s)]
  simp only [hinner]
  rw [lintegral_indicator hB, Measure.restrict_restrict_of_subset hBsub, setLIntegral_const, sq,
    mul_assoc, mul_comm (μ (Metric.closedBall 0 s)), ← mul_assoc (lam : ℝ≥0∞) (μ B), ← mul_assoc,
    mul_comm, mul_div_assoc, ENNReal.div_self, mul_one]
  · simp [hlam, hB0]
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hBt)

/-- **`K(s) = π s²` in the plane.** -/
theorem ripleyK_plane {lam : ℝ≥0} (hlam : lam ≠ 0) {W B : Set (EuclideanSpace ℝ (Fin 2))}
    [IsWindow volume W] (hB : MeasurableSet B) (hB0 : volume B ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hBW : ∀ x ∈ B, Metric.closedBall x s ⊆ W) :
    ripleyK lam volume (windowProcess lam volume W) B s = ENNReal.ofReal (Real.pi * s ^ 2) := by
  rw [ripleyK_windowProcess hlam volume hB hB0 hs hBW, EuclideanSpace.volume_closedBall,
    ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (((2 : ℕ) : ℝ) / 2 + 1) = 2 := by norm_num
  simp only [Fintype.card_fin]
  rw [this, Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le]
  ring

end Ripley

end SpatialStatistics.Poisson
