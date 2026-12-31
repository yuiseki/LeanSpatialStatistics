import Mathlib

/-!
# Areas by random points

Throw `n` independent points into a box, count those that fall into a set and multiply the share by the area of
the box. With `p` the probability that a point falls into the set:

* `integral_hitShare`, `variance_hitShare`: the share has the mean `p` and the variance `p (1 - p) / n`.
* `hitShare_tail`: **it is off by `t` or more with probability at most `2 exp (-2 n t²)`** (Hoeffding), whatever
  the set.
* `measure_no_hit`, `measure_no_hit_le`: **no point falls into the set with probability `(1 - p)ⁿ ≤ exp (-n p)`.**
  So when two shapes are compared and no point tells them apart, their difference is small, not empty.
* `mul_cond_eq`: for points uniform in the box, the area of the box times `p` is the area of the part of the
  set in the box.

The points are any random elements with a common law, so this holds on the plane and on the sphere.
-/

namespace SpatialStatistics.MonteCarlo

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure S} {n : ℕ} {X : Fin n → Ω → S} {A : Set S}

/-- `1` for a point in the set, `0` for one outside. -/
noncomputable def hit (A : Set S) (x : S) : ℝ := A.indicator (fun _ => 1) x

/-- The share of the points that fall into the set. -/
noncomputable def hitShare (X : Fin n → Ω → S) (A : Set S) (ω : Ω) : ℝ := (∑ i, hit A (X i ω)) / n

theorem measurable_hit (hA : MeasurableSet A) : Measurable (hit A) := measurable_const.indicator hA

omit [MeasurableSpace S] in
theorem hit_mem_Icc (x : S) : hit A x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit; by_cases h : x ∈ A <;> simp [h]

omit [MeasurableSpace S] in
theorem hit_sq (x : S) : hit A x ^ 2 = hit A x := by
  unfold hit; by_cases h : x ∈ A <;> simp [h]

section

variable (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = Q) (hA : MeasurableSet A)
include hX hlaw hA

omit [IsProbabilityMeasure P] in
theorem integral_hit (i : Fin n) : ∫ ω, hit A (X i ω) ∂P = Q.real A := by
  rw [← integral_map (hX i).aemeasurable (measurable_hit hA).aestronglyMeasurable, hlaw i]
  simp only [hit]
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

omit hlaw in
theorem memLp_hit (i : Fin n) : MemLp (fun ω => hit A (X i ω)) 2 P :=
  MemLp.of_bound ((measurable_hit hA).comp (hX i)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
    obtain ⟨h0, h1⟩ := hit_mem_Icc (A := A) (X i ω)
    rwa [Real.norm_eq_abs, abs_of_nonneg h0])

/-- **The share is right on average.** -/
theorem integral_hitShare (hn : 0 < n) : ∫ ω, hitShare X A ω ∂P = Q.real A := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [hitShare]
  rw [integral_div, integral_finsetSum _ fun i _ => (memLp_hit hX hA i).integrable one_le_two]
  simp only [integral_hit hX hlaw hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem variance_hit (i : Fin n) : variance (fun ω => hit A (X i ω)) P = Q.real A * (1 - Q.real A) := by
  rw [variance_eq_sub (memLp_hit hX hA i)]
  have : (fun ω => hit A (X i ω)) ^ 2 = fun ω => hit A (X i ω) := by
    funext ω; exact hit_sq _
  rw [this, integral_hit hX hlaw hA]; ring

/-- **The variance of the share is `p (1 - p) / n`.** -/
theorem variance_hitShare (hind : iIndepFun X P) (hn : 0 < n) :
    variance (hitShare X A) P = Q.real A * (1 - Q.real A) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hind' : iIndepFun (fun i ω => hit A (X i ω)) P := hind.comp (fun _ => hit A) fun _ => measurable_hit hA
  have e : hitShare X A = fun ω => (n : ℝ)⁻¹ * (∑ i, fun ω => hit A (X i ω)) ω := by
    funext ω; simp only [hitShare, Finset.sum_apply]; ring
  rw [e, variance_const_mul, IndepFun.variance_sum (fun i _ => memLp_hit hX hA i)
    fun i _ j _ hij => hind'.indepFun hij]
  simp only [variance_hit hX hlaw hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- One side of the bound. -/
theorem hitShare_upper_tail (hind : iIndepFun X P) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ hitShare X A ω - Q.real A} ≤ exp (-2 * n * t ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hind' : iIndepFun (fun i ω => hit A (X i ω) - Q.real A) P :=
    hind.comp (fun _ x => hit A x - Q.real A) fun _ => (measurable_hit hA).sub_const _
  have hsub : ∀ i ∈ (univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ω => hit A (X i ω) - Q.real A) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun i _ => by
    have := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω => hit A (X i ω)) (a := 0) (b := 1)
      ((measurable_hit hA).comp (hX i)).aemeasurable (Filter.Eventually.of_forall fun ω => hit_mem_Icc _)
    rwa [integral_hit hX hlaw hA] at this
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hsub (ε := n * t) (by positivity)
  have hset : {ω | t ≤ hitShare X A ω - Q.real A} = {ω | n * t ≤ ∑ i, (hit A (X i ω) - Q.real A)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hitShare, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hn', le_sub_iff_add_le]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine h.trans_eq ?_
  congr 1
  simp only [sub_zero, nnnorm_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The share is off by `t` or more with probability at most `2 exp (-2 n t²)`.** -/
theorem hitShare_tail (hind : iIndepFun X P) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hitShare X A ω - Q.real A|} ≤ 2 * exp (-2 * n * t ^ 2) := by
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [← hlaw ⟨0, hn⟩, Measure.map_apply (hX _) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := hitShare_upper_tail hX hlaw hA hind hn ht
  have h2 := hitShare_upper_tail hX hlaw hA.compl hind hn ht
  have hcompl : ∀ ω, hitShare X Aᶜ ω - Q.real Aᶜ = -(hitShare X A ω - Q.real A) := fun ω => by
    have hh : ∀ x, hit Aᶜ x = 1 - hit A x := fun x => by
      unfold hit; by_cases h : x ∈ A <;> simp [h]
    simp only [hitShare, hh, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [probReal_compl_eq_one_sub hA, sub_div, div_self hn']; ring
  simp only [hcompl] at h2
  have hsub : {ω | t ≤ |hitShare X A ω - Q.real A|} ⊆
      {ω | t ≤ hitShare X A ω - Q.real A} ∪ {ω | t ≤ -(hitShare X A ω - Q.real A)} := fun ω h => by
    have h' : t ≤ |hitShare X A ω - Q.real A| := h
    exact le_abs.mp h'
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **No point falls into the set with probability `(1 - p)ⁿ`.** -/
theorem measure_no_hit (hind : iIndepFun X P) : P.real {ω | ∀ i, X i ω ∉ A} = (1 - Q.real A) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [← hlaw ⟨0, hn⟩, Measure.map_apply (hX _) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have e : {ω | ∀ i, X i ω ∉ A} = ⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' Aᶜ := by ext ω; simp
  rw [e, measureReal_def, hind.measure_inter_preimage_eq_mul univ (sets := fun _ => Aᶜ) fun _ _ => hA.compl,
    ENNReal.toReal_prod]
  have : ∀ i, (P (X i ⁻¹' Aᶜ)).toReal = 1 - Q.real A := fun i => by
    rw [← Measure.map_apply (hX i) hA.compl, hlaw i, ← measureReal_def, probReal_compl_eq_one_sub hA]
  rw [prod_congr rfl fun i _ => this i, prod_const, card_univ, Fintype.card_fin]

/-- **At most `exp (-n p)`.** -/
theorem measure_no_hit_le (hind : iIndepFun X P) (hp : Q.real A ≤ 1) :
    P.real {ω | ∀ i, X i ω ∉ A} ≤ exp (-(n * Q.real A)) := by
  rw [measure_no_hit hX hlaw hA hind]
  calc (1 - Q.real A) ^ n ≤ exp (-Q.real A) ^ n :=
        pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) n
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

end

/-- **For points uniform in the box** the area of the box times the probability is the area in the box. -/
theorem mul_cond_eq {μ : Measure S} {B : Set S} (hB : MeasurableSet B) (h0 : μ B ≠ 0) (hf : μ B ≠ ⊤) (A : Set S) :
    μ.real B * (μ[|B]).real A = μ.real (B ∩ A) := by
  have : μ.real B ≠ 0 := by rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨h0, hf⟩
  rw [measureReal_def (μ := μ[|B]), cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, mul_inv_cancel_left₀ this]

end SpatialStatistics.MonteCarlo
