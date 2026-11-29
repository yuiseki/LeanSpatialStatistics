import LeanSpatialStatistics.RandomField.Kernel

/-!
# Block averages: change of support on finite supports

A *block* is a finite set `A` of locations; the block average of a field is
`Z(A) = |A|⁻¹ Σ_{a ∈ A} Z(a)`. Its covariance with another block is the
**block covariance**
`C̄(A, B) = (Σ_{a ∈ A} Σ_{b ∈ B} C(a, b)) / (|A| |B|)` (`blockCov`).

* PSD kernels can be evaluated on any finite index type, not only `Fin n`
  (`IsPSDKernel.quadForm_nonneg`).
* **Block covariances of a PSD kernel form a PSD kernel on blocks**
  (`IsPSDKernel.block`): a randomizer that assigns block values from a
  point-support model by averaging cannot produce an invalid block covariance.
* For a second-order field the variance of a block average is `C̄(A, A)`
  (`variance_blockAvg`).
* **Averaging does not increase variance**: `C̄(A, A)` is at most the mean of
  the point variances `C(a, a)` over `A` (`blockCov_self_le`), from
  `C(a, b) ≤ (C(a, a) + C(b, b))/2` (`IsPSDKernel.le_avg_diag`).
* **The block law is a different law**: for white noise `σ² 1[s = t]` the block
  variance is `σ²/|A|` (`blockCov_whiteNoise_self`); a model fitted at one
  support is not the model at another, so point and block data cannot be
  mixed without the change-of-support map.

Continuous blocks (integrals over regions) need measurability of the field in
the location and Fubini; they are not treated here.
-/

namespace SpatialStatistics

open Finset MeasureTheory ProbabilityTheory

variable {S : Type*}

/-- PSD quadratic forms over any finite index type. -/
theorem IsPSDKernel.quadForm_nonneg {C : S → S → ℝ} (hC : IsPSDKernel C) {ι : Type*} [Fintype ι]
    (loc : ι → S) (a : ι → ℝ) : 0 ≤ ∑ i, ∑ j, a i * a j * C (loc i) (loc j) := by
  let e := Fintype.equivFin ι
  have h := hC.2 (Fintype.card ι) (loc ∘ e.symm) (a ∘ e.symm)
  rw [← e.symm.sum_comp]
  refine h.trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [← e.symm.sum_comp]
  rfl

/-- `C(a, b) ≤ (C(a, a) + C(b, b))/2` for a PSD kernel. -/
theorem IsPSDKernel.le_avg_diag {C : S → S → ℝ} (hC : IsPSDKernel C) (a b : S) :
    C a b ≤ (C a a + C b b) / 2 := by
  have h := hC.2 2 ![a, b] ![1, -1]
  simp [Fin.sum_univ_two] at h
  have := hC.1 a b
  linarith

/-- The block covariance. -/
noncomputable def blockCov (C : S → S → ℝ) (A B : Finset S) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ B, C a b) / (A.card * B.card)

/-- **Block covariances of a PSD kernel are PSD.** -/
theorem IsPSDKernel.block {C : S → S → ℝ} (hC : IsPSDKernel C) : IsPSDKernel (blockCov C) := by
  refine ⟨fun A B => ?_, fun n loc c => ?_⟩
  · simp only [blockCov]
    rw [sum_comm, mul_comm]
    congr 1
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => hC.1 _ _
  · let T := Σ i : Fin n, (loc i)
    have h := hC.quadForm_nonneg (ι := T) (fun x => x.2.1) (fun x => c x.1 / (loc x.1).card)
    refine h.trans_eq ?_
    simp only [T, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [blockCov, sum_div, mul_sum, ← (loc i).sum_coe_sort]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div, mul_sum, ← (loc j).sum_coe_sort]
    refine sum_congr rfl fun b _ => ?_
    ring

/-- The block average of a field. -/
noncomputable def blockAvg {Ω : Type*} (Z : RandomField S Ω) (A : Finset S) (ω : Ω) : ℝ :=
  ∑ a ∈ A, (A.card : ℝ)⁻¹ * Z a ω

/-- **The variance of a block average is the block covariance.** -/
theorem variance_blockAvg {Ω : Type*} [MeasurableSpace Ω] {Z : RandomField S Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hZ : SecondOrder Z μ) (A : Finset S) :
    Var[blockAvg Z A; μ] = blockCov (covFn Z μ) A A := by
  have h := variance_linComb hZ (fun x : A => x.1) (fun _ => (A.card : ℝ)⁻¹)
  have hb : blockAvg Z A = fun ω => ∑ x : A, (A.card : ℝ)⁻¹ * Z x.1 ω := by
    funext ω; rw [blockAvg, ← A.sum_coe_sort]
  rw [hb, h, blockCov, div_eq_mul_inv, sum_mul, ← A.sum_coe_sort]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul, ← A.sum_coe_sort]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_inv]
  ring

/-- **Averaging does not increase variance.** -/
theorem blockCov_self_le {C : S → S → ℝ} (hC : IsPSDKernel C) {A : Finset S} (hA : A.Nonempty) :
    blockCov C A A ≤ (∑ a ∈ A, C a a) / A.card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hsum : ∑ a ∈ A, ∑ b ∈ A, C a b ≤ A.card * ∑ a ∈ A, C a a := by
    calc ∑ a ∈ A, ∑ b ∈ A, C a b ≤ ∑ a ∈ A, ∑ b ∈ A, (C a a + C b b) / 2 :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hC.le_avg_diag a b
      _ = A.card * ∑ a ∈ A, C a a := by
          simp only [add_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]
          ring
  rw [blockCov, div_le_div_iff₀ (mul_pos hn hn) hn]
  nlinarith

/-- **White noise averages to variance `σ²/|A|`.** -/
theorem blockCov_whiteNoise_self [DecidableEq S] (σ2 : ℝ) {A : Finset S} (hA : A.Nonempty) :
    blockCov (whiteNoise σ2) A A = σ2 / A.card := by
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have h : ∀ a ∈ A, ∑ b ∈ A, whiteNoise σ2 a b = σ2 := fun a ha => by simp [whiteNoise, ha]
  rw [blockCov, sum_congr rfl h, sum_const, nsmul_eq_mul]
  field_simp

end SpatialStatistics
