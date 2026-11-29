import LeanSpatialStatistics.Foundations.Basic

/-!
# Sums over all relabellings

The random permutation (randomisation) model of spatial statistics assigns the
observed values to the units by a uniformly random permutation `σ`. Its means
are sums over all `n!` permutations divided by `n!`. Two facts do all the
work: the sum over `σ` of `f (σ i)` does not depend on `i`, and the sum of
`f (σ i) (σ j)` does not depend on the pair `i ≠ j`
(`sum_perm_single_eq`, `sum_perm_pair_eq`). Summing over all positions then
gives `n · Σ_σ f (σ i) = n! · Σₐ f a` and
`n (n − 1) · Σ_σ f (σ i) (σ j) = n! · Σ_{a ≠ b} f a b`.
-/

namespace SpatialStatistics

open Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Some permutation sends `i'` to `i` and `j'` to `j`, for `i ≠ j`, `i' ≠ j'`. -/
theorem exists_perm_pair {i j i' j' : ι} (h : i ≠ j) (h' : i' ≠ j') :
    ∃ τ : Perm ι, τ i' = i ∧ τ j' = j := by
  set τ₁ := swap i' i
  have h1 : τ₁ i' = i := swap_apply_left i' i
  have hj1 : τ₁ j' ≠ i := fun e => h' (τ₁.injective (h1.trans e.symm))
  refine ⟨τ₁.trans (swap (τ₁ j') j), ?_, ?_⟩
  · rw [Equiv.trans_apply, h1]
    exact swap_apply_of_ne_of_ne (Ne.symm hj1) h
  · rw [Equiv.trans_apply]
    exact swap_apply_left _ _

theorem sum_perm_single_eq (f : ι → ℝ) (i i' : ι) :
    ∑ σ : Perm ι, f (σ i) = ∑ σ : Perm ι, f (σ i') := by
  refine Fintype.sum_equiv (Equiv.mulRight (swap i' i)) _ _ fun σ => ?_
  simp [Perm.mul_apply, swap_apply_left]

theorem sum_perm_pair_eq (f : ι → ι → ℝ) {i j i' j' : ι} (h : i ≠ j) (h' : i' ≠ j') :
    ∑ σ : Perm ι, f (σ i) (σ j) = ∑ σ : Perm ι, f (σ i') (σ j') := by
  obtain ⟨τ, hi, hj⟩ := exists_perm_pair h h'
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  simp [Perm.mul_apply, hi, hj]

/-- `n · Σ_σ f (σ i) = n! · Σₐ f a`. -/
theorem card_mul_sum_perm_single (f : ι → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * ∑ σ : Perm ι, f (σ i) = (Fintype.card ι).factorial * ∑ a, f a := by
  have h1 : ∑ i' : ι, ∑ σ : Perm ι, f (σ i') = (Fintype.card ι : ℝ) * ∑ σ : Perm ι, f (σ i) := by
    rw [sum_congr rfl fun i' _ => sum_perm_single_eq f i' i]; simp
  have h2 : ∑ i' : ι, ∑ σ : Perm ι, f (σ i') = (Fintype.card ι).factorial * ∑ a, f a := by
    rw [sum_comm, sum_congr rfl fun σ _ => Equiv.sum_comp σ f]
    simp [Fintype.card_perm]
  rw [← h1, h2]

/-- Off-diagonal sums: `Σ_b [b ≠ a] g b = Σ_b g b − g a`. -/
theorem sum_ite_ne (g : ι → ℝ) (a : ι) :
    ∑ b, (if b = a then 0 else g b) = ∑ b, g b - g a := by
  have : ∀ b, (if b = a then 0 else g b) = g b - if b = a then g b else 0 := fun b => by
    split_ifs <;> simp
  rw [sum_congr rfl fun b _ => this b, sum_sub_distrib]
  congr 1
  rw [sum_ite_eq']; simp

/-- `n (n − 1) · Σ_σ f (σ i) (σ j) = n! · Σ_{a ≠ b} f a b` for `i ≠ j`. -/
theorem card_mul_sum_perm_pair (f : ι → ι → ℝ) {i j : ι} (h : i ≠ j) :
    (Fintype.card ι : ℝ) * (Fintype.card ι - 1) * ∑ σ : Perm ι, f (σ i) (σ j) =
      (Fintype.card ι).factorial * ∑ a, ∑ b, if b = a then 0 else f a b := by
  set T := ∑ σ : Perm ι, f (σ i) (σ j)
  have hall : ∀ i' j' : ι, (if j' = i' then 0 else ∑ σ : Perm ι, f (σ i') (σ j')) =
      if j' = i' then 0 else T := fun i' j' => by
    split_ifs with e
    · rfl
    · exact sum_perm_pair_eq f (Ne.symm e) h
  have hcount : ∑ i' : ι, ∑ j' : ι, (if j' = i' then (0 : ℝ) else T) =
      (Fintype.card ι : ℝ) * (Fintype.card ι - 1) * T := by
    simp only [sum_ite_ne, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hswap : ∑ i' : ι, ∑ j' : ι, (if j' = i' then 0 else ∑ σ : Perm ι, f (σ i') (σ j')) =
      (Fintype.card ι).factorial * ∑ a, ∑ b, if b = a then 0 else f a b := by
    have e : ∀ i' j' : ι, (if j' = i' then 0 else ∑ σ : Perm ι, f (σ i') (σ j')) =
        ∑ σ : Perm ι, if σ j' = σ i' then 0 else f (σ i') (σ j') := fun i' j' => by
      by_cases e : j' = i'
      · subst e; simp
      · simp only [e, ↓reduceIte]
        exact sum_congr rfl fun σ _ => by
          have hne : ¬ σ j' = σ i' := fun e' => e (σ.injective e')
          simp only [hne, ↓reduceIte]
    simp only [e]
    calc ∑ i' : ι, ∑ j' : ι, ∑ σ : Perm ι, (if σ j' = σ i' then 0 else f (σ i') (σ j'))
        = ∑ i' : ι, ∑ σ : Perm ι, ∑ j' : ι, (if σ j' = σ i' then 0 else f (σ i') (σ j')) :=
          sum_congr rfl fun i' _ => sum_comm
      _ = ∑ σ : Perm ι, ∑ i' : ι, ∑ j' : ι, (if σ j' = σ i' then 0 else f (σ i') (σ j')) :=
          sum_comm
      _ = ∑ σ : Perm ι, ∑ a, ∑ b, (if b = a then 0 else f a b) := by
          refine sum_congr rfl fun σ _ => ?_
          rw [← Equiv.sum_comp σ fun a => ∑ b, (if b = a then 0 else f a b)]
          exact sum_congr rfl fun i' _ => Equiv.sum_comp σ fun b => if b = σ i' then 0 else f (σ i') b
      _ = _ := by simp [Fintype.card_perm]
  rw [← hcount, ← hswap]
  exact sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => (hall i' j').symm

/-- `Σ_{a ≠ b} cₐ c_b = −Σ cₐ²` for centred values. -/
theorem sum_offDiag_centered [Nonempty ι] (z : ι → ℝ) :
    ∑ a, ∑ b, (if b = a then 0 else centered z a * centered z b) = -sumSq z := by
  have h0 := sum_centered z
  simp only [sum_ite_ne, ← mul_sum, h0, mul_zero, zero_sub, sum_neg_distrib, sumSq, sq]

end SpatialStatistics
