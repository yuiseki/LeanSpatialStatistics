import LeanSpatialStatistics.Autocorrelation.Geary

/-!
# Second moments of Moran's I and Geary's C under random relabelling

The Cliff–Ord randomization variances: all `n!` assignments of the observed
values to the units are averaged. `n ≥ 4`, the weights have zero diagonal and
need not be symmetric.

The fourth-order moments `Σ_σ c_{σi} c_{σj} c_{σk} c_{σl}` of the centred data
depend only on which indices coincide. They follow from one another without
counting tuples: summing over one index gives zero, since `Σ c = 0`, and all
values of that index different from the others contribute equally
(`sum_perm_fresh`).

* `sum_weight_pairs`: a sum `Σ wᵢⱼ wₖₗ F(i,j,k,l)`, `F` depending only on the
  pattern of coincidences, in terms of `S₀ = Σ wᵢⱼ`,
  `S₁ = ½ Σ (wᵢⱼ + wⱼᵢ)²` and `S₂ = Σᵢ (wᵢ. + w.ᵢ)²`.
* `moranI_perm_sq_mean`, `moranI_perm_variance`: the second moment and the
  variance of `I`.
* `gearyC_perm_variance`: the variance of `C`.

`b₂ = n Σ c⁴ / (Σ c²)²` is the sample kurtosis. These are exact finite
identities for the permutation distribution; asymptotic normality is not
claimed.
-/

namespace SpatialStatistics

open Finset Matrix Equiv

variable {ι : Type*} [Fintype ι]

/-- `S₁ = ½ Σᵢⱼ (wᵢⱼ + wⱼᵢ)²`. -/
noncomputable def weightS1 (W : Matrix ι ι ℝ) : ℝ := (∑ i, ∑ j, (W i j + W j i) ^ 2) / 2

/-- `S₂ = Σᵢ (wᵢ. + w.ᵢ)²`, row sum plus column sum. -/
noncomputable def weightS2 (W : Matrix ι ι ℝ) : ℝ := ∑ i, (∑ j, W i j + ∑ j, W j i) ^ 2

/-- The sum of the fourth powers of the centred data. -/
noncomputable def sumFourth (z : ι → ℝ) : ℝ := ∑ i, centered z i ^ 4

/-- The sample kurtosis `n Σ c⁴ / (Σ c²)²`. -/
noncomputable def kurtosis (z : ι → ℝ) : ℝ := Fintype.card ι * sumFourth z / sumSq z ^ 2

variable [DecidableEq ι]

/-! ## Moments of a random relabelling -/

/-- Summing over the label of one more unit `l ∉ T`, when the other factor only
depends on the labels of `T`. -/
theorem sum_perm_fresh (T : Finset ι) {g : Perm ι → ℝ}
    (hg : ∀ l ∉ T, ∀ l' ∉ T, ∀ σ : Perm ι, g (σ * swap l l') = g σ) (h : ι → ℝ) {l : ι}
    (hl : l ∉ T) :
    ((Fintype.card ι : ℝ) - T.card) * ∑ σ, g σ * h (σ l) =
      (∑ σ, g σ) * ∑ a, h a - ∑ k ∈ T, ∑ σ, g σ * h (σ k) := by
  have h1 : ∀ k ∈ Tᶜ, ∑ σ, g σ * h (σ k) = ∑ σ, g σ * h (σ l) := fun k hk => by
    refine Fintype.sum_equiv (Equiv.mulRight (swap l k)) _ _ fun σ => ?_
    rw [Equiv.coe_mulRight, hg l hl k (Finset.mem_compl.mp hk), Perm.mul_apply, swap_apply_left]
  have h2 : ∑ k, ∑ σ, g σ * h (σ k) = (∑ σ, g σ) * ∑ a, h a := by
    rw [sum_comm, sum_mul]
    exact sum_congr rfl fun σ _ => by rw [← mul_sum, Equiv.sum_comp σ h]
  rw [← h2, ← Finset.sum_compl_add_sum T, add_sub_cancel_right, Finset.sum_congr rfl h1, sum_const,
    card_compl, nsmul_eq_mul, Nat.cast_sub T.card_le_univ]

section Moments

variable {c : ι → ℝ} (hc : ∑ a, c a = 0)

omit [Fintype ι] in
theorem mul_swap_apply {l l' i : ι} (h : i ≠ l) (h' : i ≠ l') (σ : Perm ι) :
    (σ * swap l l') i = σ i := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne h h']

include hc in
theorem moment_31 {i j : ι} (hij : i ≠ j) :
    ((Fintype.card ι : ℝ) - 1) * ∑ σ : Perm ι, c (σ i) ^ 3 * c (σ j) =
      -∑ σ : Perm ι, c (σ i) ^ 4 := by
  have h := sum_perm_fresh {i} (g := fun σ => c (σ i) ^ 3) (l := j) (fun l hl l' hl' σ => by
    simp only [mem_singleton] at hl hl'
    rw [mul_swap_apply (Ne.symm hl) (Ne.symm hl')]) c (by simpa using hij.symm)
  rw [hc] at h
  simp only [card_singleton, Nat.cast_one, sum_singleton, mul_zero, zero_sub] at h
  rw [h]
  exact congrArg _ (sum_congr rfl fun σ _ => by ring)

theorem moment_22 (c : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ((Fintype.card ι : ℝ) - 1) * ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) ^ 2 =
      (∑ σ : Perm ι, c (σ i) ^ 2) * (∑ a, c a ^ 2) - ∑ σ : Perm ι, c (σ i) ^ 4 := by
  have h := sum_perm_fresh {i} (g := fun σ => c (σ i) ^ 2) (l := j) (fun l hl l' hl' σ => by
    simp only [mem_singleton] at hl hl'
    rw [mul_swap_apply (Ne.symm hl) (Ne.symm hl')]) (fun a => c a ^ 2) (by simpa using hij.symm)
  simp only [card_singleton, Nat.cast_one, sum_singleton] at h
  rw [h]
  exact congrArg _ (sum_congr rfl fun σ _ => by ring)

include hc in
theorem moment_211 {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((Fintype.card ι : ℝ) - 2) * ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) * c (σ k) =
      -(∑ σ : Perm ι, c (σ i) ^ 3 * c (σ j)) - ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) ^ 2 := by
  have h := sum_perm_fresh {i, j} (g := fun σ => c (σ i) ^ 2 * c (σ j)) (l := k)
    (fun l hl l' hl' σ => by
      simp only [mem_insert, mem_singleton, not_or] at hl hl'
      rw [mul_swap_apply (Ne.symm hl.1) (Ne.symm hl'.1),
        mul_swap_apply (Ne.symm hl.2) (Ne.symm hl'.2)]) c
    (by simp [hik.symm, hjk.symm])
  rw [hc, card_pair hij, sum_pair hij] at h
  push_cast at h
  rw [h, mul_zero, zero_sub, neg_add, ← sub_eq_add_neg]
  congr 1
  · exact congrArg _ (sum_congr rfl fun σ _ => by ring)
  · exact sum_congr rfl fun σ _ => by ring

include hc in
theorem moment_1111 {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hil : i ≠ l)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    ((Fintype.card ι : ℝ) - 3) * ∑ σ : Perm ι, c (σ i) * c (σ j) * c (σ k) * c (σ l) =
      -(∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) * c (σ k)) -
        (∑ σ : Perm ι, c (σ j) ^ 2 * c (σ i) * c (σ k)) -
        ∑ σ : Perm ι, c (σ k) ^ 2 * c (σ i) * c (σ j) := by
  have h := sum_perm_fresh {i, j, k} (g := fun σ => c (σ i) * c (σ j) * c (σ k)) (l := l)
    (fun l hl l' hl' σ => by
      simp only [mem_insert, mem_singleton, not_or] at hl hl'
      rw [mul_swap_apply (Ne.symm hl.1) (Ne.symm hl'.1),
        mul_swap_apply (Ne.symm hl.2.1) (Ne.symm hl'.2.1),
        mul_swap_apply (Ne.symm hl.2.2) (Ne.symm hl'.2.2)]) c
    (by simp [hil.symm, hjl.symm, hkl.symm])
  rw [hc, card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩, sum_insert (by simp [hij, hik]),
    sum_pair hjk] at h
  push_cast at h
  rw [h, mul_zero, zero_sub, neg_add, neg_add, ← sub_eq_add_neg, ← add_sub_assoc,
    ← sub_eq_add_neg]
  congr 1
  · congr 1
    · exact congrArg _ (sum_congr rfl fun σ _ => by ring)
    · exact sum_congr rfl fun σ _ => by ring
  · exact sum_congr rfl fun σ _ => by ring

/-- The averages over all relabellings, with `s₂ = Σ c²` and `s₄ = Σ c⁴`. -/
structure MomentValues (n s₂ s₄ m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁ : ℝ) : Prop where
  h4 : n * m₄ = s₄
  h31 : (n - 1) * m₃₁ = -m₄
  h22 : n * ((n - 1) * m₂₂) = s₂ ^ 2 - s₄
  h211 : (n - 2) * m₂₁₁ = -m₃₁ - m₂₂
  h1111 : (n - 3) * m₁₁₁₁ = -3 * m₂₁₁

omit [Fintype ι] [DecidableEq ι] in
theorem MomentValues.explicit {n s₂ s₄ m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁ : ℝ}
    (hm : MomentValues n s₂ s₄ m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁) (n0 : n ≠ 0) (n1 : n - 1 ≠ 0)
    (n2 : n - 2 ≠ 0) (n3 : n - 3 ≠ 0) :
    m₄ = s₄ / n ∧ m₃₁ = -s₄ / (n * (n - 1)) ∧ m₂₂ = (s₂ ^ 2 - s₄) / (n * (n - 1)) ∧
      m₂₁₁ = (2 * s₄ - s₂ ^ 2) / (n * (n - 1) * (n - 2)) ∧
      m₁₁₁₁ = 3 * (s₂ ^ 2 - 2 * s₄) / (n * (n - 1) * (n - 2) * (n - 3)) := by
  obtain ⟨h4, h31, h22, h211, h1111⟩ := hm
  have e211 : m₂₁₁ * (n * (n - 1) * (n - 2)) = 2 * s₄ - s₂ ^ 2 := by
    linear_combination n * (n - 1) * h211 - n * h31 + h4 - h22
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff n0]; linear_combination h4
  · rw [eq_div_iff (by positivity)]; linear_combination n * h31 - h4
  · rw [eq_div_iff (by positivity)]; linear_combination h22
  · rw [eq_div_iff (by positivity)]; exact e211
  · rw [eq_div_iff (by positivity)]
    linear_combination n * (n - 1) * (n - 2) * h1111 - 3 * e211

include hc in
/-- **The fourth moments of a random relabelling** exist as constants depending
only on the pattern of coincidences. -/
theorem exists_momentValues (hn : 4 ≤ Fintype.card ι) :
    ∃ m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁ : ℝ,
      MomentValues (Fintype.card ι) (∑ a, c a ^ 2) (∑ a, c a ^ 4) m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁ ∧
      (∀ i, ∑ σ : Perm ι, c (σ i) ^ 4 = (Fintype.card ι).factorial * m₄) ∧
      (∀ i j, i ≠ j → ∑ σ : Perm ι, c (σ i) ^ 3 * c (σ j) = (Fintype.card ι).factorial * m₃₁) ∧
      (∀ i j, i ≠ j →
        ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) ^ 2 = (Fintype.card ι).factorial * m₂₂) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) * c (σ k) = (Fintype.card ι).factorial * m₂₁₁) ∧
      ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
        ∑ σ : Perm ι, c (σ i) * c (σ j) * c (σ k) * c (σ l) =
          (Fintype.card ι).factorial * m₁₁₁₁ := by
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set K : ℝ := ((Fintype.card ι).factorial : ℝ)
  set s₂ := ∑ a, c a ^ 2
  set s₄ := ∑ a, c a ^ 4
  have hn4 : (4 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have n0 : n ≠ 0 := by linarith
  have n1 : n - 1 ≠ 0 := by linarith
  have n2 : n - 2 ≠ 0 := by linarith
  have n3 : n - 3 ≠ 0 := by linarith
  let m₄ := s₄ / n
  let m₃₁ := -m₄ / (n - 1)
  let m₂₂ := (s₂ ^ 2 - s₄) / (n * (n - 1))
  let m₂₁₁ := (-m₃₁ - m₂₂) / (n - 2)
  let m₁₁₁₁ := -3 * m₂₁₁ / (n - 3)
  have H4 : ∀ i, ∑ σ : Perm ι, c (σ i) ^ 4 = K * m₄ := fun i => by
    have h := card_mul_sum_perm_single (fun a => c a ^ 4) i
    apply mul_left_cancel₀ n0
    rw [h]; simp only [m₄]; field_simp; rfl
  have H2 : ∀ i, ∑ σ : Perm ι, c (σ i) ^ 2 = K * (s₂ / n) := fun i => by
    have h := card_mul_sum_perm_single (fun a => c a ^ 2) i
    apply mul_left_cancel₀ n0
    rw [h]; field_simp; rfl
  have H31 : ∀ i j, i ≠ j → ∑ σ : Perm ι, c (σ i) ^ 3 * c (σ j) = K * m₃₁ := fun i j hij => by
    apply mul_left_cancel₀ n1
    rw [moment_31 hc hij, H4]; simp only [m₃₁]; field_simp
  have H22 : ∀ i j, i ≠ j → ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) ^ 2 = K * m₂₂ := fun i j hij => by
    apply mul_left_cancel₀ n1
    have e : ∑ a, c a ^ 2 = s₂ := rfl
    rw [moment_22 c hij, H4, H2, e]; simp only [m₂₂, m₄]; field_simp
  have H211 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∑ σ : Perm ι, c (σ i) ^ 2 * c (σ j) * c (σ k) = K * m₂₁₁ := fun i j k hij hik hjk => by
    apply mul_left_cancel₀ n2
    rw [moment_211 hc hij hik hjk, H31 i j hij, H22 i j hij]; simp only [m₂₁₁]; field_simp
  refine ⟨m₄, m₃₁, m₂₂, m₂₁₁, m₁₁₁₁, ⟨?_, ?_, ?_, ?_, ?_⟩, H4, H31, H22, H211, ?_⟩
  · simp only [m₄]; field_simp
  · simp only [m₃₁]; field_simp
  · simp only [m₂₂]; field_simp
  · simp only [m₂₁₁]; field_simp
  · simp only [m₁₁₁₁]; field_simp
  · intro i j k l hij hik hjk hil hjl hkl
    apply mul_left_cancel₀ n3
    rw [moment_1111 hc hij hik hjk hil hjl hkl, H211 i j k hij hik hjk,
      H211 j i k hij.symm hjk hik, H211 k i j hik.symm hjk.symm hij]
    simp only [m₁₁₁₁]; field_simp; ring

end Moments

/-! ## Sums over pairs of links -/

/-- **A double sum over links** of a function that depends only on how the two
links meet: `p` if they join the same two units, `q` if they share exactly one,
`r` if none. -/
theorem sum_weight_pairs {W : Matrix ι ι ℝ} (hW : ZeroDiag W) (F : ι → ι → ι → ι → ℝ) (p q r : ℝ)
    (hp : ∀ i j, i ≠ j → F i j i j = p ∧ F i j j i = p)
    (hq : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      F i j i l = q ∧ F i j l i = q ∧ F i j j l = q ∧ F i j l j = q)
    (hr : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l → F i j k l = r) :
    ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * F i j k l =
      weightS1 W * p + (weightS2 W - 2 * weightS1 W) * q +
        (totalWeight W ^ 2 - weightS2 W + weightS1 W) * r := by
  let δ : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  have key : ∀ i j k l, W i j * W k l * F i j k l =
      W i j * W k l * r + (q - r) * (W i j * W k l * δ i k + W i j * W k l * δ i l +
        W i j * W k l * δ j k + W i j * W k l * δ j l) +
        (p - 2 * q + r) * (W i j * W k l * δ i k * δ j l + W i j * W k l * δ i l * δ j k) := by
    intro i j k l
    by_cases hij : i = j
    · subst hij; simp [hW i]
    by_cases hkl : k = l
    · subst hkl; simp [hW k]
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        simp only [δ, (hp i j hij).1, hij, Ne.symm hij, ite_true, ite_false]; ring
      · simp only [δ, (hq i j l hij hkl hjl).1, hkl, Ne.symm hij, hjl, ite_true, ite_false]; ring
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk
        simp only [δ, (hp i j hij).2, hij, Ne.symm hij, ite_true, ite_false]; ring
      · simp only [δ, (hq i j k hij hik hjk).2.1, hik, Ne.symm hij, hjk, ite_true, ite_false]; ring
    by_cases hjk : j = k
    · subst hjk
      simp only [δ, (hq i j l hij hil hkl).2.2.1, hij, hil, hkl, ite_true, ite_false]; ring
    by_cases hjl : j = l
    · subst hjl
      simp only [δ, (hq i j k hij hik hjk).2.2.2, hik, hij, hjk, ite_true, ite_false]; ring
    simp only [δ, hr i j k l hij hik hjk hil hjl hkl, hik, hil, hjk, hjl, ite_false]; ring
  have e0 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l = totalWeight W ^ 2 := by
    simp only [← mul_sum, ← sum_mul, totalWeight, sq]
  have a1 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ i k = ∑ i, (∑ j, W i j) * ∑ j, W i j := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp [δ, mul_sum, mul_ite, sum_ite_irrel]
  have a2 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ i l = ∑ i, (∑ j, W i j) * ∑ j, W j i := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp [δ, mul_sum]
  have a3 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ j k = ∑ i, (∑ j, W j i) * ∑ j, W i j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp [δ, mul_sum, mul_ite, sum_ite_irrel]
  have a4 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ j l = ∑ i, (∑ j, W j i) * ∑ j, W j i := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp [δ, mul_sum]
  have b1 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ i k * δ j l = ∑ i, ∑ j, W i j * W i j := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [δ]
  have b2 : ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * δ i l * δ j k = ∑ i, ∑ j, W i j * W j i := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [δ]
  have eS2 : weightS2 W = ∑ i, (∑ j, W i j) * ∑ j, W i j + ∑ i, (∑ j, W i j) * ∑ j, W j i +
      ∑ i, (∑ j, W j i) * ∑ j, W i j + ∑ i, (∑ j, W j i) * ∑ j, W j i := by
    simp only [weightS2, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sum_add_distrib]; ring
  have eS1 : weightS1 W = ∑ i, ∑ j, W i j * W i j + ∑ i, ∑ j, W i j * W j i := by
    have hsw : ∑ i, ∑ j, W j i * W j i = ∑ i, ∑ j, W i j * W i j := sum_comm
    have : ∑ i, ∑ j, (W i j + W j i) ^ 2 = ∑ i, ∑ j, W i j * W i j +
        2 * ∑ i, ∑ j, W i j * W j i + ∑ i, ∑ j, W j i * W j i := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [weightS1, this, hsw]; ring
  have hlin : ∀ (a b : ℝ) (f₀ f₁ f₂ f₃ f₄ f₅ f₆ : ι → ι → ι → ι → ℝ),
      ∑ i, ∑ j, ∑ k, ∑ l, (f₀ i j k l * r + a * (f₁ i j k l + f₂ i j k l + f₃ i j k l + f₄ i j k l) +
        b * (f₅ i j k l + f₆ i j k l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, f₀ i j k l) * r + a * (∑ i, ∑ j, ∑ k, ∑ l, f₁ i j k l +
        ∑ i, ∑ j, ∑ k, ∑ l, f₂ i j k l + ∑ i, ∑ j, ∑ k, ∑ l, f₃ i j k l +
        ∑ i, ∑ j, ∑ k, ∑ l, f₄ i j k l) + b * (∑ i, ∑ j, ∑ k, ∑ l, f₅ i j k l +
        ∑ i, ∑ j, ∑ k, ∑ l, f₆ i j k l) := by
    intro a b f₀ f₁ f₂ f₃ f₄ f₅ f₆
    simp only [sum_add_distrib, mul_add, mul_sum, sum_mul]
  simp only [key]
  rw [hlin, e0, a1, a2, a3, a4, b1, b2, eS2, eS1]
  ring

/-! ## Moran's I -/

section Statistics

variable {W : Matrix ι ι ℝ} (z : ι → ℝ)

theorem sum_perm_moranCross_sq (hW : ZeroDiag W) {m₂₂ m₂₁₁ m₁₁₁₁ : ℝ}
    (H22 : ∀ i j, i ≠ j → ∑ σ : Perm ι, centered z (σ i) ^ 2 * centered z (σ j) ^ 2 =
      (Fintype.card ι).factorial * m₂₂)
    (H211 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∑ σ : Perm ι, centered z (σ i) ^ 2 * centered z (σ j) * centered z (σ k) =
        (Fintype.card ι).factorial * m₂₁₁)
    (H1111 : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ∑ σ : Perm ι, centered z (σ i) * centered z (σ j) * centered z (σ k) * centered z (σ l) =
        (Fintype.card ι).factorial * m₁₁₁₁) :
    ∑ σ : Perm ι, moranCross W (z ∘ σ) ^ 2 = (Fintype.card ι).factorial *
      (weightS1 W * m₂₂ + (weightS2 W - 2 * weightS1 W) * m₂₁₁ +
        (totalWeight W ^ 2 - weightS2 W + weightS1 W) * m₁₁₁₁) := by
  let c := centered z
  have h1 : ∀ σ : Perm ι, moranCross W (z ∘ σ) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, W i j * W k l * (c (σ i) * c (σ j) * c (σ k) * c (σ l)) := fun σ => by
    simp only [moranCross, centered_comp_equiv, Function.comp, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  have h2 : ∑ σ : Perm ι, moranCross W (z ∘ σ) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      W i j * W k l * ∑ σ : Perm ι, c (σ i) * c (σ j) * c (σ k) * c (σ l) := by
    simp only [h1, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
  rw [h2, sum_weight_pairs hW (fun i j k l => ∑ σ : Perm ι, c (σ i) * c (σ j) * c (σ k) * c (σ l))
    ((Fintype.card ι).factorial * m₂₂) ((Fintype.card ι).factorial * m₂₁₁)
    ((Fintype.card ι).factorial * m₁₁₁₁)]
  · ring
  · intro i j hij
    rw [← H22 i j hij]
    exact ⟨sum_congr rfl fun σ _ => by ring, sum_congr rfl fun σ _ => by ring⟩
  · intro i j l hij hil hjl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← H211 i j l hij hil hjl]; exact sum_congr rfl fun σ _ => by ring
    · rw [← H211 i j l hij hil hjl]; exact sum_congr rfl fun σ _ => by ring
    · rw [← H211 j i l hij.symm hjl hil]; exact sum_congr rfl fun σ _ => by ring
    · rw [← H211 j i l hij.symm hjl hil]; exact sum_congr rfl fun σ _ => by ring
  · exact H1111

/-- **The second moment of Moran's I under random relabelling** (Cliff–Ord). -/
theorem moranI_perm_sq_mean (hn : 4 ≤ Fintype.card ι) (hW : ZeroDiag W) (hS : totalWeight W ≠ 0)
    (hz : sumSq z ≠ 0) {n : ℝ} (hcard : (Fintype.card ι : ℝ) = n) :
    (∑ σ : Perm ι, moranI W (z ∘ σ) ^ 2) / (Fintype.card ι).factorial =
      (n * ((n ^ 2 - 3 * n + 3) * weightS1 W - n * weightS2 W + 3 * totalWeight W ^ 2) -
        kurtosis z * ((n ^ 2 - n) * weightS1 W - 2 * n * weightS2 W + 6 * totalWeight W ^ 2)) /
        ((n - 1) * (n - 2) * (n - 3) * totalWeight W ^ 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m₄, m₃₁, m₂₂, m₂₁₁, m₁₁₁₁, hm, -, -, H22, H211, H1111⟩ :=
    exists_momentValues (sum_centered z) hn
  have hK : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  have h := sum_perm_moranCross_sq z hW H22 H211 H1111
  have h1 : ∀ σ : Perm ι, moranI W (z ∘ σ) ^ 2 =
      (n / totalWeight W / sumSq z) ^ 2 * moranCross W (z ∘ σ) ^ 2 := fun σ => by
    rw [moranI, sumSq_comp_equiv, hcard]; ring
  simp only [h1]
  rw [← mul_sum, h, kurtosis, hcard]
  have hn4 : (4 : ℝ) ≤ n := by rw [← hcard]; exact_mod_cast hn
  rw [hcard] at hm
  have n0 : n ≠ 0 := by linarith
  have n1 : n - 1 ≠ 0 := by linarith
  have n2 : n - 2 ≠ 0 := by linarith
  have n3 : n - 3 ≠ 0 := by linarith
  obtain ⟨-, -, e22, e211, e1111⟩ := hm.explicit n0 n1 n2 n3
  change m₂₂ = (sumSq z ^ 2 - sumFourth z) / (n * (n - 1)) at e22
  change m₂₁₁ = (2 * sumFourth z - sumSq z ^ 2) / (n * (n - 1) * (n - 2)) at e211
  change m₁₁₁₁ = 3 * (sumSq z ^ 2 - 2 * sumFourth z) / (n * (n - 1) * (n - 2) * (n - 3)) at e1111
  rw [e22, e211, e1111]
  field_simp
  ring

/-- **The randomization variance of Moran's I** (Cliff–Ord): the mean squared
deviation from `−1/(n − 1)` over all relabellings. -/
theorem moranI_perm_variance (hn : 4 ≤ Fintype.card ι) (hW : ZeroDiag W) (hS : totalWeight W ≠ 0)
    (hz : sumSq z ≠ 0) {n : ℝ} (hcard : (Fintype.card ι : ℝ) = n) :
    (∑ σ : Perm ι, (moranI W (z ∘ σ) - -1 / (n - 1)) ^ 2) / (Fintype.card ι).factorial =
      (n * ((n ^ 2 - 3 * n + 3) * weightS1 W - n * weightS2 W + 3 * totalWeight W ^ 2) -
        kurtosis z * ((n ^ 2 - n) * weightS1 W - 2 * n * weightS2 W + 6 * totalWeight W ^ 2)) /
        ((n - 1) * (n - 2) * (n - 3) * totalWeight W ^ 2) - 1 / (n - 1) ^ 2 := by
  have hK : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  rw [← moranI_perm_sq_mean z hn hW hS hz hcard]
  have hmean := moranI_perm_mean z (by omega) hW hS hz
  rw [hcard, div_eq_iff hK] at hmean
  have e : ∑ σ : Perm ι, (moranI W (z ∘ σ) - -1 / (n - 1)) ^ 2 =
      ∑ σ : Perm ι, moranI W (z ∘ σ) ^ 2 - 2 * (-1 / (n - 1)) * ∑ σ : Perm ι, moranI W (z ∘ σ) +
        (Fintype.card ι).factorial * (-1 / (n - 1)) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm,
      nsmul_eq_mul, mul_sum]
    congr 2
    exact sum_congr rfl fun σ _ => by ring
  rw [e, hmean]
  field_simp
  ring

/-! ## Geary's C -/

theorem sum_perm_gearyNum_sq (hW : ZeroDiag W) {m₄ m₃₁ m₂₂ m₂₁₁ m₁₁₁₁ : ℝ}
    (H4 : ∀ i, ∑ σ : Perm ι, centered z (σ i) ^ 4 = (Fintype.card ι).factorial * m₄)
    (H31 : ∀ i j, i ≠ j → ∑ σ : Perm ι, centered z (σ i) ^ 3 * centered z (σ j) =
      (Fintype.card ι).factorial * m₃₁)
    (H22 : ∀ i j, i ≠ j → ∑ σ : Perm ι, centered z (σ i) ^ 2 * centered z (σ j) ^ 2 =
      (Fintype.card ι).factorial * m₂₂)
    (H211 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∑ σ : Perm ι, centered z (σ i) ^ 2 * centered z (σ j) * centered z (σ k) =
        (Fintype.card ι).factorial * m₂₁₁)
    (H1111 : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
      ∑ σ : Perm ι, centered z (σ i) * centered z (σ j) * centered z (σ k) * centered z (σ l) =
        (Fintype.card ι).factorial * m₁₁₁₁) :
    ∑ σ : Perm ι, gearyNum W (z ∘ σ) ^ 2 = (Fintype.card ι).factorial *
      (weightS1 W * (2 * m₄ - 8 * m₃₁ + 6 * m₂₂) +
        (weightS2 W - 2 * weightS1 W) * (m₄ - 4 * m₃₁ + 3 * m₂₂) +
        (totalWeight W ^ 2 - weightS2 W + weightS1 W) * (4 * m₂₂ - 8 * m₂₁₁ + 4 * m₁₁₁₁)) := by
  let c := centered z
  have hcz : ∀ a b, z a - z b = c a - c b := fun a b => by simp [c, centered]
  have h1 : ∀ σ : Perm ι, gearyNum W (z ∘ σ) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      W i j * W k l * ((c (σ i) - c (σ j)) ^ 2 * (c (σ k) - c (σ l)) ^ 2) := fun σ => by
    simp only [gearyNum, Function.comp, hcz]
    rw [sq]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  have h2 : ∑ σ : Perm ι, gearyNum W (z ∘ σ) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      W i j * W k l * ∑ σ : Perm ι, (c (σ i) - c (σ j)) ^ 2 * (c (σ k) - c (σ l)) ^ 2 := by
    simp only [h1, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
  have hp : ∀ i j, i ≠ j → ∑ σ : Perm ι, (c (σ i) - c (σ j)) ^ 2 * (c (σ i) - c (σ j)) ^ 2 =
      (Fintype.card ι).factorial * (2 * m₄ - 8 * m₃₁ + 6 * m₂₂) := fun i j hij => by
    have : ∀ σ : Perm ι, (c (σ i) - c (σ j)) ^ 2 * (c (σ i) - c (σ j)) ^ 2 =
        c (σ i) ^ 4 + c (σ j) ^ 4 - 4 * (c (σ i) ^ 3 * c (σ j)) - 4 * (c (σ j) ^ 3 * c (σ i)) +
          6 * (c (σ i) ^ 2 * c (σ j) ^ 2) := fun σ => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [H4, H4, H31 i j hij, H31 j i hij.symm, H22 i j hij]; ring
  have hq : ∀ a b d, a ≠ b → a ≠ d → b ≠ d →
      ∑ σ : Perm ι, (c (σ a) - c (σ b)) ^ 2 * (c (σ a) - c (σ d)) ^ 2 =
        (Fintype.card ι).factorial * (m₄ - 4 * m₃₁ + 3 * m₂₂) := fun a b d hab had hbd => by
    have : ∀ σ : Perm ι, (c (σ a) - c (σ b)) ^ 2 * (c (σ a) - c (σ d)) ^ 2 =
        c (σ a) ^ 4 - 2 * (c (σ a) ^ 3 * c (σ b)) - 2 * (c (σ a) ^ 3 * c (σ d)) +
          c (σ a) ^ 2 * c (σ b) ^ 2 + c (σ a) ^ 2 * c (σ d) ^ 2 + c (σ b) ^ 2 * c (σ d) ^ 2 +
          4 * (c (σ a) ^ 2 * c (σ b) * c (σ d)) - 2 * (c (σ d) ^ 2 * c (σ a) * c (σ b)) -
          2 * (c (σ b) ^ 2 * c (σ a) * c (σ d)) := fun σ => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [H4, H31 a b hab, H31 a d had, H22 a b hab, H22 a d had, H22 b d hbd,
      H211 a b d hab had hbd, H211 d a b had.symm hbd.symm hab, H211 b a d hab.symm hbd had]
    ring
  rw [h2, sum_weight_pairs hW
    (fun i j k l => ∑ σ : Perm ι, (c (σ i) - c (σ j)) ^ 2 * (c (σ k) - c (σ l)) ^ 2)
    ((Fintype.card ι).factorial * (2 * m₄ - 8 * m₃₁ + 6 * m₂₂))
    ((Fintype.card ι).factorial * (m₄ - 4 * m₃₁ + 3 * m₂₂))
    ((Fintype.card ι).factorial * (4 * m₂₂ - 8 * m₂₁₁ + 4 * m₁₁₁₁))]
  · ring
  · intro i j hij
    refine ⟨hp i j hij, ?_⟩
    rw [← hp i j hij]; exact sum_congr rfl fun σ _ => by ring
  · intro i j l hij hil hjl
    refine ⟨hq i j l hij hil hjl, ?_, ?_, ?_⟩
    · rw [← hq i j l hij hil hjl]; exact sum_congr rfl fun σ _ => by ring
    · rw [← hq j i l hij.symm hjl hil]; exact sum_congr rfl fun σ _ => by ring
    · rw [← hq j i l hij.symm hjl hil]; exact sum_congr rfl fun σ _ => by ring
  · intro i j k l hij hik hjk hil hjl hkl
    have : ∀ σ : Perm ι, (c (σ i) - c (σ j)) ^ 2 * (c (σ k) - c (σ l)) ^ 2 =
        c (σ i) ^ 2 * c (σ k) ^ 2 + c (σ i) ^ 2 * c (σ l) ^ 2 + c (σ j) ^ 2 * c (σ k) ^ 2 +
          c (σ j) ^ 2 * c (σ l) ^ 2 - 2 * (c (σ i) ^ 2 * c (σ k) * c (σ l)) -
          2 * (c (σ j) ^ 2 * c (σ k) * c (σ l)) - 2 * (c (σ k) ^ 2 * c (σ i) * c (σ j)) -
          2 * (c (σ l) ^ 2 * c (σ i) * c (σ j)) +
          4 * (c (σ i) * c (σ j) * c (σ k) * c (σ l)) := fun σ => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [H22 i k hik, H22 i l hil, H22 j k hjk, H22 j l hjl, H211 i k l hik hil hkl,
      H211 j k l hjk hjl hkl, H211 k i j hik.symm hjk.symm hij, H211 l i j hil.symm hjl.symm hij,
      H1111 i j k l hij hik hjk hil hjl hkl]
    ring

/-- **The randomization variance of Geary's C** (Cliff–Ord): the mean squared
deviation from `1` over all relabellings. -/
theorem gearyC_perm_variance (hn : 4 ≤ Fintype.card ι) (hW : ZeroDiag W) (hS : totalWeight W ≠ 0)
    (hz : sumSq z ≠ 0) {n : ℝ} (hcard : (Fintype.card ι : ℝ) = n) :
    (∑ σ : Perm ι, (gearyC W (z ∘ σ) - 1) ^ 2) / (Fintype.card ι).factorial =
      ((n - 1) * weightS1 W * (n ^ 2 - 3 * n + 3 - (n - 1) * kurtosis z) -
        (n - 1) * weightS2 W * (n ^ 2 + 3 * n - 6 - (n ^ 2 - n + 2) * kurtosis z) / 4 +
        totalWeight W ^ 2 * (n ^ 2 - 3 - (n - 1) ^ 2 * kurtosis z)) /
        (n * (n - 2) * (n - 3) * totalWeight W ^ 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m₄, m₃₁, m₂₂, m₂₁₁, m₁₁₁₁, hm, H4, H31, H22, H211, H1111⟩ :=
    exists_momentValues (sum_centered z) hn
  have hK : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  have h := sum_perm_gearyNum_sq z hW H4 H31 H22 H211 H1111
  have hmean := gearyC_perm_mean z (by omega) hW hS hz
  rw [div_eq_iff hK, one_mul] at hmean
  have e : ∑ σ : Perm ι, (gearyC W (z ∘ σ) - 1) ^ 2 =
      ∑ σ : Perm ι, gearyC W (z ∘ σ) ^ 2 - 2 * ∑ σ : Perm ι, gearyC W (z ∘ σ) +
        (Fintype.card ι).factorial := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm,
      nsmul_eq_mul, mul_sum, mul_one, one_pow]
  have h1 : ∀ σ : Perm ι, gearyC W (z ∘ σ) ^ 2 =
      ((n - 1) / (2 * totalWeight W * sumSq z)) ^ 2 * gearyNum W (z ∘ σ) ^ 2 := fun σ => by
    rw [gearyC, sumSq_comp_equiv, hcard]; ring
  rw [e, hmean]
  simp only [h1]
  rw [← mul_sum, h, kurtosis, hcard]
  have hn4 : (4 : ℝ) ≤ n := by rw [← hcard]; exact_mod_cast hn
  rw [hcard] at hm
  have n0 : n ≠ 0 := by linarith
  have n1 : n - 1 ≠ 0 := by linarith
  have n2 : n - 2 ≠ 0 := by linarith
  have n3 : n - 3 ≠ 0 := by linarith
  obtain ⟨e4, e31, e22, e211, e1111⟩ := hm.explicit n0 n1 n2 n3
  change m₄ = sumFourth z / n at e4
  change m₃₁ = -sumFourth z / (n * (n - 1)) at e31
  change m₂₂ = (sumSq z ^ 2 - sumFourth z) / (n * (n - 1)) at e22
  change m₂₁₁ = (2 * sumFourth z - sumSq z ^ 2) / (n * (n - 1) * (n - 2)) at e211
  change m₁₁₁₁ = 3 * (sumSq z ^ 2 - 2 * sumFourth z) / (n * (n - 1) * (n - 2) * (n - 3)) at e1111
  rw [e4, e31, e22, e211, e1111]
  field_simp
  ring

end Statistics

end SpatialStatistics
