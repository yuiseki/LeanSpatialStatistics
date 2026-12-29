import LeanSpatialStatistics.RandomField.ConditionalLaw

/-!
# Conditional independence and zeros of the precision matrix

For a Gaussian vector `X : V → Ω → ℝ` with positive definite covariance `Σ`,
let `Q = Σ⁻¹` be its precision matrix. For disjoint sets of units `A` and `B`,

`X_A` and `X_B` are conditionally independent given all the other coordinates
iff `Q a b = 0` for all `a ∈ A`, `b ∈ B` (`condIndepFun_iff_precision_eq_zero`).

With singletons this is the **pairwise Markov property** of a Gaussian Markov
random field (`condIndepFun_pair_iff_precision_eq_zero`): two units are
conditionally independent given the rest exactly when the precision matrix has
a zero there. For a CAR model with precision `1 − ρ W` the zeros are those of
the spatial weights (`condIndepFun_car_iff`).

Ingredients: conditional independence of `g(Y) + R₁` and `h(Y) + R₂` given `Y`
is independence of `R₁` and `R₂` when `(R₁, R₂)` is independent of `Y`
(`condIndepFun_add_iff`); the upper-left block of the inverse of a block matrix
is the inverse of the Schur complement (`toBlocks₁₁_inv`); and a symmetric
invertible block matrix is block diagonal iff its inverse is
(`toBlocks₁₂_inv_eq_zero_iff`).
-/

namespace SpatialStatistics.Conditional

open MeasureTheory ProbabilityTheory Matrix Finset

/-! ## Conditional independence after removing the observed part -/

section Shift

variable {Ω β E F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β]
  [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] [StandardBorelSpace E]
  [MeasurableSpace F] [AddCommGroup F] [MeasurableAdd₂ F] [MeasurableNeg F] [StandardBorelSpace F]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {R₁ : Ω → E} {R₂ : Ω → F}
  {g : β → E} {h : β → F}

omit [MeasurableNeg E] [StandardBorelSpace E] [MeasurableNeg F] [StandardBorelSpace F] in
/-- Addition on a product is measurable (missing from Mathlib v4.35.0). -/
instance instMeasurableAdd₂Prod : MeasurableAdd₂ (E × F) where
  measurable_add := by
    change Measurable fun p : (E × F) × (E × F) => (p.1.1 + p.2.1, p.1.2 + p.2.2)
    fun_prop

omit [MeasurableAdd₂ E] [StandardBorelSpace E] [MeasurableAdd₂ F] [StandardBorelSpace F] in
/-- Negation on a product is measurable (missing from Mathlib v4.35.0). -/
instance instMeasurableNegProd : MeasurableNeg (E × F) where
  measurable_neg := by
    change Measurable fun p : E × F => (-p.1, -p.2)
    fun_prop

omit [MeasurableNeg E] [StandardBorelSpace E] [MeasurableNeg F] [StandardBorelSpace F] in
theorem shiftKernel_prod (ν₁ : Measure E) [IsProbabilityMeasure ν₁] (ν₂ : Measure F)
    [IsProbabilityMeasure ν₂] (hg : Measurable g) (hh : Measurable h) :
    shiftKernel ν₁ g hg ×ₖ shiftKernel ν₂ h hh =
      shiftKernel (ν₁.prod ν₂) (fun y => (g y, h y)) (hg.prodMk hh) := by
  ext1 y
  rw [Kernel.prod_apply, shiftKernel_apply, shiftKernel_apply, shiftKernel_apply,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

omit [MeasurableNeg F] [StandardBorelSpace F] [StandardBorelSpace E] in
/-- A translated product determines the translated law. -/
theorem compProd_shiftKernel_injective (μ : Measure β) [IsProbabilityMeasure μ]
    {ν ν' : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (hg : Measurable g)
    (e : μ ⊗ₘ shiftKernel ν g hg = μ ⊗ₘ shiftKernel ν' g hg) : ν = ν' := by
  rw [compProd_shiftKernel, compProd_shiftKernel] at e
  have hT : Measurable (fun p : β × E => (p.1, g p.1 + p.2)) := by fun_prop
  have hU : Measurable (fun p : β × E => -g p.1 + p.2) := by fun_prop
  have e2 := congrArg (Measure.map (fun p : β × E => -g p.1 + p.2)) e
  rw [Measure.map_map hU hT, Measure.map_map hU hT] at e2
  have : (fun p : β × E => -g p.1 + p.2) ∘ (fun p : β × E => (p.1, g p.1 + p.2)) = Prod.snd := by
    funext p; simp
  rw [this] at e2
  simpa using e2

/-- **Removing the observed part.** If `(R₁, R₂)` is independent of `Y`, then
`g(Y) + R₁` and `h(Y) + R₂` are conditionally independent given `Y` iff `R₁` and
`R₂` are independent. -/
theorem condIndepFun_add_iff (hY : Measurable Y) (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hg : Measurable g) (hh : Measurable h) (hi : IndepFun (fun ω => (R₁ ω, R₂ ω)) Y P) :
    (fun ω => g (Y ω) + R₁ ω) ⟂ᵢ[Y, hY; P] (fun ω => h (Y ω) + R₂ ω) ↔ IndepFun R₁ R₂ P := by
  have h1 := map_prodMk_add hY.aemeasurable hR₁.aemeasurable hg (hi.comp measurable_fst measurable_id)
  have h2 := map_prodMk_add hY.aemeasurable hR₂.aemeasurable hh (hi.comp measurable_snd measurable_id)
  have h12 := map_prodMk_add hY.aemeasurable (hR₁.prodMk hR₂).aemeasurable (hg.prodMk hh) hi
  have hd1 := condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable
    (Y := fun ω => g (Y ω) + R₁ ω) (by fun_prop) h1
  have hd2 := condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable
    (Y := fun ω => h (Y ω) + R₂ ω) (by fun_prop) h2
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (by fun_prop) (by fun_prop) hY,
    ← Measure.compProd_eq_comp_prod]
  have hk : condDistrib (fun ω => g (Y ω) + R₁ ω) Y P ×ₖ condDistrib (fun ω => h (Y ω) + R₂ ω) Y P
      =ᵐ[P.map Y] shiftKernel (P.map R₁) g hg ×ₖ shiftKernel (P.map R₂) h hh := by
    filter_upwards [hd1, hd2] with y e1 e2
    rw [Kernel.prod_apply, Kernel.prod_apply, e1, e2]
  rw [Measure.compProd_congr hk, shiftKernel_prod,
    indepFun_iff_map_prod_eq_prod_map_map hR₁.aemeasurable hR₂.aemeasurable]
  have e : P.map (fun ω => (Y ω, g (Y ω) + R₁ ω, h (Y ω) + R₂ ω)) =
      P.map Y ⊗ₘ shiftKernel (P.map fun ω => (R₁ ω, R₂ ω)) (fun y => (g y, h y)) (hg.prodMk hh) := h12
  rw [e]
  constructor
  · exact compProd_shiftKernel_injective _ (hg.prodMk hh)
  · intro h3
    congr 1
    ext1 y
    rw [shiftKernel_apply, shiftKernel_apply, h3]

end Shift

/-! ## Blocks of the inverse -/

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The upper-left block of the inverse is the inverse of the Schur complement.** -/
theorem toBlocks₁₁_inv {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : IsUnit M) (hD : IsUnit M.toBlocks₂₂) :
    M⁻¹.toBlocks₁₁ = (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁)⁻¹ := by
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hM)
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks (fromBlocks _ _ _ _)⁻¹, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h1
  simp only [fromBlocks_toBlocks] at h1
  obtain ⟨h11, -, h21, -⟩ := h1
  have h3 : M⁻¹.toBlocks₂₁ = -(M.toBlocks₂₂⁻¹ * (M.toBlocks₂₁ * M⁻¹.toBlocks₁₁)) := by
    have := congrArg (M.toBlocks₂₂⁻¹ * ·) h21
    simp only [Matrix.mul_add, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD), Matrix.one_mul, Matrix.mul_zero] at this
    rw [← Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_right this
  symm
  refine inv_eq_right_inv ?_
  rw [h3] at h11
  rw [Matrix.sub_mul, ← h11, Matrix.mul_neg, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

theorem toBlocks₁₂_inv_eq_zero_of {S : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hS : IsUnit S) (hs : S.IsSymm)
    (h : S.toBlocks₁₂ = 0) : S⁻¹.toBlocks₁₂ = 0 := by
  have h21 : S.toBlocks₂₁ = 0 := by
    ext i j
    have := congrFun (congrFun h j) i
    simp only [toBlocks₁₂, toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    rw [← this]; exact hs.apply _ _
  have e : S = fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks S, h, h21]
  have hu : IsUnit S.toBlocks₁₁ ∧ IsUnit S.toBlocks₂₂ := by
    rw [e] at hS; exact isUnit_fromBlocks_zero₂₁.mp hS
  rw [e, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hu.1 hu.2)]
  simp

/-- **A symmetric invertible matrix is block diagonal iff its inverse is.** -/
theorem toBlocks₁₂_inv_eq_zero_iff {S : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hS : IsUnit S)
    (hs : S.IsSymm) : S⁻¹.toBlocks₁₂ = 0 ↔ S.toBlocks₁₂ = 0 := by
  refine ⟨fun h => ?_, toBlocks₁₂_inv_eq_zero_of hS hs⟩
  have hd := (isUnit_iff_isUnit_det _).mp hS
  have := toBlocks₁₂_inv_eq_zero_of (S := S⁻¹) (isUnit_nonsing_inv_iff.mpr hS)
    (by rw [IsSymm, transpose_nonsing_inv, hs]) h
  rwa [nonsing_inv_nonsing_inv _ hd] at this

end Blocks

/-! ## Gaussian vectors -/

section Gaussian

variable {Ω α β κ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype α] [Fintype β]
  [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ] {P : Measure Ω}

/-- Three-block form: units split as `(α ⊕ β) ⊕ κ`, conditioning on `κ`. -/
theorem condIndepFun_blocks_iff {X : (α ⊕ β) ⊕ κ → Ω → ℝ} (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covX X P).PosDef) :
    haveI := hX.isProbabilityMeasure
    (fun ω a => X (.inl (.inl a)) ω) ⟂ᵢ[fun ω k => X (.inr k) ω,
        measurable_pi_iff.mpr fun k => hXm (.inr k); P] (fun ω b => X (.inl (.inr b)) ω) ↔
      ∀ a b, (covX X P)⁻¹ (.inl (.inl a)) (.inl (.inr b)) = 0 := by
  have := hX.isProbabilityMeasure
  let U : α ⊕ β → Ω → ℝ := fun i => X (.inl i)
  let Y : κ → Ω → ℝ := fun k => X (.inr k)
  have hUY : HasGaussianLaw (fun ω => (fun i => U i ω, fun k => Y k ω)) P := by
    let L : ((α ⊕ β) ⊕ κ → ℝ) →L[ℝ] (α ⊕ β → ℝ) × (κ → ℝ) :=
      (ContinuousLinearMap.pi fun i => .proj (.inl i)).prod
        (ContinuousLinearMap.pi fun k => .proj (.inr k))
    exact hX.map L
  have hU2 : ∀ i, MemLp (U i) 2 P := fun i => (hX.eval (.inl i)).memLp_two
  have hY2 : ∀ k, MemLp (Y k) 2 P := fun k => (hX.eval (.inr k)).memLp_two
  -- blocks of the covariance
  have hD : (covX X P).toBlocks₂₂ = covY Y P := rfl
  have hDpd : (covY Y P).PosDef := by rw [← hD]; exact hS.submatrix Sum.inr_injective
  have hG : IsGain U Y P (gain U Y P) := isGain_gain ((isUnit_iff_isUnit_det _).mp hDpd.isUnit)
  set G := gain U Y P with hGdef
  set C : Matrix (α ⊕ β) (α ⊕ β) ℝ := covX (resid U Y G) P with hC
  have hCs : C = (covX X P).toBlocks₁₁ -
      (covX X P).toBlocks₁₂ * (covX X P).toBlocks₂₂⁻¹ * (covX X P).toBlocks₂₁ := by
    rw [hC, hG.covariance_resid hU2 hY2, hGdef, gain]
    congr 2
    ext k i
    exact covariance_comm _ _
  have hinv : (covX X P)⁻¹.toBlocks₁₁ = C⁻¹ := by
    rw [hCs]; exact toBlocks₁₁_inv hS.isUnit hDpd.isUnit
  have hCu : IsUnit C := by
    rw [← isUnit_nonsing_inv_iff, ← hinv]
    exact (hS.inv.submatrix Sum.inl_injective).isUnit
  have hCsymm : C.IsSymm := by ext i j; exact covariance_comm _ _
  -- residuals of the two groups
  let R₁ : Ω → α → ℝ := fun ω a => resid U Y G (.inl a) ω
  let R₂ : Ω → β → ℝ := fun ω b => resid U Y G (.inr b) ω
  have hRm : ∀ i, Measurable (resid U Y G i) := fun i =>
    (hXm _).sub (Finset.measurable_sum _ fun j _ => (hXm _).const_mul _)
  have hR₁ : Measurable R₁ := measurable_pi_iff.mpr fun a => hRm _
  have hR₂ : Measurable R₂ := measurable_pi_iff.mpr fun b => hRm _
  have hi : IndepFun (fun ω => (R₁ ω, R₂ ω)) (fun ω k => Y k ω) P :=
    (hG.indepFun hUY).comp (φ := fun r : α ⊕ β → ℝ => (fun a => r (.inl a), fun b => r (.inr b)))
      (ψ := id) (by fun_prop) measurable_id
  let g : (κ → ℝ) → α → ℝ := fun y a => ∑ k, G (.inl a) k * y k
  let h : (κ → ℝ) → β → ℝ := fun y b => ∑ k, G (.inr b) k * y k
  have key := condIndepFun_add_iff (P := P) (g := g) (h := h)
    (measurable_pi_iff.mpr fun k => hXm (.inr k)) hR₁ hR₂ (by fun_prop) (by fun_prop) hi
  have e1 : (fun ω => g (fun k => Y k ω) + R₁ ω) = fun ω a => X (.inl (.inl a)) ω := by
    funext ω a; simp [g, R₁, resid, U]
  have e2 : (fun ω => h (fun k => Y k ω) + R₂ ω) = fun ω b => X (.inl (.inr b)) ω := by
    funext ω b; simp [h, R₂, resid, U]
  rw [e1, e2] at key
  refine key.trans ?_
  -- independence of Gaussian residuals is a zero covariance block
  have hRG : HasGaussianLaw (fun ω => (R₁ ω, R₂ ω)) P := by
    let L : (α ⊕ β → ℝ) →L[ℝ] (α → ℝ) × (β → ℝ) :=
      (ContinuousLinearMap.pi fun a => .proj (.inl a)).prod
        (ContinuousLinearMap.pi fun b => .proj (.inr b))
    exact (hasGaussianLaw_resid_obs hUY G).fst.map L
  have hR2 : ∀ i, MemLp (resid U Y G i) 2 P := fun i => memLp_resid hU2 hY2 i
  have hcov : IndepFun R₁ R₂ P ↔ C.toBlocks₁₂ = 0 := by
    constructor
    · intro hind
      ext a b
      exact (hind.comp (measurable_pi_apply a) (measurable_pi_apply b)).covariance_eq_zero
        (hR2 _) (hR2 _)
    · intro h0
      exact hRG.indepFun_of_covariance_eval fun a b => congrFun (congrFun h0 a) b
  rw [hcov, ← toBlocks₁₂_inv_eq_zero_iff hCu hCsymm, ← hinv]
  constructor
  · intro h0 a b; exact congrFun (congrFun h0 a) b
  · intro h0; ext a b; exact h0 a b

end Gaussian

section Units

variable {Ω V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype V] [DecidableEq V]
  {P : Measure Ω} {X : V → Ω → ℝ}

open scoped Classical in
/-- **Conditional independence of two groups of units given all the others is
the vanishing of the corresponding block of the precision matrix.** -/
theorem condIndepFun_iff_precision_eq_zero (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covX X P).PosDef) {A B : Set V}
    (hAB : Disjoint A B) :
    haveI := hX.isProbabilityMeasure
    (fun ω (a : A) => X a ω) ⟂ᵢ[fun ω (k : ↥(A ∪ B)ᶜ) => X k ω,
        measurable_pi_iff.mpr fun k => hXm k; P] (fun ω (b : B) => X b ω) ↔
      ∀ a ∈ A, ∀ b ∈ B, (covX X P)⁻¹ a b = 0 := by
  let e : (A ⊕ B) ⊕ ↥(A ∪ B)ᶜ ≃ V :=
    ((Equiv.Set.union hAB).symm.sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (A ∪ B))
  have ea : ∀ a : A, e (.inl (.inl a)) = a := fun a => rfl
  have eb : ∀ b : B, e (.inl (.inr b)) = b := fun b => rfl
  have ek : ∀ k : ↥(A ∪ B)ᶜ, e (.inr k) = k := fun k => rfl
  have hX' : HasGaussianLaw (fun ω v => X (e v) ω) P :=
    hX.map (ContinuousLinearMap.pi fun v => .proj (e v))
  have hcov : covX (fun v => X (e v)) P = (covX X P).submatrix e e := rfl
  have h := condIndepFun_blocks_iff (X := fun v => X (e v)) (fun v => hXm _) hX'
    (by rw [hcov]; exact hS.submatrix e.injective)
  rw [hcov, inv_submatrix_equiv] at h
  refine h.trans ?_
  simp only [submatrix_apply, ea, eb]
  exact ⟨fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩, fun h a b => h a a.2 b b.2⟩

open scoped Classical in
/-- **Pairwise Markov property of a Gaussian Markov random field**: two units
are conditionally independent given all the others iff the precision matrix has
a zero there. -/
theorem condIndepFun_pair_iff_precision_eq_zero (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) (hS : (covX X P).PosDef) {a b : V} (hab : a ≠ b) :
    haveI := hX.isProbabilityMeasure
    X a ⟂ᵢ[fun ω (k : ↥({a} ∪ {b} : Set V)ᶜ) => X k ω,
        measurable_pi_iff.mpr fun k => hXm k; P] X b ↔ (covX X P)⁻¹ a b = 0 := by
  have := hX.isProbabilityMeasure
  have h := condIndepFun_iff_precision_eq_zero hXm hX hS (A := {a}) (B := {b}) (by simpa using hab)
  simp only [Set.mem_singleton_iff, forall_eq] at h
  rw [← h]
  constructor
  · intro hi
    have h1 : Measurable (fun (x : ℝ) (_ : ({a} : Set V)) => x) := by fun_prop
    have h2 : Measurable (fun (x : ℝ) (_ : ({b} : Set V)) => x) := by fun_prop
    convert hi.comp h1 h2 using 1
    · funext ω i; rw [Set.mem_singleton_iff.mp i.2]; rfl
    · funext ω i; rw [Set.mem_singleton_iff.mp i.2]; rfl
  · intro hi
    exact hi.comp (measurable_pi_apply (⟨a, rfl⟩ : ({a} : Set V)))
      (measurable_pi_apply (⟨b, rfl⟩ : ({b} : Set V)))

open scoped Classical in
/-- **CAR models**: with precision `1 − ρ W`, `ρ ≠ 0`, two distinct units are
conditionally independent given the rest iff their spatial weight is zero. -/
theorem condIndepFun_car_iff (hXm : ∀ v, Measurable (X v))
    (hX : HasGaussianLaw (fun ω v => X v ω) P) {W : Matrix V V ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hQ : (1 - ρ • W).PosDef) (hS : covX X P = (1 - ρ • W)⁻¹) {a b : V} (hab : a ≠ b) :
    haveI := hX.isProbabilityMeasure
    X a ⟂ᵢ[fun ω (k : ↥({a} ∪ {b} : Set V)ᶜ) => X k ω,
        measurable_pi_iff.mpr fun k => hXm k; P] X b ↔ W a b = 0 := by
  rw [condIndepFun_pair_iff_precision_eq_zero hXm hX (by rw [hS]; exact hQ.inv) hab, hS,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit)]
  simp [Matrix.one_apply_ne hab, hρ]

end Units

end SpatialStatistics.Conditional
