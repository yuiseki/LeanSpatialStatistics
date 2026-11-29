import LeanSpatialStatistics.Foundations.Basic

/-!
# Spatial weights and the spatial lag

A spatial weight matrix on finitely many spatial units `ι` is a real matrix
`W : Matrix ι ι ℝ`; `W i j` says how much unit `j` counts as a neighbour of
unit `i`. Different uses need different properties, so each is a separate
predicate and no theorem assumes more than it uses:

* `WNonneg`: nonnegative entries;
* `W.IsSymm` (Mathlib): symmetric;
* `ZeroDiag`: no unit is its own neighbour;
* `rowSum`, `RowStandardized`: every row sums to one;
* `Isolated`: a unit with no neighbours (a zero row).

`rowStandardize` divides each row by its sum. An isolated unit keeps a zero
row, so a weight matrix with an isolated unit cannot be row standardised
(`not_rowStandardized_of_isolated`); software that silently does it anyway
changes the statistic.

Contiguity weights of a graph are Mathlib's `SimpleGraph.adjMatrix`:
nonnegative, symmetric, zero diagonal, row sums the degrees
(`adjMatrix_weights`). Conversely `weightGraph W` is the graph of the units
joined by a nonzero weight.

The spatial lag of a field `x` is `W *ᵥ x` (`spatialLag`): linear, compatible
with relabelling, constant on constants and a local average for nonnegative
row-standardised weights.
-/

namespace SpatialStatistics

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- Nonnegative weights. -/
def WNonneg (W : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ W i j

/-- No unit is its own neighbour. -/
def ZeroDiag (W : Matrix ι ι ℝ) : Prop := ∀ i, W i i = 0

/-- The sum of the weights of unit `i`. -/
def rowSum (W : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, W i j

/-- The total weight `S₀ = Σᵢⱼ wᵢⱼ`. -/
def totalWeight (W : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, W i j

/-- Row-standardised weights: every row sums to one. -/
def RowStandardized (W : Matrix ι ι ℝ) : Prop := ∀ i, rowSum W i = 1

/-- An isolated unit: no neighbours. -/
def Isolated (W : Matrix ι ι ℝ) (i : ι) : Prop := ∀ j, W i j = 0

/-- Divide each row by its sum; zero rows stay zero. -/
noncomputable def rowStandardize (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if rowSum W i = 0 then 0 else W i j / rowSum W i

theorem rowSum_rowStandardize (W : Matrix ι ι ℝ) (i : ι) :
    rowSum (rowStandardize W) i = if rowSum W i = 0 then 0 else 1 := by
  show ∑ j, rowStandardize W i j = _
  by_cases h : rowSum W i = 0
  · simp only [rowStandardize, h, ↓reduceIte, sum_const_zero]
  · simp only [rowStandardize, h, ↓reduceIte]
    rw [← sum_div]; exact div_self h

/-- Rows with a nonzero sum become row-standardised. -/
theorem rowStandardize_rowStandardized {W : Matrix ι ι ℝ} (h : ∀ i, rowSum W i ≠ 0) :
    RowStandardized (rowStandardize W) := fun i => by
  rw [rowSum_rowStandardize]; simp [h i]

theorem not_rowStandardized_of_isolated {W : Matrix ι ι ℝ} {i : ι} (hi : Isolated W i) :
    ¬ RowStandardized W := fun h => by
  have := h i
  simp only [rowSum] at this
  rw [sum_eq_zero fun j _ => hi j] at this
  norm_num at this

theorem totalWeight_of_rowStandardized {W : Matrix ι ι ℝ} (h : RowStandardized W) :
    totalWeight W = Fintype.card ι := by
  calc totalWeight W = ∑ _i : ι, (1 : ℝ) := sum_congr rfl fun i _ => h i
    _ = _ := by simp

theorem rowStandardize_nonneg {W : Matrix ι ι ℝ} (hW : WNonneg W) : WNonneg (rowStandardize W) := by
  intro i j
  unfold rowStandardize
  split_ifs
  · exact le_refl _
  · exact div_nonneg (hW i j) (sum_nonneg fun k _ => hW i k)

/-! ## Weights and graphs -/

/-- **Contiguity weights.** The adjacency matrix of a graph is a nonnegative,
symmetric weight matrix with zero diagonal whose row sums are the degrees. -/
theorem adjMatrix_weights (G : SimpleGraph ι) [DecidableRel G.Adj] [DecidableEq ι] :
    WNonneg (G.adjMatrix ℝ) ∧ (G.adjMatrix ℝ).IsSymm ∧ ZeroDiag (G.adjMatrix ℝ) ∧
      ∀ i, rowSum (G.adjMatrix ℝ) i = G.degree i := by
  refine ⟨fun i j => ?_, G.isSymm_adjMatrix, fun i => by simp, fun i => ?_⟩
  · simp only [SimpleGraph.adjMatrix, of_apply]; split_ifs <;> simp
  · have := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := i)
    simpa [rowSum, mulVec, dotProduct] using this

/-- The graph of units joined by a nonzero weight in either direction. -/
def weightGraph (W : Matrix ι ι ℝ) : SimpleGraph ι := SimpleGraph.fromRel fun i j => W i j ≠ 0

omit [Fintype ι] in
theorem weightGraph_adj_iff (W : Matrix ι ι ℝ) (i j : ι) :
    (weightGraph W).Adj i j ↔ i ≠ j ∧ (W i j ≠ 0 ∨ W j i ≠ 0) := SimpleGraph.fromRel_adj _ _ _

/-! ## The spatial lag -/

/-- The spatial lag `W x`: at each unit, the weighted sum of the neighbours'
values. -/
def spatialLag (W : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := W *ᵥ x

theorem spatialLag_add (W : Matrix ι ι ℝ) (x y : ι → ℝ) :
    spatialLag W (x + y) = spatialLag W x + spatialLag W y := mulVec_add W x y

theorem spatialLag_smul (W : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    spatialLag W (c • x) = c • spatialLag W x := mulVec_smul W c x

/-- **Relabelling.** Permuting the units permutes the lag. -/
theorem spatialLag_perm (W : Matrix ι ι ℝ) (x : ι → ℝ) (σ : ι ≃ ι) :
    spatialLag (W.submatrix σ σ) (x ∘ σ) = spatialLag W x ∘ σ := by
  funext i
  simp only [spatialLag, mulVec, dotProduct, submatrix_apply, Function.comp]
  exact Equiv.sum_comp σ (fun j => W (σ i) j * x j)

/-- **Constants are preserved** by row-standardised weights. -/
theorem spatialLag_const {W : Matrix ι ι ℝ} (hW : RowStandardized W) (a : ℝ) :
    spatialLag W (fun _ => a) = fun _ => a := by
  funext i
  simp only [spatialLag, mulVec, dotProduct]
  rw [← sum_mul]
  have := hW i; simp only [rowSum] at this
  rw [this, one_mul]

/-- **Local averages.** With nonnegative row-standardised weights the lag at
each unit lies between any bounds of the values. -/
theorem spatialLag_mem_Icc {W : Matrix ι ι ℝ} (hn : WNonneg W) (hW : RowStandardized W)
    {x : ι → ℝ} {lo hi : ℝ} (hx : ∀ j, lo ≤ x j ∧ x j ≤ hi) (i : ι) :
    lo ≤ spatialLag W x i ∧ spatialLag W x i ≤ hi := by
  have hs := hW i; simp only [rowSum] at hs
  simp only [spatialLag, mulVec, dotProduct]
  constructor
  · calc lo = ∑ j, W i j * lo := by rw [← sum_mul, hs, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).1 (hn i j)
  · calc ∑ j, W i j * x j ≤ ∑ j, W i j * hi :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (hn i j)
      _ = hi := by rw [← sum_mul, hs, one_mul]

end SpatialStatistics
