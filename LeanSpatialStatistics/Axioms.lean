import LeanSpatialStatistics

/-!
# Axiom audit

Each main theorem is pinned to Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) by `#guard_msgs`: `lake build` fails if a
theorem starts to depend on anything else (an unfinished proof shows up as
`sorryAx`). Add new main theorems with `scripts/add_audit.py`.
-/

/-- info: 'SpatialStatistics.sum_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_centered

/-- info: 'SpatialStatistics.centered_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.centered_add_const

/-- info: 'SpatialStatistics.centered_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.centered_smul

/-- info: 'SpatialStatistics.centered_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.centered_comp_equiv

/-- info: 'SpatialStatistics.sumSq_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sumSq_eq_zero_iff

/-- info: 'SpatialStatistics.sumSq_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sumSq_comp_equiv

/-- info: 'SpatialStatistics.sumSq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sumSq_smul

/-- info: 'SpatialStatistics.exists_perm_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_perm_pair

/-- info: 'SpatialStatistics.sum_perm_single_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_perm_single_eq

/-- info: 'SpatialStatistics.sum_perm_pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_perm_pair_eq

/-- info: 'SpatialStatistics.card_mul_sum_perm_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.card_mul_sum_perm_single

/-- info: 'SpatialStatistics.card_mul_sum_perm_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.card_mul_sum_perm_pair

/-- info: 'SpatialStatistics.sum_offDiag_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_offDiag_centered

/-- info: 'SpatialStatistics.rowSum_rowStandardize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.rowSum_rowStandardize

/-- info: 'SpatialStatistics.rowStandardize_rowStandardized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.rowStandardize_rowStandardized

/-- info: 'SpatialStatistics.not_rowStandardized_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.not_rowStandardized_of_isolated

/-- info: 'SpatialStatistics.totalWeight_of_rowStandardized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.totalWeight_of_rowStandardized

/-- info: 'SpatialStatistics.adjMatrix_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.adjMatrix_weights

/-- info: 'SpatialStatistics.spatialLag_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spatialLag_add

/-- info: 'SpatialStatistics.spatialLag_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spatialLag_smul

/-- info: 'SpatialStatistics.spatialLag_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spatialLag_perm

/-- info: 'SpatialStatistics.spatialLag_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spatialLag_const

/-- info: 'SpatialStatistics.spatialLag_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spatialLag_mem_Icc

/-- info: 'SpatialStatistics.moranI_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_add_const

/-- info: 'SpatialStatistics.moranI_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_smul

/-- info: 'SpatialStatistics.moranI_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_perm

/-- info: 'SpatialStatistics.moranI_weight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_weight_smul

/-- info: 'SpatialStatistics.moranCross_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranCross_eq_dotProduct

/-- info: 'SpatialStatistics.centered_eq_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.centered_eq_mulVec

/-- info: 'SpatialStatistics.moranI_eq_quadForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_eq_quadForm

/-- info: 'SpatialStatistics.moranI_le_of_rayleigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_le_of_rayleigh

/-- info: 'SpatialStatistics.le_moranI_of_rayleigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.le_moranI_of_rayleigh

/-- info: 'SpatialStatistics.abs_quadForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_quadForm_le

/-- info: 'SpatialStatistics.abs_moranI_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_moranI_le

/-- info: 'SpatialStatistics.moranI_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_counterexample

/-- info: 'SpatialStatistics.card_mul_sum_perm_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.card_mul_sum_perm_centered

/-- info: 'SpatialStatistics.moranI_perm_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_perm_mean

/-- info: 'SpatialStatistics.gearyNum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyNum_nonneg

/-- info: 'SpatialStatistics.gearyC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_nonneg

/-- info: 'SpatialStatistics.gearyC_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_add_const

/-- info: 'SpatialStatistics.gearyC_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_smul

/-- info: 'SpatialStatistics.gearyC_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_perm

/-- info: 'SpatialStatistics.gearyC_weight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_weight_smul

/-- info: 'SpatialStatistics.laplacian_mulVec_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.laplacian_mulVec_const

/-- info: 'SpatialStatistics.quadForm_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.quadForm_laplacian

/-- info: 'SpatialStatistics.gearyNum_eq_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyNum_eq_laplacian

/-- info: 'SpatialStatistics.laplacian_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.laplacian_posSemidef

/-- info: 'SpatialStatistics.eq_of_laplacian_quadForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.eq_of_laplacian_quadForm_eq_zero

/-- info: 'SpatialStatistics.gearyC_perm_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_perm_mean

/-- info: 'SpatialStatistics.gearyC_eq_moranI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_eq_moranI

/-- info: 'SpatialStatistics.sum_localMoran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_localMoran

/-- info: 'SpatialStatistics.getisOrdG_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.getisOrdG_smul

/-- info: 'SpatialStatistics.getisOrdGStar_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.getisOrdGStar_smul

/-- info: 'SpatialStatistics.getisOrdGStar_not_translation_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.getisOrdGStar_not_translation_invariant

/-- info: 'SpatialStatistics.covFn_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covFn_comm

/-- info: 'SpatialStatistics.covFn_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covFn_self

/-- info: 'SpatialStatistics.covFn_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covFn_self_nonneg

/-- info: 'SpatialStatistics.variance_linComb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.variance_linComb

/-- info: 'SpatialStatistics.quadForm_covFn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.quadForm_covFn_nonneg

/-- info: 'SpatialStatistics.covFn_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covFn_isPSDKernel

/-- info: 'SpatialStatistics.covMatrix_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covMatrix_posSemidef

/-- info: 'SpatialStatistics.sq_covariance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sq_covariance_le

/-- info: 'SpatialStatistics.constKernel_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.constKernel_isPSDKernel

/-- info: 'SpatialStatistics.constKernel_not_strictPD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.constKernel_not_strictPD

/-- info: 'SpatialStatistics.whiteNoise_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.whiteNoise_isPSDKernel

/-- info: 'SpatialStatistics.covMatrix_noisy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covMatrix_noisy

/-- info: 'SpatialStatistics.cov_eq_zero_of_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cov_eq_zero_of_indep

/-- info: 'SpatialStatistics.posDef_add_nugget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.posDef_add_nugget

/-- info: 'SpatialStatistics.SecondOrder.incrementsL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.SecondOrder.incrementsL2

/-- info: 'SpatialStatistics.semivariogram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_nonneg

/-- info: 'SpatialStatistics.semivariogram_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_comm

/-- info: 'SpatialStatistics.semivariogram_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_self

/-- info: 'SpatialStatistics.semivariogram_eq_half_mean_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_eq_half_mean_sq

/-- info: 'SpatialStatistics.semivariogram_eq_covFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_eq_covFn

/-- info: 'SpatialStatistics.semivariogram_cnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_cnd

/-- info: 'SpatialStatistics.semivariogram_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.semivariogram_stationary

/-- info: 'SpatialStatistics.secondOrder_imp_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.secondOrder_imp_intrinsic

/-- info: 'SpatialStatistics.strict_imp_secondOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.strict_imp_secondOrder

/-- info: 'SpatialStatistics.intrinsic_not_secondOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.intrinsic_not_secondOrder

/-- info: 'SpatialStatistics.dotProduct_mulVec_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.dotProduct_mulVec_symm

/-- info: 'SpatialStatistics.krigingRisk_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.krigingRisk_expand

/-- info: 'SpatialStatistics.simpleKriging_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_decomp

/-- info: 'SpatialStatistics.simpleKriging_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_le

/-- info: 'SpatialStatistics.simpleKriging_risk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_risk

/-- info: 'SpatialStatistics.simpleKriging_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_solves

/-- info: 'SpatialStatistics.simpleKriging_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_unique

/-- info: 'SpatialStatistics.simpleKriging_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.simpleKriging_exact

/-- info: 'SpatialStatistics.ordinaryKriging_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_decomp

/-- info: 'SpatialStatistics.ordinaryKriging_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_le

/-- info: 'SpatialStatistics.ordinaryKriging_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_unique

/-- info: 'SpatialStatistics.ordinaryKriging_solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_solution_unique

/-- info: 'SpatialStatistics.ordinaryKriging_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_exists

/-- info: 'SpatialStatistics.ordinaryKriging_variogram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_variogram_iff

/-- info: 'SpatialStatistics.ordinaryKriging_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_exact

/-- info: 'SpatialStatistics.ordinaryKriging_not_exact_of_nugget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ordinaryKriging_not_exact_of_nugget

/-- info: 'SpatialStatistics.skError_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_eq

/-- info: 'SpatialStatistics.variance_linComb_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.variance_linComb_target

/-- info: 'SpatialStatistics.skError_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_mean

/-- info: 'SpatialStatistics.skError_mse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_mse

/-- info: 'SpatialStatistics.skError_mse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_mse_nonneg

/-- info: 'SpatialStatistics.sk_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sk_optimal

/-- info: 'SpatialStatistics.skError_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_orthogonal

/-- info: 'SpatialStatistics.ok_unbiased_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ok_unbiased_iff

/-- info: 'SpatialStatistics.ok_mse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ok_mse

/-- info: 'SpatialStatistics.ok_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ok_optimal

/-- info: 'SpatialStatistics.idwWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwWeight_pos

/-- info: 'SpatialStatistics.sum_idwLambda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_idwLambda

/-- info: 'SpatialStatistics.idwLambda_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwLambda_nonneg

/-- info: 'SpatialStatistics.idwOf_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwOf_mem_Icc

/-- info: 'SpatialStatistics.idwOf_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwOf_const

/-- info: 'SpatialStatistics.idwOf_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwOf_add

/-- info: 'SpatialStatistics.idwOf_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwOf_smul

/-- info: 'SpatialStatistics.idwOf_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwOf_scale

/-- info: 'SpatialStatistics.abs_idwOf_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_idwOf_sub_le

/-- info: 'SpatialStatistics.idwExt_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idwExt_at

/-- info: 'SpatialStatistics.idw_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idw_isometry

/-- info: 'SpatialStatistics.idw_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idw_translate

/-- info: 'SpatialStatistics.idw_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.idw_dilate

/-- info: 'SpatialStatistics.abs_idw_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_idw_sub_le

/-- info: 'SpatialStatistics.exists_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_nearest

/-- info: 'SpatialStatistics.nearest_isNearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.nearest_isNearest

/-- info: 'SpatialStatistics.mem_voronoiCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.mem_voronoiCell_iff

/-- info: 'SpatialStatistics.mem_voronoiCell_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.mem_voronoiCell_nearest

/-- info: 'SpatialStatistics.nnInterp_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.nnInterp_at

/-- info: 'SpatialStatistics.abs_nnInterp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_nnInterp_sub_le

/-- info: 'SpatialStatistics.not_identifiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.not_identifiable

/-- info: 'SpatialStatistics.not_identifiable_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.not_identifiable_continuous

/-- info: 'SpatialStatistics.lipschitz_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.lipschitz_bounds

/-- info: 'SpatialStatistics.upperEnv_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.upperEnv_lipschitz

/-- info: 'SpatialStatistics.lowerEnv_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.lowerEnv_lipschitz

/-- info: 'SpatialStatistics.envelopes_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.envelopes_at

/-- info: 'SpatialStatistics.exists_lipschitz_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_lipschitz_extension

/-- info: 'SpatialStatistics.envelope_width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.envelope_width_le

/-- info: 'SpatialStatistics.midpoint_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.midpoint_error_le

/-- info: 'SpatialStatistics.empVariogram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.empVariogram_nonneg

/-- info: 'SpatialStatistics.empVariogram_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.empVariogram_empty

/-- info: 'SpatialStatistics.empVariogram_eq_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.empVariogram_eq_unordered

/-- info: 'SpatialStatistics.empVariogram_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.empVariogram_perm

/-- info: 'SpatialStatistics.integral_empVariogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.integral_empVariogram

/-- info: 'SpatialStatistics.sum_zoneTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_zoneTotal

/-- info: 'SpatialStatistics.weighted_zoneMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.weighted_zoneMean

/-- info: 'SpatialStatistics.maup_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.maup_variance

/-- info: 'SpatialStatistics.maup_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.maup_slope

/-- info: 'SpatialStatistics.ecological_fallacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.ecological_fallacy

/-- info: 'SpatialStatistics.weightGraph_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.weightGraph_adj_iff

/-- info: 'SpatialStatistics.isPSDKernel_iff_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_iff_posSemidef

/-- info: 'SpatialStatistics.IsPSDKernel.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.add

/-- info: 'SpatialStatistics.IsPSDKernel.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.smul

/-- info: 'SpatialStatistics.IsPSDKernel.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.comp

/-- info: 'SpatialStatistics.IsPSDKernel.mul_left_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.mul_left_right

/-- info: 'SpatialStatistics.isPSDKernel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_one

/-- info: 'SpatialStatistics.isPSDKernel_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_inner

/-- info: 'SpatialStatistics.IsPSDKernel.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.mul

/-- info: 'SpatialStatistics.IsPSDKernel.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.pow

/-- info: 'SpatialStatistics.isPSDKernel_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_of_tendsto

/-- info: 'SpatialStatistics.IsPSDKernel.exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.exp

/-- info: 'SpatialStatistics.isPSDKernel_measure_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_measure_inter

/-- info: 'SpatialStatistics.isPSDKernel_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_gaussian

/-- info: 'SpatialStatistics.isPSDKernel_gaussian_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_gaussian_comp

/-- info: 'SpatialStatistics.isPSDKernel_exp_two_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_exp_two_min

/-- info: 'SpatialStatistics.isPSDKernel_exp_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_exp_abs

/-- info: 'SpatialStatistics.isPSDKernel_exp_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_exp_l1

/-- info: 'SpatialStatistics.stepKernel_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.stepKernel_antitone

/-- info: 'SpatialStatistics.decay_not_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.decay_not_psd

/-- info: 'SpatialStatistics.integral_id_affineGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.integral_id_affineGaussian

/-- info: 'SpatialStatistics.covarianceBilin_affineGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covarianceBilin_affineGaussian

/-- info: 'SpatialStatistics.covariance_eval_affineGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covariance_eval_affineGaussian

/-- info: 'SpatialStatistics.affineGaussian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.affineGaussian_eq

/-- info: 'SpatialStatistics.IsPSDKernel.posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.posSemidef

/-- info: 'SpatialStatistics.isPSDKernel_iff_exists_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_iff_exists_field

/-- info: 'SpatialStatistics.measurePreserving_ofLp_kernelFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.measurePreserving_ofLp_kernelFamily

/-- info: 'SpatialStatistics.kernelMatrix_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.kernelMatrix_posSemidef

/-- info: 'SpatialStatistics.isProjectiveMeasureFamily_kernelFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isProjectiveMeasureFamily_kernelFamily

/-- info: 'SpatialStatistics.covariance_kernelFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covariance_kernelFamily

/-- info: 'SpatialStatistics.cnd_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cnd_form

/-- info: 'SpatialStatistics.IsPSDKernel.cnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.cnd

/-- info: 'SpatialStatistics.isCNDKernel_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isCNDKernel_abs

/-- info: 'SpatialStatistics.abs_not_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.abs_not_psd

/-- info: 'SpatialStatistics.variogram_le_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.variogram_le_of_stationary

/-- info: 'SpatialStatistics.linear_variogram_not_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.linear_variogram_not_stationary

/-- info: 'SpatialStatistics.cos_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cos_isPSDKernel

/-- info: 'SpatialStatistics.cos_not_distanceDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cos_not_distanceDecay

/-- info: 'SpatialStatistics.whiteNoise_distanceDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.whiteNoise_distanceDecay

/-- info: 'SpatialStatistics.deterministic_field_cov_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.deterministic_field_cov_zero

/-- info: 'SpatialStatistics.Randomization.valid_of_preserves' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.valid_of_preserves

/-- info: 'SpatialStatistics.Randomization.valid_foldr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.valid_foldr

/-- info: 'SpatialStatistics.Randomization.PreservesValidity.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.PreservesValidity.comp

/-- info: 'SpatialStatistics.Randomization.ae_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.ae_valid

/-- info: 'SpatialStatistics.Randomization.map_invalid_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.map_invalid_eq_zero

/-- info: 'SpatialStatistics.Randomization.ae_valid_random' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.ae_valid_random

/-- info: 'SpatialStatistics.Randomization.valid_but_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.valid_but_degenerate

/-- info: 'SpatialStatistics.Randomization.valid_but_not_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.valid_but_not_covering

/-- info: 'SpatialStatistics.Randomization.nontrivial_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.nontrivial_example

/-- info: 'SpatialStatistics.PointProcess.count_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.count_eq_sum

/-- info: 'SpatialStatistics.PointProcess.integral_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.integral_count

/-- info: 'SpatialStatistics.PointProcess.card_mul_le_of_minSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.card_mul_le_of_minSep

/-- info: 'SpatialStatistics.precision_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.precision_posDef

/-- info: 'SpatialStatistics.covariance_of_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.covariance_of_precision

/-- info: 'SpatialStatistics.exists_gmrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_gmrf

/-- info: 'SpatialStatistics.sar_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sar_solution

/-- info: 'SpatialStatistics.sar_covariance_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sar_covariance_posSemidef

/-- info: 'SpatialStatistics.laplacian_add_nugget_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.laplacian_add_nugget_posDef

/-- info: 'SpatialStatistics.separable_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.separable_psd

/-- info: 'SpatialStatistics.norm_stMap_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.norm_stMap_sq

/-- info: 'SpatialStatistics.nonseparable_gaussian_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.nonseparable_gaussian_psd

/-- info: 'SpatialStatistics.nonseparable_gaussian_not_separable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.nonseparable_gaussian_not_separable

/-- info: 'SpatialStatistics.universal_unbiased_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.universal_unbiased_iff

/-- info: 'SpatialStatistics.universalKriging_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.universalKriging_decomp

/-- info: 'SpatialStatistics.universalKriging_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.universalKriging_le

/-- info: 'SpatialStatistics.universalKriging_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.universalKriging_unique

/-- info: 'SpatialStatistics.IsPSDKernel.quadForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.quadForm_nonneg

/-- info: 'SpatialStatistics.IsPSDKernel.le_avg_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.le_avg_diag

/-- info: 'SpatialStatistics.IsPSDKernel.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.block

/-- info: 'SpatialStatistics.variance_blockAvg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.variance_blockAvg

/-- info: 'SpatialStatistics.blockCov_self_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.blockCov_self_le

/-- info: 'SpatialStatistics.blockCov_whiteNoise_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.blockCov_whiteNoise_self

/-- info: 'SpatialStatistics.PointProcess.measure_le_card_mul_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.measure_le_card_mul_of_covers

/-- info: 'SpatialStatistics.PointProcess.covers_minSep_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.covers_minSep_bound

/-- info: 'SpatialStatistics.PointProcess.covers_minSep_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.covers_minSep_real

/-- info: 'SpatialStatistics.Randomization.Nondegenerate.nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.Nondegenerate.nonconstant

/-- info: 'SpatialStatistics.Randomization.nonconstant_but_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.nonconstant_but_degenerate

/-- info: 'SpatialStatistics.Randomization.Nondegenerate.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.Nondegenerate.of_comp

/-- info: 'SpatialStatistics.Randomization.nondegenerate_of_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.nondegenerate_of_hasGaussianLaw

/-- info: 'SpatialStatistics.Randomization.map_ne_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.map_ne_dirac

/-- info: 'SpatialStatistics.Randomization.nondegenerate_iff_map_ne_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.nondegenerate_iff_map_ne_dirac

/-- info: 'SpatialStatistics.Randomization.image_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.image_support_subset

/-- info: 'SpatialStatistics.Randomization.range_subset_support_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.range_subset_support_map

/-- info: 'SpatialStatistics.Conditional.covY_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.covY_symm

/-- info: 'SpatialStatistics.Conditional.memLp_gainSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.memLp_gainSum

/-- info: 'SpatialStatistics.Conditional.memLp_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.memLp_residual

/-- info: 'SpatialStatistics.Conditional.covariance_gainSum_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.covariance_gainSum_left

/-- info: 'SpatialStatistics.Conditional.covariance_residual_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.covariance_residual_obs

/-- info: 'SpatialStatistics.Conditional.covariance_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.covariance_residual

/-- info: 'SpatialStatistics.Conditional.covY_mulVec_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.covY_mulVec_gain

/-- info: 'SpatialStatistics.Conditional.gain_eq_simpleKriging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.gain_eq_simpleKriging

/-- info: 'SpatialStatistics.Conditional.schur_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.schur_posSemidef

/-- info: 'SpatialStatistics.Conditional.schur_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.schur_of_block

/-- info: 'SpatialStatistics.Conditional.hasGaussianLaw_residual_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.hasGaussianLaw_residual_obs

/-- info: 'SpatialStatistics.Conditional.indepFun_residual_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.indepFun_residual_obs

/-- info: 'SpatialStatistics.Conditional.condExp_eq_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condExp_eq_linear

/-- info: 'SpatialStatistics.integral_sq_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.integral_sq_increment

/-- info: 'SpatialStatistics.tendsto_integral_sq_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.tendsto_integral_sq_increment

/-- info: 'SpatialStatistics.measureReal_ge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.measureReal_ge_le

/-- info: 'SpatialStatistics.tendsto_measureReal_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.tendsto_measureReal_ge

/-- info: 'SpatialStatistics.isKolmogorovProcess_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isKolmogorovProcess_two

/-- info: 'SpatialStatistics.integral_sq_increment_le_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.integral_sq_increment_le_gaussian

/-- info: 'SpatialStatistics.isKolmogorovProcess_gaussianKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isKolmogorovProcess_gaussianKernel

/-- info: 'SpatialStatistics.Randomization.gaussianReal_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.gaussianReal_unbounded

/-- info: 'SpatialStatistics.Randomization.cond_ae_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.cond_ae_mem

/-- info: 'SpatialStatistics.Randomization.cond_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.cond_ne_self

/-- info: 'SpatialStatistics.Randomization.rejection_all_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.rejection_all_fail

/-- info: 'SpatialStatistics.Randomization.tendsto_rejection_all_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.tendsto_rejection_all_fail

/-- info: 'SpatialStatistics.Randomization.clamp_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.clamp_atom

/-- info: 'SpatialStatistics.Randomization.union_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.union_bound

/-- info: 'SpatialStatistics.Randomization.all_hold_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Randomization.all_hold_ge

/-- info: 'SpatialStatistics.gaussianReal_isOpenPosMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gaussianReal_isOpenPosMeasure

/-- info: 'SpatialStatistics.stdGaussian_isOpenPosMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.stdGaussian_isOpenPosMeasure

/-- info: 'SpatialStatistics.multivariateGaussian_isOpenPosMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.multivariateGaussian_isOpenPosMeasure

/-- info: 'SpatialStatistics.support_multivariateGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.support_multivariateGaussian

/-- info: 'SpatialStatistics.PointProcess.thin_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.thin_sublist

/-- info: 'SpatialStatistics.PointProcess.thin_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.thin_subset

/-- info: 'SpatialStatistics.PointProcess.pairwise_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.pairwise_thin

/-- info: 'SpatialStatistics.PointProcess.thin_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.thin_maximal

/-- info: 'SpatialStatistics.PointProcess.rel_of_pairwise' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.rel_of_pairwise

/-- info: 'SpatialStatistics.PointProcess.minSep_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.minSep_thin

/-- info: 'SpatialStatistics.PointProcess.card_mul_le_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.card_mul_le_thin

/-- info: 'SpatialStatistics.PointProcess.thin_valid_every_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.PointProcess.thin_valid_every_sample

/-- info: 'SpatialStatistics.inner_centredLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.inner_centredLp

/-- info: 'SpatialStatistics.starProjection_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.starProjection_eq_iff

/-- info: 'SpatialStatistics.exists_simpleKriging_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_simpleKriging_weights

/-- info: 'SpatialStatistics.exists_sk_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_sk_optimal

/-- info: 'SpatialStatistics.sk_optimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sk_optimal_iff

/-- info: 'SpatialStatistics.skError_ae_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.skError_ae_unique

/-- info: 'SpatialStatistics.norm_sub_starProjection_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.norm_sub_starProjection_sq

/-- info: 'SpatialStatistics.Conditional.condDistrib_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condDistrib_add_eq

/-- info: 'SpatialStatistics.Conditional.map_toLp_eq_multivariateGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.map_toLp_eq_multivariateGaussian

/-- info: 'SpatialStatistics.Conditional.isGain_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.isGain_gain

/-- info: 'SpatialStatistics.Conditional.exists_isGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.exists_isGain

/-- info: 'SpatialStatistics.Conditional.IsGain.covariance_resid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.IsGain.covariance_resid

/-- info: 'SpatialStatistics.Conditional.IsGain.indepFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.IsGain.indepFun

/-- info: 'SpatialStatistics.Conditional.IsGain.condDistrib_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.IsGain.condDistrib_eq

/-- info: 'SpatialStatistics.Conditional.condDistrib_eq_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condDistrib_eq_gaussian

/-- info: 'SpatialStatistics.Conditional.IsGain.condDistrib_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.IsGain.condDistrib_eval_eq

/-- info: 'SpatialStatistics.Conditional.condIndepFun_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condIndepFun_add_iff

/-- info: 'SpatialStatistics.Conditional.toBlocks₁₁_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.toBlocks₁₁_inv

/-- info: 'SpatialStatistics.Conditional.toBlocks₁₂_inv_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.toBlocks₁₂_inv_eq_zero_iff

/-- info: 'SpatialStatistics.Conditional.condIndepFun_iff_precision_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condIndepFun_iff_precision_eq_zero

/-- info: 'SpatialStatistics.Conditional.condIndepFun_pair_iff_precision_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condIndepFun_pair_iff_precision_eq_zero

/-- info: 'SpatialStatistics.Conditional.condIndepFun_car_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Conditional.condIndepFun_car_iff

/-- info: 'SpatialStatistics.IsPSDKernel.exists_feature_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsPSDKernel.exists_feature_map

/-- info: 'SpatialStatistics.continuous_charFun_map_Lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.continuous_charFun_map_Lp

/-- info: 'SpatialStatistics.map_eq_gaussianReal_of_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.map_eq_gaussianReal_of_mem_closure

/-- info: 'SpatialStatistics.orthonormal_noiseLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.orthonormal_noiseLp

/-- info: 'SpatialStatistics.map_eq_gaussianReal_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.map_eq_gaussianReal_of_mem_span

/-- info: 'SpatialStatistics.exists_isonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_isonormal

/-- info: 'SpatialStatistics.exists_isGaussianProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_isGaussianProcess

/-- info: 'SpatialStatistics.isPSDKernel_iff_exists_isGaussianProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_iff_exists_isGaussianProcess

/-- info: 'SpatialStatistics.exists_isProjectiveLimit_kernelFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_isProjectiveLimit_kernelFamily

/-- info: 'SpatialStatistics.Poisson.lintegral_mul_poissonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.lintegral_mul_poissonMeasure

/-- info: 'SpatialStatistics.Poisson.integral_exp_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.integral_exp_sum

/-- info: 'SpatialStatistics.Poisson.map_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.map_count

/-- info: 'SpatialStatistics.Poisson.iIndepFun_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.iIndepFun_count

/-- info: 'SpatialStatistics.Poisson.lintegral_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.lintegral_sum

/-- info: 'SpatialStatistics.Poisson.lintegral_pairSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.lintegral_pairSum

/-- info: 'SpatialStatistics.Poisson.map_count_windowProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.map_count_windowProcess

/-- info: 'SpatialStatistics.Poisson.lintegral_sum_windowProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.lintegral_sum_windowProcess

/-- info: 'SpatialStatistics.Poisson.lintegral_pairSum_windowProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.lintegral_pairSum_windowProcess

/-- info: 'SpatialStatistics.Poisson.ripleyK_windowProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.ripleyK_windowProcess

/-- info: 'SpatialStatistics.Poisson.ripleyK_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.Poisson.ripleyK_plane

/-- info: 'SpatialStatistics.sum_perm_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_perm_fresh

/-- info: 'SpatialStatistics.exists_momentValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_momentValues

/-- info: 'SpatialStatistics.sum_weight_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_weight_pairs

/-- info: 'SpatialStatistics.moranI_perm_sq_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_perm_sq_mean

/-- info: 'SpatialStatistics.moranI_perm_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.moranI_perm_variance

/-- info: 'SpatialStatistics.gearyC_perm_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.gearyC_perm_variance

/-- info: 'SpatialStatistics.posDef_information' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.posDef_information

/-- info: 'SpatialStatistics.exists_universalKriging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_universalKriging

/-- info: 'SpatialStatistics.universalKriging_system_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.universalKriging_system_unique

/-- info: 'SpatialStatistics.exists_universalKriging_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_universalKriging_iff

/-- info: 'SpatialStatistics.IsCNDKernel.psd_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsCNDKernel.psd_base

/-- info: 'SpatialStatistics.isCNDKernel_iff_exp_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isCNDKernel_iff_exp_psd

/-- info: 'SpatialStatistics.isPSDKernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_integral

/-- info: 'SpatialStatistics.isCNDKernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isCNDKernel_integral

/-- info: 'SpatialStatistics.integral_bernsteinFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.integral_bernsteinFn

/-- info: 'SpatialStatistics.IsCNDKernel.rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsCNDKernel.rpow

/-- info: 'SpatialStatistics.IsCNDKernel.cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.IsCNDKernel.cauchy

/-- info: 'SpatialStatistics.isCNDKernel_norm_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isCNDKernel_norm_rpow

/-- info: 'SpatialStatistics.isPSDKernel_exp_norm_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_exp_norm_rpow

/-- info: 'SpatialStatistics.isPSDKernel_exp_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_exp_norm

/-- info: 'SpatialStatistics.isPSDKernel_cauchy_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.isPSDKernel_cauchy_norm

/-- info: 'SpatialStatistics.sum_sq_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_sq_dist_eq

/-- info: 'SpatialStatistics.meanCentre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.meanCentre_le

/-- info: 'SpatialStatistics.eq_meanCentre_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.eq_meanCentre_of_le

/-- info: 'SpatialStatistics.exists_medianCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_medianCentre

/-- info: 'SpatialStatistics.travel_weiszfeld_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.travel_weiszfeld_le

/-- info: 'SpatialStatistics.travel_weiszfeld_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.travel_weiszfeld_lt

/-- info: 'SpatialStatistics.weiszfeld_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.weiszfeld_eq_self_iff

/-- info: 'SpatialStatistics.weiszfeld_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.weiszfeld_cancel

/-- info: 'SpatialStatistics.weights_matter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.weights_matter

/-- info: 'SpatialStatistics.spread_ellipseAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spread_ellipseAngle

/-- info: 'SpatialStatistics.spread_ellipseAngle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spread_ellipseAngle_add

/-- info: 'SpatialStatistics.cross_axis_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cross_axis_le

/-- info: 'SpatialStatistics.spread_of_uncorrelated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.spread_of_uncorrelated

/-- info: 'SpatialStatistics.sum_cos_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_cos_sub_le

/-- info: 'SpatialStatistics.sum_cos_sub_meanDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_cos_sub_meanDirection

/-- info: 'SpatialStatistics.sum_cos_sub_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.sum_cos_sub_opposite

/-- info: 'SpatialStatistics.circularVariance_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.circularVariance_mem

/-- info: 'SpatialStatistics.circularVariance_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.circularVariance_eq_zero_iff

/-- info: 'SpatialStatistics.resultant_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.resultant_add_const

/-- info: 'SpatialStatistics.inertia_assign_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.inertia_assign_le

/-- info: 'SpatialStatistics.inertia_recentre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.inertia_recentre_le

/-- info: 'SpatialStatistics.inertia_lloyd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.inertia_lloyd_le

/-- info: 'SpatialStatistics.exists_inertia_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.exists_inertia_stable

/-- info: 'SpatialStatistics.kmeans_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.kmeans_local

/-- info: 'SpatialStatistics.linked_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.linked_equivalence

/-- info: 'SpatialStatistics.cluster_eq_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cluster_eq_of_linked

/-- info: 'SpatialStatistics.disjoint_core_of_not_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.disjoint_core_of_not_linked

/-- info: 'SpatialStatistics.cluster_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cluster_closed

/-- info: 'SpatialStatistics.cluster_subset_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.cluster_subset_of_closed

/-- info: 'SpatialStatistics.border_in_two_clusters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.border_in_two_clusters

/-- info: 'SpatialStatistics.count_ball_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.count_ball_eq_zero

/-- info: 'SpatialStatistics.mean_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.mean_distance

/-- info: 'SpatialStatistics.mean_sq_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.mean_sq_distance

/-- info: 'SpatialStatistics.variance_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.variance_distance

/-- info: 'SpatialStatistics.clark_evans_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.clark_evans_constant

/-- info: 'SpatialStatistics.MonteCarlo.integral_hitShare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.MonteCarlo.integral_hitShare

/-- info: 'SpatialStatistics.MonteCarlo.variance_hitShare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.MonteCarlo.variance_hitShare

/-- info: 'SpatialStatistics.MonteCarlo.hitShare_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.MonteCarlo.hitShare_tail

/-- info: 'SpatialStatistics.MonteCarlo.measure_no_hit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.MonteCarlo.measure_no_hit_le

/-- info: 'SpatialStatistics.MonteCarlo.mul_cond_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SpatialStatistics.MonteCarlo.mul_cond_eq
