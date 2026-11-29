# Mathematical coverage ledger

Status: **Complete** (the stated property is proved, with the hypotheses
given), **Partial**, **Counterexample** (a formal counterexample to a common
claim or to an implication), **Not Started**. Every theorem named here is in
the axiom audit `LeanSpatialStatistics/Axioms.lean`. "Mathlib" lists what is
reused rather than redefined.

## 1. Objects of spatial statistics

| Object | Lean | Status | Notes |
| --- | --- | --- | --- |
| Geostatistical data (locations in a space `S`, values) | `GeoData` | Complete (definition) | `S` is the index set, never the sample space |
| Areal / lattice data | values `ι → ℝ` on a finite type, weights `Matrix ι ι ℝ` | Complete (definition) | |
| Point pattern, simple / with multiplicities / marked | `SimplePattern`, `Pattern`, `MarkedPattern`, `countIn` | Partial | descriptive statistics and point processes not started |
| Random field | `RandomField S Ω := S → Ω → ℝ`, `SecondOrder`, `meanFn`, `covFn` | Complete (definitions) | Mathlib `covariance`, `variance`, `MemLp` |

## 2. Spatial weights and autocorrelation

| Property | Theorem | Status |
| --- | --- | --- |
| Row standardisation, isolated units cannot be standardised | `rowSum_rowStandardize`, `rowStandardize_rowStandardized`, `not_rowStandardized_of_isolated` | Complete |
| Contiguity weights from a graph (Mathlib `SimpleGraph.adjMatrix`) | `adjMatrix_weights`, `weightGraph_adj_iff` | Complete |
| Spatial lag: linear, relabelling, constants, local average bounds | `spatialLag_add`, `spatialLag_smul`, `spatialLag_perm`, `spatialLag_const`, `spatialLag_mem_Icc` | Complete |
| Moran's I invariances (translation, scale, relabelling, weight scale) | `moranI_add_const`, `moranI_smul`, `moranI_perm`, `moranI_weight_smul` | Complete |
| Moran's I as a ratio of quadratic forms, centring matrix | `moranCross_eq_dotProduct`, `centered_eq_mulVec`, `moranI_eq_quadForm` | Complete |
| Rayleigh-quotient and row/column-sum bounds | `moranI_le_of_rayleigh`, `le_moranI_of_rayleigh`, `abs_quadForm_le`, `abs_moranI_le` | Partial: the eigenvalue of `MWM` is a hypothesis, not computed from Mathlib's spectral theorem |
| "`I ∈ [−1, 1]`" is false | `moranI_counterexample` (`I = −3/2`, symmetric 0/1 weights) | Counterexample |
| Mean of `I` under random permutation: `−1/(n − 1)` | `moranI_perm_mean` | Complete |
| Variance of `I` under randomization / normality | — | Not Started |
| Geary's C: nonnegativity, invariances | `gearyC_nonneg`, `gearyC_add_const`, `gearyC_smul`, `gearyC_perm`, `gearyC_weight_smul` | Complete |
| Geary numerator = 2 × Laplacian form; Laplacian PSD; kernel = constants on a connected graph | `gearyNum_eq_laplacian`, `laplacian_posSemidef`, `laplacian_mulVec_const`, `eq_of_laplacian_quadForm_eq_zero` | Complete |
| Mean of `C` under random permutation: `1` | `gearyC_perm_mean` | Complete |
| `C = ((n−1)/n)(1 − I)` for symmetric weights with equal row sums | `gearyC_eq_moranI` | Complete (only under that condition) |
| Local Moran, sum `= S₀ I` (normalisation `m₂ = Σc²/n`) | `localMoran`, `sum_localMoran` | Complete |
| Getis–Ord `Gᵢ`, `Gᵢ*`: scale invariant, not translation invariant | `getisOrdG_smul`, `getisOrdGStar_smul`, `getisOrdGStar_not_translation_invariant` | Complete / Counterexample |
| Significance of local statistics, multiple testing | — | Not Started |

## 3. Random fields, covariance, variogram

| Property | Theorem | Status |
| --- | --- | --- |
| Covariance symmetric, diagonal nonnegative | `covFn_comm`, `covFn_self`, `covFn_self_nonneg` | Complete |
| Variance of a linear combination = covariance quadratic form | `variance_linComb` | Complete (Mathlib `variance_fun_sum`) |
| `Σᵢⱼ aᵢ aⱼ C(sᵢ, sⱼ) ≥ 0` for every finite family (repetitions allowed) | `quadForm_covFn_nonneg`, `covFn_isPSDKernel` | Complete |
| Covariance matrices PSD (Mathlib `Matrix.PosSemidef`) | `covMatrix_posSemidef` | Complete |
| Cauchy–Schwarz `cov² ≤ Var · Var` | `sq_covariance_le` | Complete (not in Mathlib) |
| PSD ≠ PD | `constKernel_isPSDKernel`, `constKernel_not_strictPD` | Counterexample |
| White noise PSD (repeated locations included) | `whiteNoise_isPSDKernel` | Complete |
| Independent / uncorrelated noise: `K + τ² I`, positive definite for `τ² > 0` | `covMatrix_noisy`, `cov_eq_zero_of_indep`, `posDef_add_nugget` | Complete |
| Existence of a field with a given PSD kernel (Kolmogorov, Gaussian process) | — | Not Started |
| Semivariogram: nonnegative, symmetric, zero diagonal | `semivariogram_nonneg`, `semivariogram_comm`, `semivariogram_self` | Complete |
| `γ = E[(Z(s) − Z(t))²]/2` for mean-zero increments | `semivariogram_eq_half_mean_sq` | Complete |
| `γ(s,t) = (C(s,s)+C(t,t))/2 − C(s,t)`; `γ(h) = C(0) − C(h)` | `semivariogram_eq_covFn`, `semivariogram_stationary` | Complete |
| Conditional negative definiteness (from increments only) | `semivariogram_cnd` | Complete |
| Strict ⇒ second order (with L²); second order ⇒ intrinsic | `strict_imp_secondOrder`, `secondOrder_imp_intrinsic` | Complete |
| Intrinsic ⇏ second order | `intrinsic_not_secondOrder` (`Z(s) = sξ`, `ξ ~ N(0,1)`) | Counterexample |
| Second order ⇏ strict | — | Not Started (standard; not formalized) |
| Isotropy | `IsotropicCov` | Partial (definition only); sphere rotation invariance not defined |
| Empirical semivariogram: ordered = unordered pairs, relabelling, empty bins, expectation | `empVariogram_eq_unordered`, `empVariogram_perm`, `empVariogram_empty`, `integral_empVariogram` | Complete |

### Covariance and variogram models (literature survey; validity not formalized unless stated)

| Model | Valid as | Spaces (literature) | Here |
| --- | --- | --- | --- |
| Constant | covariance, PSD not PD | any set | `constKernel_isPSDKernel` (Complete) |
| White noise / nugget | covariance, PSD (PD on distinct points) | any set | `whiteNoise_isPSDKernel` (Complete) |
| Linear `γ(h) = c‖h‖` | variogram only (unbounded, no covariance) | `ℝᵈ`, all `d` | Not Started |
| Spherical | covariance | `ℝᵈ`, `d ≤ 3` only | Not Started |
| Exponential `e^{−h/a}` | covariance | `ℝᵈ` all `d`; sphere with geodesic distance | Not Started |
| Gaussian `e^{−(h/a)²}` | covariance | `ℝᵈ` all `d`; **not** valid on the sphere with geodesic distance (Gneiting 2013) | Not Started |
| Matérn `ν` | covariance | `ℝᵈ` all `d`; on the sphere with geodesic distance only for `ν ≤ 1/2` | Not Started |

## 4. Interpolation and kriging

| Property | Theorem | Status |
| --- | --- | --- |
| IDW weights positive, sum one; between extremes; constants; linearity | `idwWeight_pos`, `sum_idwLambda`, `idwOf_mem_Icc`, `idwOf_const`, `idwOf_add`, `idwOf_smul` | Complete |
| IDW invariance: distance scaling, isometries, translations, dilations | `idwOf_scale`, `idw_isometry`, `idw_translate`, `idw_dilate` | Complete |
| IDW at observation locations (convention, consistent data) | `idwExt_at` | Complete |
| IDW Lipschitz error bound | `abs_idwOf_sub_le`, `abs_idw_sub_le` | Complete |
| Nearest neighbour: existence, ties, Voronoi cells, reproduction, Lipschitz error | `exists_nearest`, `mem_voronoiCell_iff`, `mem_voronoiCell_nearest`, `nnInterp_at`, `abs_nnInterp_sub_le` | Complete |
| Triangulation-based linear interpolation (via LeanComputationalGeometry) | — | Not Started |
| Simple kriging: risk decomposition, optimality (PSD), uniqueness and existence (PD), kriging variance | `krigingRisk_expand`, `simpleKriging_decomp`, `simpleKriging_le`, `simpleKriging_unique`, `simpleKriging_solves`, `simpleKriging_risk` | Complete |
| Simple kriging from the probability model: mean-zero error, MSE = risk, best linear predictor, orthogonality | `skError_mean`, `skError_mse`, `sk_optimal`, `skError_orthogonal`, `skError_mse_nonneg` | Complete |
| Ordinary kriging: unbiased for all constant means ⟺ `Σw = 1` | `ok_unbiased_iff` | Complete |
| Ordinary kriging: MSE, optimality, uniqueness, existence, variogram form | `ok_mse`, `ok_optimal`, `ordinaryKriging_le`, `ordinaryKriging_unique`, `ordinaryKriging_solution_unique`, `ordinaryKriging_exists`, `ordinaryKriging_variogram_iff` | Complete |
| Exactness without noise; failure with a nugget | `simpleKriging_exact`, `ordinaryKriging_exact`, `ordinaryKriging_not_exact_of_nugget` | Complete |
| Kriging weights can be negative | `Examples.simpleKriging_negative_weight` | Counterexample |
| Universal kriging | — | Not Started |
| Gaussian process regression = conditional expectation | — | Not Started |
| Relation to L² orthogonal projection | `skError_orthogonal` (orthogonality only) | Partial |

## 5. Sampling and identifiability

| Property | Theorem | Status |
| --- | --- | --- |
| Finitely many observations do not determine a function | `not_identifiable` | Counterexample |
| Continuity (even Lipschitz with unknown constant) does not help | `not_identifiable_continuous` | Counterexample |
| Known Lipschitz constant: bounds, attained by McShane envelopes | `lipschitz_bounds`, `upperEnv_lipschitz`, `lowerEnv_lipschitz`, `envelopes_at`, `exists_lipschitz_extension` | Complete |
| Width `≤ 2 L dist` to the data; fill-distance bound `L h` | `envelope_width_le`, `midpoint_error_le` | Complete |
| Separation distance, covering radius, cross-validation | — | Not Started |

## 6. Aggregation and change of support

| Property | Theorem | Status |
| --- | --- | --- |
| Totals preserved; grand mean = size-weighted mean of zone means | `sum_zoneTotal`, `weighted_zoneMean` | Complete |
| MAUP: variance and slope depend on the zoning | `maup_variance`, `maup_slope` | Counterexample |
| Ecological fallacy | `ecological_fallacy` | Counterexample |
| Block averages of a random field (change of support) | — | Not Started |

## 7. Point processes, spatial regression

| Topic | Status |
| --- | --- |
| Point process as random counting measure, intensity, moment measures, Poisson process, CSR, K-function | Not Started (Mathlib has `poissonMeasure` on `ℕ`, not a Poisson point process) |
| SAR, CAR, GMRF, precision matrices | Not Started (the Laplacian results of §2 are the first step) |

## 8. Textbooks

| Source | Chapters | Coverage |
| --- | --- | --- |
| Cressie, *Statistics for Spatial Data* (rev. ed. 1993) | Ch. 2 (geostatistics: stationarity, variogram, estimation, models) | Partial: §2.3 stationarity, variogram properties, classical estimator; models surveyed only |
| | Ch. 3 (kriging) | Partial: simple and ordinary kriging complete; universal, block, lognormal kriging not started |
| | Ch. 6–7 (lattice models and data) | Partial: Moran, Geary, randomization means complete; SAR/CAR not started |
| | Ch. 8 (point patterns) | Not Started |
| Cressie & Wikle, *Statistics for Spatio-Temporal Data* (2011) | spatio-temporal covariance, dynamical models | Not Started |
| Diggle, *Statistical Analysis of Spatial and Spatio-Temporal Point Patterns* (3rd ed. 2013) | CSR, K-function, nearest-neighbour distances | Not Started |
| Baddeley, Rubak, Turner, *Spatial Point Patterns* (2015) | windows, intensity, K, edge correction | Not Started (data types only) |
| Chilès & Delfiner, *Geostatistics* (2nd ed. 2012) | variogram (conditional negative definiteness), kriging, change of support | Partial: CND, simple/ordinary kriging, nugget and exactness; change of support not started |
