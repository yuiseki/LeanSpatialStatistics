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
| Cliff–Ord randomization second moment and variance of `I`, variance of `C` (`n ≥ 4`, zero diagonal, weights not necessarily symmetric) | `exists_momentValues`, `sum_weight_pairs`, `moranI_perm_sq_mean`, `moranI_perm_variance`, `gearyC_perm_variance` (`Autocorrelation/Randomization.lean`) | Complete; asymptotic normality Not Started |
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
| Existence of a field with a given PSD kernel (Kolmogorov, Gaussian process) | `isPSDKernel_iff_exists_field`, `isPSDKernel_iff_exists_isGaussianProcess`, `exists_isGaussianProcess` | Complete: every finite family of locations, and one Gaussian process on all of `S` for any index set (see §4) |
| Semivariogram: nonnegative, symmetric, zero diagonal | `semivariogram_nonneg`, `semivariogram_comm`, `semivariogram_self` | Complete |
| `γ = E[(Z(s) − Z(t))²]/2` for mean-zero increments | `semivariogram_eq_half_mean_sq` | Complete |
| `γ(s,t) = (C(s,s)+C(t,t))/2 − C(s,t)`; `γ(h) = C(0) − C(h)` | `semivariogram_eq_covFn`, `semivariogram_stationary` | Complete |
| Conditional negative definiteness (from increments only) | `semivariogram_cnd` | Complete |
| Strict ⇒ second order (with L²); second order ⇒ intrinsic | `strict_imp_secondOrder`, `secondOrder_imp_intrinsic` | Complete |
| Intrinsic ⇏ second order | `intrinsic_not_secondOrder` (`Z(s) = sξ`, `ξ ~ N(0,1)`) | Counterexample |
| Second order ⇏ strict | — | Not Started (standard; not formalized) |
| Isotropy | `IsotropicCov` | Partial (definition only); sphere rotation invariance not defined |
| Empirical semivariogram: ordered = unordered pairs, relabelling, empty bins, expectation | `empVariogram_eq_unordered`, `empVariogram_perm`, `empVariogram_empty`, `integral_empVariogram` | Complete |

### PSD kernels and Gaussian fields (`RandomField/Kernel.lean`, `RandomField/Gaussian.lean`)

| Property | Theorem | Status |
| --- | --- | --- |
| PSD kernel ⟺ every kernel matrix PSD | `isPSDKernel_iff_posSemidef`, `IsPSDKernel.posSemidef` | Complete |
| Closure: sums, nonnegative multiples, pullbacks, rescaling, feature maps, Schur products, powers, pointwise limits, exp | `IsPSDKernel.add`, `.smul`, `.comp`, `.mul_left_right`, `isPSDKernel_inner`, `.mul`, `.pow`, `isPSDKernel_of_tendsto`, `.exp` | Complete |
| Measures of intersections are PSD | `isPSDKernel_measure_inter` | Complete |
| Anisotropic transforms preserve PSD | `isPSDKernel_gaussian_comp`, `IsPSDKernel.comp` | Complete |
| Distance decay does not imply PSD | `decay_not_psd` | Counterexample |
| `μ + L ε` has mean `μ`, covariance `L Lᵀ`; same law for every factor (singular allowed) | `integral_id_affineGaussian`, `covarianceBilin_affineGaussian`, `covariance_eval_affineGaussian`, `affineGaussian_eq` | Complete (Mathlib `multivariateGaussian`) |
| PSD kernels are exactly the covariances of finite families | `isPSDKernel_iff_exists_field` | Complete |
| Consistency of finite-dimensional Gaussian laws (marginalisation) | `isProjectiveMeasureFamily_kernelFamily`, `covariance_kernelFamily` | Complete |
| Gaussian field on all of `S` (projective limit of the finite-dimensional laws), any index set, any mean | `IsPSDKernel.exists_feature_map`, `exists_isonormal`, `exists_isGaussianProcess`, `exists_isProjectiveLimit_kernelFamily` (`RandomField/GaussianProcess.lean`) | Complete, by the isonormal process. Kolmogorov's extension theorem for general laws is not in Mathlib v4.35.0 and is not proved |
| Sample path regularity, continuous modifications | `integral_sq_increment`, `tendsto_integral_sq_increment`, `measureReal_ge_le`, `tendsto_measureReal_ge`, `isKolmogorovProcess_two`, `integral_sq_increment_le_gaussian`, `isKolmogorovProcess_gaussianKernel` (`RandomField/Regularity.lean`) | Partial: mean-square increment formula, mean-square continuity and continuity in probability from continuous covariance and mean, Mathlib's Kolmogorov condition from mean-square Hölder bounds (exponents `(2, q)`), Gaussian covariance gives `(2, 2)` Complete; higher Gaussian moments (`(2k, 2k)`), the Kolmogorov–Chentsov theorem (not in Mathlib v4.35.0), sample-path continuity, Hölder and differentiability Not Started. Finite-grid statements and sample-path statements are kept apart: nothing here is about paths |
| Conditional Gaussian distribution, GP regression = kriging as conditional expectation | `covariance_residual_obs`, `covariance_residual`, `schur_posSemidef`, `schur_of_block`, `indepFun_residual_obs`, `condExp_eq_linear`, `gain_eq_simpleKriging` (`RandomField/Conditional.lean`) | Complete: for invertible `Σyy` and measurable vectors, residual uncorrelated with and (Gaussian) independent of the observations, residual covariance = Schur complement (PSD), `E[X | σ(Y)]` = linear predictor = simple kriging. The regular conditional law and singular `Σyy` are in `RandomField/ConditionalLaw.lean` (§4) |

### Covariance and variogram models

| Model | Valid as | Spaces (literature) | Here |
| --- | --- | --- | --- |
| Constant | covariance, PSD not PD | any set | `constKernel_isPSDKernel` (Complete) |
| White noise / nugget | covariance, PSD | any set | `whiteNoise_isPSDKernel` (Complete) |
| Gaussian `exp(−‖x − y‖²)` | covariance | every real inner product space, anisotropic versions | `isPSDKernel_gaussian`, `isPSDKernel_gaussian_comp` (Complete) |
| Exponential `exp(−|x − y|)` | covariance | `ℝ`; `ℓ¹` version on `ℝⁿ` | `isPSDKernel_exp_abs`, `isPSDKernel_exp_l1`; Euclidean norm in every dimension: `isPSDKernel_exp_norm` (Complete) |
| Powered exponential `exp(−a‖x − y‖^β)`, `0 < β ≤ 2` | covariance | every real inner product space | `isPSDKernel_exp_norm_rpow` (Complete; failure for `β > 2` Not Started) |
| Generalized Cauchy, rational quadratic `(1 + a‖x − y‖^β)^{−p}` | covariance | every real inner product space | `isPSDKernel_cauchy_norm` (Complete) |
| Power variogram `‖x − y‖^β`, `0 < β ≤ 2` | variogram | every real inner product space | `isCNDKernel_norm_rpow` (Complete) |
| Schoenberg: `γ` CND iff `exp(−tγ)` PSD for all `t ≥ 0`; powers `γ^α`, `0 < α ≤ 1`; mixtures | — | any set | `isCNDKernel_iff_exp_psd`, `IsCNDKernel.rpow`, `IsCNDKernel.cauchy`, `isPSDKernel_integral` (Complete) |
| Linear variogram `|h|` | variogram only | `ℝ` | `isCNDKernel_abs`, `abs_not_psd`, `linear_variogram_not_stationary` (Complete, Counterexample) |
| Spherical | covariance | `ℝᵈ`, `d ≤ 3` only | Not Started |
| Matérn `ν` | covariance | `ℝᵈ` all `d`; sphere with geodesic distance only `ν ≤ 1/2` | Not Started (needs Bessel functions) |
| `cos(s − t)` (periodic) | covariance | `ℝ` | `cos_isPSDKernel` (Complete) |
| Gaussian with geodesic distance on `S²` | **not** a covariance | sphere | `JointWorld.geodesicGaussian_not_psd` (Counterexample, joint library); chordal version PSD: `JointWorld.chordalGaussian_psd` |

### Tobler's first law (`RandomField/Tobler.lean`)

| Property | Theorem | Status |
| --- | --- | --- |
| Distance decay as a property of a kernel | `DistanceDecay` | Complete (definition) |
| PSD does not imply decay | `cos_isPSDKernel`, `cos_not_distanceDecay` | Counterexample |
| Decay is compatible with no dependence (white noise) | `whiteNoise_distanceDecay` | Complete |
| A sample's Moran's I does not determine the covariance | `deterministic_field_cov_zero` with `moranI_counterexample` | Counterexample |
| Stationarity, isotropy, heterogeneity, scale dependence relations | partly in §3 | Partial |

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
| Universal kriging: unbiased iff `Fᵀ w = f₀`; optimality and uniqueness of the bordered system | `universal_unbiased_iff`, `universalKriging_decomp`, `universalKriging_le`, `universalKriging_unique` | Complete |
| Universal kriging: the bordered system has exactly one solution for positive definite `K` and full column rank; full column rank is necessary for solvability at every target | `exists_universalKriging`, `universalKriging_system_unique`, `exists_universalKriging_iff` | Complete |
| Gaussian process regression = conditional expectation | `condExp_eq_linear`, `gain_eq_simpleKriging`, `covY_mulVec_gain` | Complete for invertible observation covariance (jointly Gaussian, measurable) |
| Regular conditional law `X given Y = y ~ N(E X + G(y − E Y), Σxx − G Σyx)`, singular `Σyy` allowed; predictive law of one coordinate | `Conditional.exists_isGain`, `Conditional.IsGain.condDistrib_eq`, `Conditional.condDistrib_eq_gaussian`, `Conditional.IsGain.condDistrib_eval_eq` (`RandomField/ConditionalLaw.lean`) | Complete (Mathlib `condDistrib`) |
| Simple kriging = orthogonal projection in `L²`; existence of a best linear predictor for singular `K`; normal equations necessary and sufficient; a.s. uniqueness of the predictor | `starProjection_eq_iff`, `exists_simpleKriging_weights`, `exists_sk_optimal`, `sk_optimal_iff`, `skError_ae_unique`, `norm_sub_starProjection_sq` (`Kriging/Projection.lean`) | Complete |

## 5. Sampling and identifiability

| Property | Theorem | Status |
| --- | --- | --- |
| Finitely many observations do not determine a function | `not_identifiable` | Counterexample |
| Continuity (even Lipschitz with unknown constant) does not help | `not_identifiable_continuous` | Counterexample |
| Known Lipschitz constant: bounds, attained by McShane envelopes | `lipschitz_bounds`, `upperEnv_lipschitz`, `lowerEnv_lipschitz`, `envelopes_at`, `exists_lipschitz_extension` | Complete |
| Width `≤ 2 L dist` to the data; fill-distance bound `L h` | `envelope_width_le`, `midpoint_error_le` | Complete |
| Separation distance, covering radius, cross-validation | `Covers`, `measure_le_card_mul_of_covers`, `covers_minSep_bound`, `covers_minSep_real` (`PointProcess/Design.lean`) | Partial: covering and packing bounds and their combination (fill distance and separation constrain each other; on `[0,1]`, `r ≤ 2h(1+r)`) Complete; cross-validation and fill-distance error bounds of kernel interpolation Not Started |
| Area from random points: mean, variance `p (1 - p) / n`, Hoeffding bound `2 exp (-2 n t²)`, probability `(1 - p)ⁿ` that no point falls into the set | `MonteCarlo.integral_hitShare`, `MonteCarlo.variance_hitShare`, `MonteCarlo.hitShare_tail`, `MonteCarlo.measure_no_hit_le`, `MonteCarlo.mul_cond_eq` | Complete for independent points with a common law |

## 6. Aggregation and change of support

| Property | Theorem | Status |
| --- | --- | --- |
| Totals preserved; grand mean = size-weighted mean of zone means | `sum_zoneTotal`, `weighted_zoneMean` | Complete |
| MAUP: variance and slope depend on the zoning | `maup_variance`, `maup_slope` | Counterexample |
| Ecological fallacy | `ecological_fallacy` | Counterexample |
| Block averages of a random field on finite blocks (change of support) | `blockCov`, `IsPSDKernel.block`, `variance_blockAvg`, `blockCov_self_le`, `blockCov_whiteNoise_self` | Partial: finite blocks Complete (block covariance is PSD, equals the block-average variance, at most the mean point variance; white noise averages to `σ²/|A|`); continuous blocks (integrals over regions) Not Started |

## 7. Point processes, spatial regression

| Topic | Status |
| --- | --- |
| Point process as random counting measure, intensity, moment measures, Poisson process, CSR, K-function | Partial: fixed-count CSR, the Poisson process on a window, its moment measures and K-function in §10; general random counting measures Not Started |
| SAR, CAR, GMRF, precision matrices | Partial: `precision_posDef`, `covariance_of_precision`, `exists_gmrf`, `sar_solution`, `sar_covariance_posSemidef`, `laplacian_add_nugget_posDef`; conditional independence in the next row |
| Conditional independence given the rest ⟺ zero precision block (Gaussian vectors with positive definite covariance); pairwise Markov property; CAR models | Complete: `Conditional.condIndepFun_iff_precision_eq_zero`, `Conditional.condIndepFun_pair_iff_precision_eq_zero`, `Conditional.condIndepFun_car_iff` (`RandomField/Markov.lean`) |
| Space–time covariance: separable models PSD; a non-separable valid model | Complete: `separable_psd`, `nonseparable_gaussian_psd`, `nonseparable_gaussian_not_separable` |

## 9. Constrained domain randomization (`Randomization/Basic.lean`)

| Property | Theorem | Status |
| --- | --- | --- |
| Deterministic validity preservation | `Randomization.valid_of_preserves` | Complete |
| Compositional preservation | `Randomization.valid_foldr`, `Randomization.PreservesValidity.comp` | Complete |
| Almost sure preservation, pushforward law, random initial worlds | `Randomization.ae_valid`, `Randomization.map_invalid_eq_zero`, `Randomization.ae_valid_random` | Complete |
| Valid but degenerate; valid but not covering | `Randomization.valid_but_degenerate`, `Randomization.valid_but_not_covering` | Counterexample |
| Nontriviality for a concrete generator | `Randomization.nontrivial_example` | Complete |
| Support of generated laws in general | `Randomization.image_support_subset`, `Randomization.range_subset_support_map` (`Randomization/Diversity.lean`); `gaussianReal_isOpenPosMeasure`, `stdGaussian_isOpenPosMeasure`, `multivariateGaussian_isOpenPosMeasure`, `support_multivariateGaussian` (`Randomization/Support.lean`) | Partial: continuous generators map input support into output support; full-support inputs cover the range; a Gaussian vector with positive definite covariance has full support. Singular covariances and non-Gaussian inputs not covered |
| Nonconstant map vs nondegenerate law | `Randomization.Nonconstant`, `Randomization.Nondegenerate`, `Randomization.Nondegenerate.nonconstant`, `Randomization.nonconstant_but_degenerate`, `Randomization.map_ne_dirac`, `Randomization.nondegenerate_iff_map_ne_dirac` | Complete (with counterexample to the converse) |
| Nondegeneracy from a Gaussian statistic | `Randomization.Nondegenerate.of_comp`, `Randomization.nondegenerate_of_hasGaussianLaw` | Complete |
| Constrained sampling: Gaussian laws are unbounded; truncation is supported in the constraint set and changes the law; rejection fails `n` times with probability `(1 − μ A)ⁿ`, tending to zero iff `μ A > 0`; clamping creates boundary atoms; union bound for chance constraints | `Randomization.gaussianReal_unbounded`, `Randomization.cond_ae_mem`, `Randomization.cond_ne_self`, `Randomization.rejection_all_fail`, `Randomization.tendsto_rejection_all_fail`, `Randomization.clamp_atom`, `Randomization.union_bound`, `Randomization.all_hold_ge` (`Randomization/Constrained.lean`) | Complete for these statements; Markov transition kernels and sequential generation not formalised |

## 10. Point patterns (`PointProcess/Basic.lean`)

| Property | Theorem | Status |
| --- | --- | --- |
| Uniform points in a window, mean count `n μ(A ∩ W)/μ(W)` | `PointProcess.uniformPoints`, `PointProcess.count_eq_sum`, `PointProcess.integral_count` | Complete |
| Hard-core packing bound | `PointProcess.MinSep`, `PointProcess.card_mul_le_of_minSep` | Complete |
| Hard-core generator: sequential inhibition keeps `r`-separated candidates; sound, subset of the candidates, maximal (rejected candidates within `r` of a kept point), valid for every sample | `PointProcess.thin`, `PointProcess.pairwise_thin`, `PointProcess.minSep_thin`, `PointProcess.thin_subset`, `PointProcess.thin_maximal`, `PointProcess.card_mul_le_thin`, `PointProcess.thin_valid_every_sample` (`PointProcess/HardCore.lean`) | Partial: deterministic guarantees Complete; the law of the thinned configuration (intensity, pair correlation) not computed |
| Poisson process on a window: Poisson counts, independence in disjoint sets, characteristic functional | `Poisson.poissonProcess`, `Poisson.integral_exp_sum`, `Poisson.map_count`, `Poisson.iIndepFun_count`, `Poisson.map_count_windowProcess` (`PointProcess/Poisson.lean`) | Complete (finite intensity measure; not on all of `ℝⁿ`) |
| Campbell's formula, first and second order (moment measures) | `Poisson.lintegral_sum`, `Poisson.lintegral_pairSum`, `Poisson.lintegral_sum_windowProcess`, `Poisson.lintegral_pairSum_windowProcess` | Complete for the Poisson process |
| Ripley's K under CSR: volume of a ball, `π s²` in the plane (minus sampling) | `Poisson.ripleyK`, `Poisson.ripleyK_windowProcess`, `Poisson.ripleyK_plane` | Complete; estimators and other edge corrections not started |
| Distance to the nearest point under CSR: empty disks, mean, variance, the constant 0.26136 | `count_ball_eq_zero`, `mean_distance`, `mean_sq_distance`, `variance_distance`, `clark_evans_constant` | Complete for a disk inside the window; edge effects and the dependence between points not covered |
| Mean centre and median centre; Weiszfeld's iteration | `sum_sq_dist_eq`, `meanCentre_le`, `eq_meanCentre_of_le`, `exists_medianCentre`, `travel_weiszfeld_le`, `travel_weiszfeld_lt`, `weiszfeld_eq_self_iff`, `weiszfeld_cancel`, `weights_matter` | Convergence of the iterates and iterates that hit a point not covered |
| Standard deviational ellipse: directions of largest and smallest spread | `spread_ellipseAngle`, `spread_ellipseAngle_add`, `cross_axis_le`, `spread_of_uncorrelated` | Complete for the angle and the order of the axes |
| Mean direction and circular variance | `sum_cos_sub_le`, `sum_cos_sub_meanDirection`, `sum_cos_sub_opposite`, `circularVariance_mem`, `circularVariance_eq_zero_iff`, `resultant_add_const` | Complete; distributions on the circle not started |
| k-means (Lloyd) | `inertia_assign_le`, `inertia_recentre_le`, `inertia_lloyd_le`, `exists_inertia_stable`, `kmeans_local` | The sum settles; that the division itself settles, and how fast, not covered |
| Density-based clusters (DBSCAN) | `linked_equivalence`, `cluster_eq_of_linked`, `disjoint_core_of_not_linked`, `cluster_closed`, `cluster_subset_of_closed`, `border_in_two_clusters` | The clusters, not a program that finds them |
| Nearest-neighbour distribution, marks, inhomogeneous K, Cox and cluster processes | — | Not Started |

## 8. Textbooks

| Source | Chapters | Coverage |
| --- | --- | --- |
| Cressie, *Statistics for Spatial Data* (rev. ed. 1993) | Ch. 2 (geostatistics: stationarity, variogram, estimation, models) | Partial: §2.3 stationarity, variogram properties, classical estimator; models surveyed only |
| | Ch. 3 (kriging) | Partial: simple, ordinary and universal kriging complete (known covariance); simple kriging as Gaussian conditional expectation complete; block and lognormal kriging not started |
| | Ch. 6–7 (lattice models and data) | Partial: Moran, Geary, randomization means and variances complete; SAR/CAR precision and solution partial |
| | Ch. 8 (point patterns) | Partial: fixed-count CSR mean count, hard-core packing bound, Poisson process on a window, K-function under CSR; other models and estimation not started |
| Cressie & Wikle, *Statistics for Spatio-Temporal Data* (2011) | spatio-temporal covariance, dynamical models | Partial: separable and one non-separable space–time covariance; dynamical models not started |
| Diggle, *Statistical Analysis of Spatial and Spatio-Temporal Point Patterns* (3rd ed. 2013) | CSR, K-function, nearest-neighbour distances | Partial: CSR conditional on the count and as a Poisson process, K-function under CSR; mean and variance of the nearest-neighbour distance without edge effects |
| Baddeley, Rubak, Turner, *Spatial Point Patterns* (2015) | windows, intensity, K, edge correction | Not Started (data types only) |
| Chilès & Delfiner, *Geostatistics* (2nd ed. 2012) | variogram (conditional negative definiteness), kriging, change of support | Partial: CND, simple/ordinary kriging, nugget and exactness; change of support on finite blocks; continuous blocks not started |
