# Limitations

- **Division by zero.** Lean defines `x / 0 = 0`. Moran's I, Geary's C, local
  statistics, IDW, zone means, sample slopes and the empirical
  semivariogram all have a value in degenerate cases (zero total weight,
  constant data, empty bins, empty zones, constant predictor); that value is
  a convention and not the statistic. The theorems carry the nondegeneracy
  hypotheses explicitly (`MoranDefined`, `sumSq z ≠ 0`, `(binPairs B).Nonempty`).
- **No sample paths.** Random fields are families of random variables;
  nothing about sample paths or measurability in the location is formalized.
  A PSD kernel is shown to be the covariance of a Gaussian process on the
  whole index set (`exists_isGaussianProcess`), but no continuous or jointly
  measurable version of it is constructed. Kolmogorov's extension theorem for
  general (non-Gaussian) consistent laws is not proved.
- **Kriging optimality** is optimality among linear predictors for the
  assumed covariance. It is not a statement about the correctness of that
  covariance for real data. For jointly Gaussian vectors with invertible
  observation covariance the simple-kriging predictor is the conditional
  expectation (`condExp_eq_linear`), and the regular conditional law is
  identified also for a singular one (`IsGain.condDistrib_eq`).
- **Moran's I bounds** use a Rayleigh-quotient hypothesis; the identification
  of the best constant with an eigenvalue of `M W M` is not proved here.
  Randomization variances of I and C are exact; asymptotic normality and
  significance testing are absent.
- **Stationarity.** Second-order stationarity not implying strict
  stationarity, isotropy versus anisotropy examples, and invariance under
  rotations of the sphere are not formalized. Gaussian, exponential,
  powered exponential and generalized Cauchy models are proved PSD in every
  dimension; the spherical and Matérn models are recorded from the literature
  only.
- **Point processes**: a fixed number of uniform points, hard-core bounds, and
  the Poisson process with a finite intensity measure (a window). The K-function
  is computed for that model by minus sampling; no estimator, no process on
  all of `ℝⁿ`, no clustering models. **SAR/CAR/GMRF**: precision
  matrices, solutions and the pairwise and setwise Markov properties given
  *all* other units; the global Markov property for separating sets of a graph
  is not stated. **Change of
  support**: finite blocks only. **Cross-validation**: not started.
- **No dependency on the siblings.** Statements that need another library
  (terrain interpolation on LeanComputationalGeometry's triangles, spherical
  kernels with LeanGeodesy, the integrated world generator) live in the joint
  library `joint/JointWorld` of LeanGeodesy, built by `scripts/joint_check.sh`.
- **Centres and clusters.** That the iterates of Weiszfeld and of Lloyd converge is
  not proved, only that the sums do not grow (and that Lloyd's sum settles).
  Density-based clusters are described as sets; no program that finds them is verified.
- **Distance to the nearest point.** Edge effects are not covered, and the distances of
  different points depend on each other, so the usual standard error is an approximation.
