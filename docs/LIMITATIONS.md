# Limitations

- **Division by zero.** Lean defines `x / 0 = 0`. Moran's I, Geary's C, local
  statistics, IDW, zone means, sample slopes and the empirical
  semivariogram all have a value in degenerate cases (zero total weight,
  constant data, empty bins, empty zones, constant predictor); that value is
  a convention and not the statistic. The theorems carry the nondegeneracy
  hypotheses explicitly (`MoranDefined`, `sumSq z ≠ 0`, `(binPairs B).Nonempty`).
- **Finite-dimensional theory only.** Random fields are families of random
  variables; nothing about sample paths, measurability in the location, or
  existence of a field with a prescribed covariance (Kolmogorov extension,
  Gaussian processes) is formalized. A PSD kernel is not shown to be the
  covariance of some field.
- **Kriging optimality** is optimality among linear predictors for the
  assumed covariance. It is not a statement about the correctness of that
  covariance for real data, and Gaussian conditional-expectation optimality
  is not formalized. Universal kriging is not formalized.
- **Moran's I bounds** use a Rayleigh-quotient hypothesis; the identification
  of the best constant with an eigenvalue of `M W M` is not proved here.
  Randomization variances of I and C, and significance testing, are absent.
- **Stationarity.** Second-order stationarity not implying strict
  stationarity, isotropy versus anisotropy examples, and invariance under
  rotations of the sphere are not formalized. Covariance model validity
  (spherical, exponential, Gaussian, Matérn) is recorded from the literature
  only.
- **Point processes, SAR/CAR/GMRF, change of support, triangulation-based
  interpolation, cross-validation**: not started.
- **No dependency on the siblings yet.** The metric Voronoi cell and the
  plane are defined generally here; connecting to LeanComputationalGeometry's
  Voronoi diagrams and triangulations (and to `Point2D`) is future work.
