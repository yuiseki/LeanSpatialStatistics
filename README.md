# LeanSpatialStatistics

The mathematical foundations of spatial statistics in Lean 4 and Mathlib:
spatial weights and autocorrelation, random fields and covariance,
variograms, interpolation, kriging, and the limits of estimating an unknown
spatial phenomenon from finitely many observations. Every main theorem is
checked by Lean's kernel and audited to depend only on the standard axioms.

The aim is not to reimplement statistical software, but to make precise why
each statistic or predictor works, which assumptions it depends on, and what
it does and does not guarantee.

## What is proved

- Spatial weights and the spatial lag; Moran's I (invariances, quadratic
  form, bounds, a counterexample to `I ∈ [−1, 1]`, mean `−1/(n−1)` under the
  random permutation model); Geary's C (invariances, Laplacian form, mean `1`,
  relation to Moran's I); Cliff–Ord randomization variances of both; local
  Moran and Getis–Ord.
- Random fields: covariance kernels are positive semidefinite, Cauchy–Schwarz,
  observation noise and nuggets; the semivariogram, its conditional negative
  definiteness, strict / second-order / intrinsic stationarity with a
  counterexample; the empirical semivariogram and its expectation.
- Interpolation: IDW and nearest neighbour with invariances and Lipschitz
  error bounds.
- Kriging derived from quadratic optimization and the probability model:
  simple kriging (best linear predictor, orthogonality, uniqueness),
  ordinary kriging (unbiased iff weights sum to one, best linear unbiased
  predictor, existence, variogram form, exactness and its failure with a
  nugget).
- Limits of estimation: finitely many observations do not identify a
  function, even a continuous one; with a known Lipschitz constant the
  possible values are exactly an interval controlled by the fill distance.
- Aggregation: totals and weighted means; MAUP and ecological-fallacy
  counterexamples; block averages of a field on finite blocks.
- PSD kernels: closure under sums, products, limits and pullbacks; Gaussian,
  exponential, powered exponential and Cauchy models with the Euclidean norm in
  every dimension (Schoenberg's theorem), periodic and space–time models; distance
  decay does not imply PSD. Finite-dimensional Gaussian fields `μ + Lε`,
  PSD kernels as exactly the covariances of Gaussian processes on any index
  set, consistency of the finite-dimensional laws.
- Conditioning: for jointly Gaussian vectors with invertible observation
  covariance, the residual is independent of the observations, its
  covariance is the Schur complement, and the conditional expectation is the
  simple-kriging predictor (Gaussian process regression = simple kriging);
  the regular conditional law is identified, also for a singular observation
  covariance. Two groups of units are conditionally independent given the rest
  iff the precision matrix vanishes between them (GMRF, CAR).
- Simple kriging as the orthogonal projection in `L²`: a best linear predictor
  always exists, and the kriging system is necessary and sufficient.
- Universal kriging (unbiasedness, optimality, existence, uniqueness); SAR/CAR/GMRF
  precision matrices; Tobler's first law as a model assumption, with
  counterexamples in both directions.
- Point patterns: fixed-count CSR, the Poisson process on a window (independent
  Poisson counts, Campbell's formulas, `K(s) = πs²`), hard-core packing, covering and
  separation bounds.
- Centres: the mean centre is the only minimiser of the weighted squared distances; a median centre
  exists, a step of Weiszfeld's iteration never makes the sum of distances larger, and where it stands
  still away from the points is a median centre.
- Spread and direction: the angle of the standard deviational ellipse is the direction of largest
  spread; the mean direction and the circular variance.
- Clusters: Lloyd's iteration for k-means settles after finitely many rounds, possibly above the
  smallest value; density-based clusters (DBSCAN) do not depend on the order of the points, except for
  border points.
- Distance to the nearest point under complete randomness: mean `1/(2√λ)` and variance
  `(4 − π)/(4πλ)`, the constants of the nearest-neighbour index.
- Constrained domain randomization: deterministic, compositional and almost
  sure validity preservation; nonconstant generator versus nondegenerate law
  versus support.

Status, theorem tables and the textbook coverage ledger: `docs/COVERAGE.md`.
Known limits: `docs/LIMITATIONS.md`. Plan: `docs/ROADMAP.md`. Sources:
`docs/REFERENCE.md`.

Sibling libraries (same Lean `v4.35.0` and Mathlib `v4.35.0`):
[LeanGeodesy](https://github.com/yuiseki/LeanGeodesy),
[LeanGeospatial](https://github.com/yuiseki/LeanGeospatial),
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry),
[LeanSymbolEmergence](https://github.com/yuiseki/LeanSymbolEmergence).

## Build

```
lake exe cache get
lake build
scripts/audit_axioms.sh
```

## Trust boundary

Lean `v4.35.0`, Mathlib `v4.35.0`, and the axioms `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, `admit`, project axioms or
`native_decide`. Formalized statements are known mathematics unless the
ledger says otherwise; statistical optimality theorems are statements about
a model, not about the world the model describes.

## License

Apache-2.0.
