# Roadmap

Done since the first version of this file: universal kriging,
PSD kernel closure and Gaussian / exponential models, SAR/CAR precision,
finite block averages, fixed-count point patterns, randomization theory,
conditional Gaussian vectors (`RandomField/Conditional.lean`), their regular
conditional law (`RandomField/ConditionalLaw.lean`), conditional independence
and zero precision entries (`RandomField/Markov.lean`), simple kriging as an
`L²` projection (`Kriging/Projection.lean`), the Gaussian process on all locations
(`RandomField/GaussianProcess.lean`), the Poisson process on a window with
Campbell's formulas and `K(s) = πs²` (`PointProcess/Poisson.lean`), the
Cliff–Ord randomization variances (`Autocorrelation/Randomization.lean`), and
Schoenberg's theorem with the Euclidean exponential, powered exponential,
Cauchy and power models (`Variogram/Schoenberg.lean`).

Smallest next steps, in dependency order:

1. **Covariance models**: Wendland and spherical models, Matérn models
   (half-integer orders from their closed forms).
2. **Sample path regularity**: Mathlib's `IsKolmogorovProcess` and moment
   bounds for Gaussian increments.
3. **Continuous change of support** (needs measurability of the field in the
   location).
