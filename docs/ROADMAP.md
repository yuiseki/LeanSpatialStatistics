# Roadmap

Done since the first version of this file: universal kriging (partial),
PSD kernel closure and Gaussian / exponential models, SAR/CAR precision,
finite block averages, fixed-count point patterns, randomization theory,
conditional Gaussian vectors (`RandomField/Conditional.lean`), their regular
conditional law (`RandomField/ConditionalLaw.lean`), conditional independence
and zero precision entries (`RandomField/Markov.lean`), simple kriging as an
`L²` projection (`Kriging/Projection.lean`), the Gaussian process on all locations
(`RandomField/GaussianProcess.lean`), the Poisson process on a window with
Campbell's formulas and `K(s) = πs²` (`PointProcess/Poisson.lean`), and the
Cliff–Ord randomization variances (`Autocorrelation/Randomization.lean`).

Smallest next steps, in dependency order:

1. **Covariance models**: the exponential kernel with the Euclidean norm on
   `ℝⁿ` (as a mixture of Gaussian kernels), Wendland and spherical models,
   half-integer Matérn models from their closed forms.
2. **Sample path regularity**: Mathlib's `IsKolmogorovProcess` and moment
   bounds for Gaussian increments.
3. **Continuous change of support** (needs measurability of the field in the
   location).
4. **Universal kriging**: existence of the bordered solution under full column
   rank.
