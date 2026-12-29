# Roadmap

Done since the first version of this file: universal kriging (partial),
PSD kernel closure and Gaussian / exponential models, SAR/CAR precision,
finite block averages, fixed-count point patterns, randomization theory,
conditional Gaussian vectors (`RandomField/Conditional.lean`), their regular
conditional law (`RandomField/ConditionalLaw.lean`), conditional independence
and zero precision entries (`RandomField/Markov.lean`), and simple kriging as
an `L²` projection (`Kriging/Projection.lean`).

Smallest next steps, in dependency order:

1. **Covariance models**: the exponential kernel with the Euclidean norm on
   `ℝⁿ` (as a mixture of Gaussian kernels), Wendland and spherical models,
   half-integer Matérn models from their closed forms.
2. **Kolmogorov extension** for countable index sets, then the Gaussian
   process on all locations.
3. **Sample path regularity**: Mathlib's `IsKolmogorovProcess` and moment
   bounds for Gaussian increments.
4. **Poisson point process on a window** (Poisson count, independent uniform
   locations), independence of counts in disjoint sets, Campbell's formula,
   `K(r) = πr²`.
5. **Randomization variances** of Moran's I and Geary's C (Cliff–Ord).
6. **Continuous change of support** (needs measurability of the field in the
   location).
