# Roadmap

Done since the first version of this file: universal kriging (partial),
PSD kernel closure and Gaussian / exponential models, SAR/CAR precision,
finite block averages, fixed-count point patterns, randomization theory,
and conditional Gaussian vectors (`RandomField/Conditional.lean`).

Smallest next steps, in dependency order:

1. **Regular conditional law** of a Gaussian vector given another
   (`condDistrib`), from the independence of the residual.
2. **Conditional independence and zero precision entries** for GMRFs, from
   step 1 and the block inverse.
3. **L² projection**: simple kriging as Mathlib's orthogonal projection onto
   the span of the centred observations in `Lp ℝ 2 μ`, giving existence of a
   best predictor for a singular `K`.
4. **Covariance models**: the exponential kernel with the Euclidean norm on
   `ℝⁿ` (as a mixture of Gaussian kernels), Wendland and spherical models,
   half-integer Matérn models from their closed forms.
5. **Kolmogorov extension** for countable index sets, then the Gaussian
   process on all locations.
6. **Sample path regularity**: Mathlib's `IsKolmogorovProcess` and moment
   bounds for Gaussian increments.
7. **Poisson point process on a window** (Poisson count, independent uniform
   locations), independence of counts in disjoint sets, Campbell's formula,
   `K(r) = πr²`.
8. **Randomization variances** of Moran's I and Geary's C (Cliff–Ord).
9. **Continuous change of support** (needs measurability of the field in the
   location).
