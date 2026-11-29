# Roadmap

Smallest next steps, in dependency order:

1. **Universal kriging**: weights with `Fᵀ w = f₀` for a design matrix `F`;
   the bordered system, unbiasedness for every coefficient vector, and the
   reduction to ordinary kriging for `F = 𝟙`.
2. **L² projection**: simple kriging as Mathlib's orthogonal projection onto
   the span of the centred observations in `Lp ℝ 2 μ`, giving existence of a
   best predictor for a singular `K`.
3. **Covariance models**: positive definiteness of the exponential kernel on
   `ℝ` (via Bochner or an explicit Ornstein–Uhlenbeck construction) and of
   the linear variogram's conditional negative definiteness.
4. **Randomization variances** of Moran's I and Geary's C (Cliff–Ord).
5. **Point processes**: random counting measures on a measurable space,
   intensity measure, the homogeneous Poisson process on a window, and
   `K(r) = πr²` in the plane.
6. **SAR/CAR**: invertibility of `I − ρW` for `|ρ| ‖W‖ < 1`, precision
   matrices from the Laplacian, conditional independence and zero entries.
7. **Change of support**: block means of a second-order field and their
   covariances (needs measurability of the field in the location).
8. **Triangulation interpolation** on LeanComputationalGeometry's
   triangulations (would add the first sibling dependency).
