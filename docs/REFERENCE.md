# References

Textbooks (structure of the ledger):

- N. Cressie, *Statistics for Spatial Data*, revised ed., Wiley, 1993.
- N. Cressie, C. K. Wikle, *Statistics for Spatio-Temporal Data*, Wiley, 2011.
- P. J. Diggle, *Statistical Analysis of Spatial and Spatio-Temporal Point
  Patterns*, 3rd ed., CRC, 2013.
- A. Baddeley, E. Rubak, R. Turner, *Spatial Point Patterns: Methodology and
  Applications with R*, CRC, 2015.
- J.-P. Chilès, P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*,
  2nd ed., Wiley, 2012.

Original sources of the formalized statements:

- P. A. P. Moran, Notes on continuous stochastic phenomena, *Biometrika* 37
  (1950). Moran's I.
- R. C. Geary, The contiguity ratio and statistical mapping, *The
  Incorporated Statistician* 5 (1954). Geary's C.
- A. D. Cliff, J. K. Ord, *Spatial Processes: Models and Applications*,
  Pion, 1981. Randomization moments of I and C.
- L. Anselin, Local indicators of spatial association — LISA, *Geographical
  Analysis* 27 (1995).
- A. Getis, J. K. Ord, The analysis of spatial association by use of
  distance statistics, *Geographical Analysis* 24 (1992).
- G. Matheron, Principles of geostatistics, *Economic Geology* 58 (1963).
  Semivariogram, classical estimator, kriging.
- E. J. McShane, Extension of range of functions, *Bull. AMS* 40 (1934).
  Lipschitz envelopes.
- S. Openshaw, *The Modifiable Areal Unit Problem*, CATMOG 38, 1984.
- W. S. Robinson, Ecological correlations and the behavior of individuals,
  *American Sociological Review* 15 (1950).
- I. J. Schoenberg, Metric spaces and positive definite functions, *Trans.
  AMS* 44 (1938).
- A. D. Cliff, J. K. Ord, *Spatial Processes: Models and Applications*, Pion,
  1981. Randomization moments of I and C.
- B. D. Ripley, The second-order analysis of stationary point processes,
  *J. Appl. Probab.* 13 (1976).
- T. Gneiting, Strictly and non-strictly positive definite functions on
  spheres, *Bernoulli* 19 (2013). Validity of covariance models with
  geodesic distance (cited in the model table, not formalized).

Mathlib (v4.35.0) definitions reused: `ProbabilityTheory.covariance`,
`ProbabilityTheory.variance`, `variance_fun_sum`, `covariance_*`,
`IndepFun.covariance_eq_zero`, `MeasureTheory.MemLp`, `integral_*`,
`gaussianReal`, `Matrix.PosSemidef`, `Matrix.PosDef`, `PosDef.inv`,
`PosDef.isUnit`, `Matrix.mulVec`, `dotProduct`, `SimpleGraph.adjMatrix`,
`SimpleGraph.fromRel`, `discrim_le_zero`, `Finset.sum_fiberwise`,
`Equiv.Perm`, `Real.rpow`.
