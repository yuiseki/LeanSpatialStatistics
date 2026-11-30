# AGENTS.md

Guidance for coding agents (and people) working on LeanSpatialStatistics.

## Scope

| Library | Responsibility |
| --- | --- |
| LeanGeodesy | distance on the Earth, ellipsoid, coordinate systems, geodesy |
| LeanGeospatial | topology, regions, spatial relations, spatial logic |
| LeanComputationalGeometry | geometric predicates, convex hulls, Voronoi, Delaunay, triangulations |
| LeanSymbolEmergence | Bayesian inference, finite probability models, Markov chains, factor graphs |
| **LeanSpatialStatistics** | spatial statistics, spatial dependence, random fields, covariance, estimation, prediction, point processes |

## Rules

- Build on Mathlib: `ProbabilityTheory.covariance`, `variance`,
  `Matrix.PosSemidef`, `Matrix.PosDef`, `SimpleGraph.adjMatrix`, `MemLp`,
  measures and integrals. Do not redefine what Mathlib has.
- Keep the sample space and the spatial index set apart: a random field is
  `Z : S → Ω → ℝ` over a probability space `(Ω, μ)`; `S` is where the field
  lives. Observed data (`GeoData`, values on units) are not random variables,
  and estimators are functions of data.
- Generality: definitions that need only a distance live on a metric space,
  those that need a measure on a measure space; specialise to the plane
  (`EuclideanSpace ℝ (Fin 2)`, the siblings' `Point2D`) or the sphere only
  when a theorem needs it. Do not introduce a new point type.
- No dependency on the siblings until a theorem needs their mathematics
  (Voronoi cells, triangulations). Never add a circular dependency, and do
  not change the siblings for this library's sake.
- State the hypotheses: nondegeneracy (nonzero total weight, nonconstant
  data, invertible covariance), measurability, square integrability. Lean's
  `x / 0 = 0` gives every ratio a value; that value is not the statistic, and
  every such formula has a `...Defined` predicate or explicit hypotheses.
- Distinguish positive definite from positive semidefinite, a valid kernel
  from the existence of a field with that kernel, statistical optimality from
  correctness of the model.
- Counterexamples are first-class results: record them in the ledger.
- No `sorry`, `admit`, project `axiom`, `native_decide`; standard axioms only.

## Build and check

```
lake exe cache get
lake build
scripts/audit_axioms.sh
```

`lake build` must finish with no errors and no warnings; it replays the
axiom audit in `LeanSpatialStatistics/Axioms.lean`. Add each main theorem to
the audit with `scripts/add_audit.py name...` and to `docs/COVERAGE.md`.
Use the same Lean toolchain and Mathlib as the siblings (Lean `v4.35.0`,
Mathlib `v4.35.0`).

## Git

Work on `main` in small commits that each build and pass the audit. No
squash, no force push. Identifiers, docstrings, commit messages and docs are
in English.
