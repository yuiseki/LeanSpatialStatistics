# LeanSpatialStatistics

The mathematical foundations of spatial statistics in Lean 4 and Mathlib:
spatial weights and autocorrelation, random fields and covariance,
variograms, interpolation, kriging, and the limits of estimating an unknown
spatial phenomenon from finitely many observations. Every main theorem is
checked by Lean's kernel and audited to depend only on the standard axioms.

The aim is not to reimplement statistical software, but to make precise why
each statistic or predictor works, which assumptions it depends on, and what
it does and does not guarantee.

Status, theorem tables and the textbook coverage ledger: `docs/COVERAGE.md`.
Known limits: `docs/LIMITATIONS.md`. Plan: `docs/ROADMAP.md`. Sources:
`docs/REFERENCE.md`.

Sibling libraries (same Lean `v4.34.0` and Mathlib `v4.34.0`):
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

Lean `v4.34.0`, Mathlib `v4.34.0`, and the axioms `propext`,
`Classical.choice`, `Quot.sound`. No `sorry`, `admit`, project axioms or
`native_decide`. Formalized statements are known mathematics unless the
ledger says otherwise; statistical optimality theorems are statements about
a model, not about the world the model describes.

## License

Apache-2.0.
