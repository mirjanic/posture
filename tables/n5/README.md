# Quintic equal-volume tables

This is the standard location for the computed n=5 levels. It currently
contains 390 completed levels, with the largest at k=684. The upper range
is a sparse continuation ladder; not every integer degree was computed.

The promoted `kNNN.csv` files have one row per permutation orbit, in the
chamber solver's canonical order. Their columns are `n,k,a1,a2,a3,a4,a5,f`,
with the coordinates ascending and `f` in the minimum-zero gauge. Some
older tables list every physical monomial instead; the package reader
supports both layouts. The adjacent JSON retains the solver's mass
residual, iteration history when available, and provenance.

On 4 November 2026, all 97 completed checkpoints at k>=312 from
`tables/continuum/quintic_high_k_20261025` were merged here. Every one of their
71,553,319 CSV rows was checked against the checkpoint, including exact
float round trips. Byte-identical `kNNN.npz` sidecars make those large levels
quick to read. Original checkpoints remain available for existing references.

The [promotion manifest](../continuum/resonant_capacity_audit_20261103/quintic_table_promotion.json)
lists degrees, row counts, hashes and recorded residuals. Reproduce the merge
with `uv run python scripts/continuum/promote_quintic_tables_20261104.py`.
The merge reuses completed solutions; it does not recompute their cells or
claim a new numerical certificate. The large-k audit recomputes the geometry
at selected levels with the current implementation.
