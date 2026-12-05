# Tables

The results behind the numerical statements of the paper, in folders that follow `scripts/`.

| Path | Contents |
| --- | --- |
| `n4/`, `n5/` | a record of the solve at each degree, for the quartic K3 surface (degrees 2 to 1882) and the quintic threefold (degrees 15 to 684, with gaps): residual, iterations, time and memory |
| `continuum/extension/n4/` | the quartic K3 surface at degrees 3072 and 3600; the first is the largest K3 run of Appendix A.3 |
| `continuum/refined/` | solutions at selected degrees, polished to smaller residuals, behind the convergence rates of Section 6 |
| `continuum/refined_rates*` | the measured convergence rates, with their fits and figures |
| `paper/table1_fit_comparison_20261128/` | the comparison behind Table 1 |
| `k3_exponents_highk.csv` | the weights of the quartic K3 surface by orbit, at every degree up to 50 |
| `transport_n3_k2_12.csv`, `transport_n4_k2_16.csv` | summaries of the solutions at low degree, for the elliptic curves and the K3 surface |

The per-level weights (`k<N>.csv`) and other bulk arrays are not tracked, since they are
regenerable and run to gigabytes; `.gitignore` in this folder lists what stays out.

A result of a long run has a manifest `<name>.manifest.json` beside it, written by
`tooling/bin/record.sh`. It records the command, the start time, the git revision with a flag
for uncommitted changes, the SHA-256 of the scripts and package files that the run used, the
exit status and the peak memory. The runs were made in the development repository, whose
history is not public, so the recorded revisions do not resolve here. Records written before
28 November 2026 call the package by its earlier name, `tropf`.
