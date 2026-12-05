# Scripts

The computations behind the numerical results of the paper. Each script states its purpose and
its options in its docstring and under `--help`. Long computations run through
`tooling/bin/record.sh`, which caps the memory of the run and writes a manifest next to its
results in `tables/`:

```bash
tooling/bin/record.sh tables/<topic>/<run> -- uv run python scripts/<topic>/<script>.py [options]
```

| Script | Results | In the paper |
| --- | --- | --- |
| `continuum/chamber_ladder.py` | `tables/n4/`, and `tables/n5/` up to degree 307: the solution at each degree with the chamber solver | Appendix A.3 |
| `continuum/quintic_high_k_20261025.py` | `tables/n5/` from degree 313 to 684: the quintic threefold at high degree, including the run at degree 600 | Appendix A.3 |
| `continuum/sparse_extension.py` | `tables/continuum/extension/n4/`: the quartic K3 surface at degrees 3072 and 3600, from a coarser solution | Appendix A.3 |
| `continuum/polish_rates.py` | `tables/continuum/refined/`: solutions at selected degrees, polished to smaller residuals | Section 6 |
| `continuum/refined_rate_analysis.py` | `tables/continuum/refined_rates*`: how fast the weights converge as the degree grows | Section 6 |
| `paper/table1_fit_comparison.py` | `tables/paper/table1_fit_comparison_20261128/`: the comparison behind Table 1 | Appendix A.4 |
