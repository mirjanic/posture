.PHONY: help bootstrap check python test-tooling

# The package's own environment. The viz and tables extras are needed by the plotting and
# parquet tests and by pyrefly; without them those fail on missing imports.
PY := uv run --extra viz --extra tables

# Python sources held to the lint and format rules; pyproject.toml sets the rules per folder.
PY_SOURCES := posture tests scripts tooling

help:
	@echo 'make check            the Python checks and the tooling tests'
	@echo 'make python           pytest, ruff, pyrefly and the CLI smoke test'
	@echo 'make test-tooling     tests of the tooling'
	@echo 'make bootstrap        sync the Python environment'
	@echo 'Kept computations: tooling/bin/record.sh OUTDIR -- command (memory cap + manifest)'
	@for f in $(wildcard *.mk); do sed -n 's/^## //p' $$f; done

bootstrap:
	uv sync --extra viz --extra tables

python:
	$(PY) pytest tests/ -q
	$(PY) ruff check $(PY_SOURCES)
	$(PY) ruff format --check $(PY_SOURCES)
	$(PY) pyrefly check
	$(PY) posture --n 3 --k 10 --certify

test-tooling:
	python3 -m unittest discover -s tooling/tests -p 'test_*.py'

check: python test-tooling

# Optional parts of the project add their own targets in *.mk files.
-include $(wildcard *.mk)
