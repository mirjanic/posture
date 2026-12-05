# Targets of the Lean formalisation in lean/. The Makefile includes this file when it is
# present; check then also runs lean, and bootstrap also installs Lean and Mathlib.

.PHONY: bootstrap-lean lean certify audit test-comparator

# The Lean project.
LEAN_DIR := lean

# Process-tree memory cap in GB for the sandboxed kernel checks (certify, audit).
LEAN_MEMORY_GB ?= 10
LEAN_CAPPED := ../tooling/bin/capped.sh -T -g $(LEAN_MEMORY_GB)

## Lean targets (lean.mk; check also runs lean, bootstrap also installs Lean):
## make lean             build lean/, apply the warning policy, audit every axiom
## make certify          Comparator: trusted statements vs the Posture library, all kernels
## make audit            replay the whole Lean library through all bundled kernels;
##                        fails by design while lean/deferred.json is non-empty
## make test-comparator  real Comparator acceptance and rejection controls

check: lean
bootstrap: bootstrap-lean

bootstrap-lean:
	elan toolchain install "$$(cat $(LEAN_DIR)/lean-toolchain)"
	cd $(LEAN_DIR) && lake exe cache get

lean:
	python3 tooling/check_lean.py --build

certify:
	cd $(LEAN_DIR) && $(LEAN_CAPPED) lake comparator --paranoid

audit:
	cd $(LEAN_DIR) && $(LEAN_CAPPED) lake check --paranoid

test-comparator:
	python3 tooling/test_comparator.py
