# `make check`  : arithmetic checkers (Python + PARI/GP), a few seconds.
# `make lean`   : builds the Lean proof and checks its axioms are only propext, Classical.choice,
#                Quot.sound (needs elan; downloads Mathlib's cache; about an hour on two cores).
# `make all`    : both.
# `make grh`    : C6, the full class group ASSUMING GRH (PARI quadclassunit); separate on purpose.
# Every step must exit 0 AND print its PASS line; otherwise make stops with an error.
SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
.PHONY: all check hashes python pari lean grh

all: check lean
	@echo "ALL PASS (arithmetic checks and Lean build)"

check: hashes python pari
	@echo "ALL PASS (arithmetic checks; run 'make lean' or 'make all' for the Lean proof)"

hashes:
	cd data && sha256sum -c SHA256SUMS

python:
	python3 verify/classgroup.py | tee .out_cg
	grep -q "^C4 PASS" .out_cg
	python3 verify/fundamental.py | tee .out_fd
	grep -q "^C2 PASS" .out_fd
	rm -f .out_cg .out_fd

pari:
	gp -q -f verify/check.gp < /dev/null | tee .out_gp
	grep -qx "PARI ALL PASS" .out_gp
	! grep -q "PARI FAIL" .out_gp
	rm -f .out_gp

lean:
	cd lean && lake exe cache get && lake build
	cd lean && lake env lean CheckAxioms.lean | tee ../.out_ax
	grep -q "classGroup_contains_Z3_pow_9' depends on axioms: \[propext, Classical.choice, Quot.sound\]" .out_ax
	! grep -q "ofReduceBool\|native" .out_ax
	rm -f .out_ax

grh:
	gp -q -f verify/grh_classgroup.gp < /dev/null | tee .out_grh
	grep -qx "PASS C6 (assuming GRH)" .out_grh
	rm -f .out_grh
