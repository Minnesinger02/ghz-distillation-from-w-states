PYTHON ?= python3
PDFLATEX ?= pdflatex

.PHONY: check paper numerical formal replay

check: paper numerical formal

paper:
	mkdir -p build
	@set -e; for pass in 1 2 3; do \
		$(PDFLATEX) -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error \
			-output-directory=build paper/main.tex >build/pass-$$pass.txt || \
			{ tail -n 30 build/pass-$$pass.txt; exit 1; }; \
	done
	@if grep -E 'LaTeX Warning|Package .* Warning|Overfull|Underfull|Missing character:' build/main.log; then exit 1; fi
	@grep 'Output written on' build/main.log

numerical:
	$(PYTHON) -B checks/run.py

formal:
	cd formal && $(PYTHON) -B test_check.py && $(PYTHON) -B check.py

replay: formal
	cd formal && lake env $(PYTHON) -B replay.py
