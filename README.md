# GHZ distillation from W states by coherent weak measurements

[Read the paper](paper/GHZ-from-W.pdf) · [LaTeX](paper/main.tex) · [Review guide](REVIEW.md) · [Changes](CHANGES.md) · [Citation](CITATION.md)

**Manuscript revision 4 · 21 December 2026 · [paper-v4](https://github.com/Minnesinger02/ghz-distillation-from-w-states/tree/paper-v4)**

This repository contains the manuscript, eight standalone Python test programs and [Lean 4 proofs](formal/README.md) organized by section. Page 19 of the paper explains which statements are machine-checked and which parts use analytic arguments.

## The result

Starting with $n$ copies of the symmetric $r$-party W state, how many GHZ bits can be extracted with vanishing trace distance on the entire target? For $r\ge 3$ the protocol uses trace-preserving LOCC with no shared ancillary entanglement. It achieves every rate below

$$R_r=\frac{r}{2(r-1)}h_2(1/r).$$

A weak measurement transfers excitation weight to the vacuum. The parties decode a shared index coherently and correct the residual state so they can use it again. The three-party case illustrates the gain.

| Three-party benchmark | GHZ bits per input |
| --- | ---: |
| [Smolin, Verstraete and Winter](https://arxiv.org/abs/quant-ph/0505038), also one balanced sweep | 0.6432719543 |
| Two balanced sweeps | 0.6737877219 |
| Limiting lower bound in Theorem 1 | **0.6887218755** |
| Upper bound for unrestricted protocols in Proposition 10 | 0.7924812504 |

The [unrestricted capacity](https://qiqc-op.com/problem/op_89a8760b846e58b1/) remains open. Theorem 2 identifies the supremum assigned by a particular recursion of the [Salek–Winter formula](https://arxiv.org/abs/2008.04964) with single-copy instruments. It permits joint coding over independently measured factors and excludes operations that couple the original copies at the instrument stage.

For fixed $r$ and $c>0$, Theorem 6 yields $nR_r-O_{r,c}(n^{3/5}(\ln n)^{2/5})$ bits at trace distance at most $n^{-c}$. The estimate is achievable. Its optimality for general protocols is open.

## Where to start

| Goal | Files |
| --- | --- |
| Audit the improved lower bound | [Paper](paper/GHZ-from-W.pdf), Sections 2–3, and [questions for review](REVIEW.md) |
| Reproduce the short schedules, spectra, linear programs and separable bound | [Eight scripts and their recorded outputs](checks/README.md) |
| Inspect the Lean statements and their hypotheses | [Verification map](formal/README.md), [proof notes](formal/PROOFS.md) and [axiom reports](formal/axioms.txt) |
| Compare with the original review snapshot | [Revision notes](CHANGES.md) and the Git tag `paper-v2` |

## Reproduction

The three parts can be run separately. With all dependencies installed, `make check` runs all three from the repository root. The Makefile writes only local build outputs. The Python and Lean checks are independent. No numerical data are imported into the Lean proofs.

### Manuscript

Use a full TeX Live installation with pdfLaTeX. The source has an inline bibliography and a TikZ figure. The reference PDF was built with TeX Live 2023.

```sh
make paper
```

The result is `build/main.pdf`. Without Make, run `mkdir -p build` and invoke `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build paper/main.tex` three times.

### Numerical tests

The pinned environment was tested with CPython 3.13.2. Keep assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -B checks/run.py
```

### Lean

Install Elan and Git. The toolchain and the Mathlib commit are pinned. A fresh checkout needs access to the package repositories or a local dependency cache.

```sh
cd formal
lake exe cache get
python3 -B test_check.py
python3 -B check.py
```

For kernel replay, run `lake env python3 -B replay.py` in `formal/`. The local audit covers 365 named results in 76 proof modules. It checks the axiom dependencies of each result against the recorded report.

| Question | Lean entry point |
| --- | --- |
| How are the common bins and decoding effects obtained? | [`code_bins`](formal/S7/Blocks.lean) and [`residual_distance`](formal/S7/Residual.lean) |
| What yields can a finite schedule approach? | [`reliable_schedule`](formal/S7/ScheduleCode.lean) and [`unequal_optimal`](formal/S7/UnequalOptimal.lean) |
| How do local charges give the finite-length exponent? | [`length_from_groups`](formal/S7/LengthFromGroups.lean) |
| What does the recursive optimization prove? | [`recursion_optimal`](formal/S7/Supremum.lean) and [`orbit_optimal`](formal/S7/OrbitOptimal.lean) |
| How does conditional fidelity enter the upper bound? | [`product_overlap`](formal/S7/Converse.lean) and [`rate_ceiling`](formal/S7/Capacity.lean) |

**Scope.** The code provides proofs in explicit spectral, operator, rate and product-map models. The physical implementation of the code, verification of the group hypotheses for the W-state protocol, quantum data processing for physical entropy data and the reduction of LOCC to product maps rely on the paper. The [verification map](formal/README.md) lists these assumptions.

The author block remains empty. Section 9 describes the substantial use of generative AI in developing the research and manuscript. No software or manuscript license has been assigned to this revision.
