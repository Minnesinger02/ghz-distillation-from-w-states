# GHZ distillation from W states by coherent weak measurements

[Read the paper](paper/GHZ-from-W.pdf) · [LaTeX](paper/main.tex) · [Review guide](REVIEW.md) · [Changes](CHANGES.md) · [Citation](CITATION.md)

**Manuscript revision 3 · 14 December 2026**

This research repository accompanies an unpublished manuscript. It contains the analytic proofs, eight standalone Python test programs, and a partial formalization in Lean 4.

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

For optional kernel replay, run `lake env python3 -B replay.py` in `formal/`. The formalization checks mathematical components, including the closed-domain convexity of the kernel and strict schedule margins. The complete quantum coding theorem, general finite-length proof and entire restricted converse remain analytic proofs.

The author block is empty for review. Section 9 describes the substantial use of generative AI in developing the research and manuscript. No software or manuscript license has been assigned in this review copy.
