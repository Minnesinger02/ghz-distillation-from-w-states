# GHZ distillation from W states by coherent weak measurements

[Manuscript (PDF)](paper/GHZ-from-W.pdf) · [LaTeX source](paper/main.tex) · [Guide for referees](REVIEW.md) · [Lean verification](formal/README.md) · [Computational checks](checks/README.md)

This anonymous review copy studies reliable GHZ distillation from the symmetric single-excitation state on $r\ge 3$ qubits. The output criterion is vanishing trace distance on the entire target under trace-preserving LOCC, without shared ancillary entanglement.

The construction achieves every rate below

$$R_r=\frac{r}{2(r-1)}h_2(1/r).$$

For three parties this raises the explicit $0.64327195\ldots$ lower bound of [Smolin, Verstraete and Winter](https://arxiv.org/abs/quant-ph/0505038) to $0.68872187\ldots$. A finite schedule of two balanced sweeps already gives $0.67378772\ldots$. The upper bound for unrestricted protocols is $0.79248125\ldots$ in the paper. The capacity remains open.

The second theorem identifies the supremum of a specific recursive application of the [Salek–Winter](https://arxiv.org/abs/2008.04964) rate formula with single-copy instruments. This includes joint coding over independently measured factors. Instruments acting jointly on multiple original copies are outside that calculation. The paper also gives a finite-length achievable bound and a permutation-ensemble interpretation of the potential.

## Reproduce the manuscript

The bibliography and figure are embedded in [main.tex](paper/main.tex). From the repository root, with a full TeX Live installation, run

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build paper/main.tex || exit 1
done
```

The output is `build/main.pdf`. The review copy was typeset with pdfLaTeX from TeX Live 2023. The author block is deliberately empty for review.

## Reproduce the mathematical checks

The Python and Lean parts are independent. No Python result is imported as a premise into Lean.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -B checks/run.py
```

Use the Lean version selected by `formal/lean-toolchain` with Elan. The first run needs the dependencies recorded in the Lake manifest.

```sh
cd formal
lake exe cache get
python3 check.py
```

See the [formalization map](formal/README.md) for the precise statements checked by Lean and the gaps between those statements and the quantum coding theorem. The analytic proofs in the paper stand on their own. The [computational notes](checks/README.md) separate exact arithmetic from finite numerical tests.

Generative AI tools were used extensively in the research, manuscript and software. The manuscript provides the disclosure in Section 9.
