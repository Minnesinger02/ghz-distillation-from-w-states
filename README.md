# GHZ distillation from W states by coherent weak measurements

[Anonymous manuscript](paper/GHZ-from-W.pdf) · [LaTeX](paper/main.tex) · [Formal statements](formal/Statements.lean) · [Verification map](formal/README.md) · [Checks](checks/README.md) · [Citation](CITATION.md)

**Code release `proofs-v5.1`** · **Manuscript [`paper-v4`](https://github.com/Minnesinger02/ghz-distillation-from-w-states/tree/paper-v4)**

The paper in this repository is the original anonymous fourth revision. The current code extends its verification. For the current scope of the Lean proofs, use [the verification map](formal/README.md). The guide at the end of the PDF describes the earlier snapshot.

## How much of a W state can the parties use?

In a three-party W state one party carries an excitation in a coherent superposition of three possible locations. A GHZ bit gives all three parties a coherent copy of the same label. A sender can attach a flag to its qubit, publicly announce a bin of possible flag sequences and let the other parties decode the index inside that bin. After correction the parties keep both the shared index and a W-type state with less excitation weight. They can repeat the procedure with a new sender.

For $r\ge 3$, the resulting trace-preserving protocol achieves every rate strictly below

$$R_r=\frac{r}{2(r-1)}h_2(1/r)$$

in GHZ bits per input, where $h_2$ is binary entropy in bits. The error on the entire target tends to zero. No shared entangled ancilla is supplied.

| Three-party comparison | GHZ bits per input, rounded |
| --- | ---: |
| [Smolin, Verstraete and Winter](https://arxiv.org/abs/quant-ph/0505038), also one balanced sweep | 0.6432719543 |
| Two balanced sweeps | 0.6737877219 |
| Four balanced sweeps | 0.6841052525 |
| Limiting lower bound | **0.6887218755** |
| Unrestricted upper bound | 0.7924812504 |

A concrete guarantee is $\lfloor 0.67n\rfloor$ bits with vanishing error and at most 18 public broadcasts. The exact lower bound $R_3=\tfrac34 h_2(1/3)$ is slightly **less** than its six-place display $0.688722$.

The [unrestricted capacity](https://qiqc-op.com/problem/op_89a8760b846e58b1/) remains open. Equality is proved for the supremum of credits assigned by a specific recursion of the [Salek–Winter formula](https://arxiv.org/abs/2008.04964). The recursion allows joint coding and sorting of independent residual factors. Each instrument acts on one factor at a time.

## Read the proofs

| Question | Starting point |
| --- | --- |
| What is proved about unrestricted conversion? | [`symmetric_results` and `tripartite_results`](formal/S7/PaperResults.lean) |
| Can an index and a reusable state be recovered together? | [`joint_protocol_integer`](formal/S7/JointProtocol.lean) |
| What makes the instruments local? | [`LocalPlan`](formal/S7/LocalPlan.lean), [`GHZProtocol`](formal/S7/Operational.lean) |
| Why do two sweeps beat the earlier benchmark? | [Exact intervals](formal/S7/NumericalRates.lean), [18 broadcasts](formal/S7/ShortProtocol.lean) |
| Does splitting a balanced sweep always help? | [Strict gain for $r\ge3$](formal/S7/Refinement.lean), [loss over a grid](formal/S7/GridInfimum.lean) |
| How does block length enter? | [Uniform protocol](formal/S7/UniformExecution.lean), [fixed and growing party counts](formal/S7/ReliableInterval.lean) |
| Which optimization has a matching upper bound? | [Weighted classes](formal/S7/WeightedRecursion.lean), [suprema](formal/S7/PoolOptimum.lean) |
| How is the upper bound proved? | [Product maps](formal/S7/ProductMap.lean), [adaptive local measurements](formal/S7/Adaptive.lean) |
| How are continuous outcomes handled? | [Event maps and Kraus refinement](formal/S7/CPRefinement.lean), [histories](formal/S7/CPHistory.lean) |

For fixed $r$ and $c>0$, the protocol gives at least $nR_r-O_{r,c}(n^{3/5}(\ln n)^{2/5})$ bits with trace distance at most $n^{-c}$. For growing $r$, the relative deficit tends to zero if $r^3\ln n=o(n)$. The estimates are sufficient bounds. Their optimality over LOCC is open.

## Reproduce the results

The manuscript, Python tests and Lean checks can run independently. The repository includes no precompiled proofs. Lean reads no numerical outputs.

**Manuscript.** Run `make paper` from the repository root with a full TeX Live installation. The command produces `build/main.pdf` from the anonymous source using pdfLaTeX with shell escape disabled.

**Numerical tests.** The pinned environment uses CPython 3.13.2. Keep assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -B checks/run.py
```

**Formal proofs.** Install Elan, Git and Python 3. The manifest pins the dependencies. The first run needs access to the repositories and binary cache or a compatible local cache.

```sh
cd formal
lake exe cache get
lake build
python3 -B test_check.py
python3 -B check.py
lake env lean Statements.lean
lake env python3 -B replay.py
```

After dependency setup, `make check` runs the paper, the nine numerical programs and the Lean inventory check. `make replay` additionally checks each local proof module with the Lean toolchain's own kernel. This last step can take much longer. See [proof notes](formal/PROOFS.md), [review questions](REVIEW.md) and [revision history](CHANGES.md).

The manuscript describes the use of generative AI. Formal checking and numerical tests have different scopes. Independent review of the mathematical models and the relation to earlier results is welcome. No additional software or manuscript license is assigned in this release.
