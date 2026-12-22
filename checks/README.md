# Computational checks

Run `python3 -B checks/run.py` from the repository root after installing `requirements.txt`. The runner executes each script in a fresh process with assertions on. A failure terminates the run. Each file under [results](results) is the captured output of the corresponding script. Floating-point last digits, linear programming bases and optimal order supports may vary between systems.

| Script | Evidence | Limits |
| --- | --- | --- |
| [verify_s7.py](verify_s7.py) | Rational enclosures for the short schedules and limiting rate. Direct matrix and sampling checks. | Only the arithmetic bounds are certificates. |
| [verify_s7_finite.py](verify_s7_finite.py) | Ordered projections, Hayashi–Nagaoka bound, a positive-endpoint grid, conditional qubit spectra. | Additional grid regression. The zero endpoint is covered by the sweep tests below. |
| [verify_s7_potential.py](verify_s7_potential.py) | Rational coefficient comparison through degree 60, numerical integration, convexity tests and instrument checks. | For the all-index inequality see the Lean proof. |
| [verify_s7_v2_code.py](verify_s7_v2_code.py) | Full coherent lift on small bins, including wrong labels, kernel complement, controlled correction and nonzero tails. | Tiny blocks can have large trace distance. These tests check the inequalities and channel normalization. |
| [verify_s7_v2_audit.py](verify_s7_v2_audit.py) | Split high-precision quadrature in consistent units, constant regions, repeated eigenvalues and phase-sensitive branches. | 48-digit numerical comparisons are diagnostic. |
| [verify_s7_v2_lp.py](verify_s7_v2_lp.py) | Full linear programs for individual and product factors, complementary Bell example, complex instruments and the data-processing inequality. | The strict pooling gain refutes additivity of the optimized formula. The constraints used in the proof still add. |
| [verify_s7_v2_sweeps.py](verify_s7_v2_sweeps.py) | Chord gaps, sparse order distributions, rounding losses, last-sweep singular states and permuted inputs. | The support construction uses exact rational checks after numerical search for small party counts. |
| [verify_s7_v3_separable.py](verify_s7_v3_separable.py) | Tests the weighted product-overlap bound, local matrices coupling copies, postselection and a complete channel. Exact path filters vary the conditional fidelity at fixed success probability. | Evaluates explicit finite examples and intermediate inequalities from Proposition 10. |
| [verify_s7_v5_refinement.py](verify_s7_v5_refinement.py) | Enumerates sender orders, computes receiver spectra, checks splitting gains including zero endpoints, and contrasts three or more parties with two-party controls. | High precision is useful for near-degenerate intervals. The general inequality is proved in [Lean](../formal/S7/Refinement.lean). |

The proof of the channel coding theorem, the uniform estimates and the scope of the converse should be assessed directly in the manuscript. A successful run alone establishes none of those general theorems.
