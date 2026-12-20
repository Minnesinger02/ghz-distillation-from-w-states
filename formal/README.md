# Lean 4 verification map

This is a partial formalization of mathematical components of *GHZ distillation from W states by coherent weak measurements*. The [proof notes](PROOFS.md) explain the schedule and a second proof of the scalar inequality. All declarations are in the namespace `S7`. The development uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The manifest fixes the transitive revisions.

## Replay

From this directory, with Elan, Git and Python 3 available, run

```sh
lake exe cache get
python3 test_check.py
python3 check.py
```

The first command retrieves compiled Mathlib dependencies. If the cache is unavailable, Lake can build them from source. The Python script uses only the standard library. It runs `lake build` followed by `lake env lean Audit.lean`, checks that every named theorem in the local modules has a matching report, and compares the dependencies theorem by theorem against [axioms.txt](axioms.txt). The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. To inspect the statements in Lean, import `S7` and use `#check S7.eventually_above`, for example.

The parser tests cover Lake diagnostics, reordered or missing declarations, and unexpected dependencies. Git mirror notices on the diagnostic stream remain visible and do not enter the comparison.

For optional kernel replay of the local compiled declarations against their imports, run `lake env python3 replay.py` to check one module at a time. This uses Lean's own kernel. It shares the toolchain's trust assumptions. The dependency cache and local build products are excluded from version control.

## Scope

| File | Main results | Link to the manuscript |
| --- | --- | --- |
| [Rates.lean](S7/Rates.lean) | `rate_comparison` proves the two strict inequalities symbolically with real logarithms. | Section 1, explicit rates only |
| [Instrument.lean](S7/Instrument.lean) | `binary_kraus_complete` checks the two complex matrices. `half_probability` and `phase_recovery` verify the amplitude identities. | Section 3.1, equation (12) |
| [Entropy.lean](S7/Entropy.lean) | `f_mono`, `f_concave` and `f_symmetric` concern the binary entropy of the smaller eigenvalue. | Equations (10)–(11) |
| [Step.lean](S7/Step.lean) | `sweep_credit_lower` bounds the sum over sender positions of the actual finite minima over the other positions. | Section 3.2 |
| [Grid.lean](S7/Grid.lean) | `eventually_above` takes $b=r-1\ge2$ and proves that the sum of the separate credits with $m=q^2$ eventually exceeds every $R<R_r$. `schedule_beats_svw` specializes the existence statement to three parties. | Equation (14) with $x_0=1/r$ |
| [Coherence.lean](S7/Coherence.lean) | `joint_recovery_bound` proves the spectral overlap estimate and the aggregate square-root error bound for subnormalized mixtures of full bins. It starts with the joint spectra and a bound on the pure-state distance. | Equations (7), (9) |
| [Coefficients.lean](S7/Coefficients.lean) | `coefficient_comparison` proves the inequality between the two specified coefficient sums for all natural $\alpha\ge\beta$. A polynomial positivity certificate handles the exceptional index zero directly. | Equations (37)–(38) |
| [Convolution.lean](S7/Convolution.lean) | `convolution_identity` proves that the coefficient of the product of the divided differences, written as a rectangular sum, agrees with (38). | Equation (38) |
| [SeriesFinite.lean](S7/SeriesFinite.lean) | `trunc_bound` maps the product of two finite differences into a larger triangular sum of nonnegative terms. | Alternative proof of (35) |
| [Hessian.lean](S7/Hessian.lean) | `hessian_determinant` and `hessian_psd` prove the algebraic implication from (35) and the sign assumptions. | Section 7.3 |
| [Series.lean](S7/Series.lean) | `scalar_inequality` and `series_hessian_psd` prove (35) and the nonnegativity of the displayed interior quadratic form for the actual infinite sums in (36). | Sections 7.2–7.3 |
| [Weight.lean](S7/Weight.lean) | `w_eq_entropy` identifies the series with $D(\ln 2) f'(D)$ for $0<D<1/4$. `w_deriv` and `sh_deriv` prove both differentiations by locally uniform bounds, including the analytic extension to $D=1/4$. | Equations (10), (32) and (36) |
| [Kernel.lean](S7/Kernel.lean) | `w_continuous` covers the singular endpoint. `dInnerK_nonneg` differentiates twice along affine paths on the inner piece. | Section 7.3 |
| [Slab.lean](S7/Slab.lean) | `innerK_segment` and `innerK_anti` give the convexity along segments to an interior endpoint and first-coordinate monotonicity. | Section 7.3 |
| [Triangle.lean](S7/Triangle.lean) | `kernel_convex` and `kernelK_anti` cover the closed triangle, the join at $A=X$, and $z=0$. | Equation (34) |
| [Jensen.lean](S7/Jensen.lean) | `branch_means` covers zero-mass outcomes. `integrated_kernel_jensen` handles an integrable positive mixture. `local_receiver_bound` gives the potential accounting. | Equations (29), (33) |
| [RateProgram.lean](S7/RateProgram.lean) | `joint_program_bound` uses the complement constraints and additive entropy expression. `receiver_dpi`, `receiver_telescope` and `total_credit_bound` check the algebra under explicit entropy hypotheses. | Equations (30)–(31) |
| [Margins.lean](S7/Margins.lean) | `schedule_integer_targets` fixes rates with strict margins or zero yield and bounds integer rounding for all sufficiently large block lengths. `composite_distance` assumes contractive maps. | End of Section 3.2 |
| [Heights.lean](S7/Heights.lean) | Right derivatives of capped paths, integrability, the integral identity with common rescaling, and Jensen for the actual receiver function including zero probabilities. | Section 7.1, (33) and the branch inequality for U |

The rate comparison uses natural logarithms divided by `Real.log 2`. In `Step` the sender and receiver positions are indexed from zero. A stored sweep credit is a sum of entropy differences. Its operational interpretation depends on the analytic coding argument.

## Boundary of the verification

The development does not define a general LOCC channel model or prove the complete coherent coding theorem. In particular it does not certify the full achievability or unrestricted converse, the uniform finite-length estimate, or the whole potential argument. Quantum data processing and the information-theoretic interpretation of the margins remain analytic inputs. The paper supplies those arguments and states the restriction on its second theorem. The named statements and definitions, rather than the number of successful checks, determine the coverage. No numerical logs are trusted by these proofs.
