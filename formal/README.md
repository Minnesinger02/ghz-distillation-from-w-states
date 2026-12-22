# Lean verification map

This directory accompanies the anonymous fourth revision of *GHZ distillation from W states by coherent weak measurements*. The code release `proofs-v5.1` includes further proofs. The file [Statements.lean](Statements.lean) prints the types of 65 results and expands 21 definitions and structures. Start with [PaperResults.lean](S7/PaperResults.lean) and the definitions below. Declarations use the namespace `S7`.

## What to read first

The three-party result is a pair of inequalities for a physical conversion rate and an equality for a restricted optimization. In `tripartite_results`, the expression `IsLUB (poolSymRates 2) (rate 3)` gives the least upper bound of credits in the recursion. The inequalities containing `Distillable (initial 3)` refer to trace-preserving conversion. There is a strict gap between the proved lower and upper constants.

In several files `b` counts receivers and the number of parties is `b+1`. Elsewhere `r` or `p` counts all parties. `Real.log` uses the natural logarithm. `potential`, `balanced`, the stage entropies and many intermediate scores use nats. `bits`, `rate`, `swOptBits` and the public rate statements use bits. The output dimension for `m` GHZ bits is $2^m$.

| Paper statement | Lean results | Interpretation |
| --- | --- | --- |
| Theorem 1 | [`symmetric_results`](S7/PaperResults.lean#L34), [`reliable_protocol`](S7/ReliableInterval.lean#L22), [`finite_length_protocol`](S7/ReliableInterval.lean#L66) | For every strict rate the broadcast bound is independent of block length. The finite-length estimate has a separate quantifier order. |
| Theorem 2 | [`weighted_scope_theorem`](S7/PoolOptimum.lean#L24), [`history_scope_theorem`](S7/PhysRecursion.lean#L451), [`sw_minimum`](S7/StageAttained.lean#L26) | Least upper bound for the specified single-factor recursion, with the full joint rate program and arbitrary nonnegative class weights. |
| Lemma 3 | [`joint_protocol_integer`](S7/JointProtocol.lean#L52), [`joint_protocol_one`](S7/JointProtocol.lean#L56), [`joint_protocol_liminf`](S7/JointProtocol.lean#L60) | One actual public message, arbitrary integer label size, exact recovery for one label and a finite list of varying position types. |
| Corollary 4 | [`unequal_operational`](S7/LetterRates.lean#L59), [`exact_domination`](S7/SeparateSteps.lean#L29), [`separate_exact`](S7/SeparateSteps.lean#L57) | Reliable lower bound and an exact supremum over finite paths scored by the minimum receiver loss at each step. |
| Lemma 5 | [`sweep_bounds_bits`](S7/GridInfimum.lean#L21), [`grid_infimum`](S7/GridInfimum.lean#L30), [`balanced_refinement_strict`](S7/Refinement.lean#L81) | Two-sided deficit and grid infimum. The strict improvement under subdivision strengthens the claim in the anonymous paper. |
| Theorem 6 | [`uniform_length_protocol`](S7/UniformExecution.lean#L14), [`growing_length_protocol`](S7/ReliableInterval.lean#L76) | Integer output with sparse orders, rounding of the original supply, error $n^{-c}$ and the relative loss for growing party count. |
| Lemma 7 | [`sourceU_formula`](S7/Distinguished.lean#L99), [`distinguished_convex`](S7/Distinguished.lean#L40), [`distinguished_anti`](S7/Distinguished.lean#L22) | Integral representation, joint convexity in the distinguished weight and scale, and monotonicity in the weight. |
| Lemma 8 | [`local_measurement`](S7/LocalLoss.lean#L23), [`physPost_representable`](S7/PhysicalFactors.lean#L347) | One arbitrary finite-dimensional pure instrument, probability weights, physical residual and a bound on the sum of the other parties' losses. |
| Corollary 9 | [`orbit_results`](S7/PaperResults.lean#L61), [`weighted_orbit_theorem`](S7/PoolOptimum.lean#L46), [`orbit_operational`](S7/LetterRates.lean#L64) | One input list contains all permutations, including repeats. Divide by $r!$ for the per-factor rate. |
| Proposition 10 | [`finite_product_overlap`](S7/ProductMap.lean#L82), [`finite_output_product`](S7/ModelInterval.lean#L25), [`adaptive_overlap`](S7/Adaptive.lean#L76), [`model_interval`](S7/ModelInterval.lean#L60) | Conditional squared fidelity, a finite product-Kraus event, adaptive integral bound and the reliable-rate ceiling. |

The two examples where combining inputs matters are [`bell_pooling_superadditive`](S7/ScopeExamples.lean#L323) and [`collective_outside_scope`](S7/ScopeExamples.lean#L607). The second has probability $2/9$ by [`collective_probability`](S7/CollectiveBranch.lean#L15). It demonstrates a change of factorization. It gives no rate for a collective protocol. For the numerical benchmarks see [`entropy_share`](S7/EntropyShare.lean#L16), [`three_rate_bracket`](S7/NumericalRates.lean#L56), [`two_sweep_margin`](S7/NumericalRates.lean#L68), [`table_values`](S7/ScheduleNumbers.lean#L43) and [`eighteen_broadcasts`](S7/ShortProtocol.lean#L48).

## Definitions that determine the scope

- [`Channel`](S7/Channel.lean#L15) imposes the Kraus completeness relation on the whole input space. [`LocalPlan`](S7/LocalPlan.lean#L33) uses public measurement outcomes, local isometries, private disposal, composition, adaptive continuations and local wire changes. [`Executes`](S7/LocalPlan.lean#L69) identifies the global Kraus family with these local maps. [`GHZProtocol`](S7/Operational.lean#L16) checks a normalized output at half trace distance from the pure target. [`LOCCRate`](S7/Operational.lean#L26) allows sufficiently large block lengths, and [`Distillable`](S7/Operational.lean#L30) is a supremum. The lower and upper bounds here use this same convention.
- [`Letter`](S7/LetterRecovery.lean#L18) and [`Preparation`](S7/FlagPreparation.lean#L17) specify the assumptions of the coding lemma. The alphabet and local coordinate type may change with position. A common ambient dimension within a position suffices by padding the local systems with zero coordinates. The flag operation is given by local Kraus rows. The phase-sensitive correction is an exact product of local unitaries. [`JointProtocol`](S7/JointProtocol.lean#L19) also bounds the error of a perturbed input.
- [`PoolRun`](S7/WeightedRecursion.lean#L17) is a **rate calculation** on a collection of pure factors. It is defined independently of the potential that bounds it. [`SWFeasible`](S7/SalekWinter.lean#L240) includes all subset constraints. [`poolSymRates`](S7/PoolOptimum.lean#L14) and [`poolOrbitRates`](S7/PoolOptimum.lean#L19) divide the total optimized credit by the original number of factors. The code proves the upper bound for this recursion and constructs specific protocols approaching the bound. It makes no physical implementation claim for every allowed scored path.
- [`ProductOutput`](S7/ModelInterval.lean#L17) and [`OuterOutput`](S7/ModelInterval.lean#L36) describe larger classes for the converse. [`model_interval`](S7/ModelInterval.lean#L60) explicitly requires inclusion of the finite local constructions and domination by the output model of the converse. [`adaptive_overlap`](S7/Adaptive.lean#L76) also treats integrable outcome kernels. For instruments specified by CP event maps, [`cp_refinement`](S7/CPRefinement.lean#L35) constructs a measurable family with the same action on every event. [`cp_entangled_event`](S7/CPRefinement.lean#L58) permits an arbitrary finite reference system. [`cp_history_overlap`](S7/CPHistory.lean#L42) and [`cp_model_interval`](S7/CPHistory.lean#L58) carry the bound through integrable adaptive continuations. The latter uses a relaxation for the upper bound, allowing hidden labels to be revealed. The lower bound still uses trace-preserving local plans.
- The general Salek–Winter achievability theorem and the priority of earlier work are external to the verification. The lower bounds here have their own single-sender coding construction. The physical interpretation of finite complex Hilbert spaces and the identification of mathematical definitions with a chosen operational convention still require review.

[Proof notes](PROOFS.md) explain some differences in the proofs, including the series argument and the proof for the permutation orbit.

## Build, inventory and kernel replay

Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as recorded by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From this directory, with Elan, Git and Python 3 available, run

```sh
lake exe cache get
lake build
python3 -B test_check.py
python3 -B check.py
lake env lean Statements.lean
lake env python3 -B replay.py
```

The first command obtains third-party build artifacts. For a clean local check keep the dependency cache and start with no local `.lake/build` directory. The 233 source modules in [S7/](S7) contain 1,111 named theorem or lemma declarations. The count excludes definitions, generated declarations, the umbrella import and the command files.

[check.py](check.py) verifies imports, scans source features and compares each current `#print axioms` report against [axioms.txt](axioms.txt) in inventory order. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. [test_check.py](test_check.py) exercises missing, malformed, duplicated, reordered and unexpected reports. [replay.py](replay.py) invokes `leanchecker --verbose S7.ModuleName` separately for every proof module to limit memory use. It uses the Lean toolchain kernel with the compiled imports. This is a local replay, with those imports as dependencies, and carries no independent third-party endorsement.
