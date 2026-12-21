# Lean 4 verification map

This directory accompanies *GHZ distillation from W states by coherent weak measurements*. The [proof notes](PROOFS.md) explain where the formal arguments differ from the analytic proofs. All declarations are in the namespace `S7`. The development uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The manifest fixes the transitive revisions.

## Replay

From this directory, with Elan, Git and Python 3 available, run

```sh
lake exe cache get
python3 test_check.py
python3 check.py
```

The first command retrieves compiled Mathlib dependencies. If the cache is unavailable, Lake can build them from source. The Python script uses only the standard library. It runs `lake build` followed by `lake env lean Audit.lean`, checks that every named theorem in the local modules has a matching report, and compares the dependencies theorem by theorem against [axioms.txt](axioms.txt). The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. To inspect the statements in Lean, import `S7` and use `#check S7.recursion_optimal`, for example.

The parser tests cover Lake diagnostics, reordered or missing declarations, and unexpected dependencies. Git mirror notices on the diagnostic stream remain visible and do not enter the comparison.

For optional kernel replay of the local compiled declarations against their imports, run `lake env python3 replay.py` to check one module at a time. This uses Lean's own kernel. It shares the toolchain's trust assumptions. The dependency cache and local build products are excluded from version control.

## What the statements establish

The [paper](../paper/GHZ-from-W.pdf) gives a reading guide on page 19. The local audit covers **365 named theorems and lemmas in 76 proof modules**. The proof statements spell out the interface to the paper. There is no single checked theorem about an arbitrary LOCC channel.

- **Theorem 1 and Lemma 3.** `Flags` supplies an ordered finite ensemble and an expansion of the mean state. `JointInput` supplies commuting local representations and consistent marginals. The bin assignment and decoder are outputs of the proof. `ProductBasis` assumes the spectral factorization. `StepGuarantee` takes bounds on the information and second moment. The physical tensor representation, implementation of the controlled corrections, and application of contractivity to the output channel are analytic steps.
- **Lemma 5 and Theorem 6.** The ideal grid estimates are unconditional in their stated domain. `length_from_groups` takes bounds on the actual flag losses and on each rounded group's shortfall. `group_code` proves a local coding bound under explicit variance, range and spectrum hypotheses. Matching every physical group to these data with a common constant uses Section 5 of the paper.
- **Theorem 2 and Corollary 9.** `Program` is a relaxation over real numbers with complement constraints, a chain identity and data processing. The bound on the reward is proved inside Lean. The embedding of physical entropy data uses Section 6. The orbit calculation requires the supplied tensor factors in all permutations.
- **Proposition 10.** The finite product-map inequality starts with complex rows and a trace bound on every computational basis input. The reduction of finite-round LOCC to finite product maps is the separable Choi argument in Section 8.

## Index by manuscript section

All names below belong to `S7`. The rate `rate`, separate schedule credits and `sepVal` use bits. The spectral variables, balanced losses, potential and raw flow rewards use nats. In `programRates` a requested bit rate is multiplied by `Real.log 2`. The variable `b` denotes the number of receivers, so the number of parties is `b + 1`. Sender positions are zero-based.

### 1. Rate comparison

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Rates](S7/Rates.lean) | `rate_comparison` | The three-party benchmark lies strictly below the new lower bound, which is strictly below the ceiling. |

### 2. Coherent recovery

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Flags](S7/Flags.lean) · [Spectral](S7/Spectral.lean) · [Ordered](S7/Ordered.lean) | `flag_tests`, `ordered_projection` | Construct the nested projections from ordered ensemble data and the expansion of the mean state. Bound the missed mass and the false alarm separately. |
| [Information](S7/Information.lean) · [ProductFlags](S7/ProductFlags.lean) | `information_mean`, `information_exp`, `information_tail`, `product_moment`, `product_information_tail` | Identify the law in (6), including its support and exponential moment. ProductBasis supplies the reindexing and factorization needed for independent positions. |
| [Decoder](S7/Decoder.lean) · [POVM](S7/POVM.lean) | `hayashi_nagaoka`, `complete_povm`, `matrix_decoder` | Use the finite spectrum to construct the support inverse. Assign the kernel to one label and prove the operator inequality. |
| [Sampling](S7/Sampling.lean) · [Packing](S7/Packing.lean) | `perm_pair`, `common_partition` | Sample without replacement and choose one permutation controlling the sum of receiver errors. |
| [Joint](S7/Joint.lean) · [Recovery](S7/Recovery.lean) | `coherent_isometry`, `joint_coding` | Construct the joint branch operators and prove (9) from commuting local observables with matching marginals. |
| [Residual](S7/Residual.lean) · [Coherence](S7/Coherence.lean) | `residual_distance`, `effect_gap`, `full_bin_bound` | Compute the corrected vector distance, bound binary effect differences and aggregate the full-bin bounds. |
| [Blocks](S7/Blocks.lean) · [Reliability](S7/Reliability.lean) | `code_bins`, `block_code`, `spectral_chebyshev` | Obtain (7) with the exact tail weight and integer bin count. Give a vanishing error bound at a fixed margin. |

### 3. Weak instruments and separate schedules

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Instrument](S7/Instrument.lean) · [Binary](S7/Binary.lean) | `binary_kraus_complete`, `phase_recovery`, `weak_on` | Verify the binary instrument and construct the trial for a prescribed coordinate decrease. |
| [Entropy](S7/Entropy.lean) · [Step](S7/Step.lean) | `f_concave`, `sweep_credit_lower` | Prove concavity on the closed determinant interval and take the actual minimum over all receivers at each position. |
| [Grid](S7/Grid.lean) · [Margins](S7/Margins.lean) | `eventually_above`, `schedule_integer_targets`, `composite_distance` | Establish (14), obtain integer allocations with strict margins and propagate errors for contractive maps. |
| [ScheduleCode](S7/ScheduleCode.lean) | `announce_word`, `reliable_schedule` | Obtain codes with a vanishing total error bound under the step data stated in StepGuarantee. Use exact announcement for zero yield. |
| [Path](S7/Path.lean) · [Optimal](S7/Optimal.lean) | `schedule_bound`, `grid_realized`, `grid_optimal` | Realize each finite grid and prove the least upper bound of separate schedule credits. |
| [Secants](S7/Secants.lean) · [Unequal](S7/Unequal.lean) | `later_slope`, `across_tie`, `sep_drop` | Use secants across ties of the minimum weight to prove the upper bound in Corollary 4. |
| [Flatten](S7/Flatten.lean) · [SymmetricGrid](S7/SymmetricGrid.lean) · [UnequalOptimal](S7/UnequalOptimal.lean) | `level_minimum`, `any_grid`, `unequal_optimal` | Lower all coordinates to the minimum and approach the matching value in (15), including a zero minimum. |

### 4. Balanced sweeps

| Sources | Entry points | What to check |
| --- | --- | --- |
| [BalancedCredit](S7/BalancedCredit.lean) | `balanced_identity`, `fractional_credit`, `rounded_sweep` | Derive (16) in time order. Match sparse fractional credits and sum the loss for arbitrary receiver choices after rounding. |
| [Curvature](S7/Curvature.lean) · [Chords](S7/Chords.lean) · [SweepBounds](S7/SweepBounds.lean) | `g_bounds`, `curv_secant`, `gap_order`, `chord_estimate` | Bound curvature by the series and compare the chord gaps all the way to zero. |
| [Sweep](S7/Sweep.lean) · [GridLoss](S7/GridLoss.lean) | `sweep_loss`, `grid_identity`, `grid_loss_lower`, `grid_loss_upper` | Prove the two-sided estimate in Lemma 5, the lower bound for any strict grid and the quadratic mesh upper bound. |

### 5. Finite block length

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Orders](S7/Orders.lean) | `sparse_orders`, `rounded_group`, `rounding_cost` | Preserve all sender and early-receiver means with at most r³ + 1 orders. Bound rounded group sizes and rounding losses. |
| [FlagBounds](S7/FlagBounds.lean) · [Concentration](S7/Concentration.lean) | `flag_mean`, `grid_weight`, `likelihood_variance`, `product_tail` | Bound the flag mean, sum the logarithmic charges and prove concentration for independent bounded summands. |
| [Shortfall](S7/Shortfall.lean) · [GroupCode](S7/GroupCode.lean) | `group_round`, `group_code`, `compose_polynomial` | Obtain integer group yields under the product spectral hypotheses, including zero yield, and sum the polynomial error bound. |
| [Uniform](S7/Uniform.lean) · [FiniteLength](S7/FiniteLength.lean) · [LengthFromGroups](S7/LengthFromGroups.lean) | `uniform_deficit`, `uniform_from_sweeps`, `length_from_groups` | Derive (21) and the broadcast count from local flag and group bounds with a common constant. |

### 6. The recursion and the potential

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Potential](S7/Potential.lean) · [Symmetric](S7/Symmetric.lean) · [Invariant](S7/Invariant.lean) | `potential_nonneg`, `potential_W`, `potential_invariant` | Prove nonnegativity, evaluate (28) and check invariance from pair products, even with only two active coordinates. |
| [Columns](S7/Columns.lean) · [Branch](S7/Branch.lean) · [Receiver](S7/Receiver.lean) | `pure_columns`, `branch_loss`, `potential_average` | Preserve the complex Gram matrices of instrument columns and prove Lemma 8 with interference and zero outcomes. |
| [Tree](S7/Tree.lean) · [RateProgram](S7/RateProgram.lean) | `trial_bound`, `joint_program_bound`, `complementary_gain` | Account for nonsender losses along instrument trees and check the joint complement inequalities, including the gain from pooling. |
| [Program](S7/Program.lean) · [Supremum](S7/Supremum.lean) | `flow_bound`, `recursion_optimal`, `intermediate_optimal` | Prove the upper bound and matching supremum of the real relaxation. State the two inclusions needed for Theorem 2. |
| [Clipping](S7/Clipping.lean) · [Pooled](S7/Pooled.lean) · [Band](S7/Band.lean) | `own_majorant`, `band_fee`, `geometric_path` | Construct the capped path of Corollary 9 on a geometric grid and bound the accumulated loss of the senders. |
| [PooledOptimal](S7/PooledOptimal.lean) · [Orbit](S7/Orbit.lean) · [OrbitOptimal](S7/OrbitOptimal.lean) | `role_average`, `group_step`, `orbit_optimal` | Group every supplied role permutation by physical sender. Prove the supremum per input factor in the relaxation. |

### 7. Convexity

| Sources | Entry points | What to check |
| --- | --- | --- |
| [Heights](S7/Heights.lean) · [Jensen](S7/Jensen.lean) | `height_rep`, `scaled_rep`, `potential_jensen`, `instrument_U` | Derive (33), its integrability and scaling, then combine the kernel inequalities for the actual receiver function. |
| [Coefficients](S7/Coefficients.lean) · [Convolution](S7/Convolution.lean) · [SeriesFinite](S7/SeriesFinite.lean) | `coefficient_comparison`, `convolution_identity`, `trunc_bound` | Count the terms of (37)–(38) and prove a second finite-sum estimate that avoids infinite rearrangements. |
| [Series](S7/Series.lean) · [Weight](S7/Weight.lean) | `scalar_inequality`, `w_eq_entropy`, `w_deriv`, `sh_deriv` | Prove (35) for the infinite series, connect it to the entropy and justify differentiating the series. |
| [Hessian](S7/Hessian.lean) · [Kernel](S7/Kernel.lean) · [Slab](S7/Slab.lean) · [Triangle](S7/Triangle.lean) | `hessian_psd`, `dInnerK_nonneg`, `kernel_convex`, `kernelK_anti` | Prove convexity and monotonicity in (34) on the closed triangle, including the join and singular endpoint. |

### 8. Product maps

| Sources | Entry points | What to check |
| --- | --- | --- |
| [WNorm](S7/WNorm.lean) · [WTensor](S7/WTensor.lean) | `one_bound`, `rawW_bound`, `wOut_bound` | Optimize the one-copy inequality and iterate over arbitrary complex rows on the full input block. |
| [Holder](S7/Holder.lean) · [Converse](S7/Converse.lean) · [Capacity](S7/Capacity.lean) | `holder_power`, `product_overlap`, `output_bits`, `rate_ceiling` | Prove (39) under the basis contraction test, the finite bit ceiling and its asymptotic implication. |
