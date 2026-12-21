# Questions for independent review

Please check the proof of the improvement first. It uses Sections 2 and 3 alone. Sections 4–5 give a quantitative refinement. Sections 6–7 address a restricted optimization problem. Section 8 discusses the remaining gap.

| Claim | What could invalidate the argument? | Check |
| --- | --- | --- |
| Lemma 3 | The code transmits a classical label while destroying the residual or its coherence. | Keep the local flags and the work space until the comparison has been made. Check that the sender retains an orthogonal index, every kernel subspace gets an index before the isometry, and the same controlled operations are applied to both comparison states. |
| Lemma 3 | The tests or the packing calculation tacitly use independent competitors or divisibility. | Follow the increasing eigenvalue ordering, condition on a competing word sampled without replacement, and keep the exact tail weight. Distinguish the finite-list corollary from the one-shot bound used when the number of sweeps grows. |
| Theorem 1 | A minimum over receivers is replaced by an average before any pooling has been justified. | In the separate schedule take the minimum at each step. Verify the two disjoint secants for every sender and telescope (14). Inspect the phase of the vacuum amplitude in both branches. |
| Lemma 5 and Theorem 6 | The last sweep has a singular conditional state. Rounding or a hidden factorial cost breaks the estimate. | Verify the chord gap down to zero, support and logarithmic moment bounds on the final sweep, the order-indicator constraints and errors after integer rounding. Track the dependence on both $r$ and $n$. |
| Theorem 2 | A rate-program optimum splits over factors, or the wrong conditional ensemble is used. | Test the two complementary Bell factors in Section 6. Use only the constraints with one receiver omitted. Derive (31) on the actual conditional pure-state ensemble. Check zero-probability branches and two active weights. |
| Lemma 7 | A coefficient, boundary point or Hessian sign fails. | Recompute the convolution multiplicities and exceptional index zero. Test the determinant in the variables $(p+yq,q)$ and check the direction of the inequality when substituting the concave function $\min(A,X)$. Only take derivatives in the interior. |
| Corollary 9 | Relabelling a single asymmetric input silently supplies all permutations. | Check the input ensemble and the end of the capped path. |
| Proposition 10 | The product-overlap inequality is used on a state of the wrong normalization. | Keep the success probability and the normalized conditional squared fidelity separate. Audit the induction over copies. |

For counterexamples, please identify the input state, party order, physical Kraus maps, conditioning convention and the first equation that fails. Complex phase corrections on one site can change how later instruments must be represented. Specify whether entropies are in bits or nats.

The numerical scripts and the Lean proofs are supplementary. The central independent review questions are whether the coherent instrument can be reused with the claimed residual, whether the restricted converse bounds exactly the defined recursion, and whether an earlier work already states an equivalent reliable rate.

## Matching the paper to Lean

The [verification map](formal/README.md) follows the section numbers. For each result, read the input structure as well as the conclusion. In particular, check the spectral factorization in `ProductBasis`, the representation of the marginals in `JointInput`, and the local bounds passed to `length_from_groups`. For Theorem 2, check both inclusions in `intermediate_optimal` against the permitted instruments and the conditioning in (25). For Proposition 10, verify that the physical maps satisfy `basisTNI`. These checks connect the physical protocol in the manuscript to the mathematical models in the repository.
