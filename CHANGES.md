# Revision history

## Code release `proofs-v5.1` · 22 December 2026

The extension of Proposition 10 to continuous outcomes now starts with completely positive event maps. The proof constructs the trace measure and a measurable family of Kraus operators, verifies every event on inputs with an arbitrary finite reference system, and derives the adaptive bound. The proof uses the finite-dimensional density representation in [Chiribella, D'Ariano and Perinotti, Proposition 2](https://arxiv.org/abs/0810.3211v4).

This adds 36 named results in ten modules for a total of 1,111 in 233 modules. The previous source modules, numerical tests and anonymous manuscript are unchanged. See the [verification map](formal/README.md) and [proof notes](formal/PROOFS.md).

## Code release `proofs-v5` · 22 December 2026

The two files in `paper/` are byte-for-byte identical to the anonymous `paper-v4` snapshot. This revision updates the proofs, numerical checks and review documentation.

- The code builds a trace-preserving physical channel from local operations, connects its output to a standard GHZ register, and bounds its joint error. One reliable-rate definition covers both inequalities.
- The restriction to separate instruments is explicit. A weighted collection can combine independent factors from different histories in one joint rate program. The optimal credit is proved for symmetric inputs and for a supplied permutation orbit.
- The finite-length proof includes the sparse allocation and every rounded group. Splitting any balanced sweep at an interior point strictly improves ideal credit for at least three parties.
- A two-sweep protocol gives 0.67 bits per input with at most 18 broadcasts. Integer arithmetic and analytic bounds in Lean certify the displayed rate comparisons. An additional numerical test checks the refinement by independent enumeration.
- The inventory contains 1,075 named results in 223 modules. [Statements.lean](formal/Statements.lean) prints selected types. [The verification map](formal/README.md) describes the operational models and the role of external results.

## Manuscript revision 4 · 21 December 2026

Tag `paper-v4`. The theorem statements, equation numbers and analytic arguments from `paper-v3` are unchanged. Section 9 and the new guide on page 19 describe the Lean development and the remaining analytic steps.

- Lemma 3 now has a proof of the decoder construction from spectral data, with common bins, kernel completion and estimates for the corrected vectors.
- The schedule calculations include the unequal case, balanced sweep bounds, sparse orders and the finite-length exponent under explicit flag and group hypotheses.
- The instrument inequalities now lead to a supremum theorem for the real relaxation, including the case of a supplied permutation orbit.
- The finite product-map inequality and the rate ceiling are checked from complex rows and a basis contraction test.

The [verification map](formal/README.md) lists the assumptions and entry points. The eight verification programs are unchanged.

## Manuscript revision 3 · 14 December 2026

The statements retain the numbering of the review copy at `paper-v2`. The main rates and the scope of both theorems are unchanged.

| Location | Change |
| --- | --- |
| Theorem 1 and Lemma 3 | Specified what a broadcast counts. Added the finite-list version of the achievable rate, with a common variance bound and a strict margin. Clarified the joint error when the physical input is only close to the ideal product. |
| Theorem 6 | Allowed zero output explicitly. Gave the conditional receiver frequencies of the order design and the two inequalities needed in Bernstein's bound. |
| Section 6 | Expanded the zero-column case and basis convention. Derived the receiver entropy sum by removing each sender's own term. Wrote the conditional potential inequality per original input with discarded factors accounted for. |
| Section 7 | Expanded the integral over heights. The closed-domain proof now uses monotone composition with the concave function $P=\min(A,X)$. Added the continuous bound for $w$ at zero. |
| Proposition 10 | Spelled out the product-Kraus hypothesis, the separable Choi argument for finite-round LOCC, and the finite-error bound on the output dimension. |
| Reproduction | Added a product-overlap test with record mixing and explicit conditional fidelities. Expanded the Lean proofs to cover the closed kernel, series manipulation, conditional accounting and integer targets. Added an alternative proof of (35) in the [proof notes](formal/PROOFS.md). |

The Lean checker now compares the axiom dependencies of each theorem separately. It reports package-manager messages on their own stream. The optional replay script checks one module at a time to limit peak memory.

## Manuscript revision 2 · 14 December 2026

Tag `paper-v2`, commit `38a6654`. The original review snapshot consists of the 18-page anonymous paper, seven Python checks, and 39 Lean statements in six modules. The manuscript in this snapshot can be recovered without modifying the current working tree.

```sh
git show paper-v2:paper/GHZ-from-W.pdf > review-v2.pdf
```
