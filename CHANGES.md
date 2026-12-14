# Revision history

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
