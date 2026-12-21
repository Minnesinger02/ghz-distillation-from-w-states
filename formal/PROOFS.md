# Notes on the formal proofs

Use these notes with Sections 2–8 of the [manuscript](../paper/GHZ-from-W.pdf). The names below are Lean declarations in the namespace `S7`. The [verification map](README.md) lists all modules.

## Which part of achievability is formal?

Fix $b=r-1\ge2$. Write $d=1/(rq^2)$ and $x=\ell d$. The code indexes the sender by its position $k=0,\ldots,b$ in the sweep. A receiver at position $j<k$ has already moved, so its weight is $x-d$ and the sum of its other weights is $bx-(k-1)d$. If $j>k$, the two quantities are $x$ and $bx-kd$. In either case the second quantity falls by $d$ when the sender moves.

[Step.lean](S7/Step.lean) uses these expressions in `loss` and minimizes over the finite set of receivers at *each* position. The lowest part of this particular grid is omitted from the credited sum. The entropy function is defined by binary entropy of the smaller root, with the conversion from nats to bits included. Its concavity follows from convexity of the log odds and monotonicity of the slope from zero. In particular the secant bound uses the actual entropy function on the entire closed determinant interval.

[Grid.lean](S7/Grid.lean) establishes the lower approximation in (14). The statement `eventually_above` suffices for any strict target. [Margins.lean](S7/Margins.lean) fixes one finite schedule and a real rate for every step. For all sufficiently large block lengths the integer outputs sum to at least the integer target. Any step with a zero allocation may simply announce its full word. The separate theorem `composite_distance` formalizes the contraction argument in an abstract metric space.

For the coding inequality, [Coherence.lean](S7/Coherence.lean) starts with joint spectra on a full bin. The measure on the finite set of points may incorporate both the uniformly weighted word and its spectral weights. On each point one has

$$1-\prod_j\sqrt{t_j}\le\sum_j(1-t_j).$$

Then $1-A^2\le 2(1-A)$ follows by squaring $1-A$. The weighted inequality `full_bin_bound` applies even when full bins have total probability less than one. It proves the square-root term after summing, with a separate additive tail. These results require the spectral representation and the pure-state comparison from the quantum proof.

The decoder construction in [Recovery.lean](S7/Recovery.lean) gives a second route. Starting from the data in `Flags`, the code applies an ordered projection test and constructs a completed measurement by continuous functional calculus on a finite spectrum. One common permutation controls the sum of receiver errors. If $R=\sqrt H$ and $E$ is the completed correct effect, $RER=S$. With $B=I-E$, positivity of $(2R-I)B(2R-I)$ gives

$B\le 2RBR+2(I-R)B(I-R)\le 2(H-S)+2(I-R)^2.$

The last term is at most $2(I-S)+2(H-S)$ because $R\ge S$. This proves the same estimate on the whole space, including the kernel. [Residual.lean](S7/Residual.lean) sums squared norms over all output labels. Only the diagonal labels contribute to the cross term with the ideal corrected vector. Its Euclidean error bound is $\sqrt{2(1-A)}$, sufficient for the trace distance estimate in Section 2.

## From sweeps to a finite length

All losses here are in nats. The grid in [GridLoss.lean](S7/GridLoss.lean) is indexed upwards from zero and is traversed downwards. For $d=x-y$, the sweep loss lies between $rd^3/(48x)$ and $4rd^3/x$. The lower bound summed on an arbitrary strict grid is $1/(48rT^2)$. For $x_k=(k/T)^2/r$ the upper bound is $32/(rT^2)$. These inequalities refer to ideal balanced credits.

[Orders.lean](S7/Orders.lean) puts the sender indicator on the diagonal of the three-index array. Off the diagonal it records whether the receiver has already moved. [BalancedCredit.lean](S7/BalancedCredit.lean) subtracts the own loss at each position from the telescoping sum of all losses. Let $N$ count the orders, $L$ bound one flag loss and $d_0$ bound the shortfall of a rounded group. The charge for the sweep is at most $rNL+r^2d_0$. The receiver realizing the minimum may change after rounding. Each order participates at only one sender per position.

[LengthFromGroups.lean](S7/LengthFromGroups.lean) takes explicit bounds on $L$ and $d_0$ with a common constant $C\ge1$. It uses $N\le r^3+1$ and sums those charges to give (21) with $4096C$. [GroupCode.lean](S7/GroupCode.lean) uses the sufficient conditions $t^2\ge4aV$ and $t\ge2aK$ on the centered summands, with $a=p\ln n$. These replace the Bernstein constants used in the paper. The choice of a uniform constant across physical groups is an analytic step.

## A finite-sum proof of (35)

The paper expands the two divided differences coefficient by coefficient. [Convolution.lean](S7/Convolution.lean) proves the rectangular counting identity behind (38). A second route, used in [SeriesFinite.lean](S7/SeriesFinite.lean), avoids rearranging infinite double series.

Let $0\le v\le u<1$, $A_{ij}=u^iv^j-v^iu^j$, and write $[a]_N(u)=\sum_{n<N}a_nu^n$. Define $d_n=(n+2)b_n$. Pairing each summand with its transpose gives

$$
2\big([d]_M(u)[b]_M(v)-[d]_M(v)[b]_M(u)\big)
=\sum_{0\le j<i<M}2(i-j)b_i b_j A_{ij}.
$$

All terms on the right are nonnegative. The elementary identity

$$
(u^{p+1}-v^{p+1})(u^{q+1}-v^{q+1})
=(u-v)\sum_{j=0}^{\min(p,q)} A_{p+q+1-j,j}
$$

follows by removing $j=0$ and factoring $uv$ from the remaining terms. Multiply by $c_{p+1} b_{q+1}$ and sum over $0\le p,q<N$. Map each summand to

$$
(i,j,k)=(p+q+1-j,\ j,\ p-j).
$$

This is injective since $p=k+j$ and $q=i-k-1$. Its image lies in $j<i<2N$, $0\le k<i-j$. By `inner_coefficient` with offsets $p-j$ and $q-j$,

$$
c_{p+1} b_{q+1}\le 2 b_i b_j.
$$

The Lean certificate clears the positive denominators and expands in the three nonnegative indices, including $j=0$. There are at most $i-j$ summands for each $(i,j)$. Thus the product of the two differences truncated at $N+1$ is at most $u-v$ times the paired expression with $M=2N$. The constants in the differences cancel. This is `trunc_bound`.

In [Series.lean](S7/Series.lean), each coefficient sequence $b,c,d$ is positive and bounded by 2. Geometric comparison gives convergence. Take limits of the two finite expressions and put $u=1-4E$, $v=1-4D$. The identity $g=4[d]_\infty$ gives exactly (35). There is no argument at $u=1$.

## Connection to the entropy and the closed triangle

[Weight.lean](S7/Weight.lean) starts from the log-odds expansion. With $a_n=2/(2n+1)$ it identifies $w(D)=D\sum_n a_n(1-4D)^n$ with $(\ln 2)D f'(D)$ for the bit-valued $f$ of Section 3 and $0<D<1/4$. Local uniform summability of the derivative series justifies both differentiations. At the repeated root the series gives the smooth extension. At zero the bound $0\le w(D)\le (\ln 2) f(D)$ gives continuity.

[Kernel.lean](S7/Kernel.lean) differentiates the kernel along affine lines on $0<A<X$. [Slab.lean](S7/Slab.lean) applies the Hessian test to these lines. To extend the inequality to the closed region one endpoint can be moved towards $(c,2c)$ with $c=1/(3+2z)$, then returned by continuity. [Triangle.lean](S7/Triangle.lean) uses $\min(A,X)$, concave in its two arguments, in the nonincreasing coordinate of the resulting convex function. The conclusion `kernel_convex` is a `ConvexOn` statement on the full feasible triangle, including the join and all zero coordinates.

[Jensen.lean](S7/Jensen.lean) takes the integral representation and integrability as inputs. It proves Jensen's inequality for that mixture of kernels and checks the moment identities used in the instrument update. In `branch_means` the variables `alpha` and `gamma` denote **squared magnitudes**. A positive spectator weight forces the first column to vanish on any branch of probability zero. The entropy bookkeeping in [RateProgram.lean](S7/RateProgram.lean) treats the entropies as real variables. It makes the complement constraints, data processing and factor bounds explicit hypotheses. It never assumes additivity of the optimized rate program.

## From the kernel to the recursion

[Heights.lean](S7/Heights.lean) proves the required integral and integrability statements for the capped path. [Columns.lean](S7/Columns.lean) preserves the Gram matrix of each pair of complex columns, including a vanishing first column. The branch calculation keeps the interference term in the vacuum. The trial bound then accounts for the entropy lost by parties other than the acting party, conditional on the branch history.

The constraints of [Program.lean](S7/Program.lean) retain just the entropy data needed in the upper bound. The independent proof that physical data obey these constraints is in Section 6. The reverse inclusion needed for the supremum only concerns the grid schedules. [Supremum.lean](S7/Supremum.lean) realizes them in the relaxation using the binary trials. The values for separate schedules and for the real relaxation coincide at the symmetric input.

For Corollary 9 the formal proof can avoid a Riemann-sum convergence claim. Fix $c>1$ and clip at heights $1,c^{-1},\ldots,c^{-n}$. Within a band $[y,x]$ with $x=cy$, every other weight at the top is at most $c$ times its value at $t\in[y,x]$. When $0\le D\le E\le cD$ and $E\le1/4$, the series for $w$ gives $w(E)\le c w(D)$. Thus the sum of the own losses is bounded by $c$ times the integral over the traversed heights. First let $n$ increase to infinity, then let $c$ decrease to one. The result for the orbit uses the physical sender groups and counts repetitions of a permutation of equal weights.

## Product maps

[Converse.lean](S7/Converse.lean) uses the complex amplitudes of normalized W inputs. Testing contraction on computational basis strings bounds the total output mass of the diagonal reference distribution. Two applications of a finite Hölder inequality give $P F^{r-1}\le r^n/d^{r-1}$. Here $P$ is the total probability of the selected records and $F$ divides their summed GHZ mass by $P>0$. For deterministic protocols, [Capacity.lean](S7/Capacity.lean) needs only an eventual lower bound of $1/2$ on the fidelity to derive the ceiling for the integer targets.
