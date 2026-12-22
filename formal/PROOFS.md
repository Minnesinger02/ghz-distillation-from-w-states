# Notes on the formal proofs

Use these notes with Sections 2–8 of the [manuscript](../paper/GHZ-from-W.pdf). The names below are Lean declarations in the namespace `S7`. The [verification map](README.md) links the main statements to their definitions. Equation numbers on this page refer to the anonymous fourth revision.

## From individual steps to an output channel

Fix $b=r-1\ge2$. Write $d=1/(rq^2)$ and $x=\ell d$. The code indexes the sender by its position $k=0,\ldots,b$ in the sweep. A receiver at position $j<k$ has already moved, so its weight is $x-d$ and the sum of its other weights is $bx-(k-1)d$. If $j>k$, the two quantities are $x$ and $bx-kd$. In either case the second quantity falls by $d$ when the sender moves.

[Step.lean](S7/Step.lean) uses these expressions in `loss` and minimizes over the finite set of receivers at *each* position. The lowest part of this particular grid is omitted from the credited sum. The entropy function is defined by binary entropy of the smaller root, with the conversion from nats to bits included. Its concavity follows from convexity of the log odds and monotonicity of the slope from zero. In particular the secant bound uses the actual entropy function on the entire closed determinant interval.

[Grid.lean](S7/Grid.lean) establishes the lower approximation in (14). The statement `eventually_above` suffices for any strict target. [Margins.lean](S7/Margins.lean) fixes one finite schedule and a real rate for every step. For all sufficiently large block lengths the integer outputs sum to at least the integer target. Any step with a zero allocation may simply announce its full word. The channel proof in [CircuitPlan.lean](S7/CircuitPlan.lean) identifies the local action on every input basis vector. The rule for carrying a register uses the same local outcome for every coherent value of the old label. The local output map in [ExecuteOutput.lean](S7/ExecuteOutput.lean) groups the labels by owner and discards excess bits and data. In particular [ReliableInterval.lean](S7/ReliableInterval.lean) gives exactly the integer target.

For the coding inequality, [Coherence.lean](S7/Coherence.lean) starts with joint spectra on a full bin. The measure on the finite set of points may incorporate both the uniformly weighted word and its spectral weights. On each point one has

$$1-\prod_j\sqrt{t_j}\le\sum_j(1-t_j).$$

Then $1-A^2\le 2(1-A)$ follows by squaring $1-A$. The weighted inequality `full_bin_bound` applies even when full bins have total probability less than one. It proves the square-root term after summing, with a separate additive tail. The actual decoding argument below constructs the corresponding measurement effects.

The decoder construction in [Recovery.lean](S7/Recovery.lean) gives a second route. Starting from the data in `Flags`, the code applies an ordered projection test and constructs a completed measurement by continuous functional calculus on a finite spectrum. One common permutation controls the sum of receiver errors. If $R=\sqrt H$ and $E$ is the completed correct effect, $RER=S$. With $B=I-E$, positivity of $(2R-I)B(2R-I)$ gives

$B\le 2RBR+2(I-R)B(I-R)\le 2(H-S)+2(I-R)^2.$

The last term is at most $2(I-S)+2(H-S)$ because $R\ge S$. This proves the same estimate on the whole space, including the kernel. [Residual.lean](S7/Residual.lean) sums squared norms over all output labels. Only the diagonal labels contribute to the cross term with the ideal corrected vector. Its Euclidean error bound is $\sqrt{2(1-A)}$, sufficient for the trace distance estimate in Section 2.

[MixedStatistic.lean](S7/MixedStatistic.lean) derives the product spectral law with a separate alphabet and local coordinate type at each position. [FlagPreparation.lean](S7/FlagPreparation.lean) starts from the unflagged input. [LetterAction.lean](S7/LetterAction.lean) proves that a public bin and local operations implement the code. The sender can fix a permutation after bounding the sum of all receivers' mean errors. The optimum permutation for each individual receiver is irrelevant. Every leftover word can be announced as its own outcome of that same broadcast. Its product output label contributes at most its probability to the joint error. The bound also covers $M=1$, for which a separate exact statement is available. The fixed-type limit takes the minimum over receivers inside the lower limit over block lengths.

## From sweeps to a finite length

All losses here are in nats. The grid in [GridLoss.lean](S7/GridLoss.lean) is indexed upwards from zero and is traversed downwards. For $d=x-y$, the sweep loss lies between $rd^3/(48x)$ and $4rd^3/x$. The lower bound summed on an arbitrary strict grid is $1/(48rT^2)$. For $x_k=(k/T)^2/r$ the upper bound is $32/(rT^2)$. These inequalities refer to ideal balanced credits.

[Orders.lean](S7/Orders.lean) puts the sender indicator on the diagonal of the three-index array. Off the diagonal it records whether the receiver has already moved. [BalancedCredit.lean](S7/BalancedCredit.lean) subtracts the own loss at each position from the telescoping sum of all losses. Let $N$ count the orders, $L$ bound one flag loss and $d_0$ bound the shortfall of a rounded group. The charge for the sweep is at most $rNL+r^2d_0$. The receiver realizing the minimum may change after rounding. Each order participates at only one sender per position.

[LengthFromGroups.lean](S7/LengthFromGroups.lean) takes explicit bounds on $L$ and $d_0$ with a common constant $C\ge1$. It uses $N\le r^3+1$ and sums those charges to give (21) with $4096C$. [GroupCode.lean](S7/GroupCode.lean) uses the sufficient conditions $t^2\ge4aV$ and $t\ge2aK$ on the centered summands, with $a=p\ln n$. These replace the Bernstein constants used in the paper. [CellVariance.lean](S7/CellVariance.lean) and [UniformProtocol.lean](S7/UniformProtocol.lean) verify the physical group hypotheses and their uniform bounds. [Supply.lean](S7/Supply.lean) realizes rounded multiplicities inside the given $n$ inputs. [UniformExecution.lean](S7/UniformExecution.lean) gives the protocol for every $r\ge3$ and $n\ge2$, with an error exponent chosen before the common constant.

[Refinement.lean](S7/Refinement.lean) proves a stronger statement about ideal credits. At any interior fraction of a chord of a strictly concave function, moving either endpoint inward reduces the vertical gap. This follows by comparing two secants and still holds for a chord starting at zero. The difference of entropies for a sweep is the sum of the two differences on a split sweep. Apply the chord comparison to each summand. The strict inequality needs an interior mesh point, which exists for $r\ge3$. The result concerns asymptotic credit. An extra subdivision also introduces new coding costs at fixed block length.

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

The constraints of [Program.lean](S7/Program.lean) retain just the entropy data needed in the upper bound. [Relative.lean](S7/Relative.lean) and [Holevo.lean](S7/Holevo.lean) prove the data-processing inequalities underlying the physical channel calculation. The proof processes fixed simultaneous instruments in an arbitrary order. At a stage the sum over receiver losses exceeds the complement-constraint expression by a sum of nonnegative data-processing differences. [JointStage.lean](S7/JointStage.lean) and [PureStage.lean](S7/PureStage.lean) supply the physical data for these inequalities. Add the complement-constraint expressions across independent factors, keeping one optimized communication program for the product. [StageAttained.lean](S7/StageAttained.lean) proves that the minimum is attained.

[Distinguished.lean](S7/Distinguished.lean) verifies the integral representation and convexity used by the measurement bound. [LocalLoss.lean](S7/LocalLoss.lean) treats the actual columns of each branch operator and identifies the conditional vectors using an isometry in a padded output space. [PhysicalFactors.lean](S7/PhysicalFactors.lean) and [PhysicalStep.lean](S7/PhysicalStep.lean) pass physical residuals to later instruments. It is important that a choice of coordinates for the proof does not change a later instrument.

[WeightedRecursion.lean](S7/WeightedRecursion.lean) defines rules on physical state classes. A collection is represented by its sums against all real-valued test functions on factors. Stage outputs are weighted by joint Born probabilities. Adding collections, scaling by a nonnegative number and composing at equal intermediate collections allow arbitrary splitting and regrouping. In the proof, [PhysicalValue.lean](S7/PhysicalValue.lean) takes the infimum of the potential over representations of each normalized factor. The independent finite sum of these infima controls any weighted regrouping, even without selecting a distinguished representative for equal states. An additional indicator ensures the class of W-representable factors is preserved. The upper bound and the explicit histories embedded by [HistoryPool.lean](S7/HistoryPool.lean) meet in [PoolOptimum.lean](S7/PoolOptimum.lean).

For Corollary 9 the formal proof can avoid a Riemann-sum convergence claim. Fix $c>1$ and clip at heights $1,c^{-1},\ldots,c^{-n}$. Within a band $[y,x]$ with $x=cy$, every other weight at the top is at most $c$ times its value at $t\in[y,x]$. When $0\le D\le E\le cD$ and $E\le1/4$, the series for $w$ gives $w(E)\le c w(D)$. Thus the sum of the own losses is bounded by $c$ times the integral over the traversed heights. First let $n$ increase to infinity, then let $c$ decrease to one. The result for the orbit uses the physical sender groups and counts repetitions of a permutation of equal weights.

## Product maps

[Converse.lean](S7/Converse.lean) uses the complex amplitudes of normalized W inputs. Testing contraction on computational basis strings bounds the total output mass of the diagonal reference distribution. Two applications of a finite Hölder inequality give $P F^{r-1}\le r^n/d^{r-1}$. Here $P$ is the total probability of the selected records and $F$ divides their summed GHZ mass by $P>0$. For deterministic protocols, [Capacity.lean](S7/Capacity.lean) needs only an eventual lower bound of $1/2$ on the fidelity to derive the ceiling for the integer targets.

[ProductMap.lean](S7/ProductMap.lean) starts from product Kraus maps and an operator inequality on the full space. It obtains the row hypothesis of the finite calculation and identifies the normalized conditional output. [ModelInterval.lean](S7/ModelInterval.lean) embeds the constructed protocols in the product model.

A second proof covers integrable adaptive instruments. For an accepted record, let $p$ denote its output mass, $f$ its unnormalized overlap with the target projector and $s$ its reference mass. For every $t>0$, the power bound implies

$$(r-1)t^{r-2}df\le r^n s+(r-2)t^{r-1}p.$$

This inequality is linear in the quantities being averaged. [Laboratory.lean](S7/Laboratory.lean) shows that integrating the child reference masses cannot exceed the parent mass. [Adaptive.lean](S7/Adaptive.lean) inducts up the tree and recovers the power inequality by optimizing over $t$. The local maps may depend on their entire preceding public history.
## From CP event maps to adaptive histories

The continuous-outcome extension is used only in the upper bound. [CPMeasure.lean](S7/CPMeasure.lean) starts with linear event maps on finite matrices, countable additivity of their scalar coordinates, complete positivity, and trace nonincrease of the total map. Applying the extended map to the unnormalized maximally entangled projector gives a positive Choi matrix measure. Matrix units recover the original event map. See also the standard density representation in [Chiribella, D'Ariano and Perinotti, Proposition 2](https://arxiv.org/abs/0810.3211v4).

[ChoiMeasure.lean](S7/ChoiMeasure.lean) constructs a finite scalar measure from the trace and applies Radon–Nikodym to its entries. The exceptional set for positivity must work for every vector. [ChoiPositive.lean](S7/ChoiPositive.lean) uses a countable dense sequence and closedness of the quadratic inequalities. [ChoiDensity.lean](S7/ChoiDensity.lean) takes a measurable positive representative and reshapes its square root by columns. [ChoiRecords.lean](S7/ChoiRecords.lean) adds a finite counting measure for the column label.

[ChoiAction.lean](S7/ChoiAction.lean) and [ChoiAncilla.lean](S7/ChoiAncilla.lean) establish the event identities on all input matrices, including blocks of joint states with a finite reference. [ChoiStep.lean](S7/ChoiStep.lean) constructs the local operation used in the earlier adaptive model. The public statements in [CPRefinement.lean](S7/CPRefinement.lean) use one fixed family for all input and reference states.

[CPHistory.lean](S7/CPHistory.lean) sums over the finite label within each original outcome. For the upper bound, later choices may depend on that label. The tree requires integrability of continuation outputs against each test. Each operation has its own finite input and output spaces. The proof allows any given measurable outcome space. To see the scope of the operational claim, compare `cpOutput` with `GHZProtocol` and the two inclusions in `model_interval`.
