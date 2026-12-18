# How the Lean proof relates to the paper

Section numbers refer to *Arbitrary logarithmic savings for prime coverings and Jacobsthal's function*. The main differences concern the common sample in §5 and the treatment of growing lists in §7.

## What to check first

[Upstream/Main.lean](Upstream/Main.lean) assembles the following declarations in the `PrimeCover` namespace.

| Declaration | Conclusion |
| --- | --- |
| `cut_estimates` | The signed cut and all three error bounds at the same coefficient as the reference estimate. |
| `survivors_bound` | Theorem 1.2. At least $cNV_0/B^2$ integers in $[1,N]$ survive, with absolute coefficient $c=e^\gamma\,313/10000$. For each fixed real $a\ge 2$, the threshold in $z$ precedes every choice of residue classes. |
| `main_proof : Main` | The five claims in [Statement.lean](PrimeCover/Statement.lean), including bounds on every covered length and an actual uniform Jacobsthal length for each sufficiently large $k$. |
| `paper_proof` | Theorem 1.1 gives $Y(x)\ll_a x^2/(\log x)^a$ and $h(k)\ll_a k^2/(\log k)^a$ for every fixed real $a>0$. It uses $Y(\lfloor x\rfloor)$ for real $x$ and the supremum of the individual least lengths for positive moduli having at most $k$ distinct prime factors. |

[Solution.lean](Solution.lean) applies `paper_proof` and the first projection of `main_proof` by definitional equality. [Challenge.lean](Challenge.lean) presents the same definitions using only Mathlib. [Paper.lean](PrimeCover/Paper.lean) relates the two conventions for Jacobsthal's function. The results allow arbitrary **fixed** logarithmic powers. The threshold may depend on the exponent. A bound of the form $Y(x)\ll x^{2-\varepsilon}$ for fixed $\varepsilon>0$ remains outside the claim. Sections 9 and 10 are also outside the target.

## §§2 and 8 · Two lengths and one cut

Write $L=\log z$, $w=L/(\log L)^2$, $B=L/\log w$, $N_*=\lfloor z^2/L^2\rfloor$ and $N=\lfloor z^2/L^a\rfloor$. Let $V_0$ denote the product of $1-1/p$ over all primes through $w$, including 2. [Reference.lean](PrimeCover/Reference.lean) uses $N_*$ for admission and $NV_0$ for the root mass. [HistoryBridge.lean](PrimeCover/HistoryBridge.lean) and [HistoryOpenAI.lean](Upstream/HistoryOpenAI.lean) identify the normalized root polynomial with OpenAI's finite sum over prime histories, reversing the local path order.

[Margin.lean](Upstream/Margin.lean) combines OpenAI's limit with Banthia's `reference_margin_eighth` to obtain `ReferenceMargin coefficient`. This supplies $4cNV_0/B^2$ at the root. [InteriorOpenAI.lean](Upstream/InteriorOpenAI.lean) connects the small sieve and the path estimates to the interior cost and entry mass.

[Reduction.lean](PrimeCover/Reduction.lean) reserves $cNV_0/B^2$ each for the interior, good entries and exceptional entries. The entry threshold $K$ is fixed before $z$ and the assignment. The early correction must be nonnegative in total. `cut_estimates` supplies these bounds at the same $c$, via `cuts_for_any_tolerance`. [Consequences.lean](PrimeCover/Consequences.lean) and [Deletion.lean](PrimeCover/Deletion.lean) use $z=k(\log k)^4$ and $a=b+8$ to account for the larger prime divisors, uniformly over signed interval starts.

## §§3–4 · Sampling and frozen families

[Envelope.lean](PrimeCover/Envelope.lean) proves the subset product bound along admitted paths. [FrozenBoxes.lean](Upstream/FrozenBoxes.lean) imports OpenAI's regularity estimates. [FrozenRectangle.lean](Upstream/FrozenRectangle.lean) and [Sandwich.lean](PrimeCover/Sandwich.lean) compare the actual counts with two families attained at the ends of a cell.

[Detection.lean](PrimeCover/Detection.lean) and [FrozenMarks.lean](PrimeCover/FrozenMarks.lean) sample the entire available prime set at a frozen endpoint. This can include primes absent from the family. They count toward the size cap but contribute no factor to the estimator. Moments use the original product law. A pin is fixed before the draw and can overlap the sample. Under independent uniform comparison residues, [NullModelRare.lean](PrimeCover/NullModelRare.lean) and [NullModelPinned.lean](PrimeCover/NullModelPinned.lean) give arbitrary inverse powers of $w$ for the false-alarm bounds. The prescribed residues remain arbitrary.

## §§5–6 · From marked pairs to a common rational list

For one test on a cell, [InverseSample.lean](PrimeCover/InverseSample.lean) selects a valid sample retaining at least a quarter of a nonempty set of marked pairs. For that same sample the comparison probability $\pi$ satisfies $3w^F\pi\le 1$. [InversePeriod.lean](PrimeCover/InversePeriod.lean) and [InverseSlopes.lean](PrimeCover/InverseSlopes.lean) refine $(q,b_q)$ modulo the product $M$ of the observed primes, including the small primes. With $M\le Z=\exp(L/\log L)\le R$ and $p\le2R$, the number of slopes is at most $(p+M)\pi\le R/w^F$ **for each prime** in the isolated bin. The paper budgets slopes in aggregate.

For an exceptional fraction $\delta$, set $D_1=K+10$, $F=2D_1+14$ and $u=\delta/64$. [ThinPolynomial.lean](Upstream/ThinPolynomial.lean) interpolates with degree bound $\lfloor uR/L^2\rfloor$ while keeping the prime bin at $R$. [ThinInverse.lean](Upstream/ThinInverse.lean) adapts OpenAI's line argument to the varying density. [InverseLists.lean](Upstream/InverseLists.lean) uses alignment fraction $\delta/256$ in place of $\delta/1000$. Each box has two lists, for $\delta=\sigma$ and $\delta=w^{-D_1}$, shared across endpoints, depths and pins.

For a rational $A/D$, let $q_E$ be the product of the misaligned prime factors of $q$. [LargeModulusBoxBound.lean](PrimeCover/LargeModulusBoxBound.lean) compares $H=Dq_E$ to $R^{4/5}$. Above the threshold [LargeModulusOpenAI.lean](Upstream/LargeModulusOpenAI.lean) supplies the pair sieve. At or below it [SmallArithmetic.lean](Upstream/SmallArithmetic.lean) combines a prime progression bound with sieve estimates for [SmallModulusTransfer.lean](PrimeCover/SmallModulusTransfer.lean). The basic test uses a centered second moment and the pinned test uses positive moments. [PolynomialReduction.lean](Upstream/PolynomialReduction.lean) obtains polynomially many eligible rationals per box.

## §7 · Two search bins and a moving window

The paper treats growing lists directly with fixed stopping endpoints. In Lean, [Prune.lean](Upstream/Prune.lean) uses two distinct search bins of multiplicity one. Pairwise determinant bounds limit the sum of harmonic alignment fractions in each bin to two. Keeping fractions at least $\theta/2$ in the first bin leaves at most $\lceil4/\theta\rceil$ candidates. Independence and the second sum bound the discarded agreement mass by $\theta$ times the box volume. [PrunedLists.lean](Upstream/PrunedLists.lean) and [ListCut.lean](Upstream/ListCut.lean) can then apply OpenAI's bounded-list capture theorem.

[Moving.lean](Upstream/Moving.lean) uses $b_0=\kappa(\log w)^2$ and $b_1=\rho b_0$. The eventual bound $E_z=1.99+\log_w(N_*/N)\le a$ gives $200E_z+1\le b_0$ for sufficiently large $z$. This keeps the progression length in the required band throughout the tag bin at the actual $N$. [StoppedValues.lean](Upstream/StoppedValues.lean) and [StopActual.lean](Upstream/StopActual.lean) transport the summed correction to the local cut. The proof only needs the aggregate sign.

## Sources and verification

See the [reproduction and provenance notes](README.md), the [notice](NOTICE) and the [dependency manifest](deps/provenance.json).
