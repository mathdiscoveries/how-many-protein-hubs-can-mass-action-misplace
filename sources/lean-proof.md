# The Lean proof beside the written proof

This file goes through `sources/proof.md` from start to end and names, for each lemma and each separate
argument, the Lean theorem that proves it, or the one that replaces it where the Lean proof takes another
route. Every Lean name is in the namespace `SquareRootThresholdMassActionAccuracyShared`.

*Proved* means that the theorem states the step. *Replaced* means that Lean proves something else that is
enough for the theorems, and the last column says what.

## Names

| Text | Lean |
|---|---|
| Bernoulli variables `B_i` with parameters `p_i` | trials `j` in a finite set, with success probabilities `p j` |
| the probability of one pattern of successes | `trialWeight s p A`, where `A` is the set of the trials in `s` that succeed |
| the probability of `c` successes in a group | `PB s p c`, for an integer `c` |
| the groups `i` with weight `d_i` | an index `i : K` with the weight `d i` and the set `s i` of its trials |
| the centered success count `y_i` | `dev s p c i`, the count `c i` minus its mean |
| the slice | `slice s d m`, the vectors of counts with weighted total `m` |
| the mass `P(y)` | `countWeight s p c`, a product of factors `PB` |
| `y_i²/l_i` | `en s p c i = y²/(v + \|y\|)` for the variance `v` of the group |
| the cutoff `ρ` and the slope `L` | `cut v y` and `slope s p c` |
| the zero-sum vector `z` of (9) | `z` with `Within a z`: it uses some of the copies that `a` has, with the same signs |
| the absolute constant | `2^33` |

## Where the Lean proof takes another route

The written proof treats four cases: large variance by Fourier analysis, fair coins with many distinct
weights by Fourier analysis, fair coins with few distinct weights by a translation argument, and general
variables by symmetrization. In Lean the translation argument of Section 5 covers all cases. There is no
Fourier analysis, no condition on residues, no lower bound for a local probability and no restriction to
fair coins. This needs the following changes.

**Order of the reductions.** Laws on `{0, …, r}` are written as mixtures of laws with at most two values
and the same mean (`mixture`). So the variables become weighted trials with any success probabilities. For
success probabilities in `(0, 1)` and a strictly interior total `m`, an exponential change of the
probabilities moves the mean of the total to `m` (`exists_tilt`); the endpoint cases are handled directly
(`bernoulli_open`), and deterministic trials with probability `0` or `1` follow by continuity
(`bernoulli_bound`). Then, for probabilities in `(0, 1)` and a total equal to its mean, the trials are
grouped by weight and by membership in `J`. This gives at most `2r` groups, and at most two groups have the
same weight.

**Slopes for unequal probabilities.** Success probabilities within a group may differ, so no binomial
formula is available in general. Lean compares the ratio `PB (c - 1) / PB c` with the
exponential change that moves the mean of the group to `c` (`tiltMean_le`, `le_tiltMean`). For a
group with variance `v ≥ 64` and success probabilities strictly between `0` and `1`, this gives a form of (13)
with `v` in place of `l/4`. It also gives a form of (14), but only for counts at distance at most `v/8` from
the mean and translations with `|z| ≤ v/16`. The cutoff in Lean is adapted to this smaller range.

**The quadratic error (11).** The text compares each point of the slice with the most likely one and uses
the entropy, which loses a logarithm. The loss is harmless there because the number of groups is below
`2 r^(9/10)`. Lean has up to `2r` groups and may not lose it. Every point of the slice is moved about
halfway to the mean, within the slice. The move multiplies the weight by at least
`exp (energy/4 - 11 r)` (`exists_contraction`), and the preimages of one point add up to at most
`exp (O(r))`. So the mean of `exp (energy/4)` is at most `exp (27 r)` (`exp_energy_le`), and the mean of
the energy is at most `112 r` (`sum_energy_le`).

**No random record.** In place of revealing coordinates at random, Lean expands the product over the
groups of `cut + (1 - cut)`. The set `H` of the groups with the factor `cut` plays the part of the hidden
coordinates. The estimate is made for each `H`, and the results are added (`sum_part`).

**Short zero-sum vectors.** The text excludes the event `E` by a union bound that costs a power of `n`, and
this needs groups of size at least `r^(1/20)`. Lean allows groups of any variance that is at least `64`. The error at
the edge of a group is at most `exp (-c v)` for its variance `v`, and in the translation argument it is
multiplied by the weighted length of `z`, which is the number of groups that `z` uses plus `∑ d_i |z_i| / r`.
So Lean needs a vector `z` whose weighted length is at most `Q^t`, where `t` is a lower bound for the
original multiplicities on the support of `z` (which may be increased to the minimum for the length
estimate) and `Q` is a constant. `exists_cheap_zero_sum` finds it. It takes the
smallest `t` for which the elements of multiplicity `t` have a large total. If `t` is large in terms of
`r`, then a zero-sum vector of weighted length at most `8 r` will do. If not, a fraction of all weights up
to `r`, which depends only on `t`, occurs with one sign. Then either one weight `w` of the other sign has a large multiplicity, and a few of
the frequent weights have a sum divisible by `w`, or many weights of the other sign occur as well. Both
cases use a short closed walk in `ℤ/N` whose steps are distinct and allowed (`exists_short_closed_walk`). Its
existence is proved by counting random choices of `16 k²` points. For small `w` the pigeonhole principle is
enough (`exists_subset_dvd_of_card`). This is the substitute for Sections 2
to 4, where the text uses Fourier analysis.

**Limits in the lower bound.** The text uses limiting systems with vanishing probabilities and continuity
of the conditional means. Lean proves an explicit inequality for systems with positive coefficients
(`LawData.worst_ge`, `spikes_ge`) and passes to the limit in the inequality.

## Section 1: conditioning on a congruence

| Step | Lean | Status |
|---|---|---|
| (1), the reversal of loops | `grouped_bound` | Replaced. Lean conditions only on the value of the total and never on a residue, so (1) is not needed. |
| (2), the absolute moment | `sum_energy_le` | Replaced. The means of the distances on the slice are controlled by the energy bound. |

## Section 2: Fourier estimates

| Step | Lean | Status |
|---|---|---|
| (3), (4), the central interval | `slope_approx`, `cut_shift` | Replaced. Lean uses the ratios of neighbouring probabilities of each group and no characteristic function. |
| (5), (6), the count of fractions and the measure of `{F ≤ t}` | `exists_short_closed_walk`, `exists_cheap_zero_sum` | Replaced by the search for a short zero-sum vector. No lower bound for `Pr(S = s)` is proved or needed. |

## Section 3: large variance

| Step | Lean | Status |
|---|---|---|
| the removal of nonmultiples | `exists_cheap_zero_sum` | Replaced. There is no successive removal of nonmultiples or probabilistic conditioning on a residue. The short-walk construction does reduce weights modulo `w` and `2r`. |
| (7) for `σ ≥ A r²` | `bernoulli_open`, `bernoulli_bound` | Proved without the condition on `σ`, with the bound `\|m - E S\| + 2^33 r²` for every `m`. |

## Section 4: fair coins with many distinct weights

| Step | Lean | Status |
|---|---|---|
| the bound `F(θ) > 10 log r` outside the central interval | `cheap_of_large`, `cheap_of_dense` | Replaced. When many weights occur, short walks give the zero-sum vector. |
| (7) in this case | `bernoulli_bound` | Proved, with no condition on the number of weights. |

## Section 5: fair coins with few distinct weights

| Step | Lean | Status |
|---|---|---|
| the groups by weight and by membership in `J` | `sum_by_counts`, `bernoulli_at_mean` | Proved in `sum_by_counts`. `bernoulli_at_mean` uses it for success probabilities in `(0, 1)` and a total equal to its mean. |
| the cancellation fact | `walk_step`, `zero_free_min` | Proved, with the number of elements: at most `2r` of one sign. |
| the consequence (9), (10) | `exists_cheap_zero_sum`, `not_both_large`, `mult_spec`, `part_bound` | Replaced. If both signs of the mean slopes were large, there would be a short vector `z` as in (9), and `not_both_large` excludes it. `part_bound` is the resulting form of (10). |
| (11): the reduction by zero-sum sublists | `exists_zero_sum_near`, `exists_rounding`, `exists_contraction` | Replaced by the move halfway to the mean. `exists_rounding` rounds the move so that the loss of probability does not grow. |
| (11): the logarithmic gain of one step | `ratio_above`, `PB_descend`, `contract` | Replaced. For trials with success probabilities in `(0, 1)`, `ratio_above` bounds the ratio of neighbouring probabilities from below, and `PB_descend` multiplies such ratios for steps that stay above the mean. `contract` gives the gain `energy/4` in the logarithm for a move halfway to the mean, up to a constant and the error of the move. |
| (11): the comparison with the maximum and the entropy | `sum_exp_abs_le`, `exp_energy_le`, `sum_energy_le` | Replaced by the exponential moment of the energy. |
| the random record | `part`, `sum_part`, `sum_part_mem` | Replaced by the expansion of the product. |
| (12), the revealed coordinates | `abs_dev_outside` | Replaced. A group outside `H` has variance below `64` or is far from its mean, and its distance is at most `17` times its energy plus `64`. |
| the event `E` and good records | `edge`, `cut_le_exp`, `grouped_bound` | Replaced. The error at the edge of a group enters with the factor `exp (v/512)`, which the cutoff compensates. |
| (13) | `slope_approx`, `slope_sq_le`, `abs_slope_le` | Replaced by estimates of the same kind for the slope of the log weight including the cutoff in Lean: for groups with variance `v ≥ 64` and success probabilities in `(0, 1)`, for every count, with explicit constants and the energy in place of `y²/l`. This slope is `0` for counts at distance more than `v/8` from the mean. |
| (14) | `PB_shift`, `cut_shift` | Replaced by the same kind of inequality in a smaller range: for groups with variance `v ≥ 64` and success probabilities in `(0, 1)`, counts at distance at most `v/8` from the mean and translations with `\|z\| ≤ v/16`. The constant is `12` before the cutoff and `13` with it. |
| the translation argument | `part_shift`, `sum_translate_le`, `no_favoured_translation` | Replaced by an abstract form, `no_favoured_translation`. Its condition on the edges depends on the weighted length of `z`. |
| (8) | `grouped_bound` | Replaced by the case in which the total `m` equals its mean, with the constant `2^33`, for at most `2r` groups, at most two of them with the same weight, and any success probabilities in `(0, 1)`. The text allows `\|m - E S\| ≤ r`. In Lean `bernoulli_open` treats the other totals, for the mean over `J`. |

## Section 6: general summands

| Step | Lean | Status |
|---|---|---|
| (15), the induction over the list | `exists_tilt`, `tilt_trialWeight`, `bernoulli_open` | Replaced by the exponential change of the probabilities for strictly interior totals and probabilities in `(0, 1)`, with endpoint totals handled directly. Its effect on the mean over `J` is at most `\|m - E S\|`, because all probabilities move in the same direction. |
| from fair coins to any probabilities by two samples | `bernoulli_at_mean`, `bernoulli_bound` | Replaced. The groups may have unequal probabilities from the start, and the probabilities `0` and `1` follow by continuity. |
| the mixture of laws with at most two values | `mixture`, `pair_spec` | Proved for laws on `{0, …, r}`, by an explicit formula for the weights in place of the recursion. |
| the mixture of the conditional laws | `levelSum_two_point`, `law_bound` | Proved. |
| the exponential change for other totals, and the extreme totals | `bernoulli_open` | Proved for weighted trials with success probabilities in `(0, 1)`, before the mixture is formed. |
| integer-valued random variables | `integral_comp_eq_sum`, `conditional_mean_bound`, `conditioning_bound` | Proved. |

## Section 7: allocation and sharpness

| Step | Lean | Status |
|---|---|---|
| the derivative of the mean occupancy is a variance | `mean_mono`, `BindingSystem.predictedBound_mono` | Replaced. Lean proves that the mean is nondecreasing, by a double sum. The term `x` of the mass balance makes its left side strictly increasing. |
| the unique solution `x` | `BindingSystem.existsUnique_root`, `equilibrium_well_posed` | Proved. |
| the condition on the total has positive probability | `BindingSystem.independentLaw_event_pos` | Proved, by the outcome with all hubs free. |
| the approximation of `X` by a sum of trials | `sum_trials`, `BindingSystem.split_trials_bound`, `BindingSystem.tendsto_split` | Proved. |
| the bound for a union of partner types | `BindingSystem.abs_sum_boundMean_le` | Proved. |
| half the absolute sum is at most `C r²` | `BindingSystem.freeMean_add_sum`, `BindingSystem.misplaced_le` | Proved. |
| the error is below `M` | `misplaced_lt` | Proved. |
| a positive law is realized by binding coefficients | `LawData.system`, `LawData.occ_system`, `LawData.root_system` | Proved. |
| continuity of the means at laws with zeros | `LawData.worst_ge`, `spikes_ge` | Replaced by a lower bound for `W(M, r)` from positive laws, which compares the mean for one type with its value in one dominating outcome. |
| the family for `r ≥ 2` | `spikes`, `worst_ge_of_prob` | Proved. Lean puts the weight `ε` on each intermediate value in place of the binomial law, and takes `x = ε`. |
| `n i + (n+1) j = n²` forces `j = 0` | `square_split` | Proved. |
| `W(M, r) ≥ n²` | `worst_ge_square` | Proved. |
| the family for `r = 1` | `worst_ge_sixth` | Proved. Lean raises the free count in place of the parameter of the last copy, to `x = 1/2 + (M - 1) ε`. |
| at least `min(M, r²)/4` for `r ≥ 2` | `worst_ge` | Replaced. Lean proves `min(M, r²)/6` for all `r ≥ 1`, which is the bound of the theorem. |
| the criterion for sequences | `universal_quadratic_valency_law` | Proved. |
