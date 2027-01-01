# How many protein hubs can mass action misplace?

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Partner proteins of several types compete for the $M$ copies of a hub protein in a closed cell, and each
partner copy has at most $r$ binding sites. Each hub is free or held by exactly one partner copy. The law of mass action predicts how many hubs are free and how
many are bound to each type. The exact mean numbers in equilibrium can be different. This package proves how
large the difference can be. In the worst case the number of misplaced hubs is of the order of the smaller
of $M$ and $r^2$. So the worst misplaced fraction tends to $0$ exactly when $r$ grows more slowly than
$\sqrt M$.

More exactly, a system has $k \ge 1$ partner types. Type $j$ has $N_j \ge 1$ copies, and each copy has a
binding polynomial $Q_j(z) = 1 + a_{j1} z + \dots + a_{jd} z^d$ with positive coefficients and degree
$1 \le d \le r$.

- **Mass action.** Let $x > 0$ be the solution of $x + \sum_j b_j = M$ with $b_j = N_j\, x\, Q_j'(x)/Q_j(x)$.
- **The exact equilibrium.** Let $X$ be a Poisson variable with mean $x$. Let each copy of type $j$ hold $s$
  hubs with probability $a_{js} x^s/Q_j(x)$, independently of $X$ and of the other copies. The exact numbers
  $H$ of free hubs and $C_j$ of hubs on type $j$ have the law of these variables, given that the total is $M$.
- **The misplaced hubs** are $\frac12\big(|E H - x| + \sum_j |E C_j - b_j|\big)$. Let $W(M, r)$ be the
  supremum of this number over all systems.

## Compared theorems

Lean proves all **4 of 4** compared theorems, with no cited result as a hypothesis. They are stated in
`Challenge.lean`, exported in `Solution.lean` and listed in `comparator.json`. The proofs contain no
`sorry` and no `native_decide`, and they use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. The namespace is `SquareRootThresholdMassActionAccuracyShared`.

1. `universal_quadratic_valency_law`:
   - There is one constant $C \ge 1$ with $\frac16\min(M, r^2) \le W(M, r) \le \min(M, C r^2)$ for all
     $M, r \ge 1$.
   - For $M \ge 1$ and $r \ge 2$ also $W(M, r) \ge \min(\lfloor\sqrt M\rfloor, r - 1)^2$.
   - $W(n^2, r) = n^2$ for all $n \ge 1$ and $r \ge n + 1$.
   - For every sequence of integers $r_M \ge 1$: $W(M, r_M)/M \to 0$ if and only if $r_M/\sqrt M \to 0$.
2. `conditioning_bound`: one constant $C \ge 1$ serves for $W(M, r) \le \min(M, C r^2)$, for all
   $M, r \ge 1$, and for the following bound. Let $r \ge 1$, let $Z_i$, $i \in I$, be finitely many independent integer-valued variables, each with
   values in an interval of length at most $r$, and let $S$ be their sum. If $m$ is an integer with $P(S = m) > 0$, then for every
   $J \subseteq I$

   $$\Big|E\Big[\sum_{i \in J} Z_i \,\Big|\, S = m\Big] - \sum_{i \in J} E Z_i\Big| \le |m - E S| + C r^2 .$$

3. `equilibrium_well_posed`: for $M \ge 1$ the mass-action equation has exactly one positive solution, the
   condition on the total has positive probability, and the exact equilibrium is a probability law.
4. `misplaced_lt`: for $M \ge 1$ every single system misplaces fewer than $M$ hubs. So the value
   $W(n^2, r) = n^2$ is a supremum that no system attains.

The Lean proof has $C = 2^{33}$. This constant is not optimized. The bounds are for the worst system: a
particular system with large $r$ can still be described well by mass action.

## The proof in short

- **Weighted trials.** Every law on $\{0, \dots, r\}$ is a mixture of laws with at most two values and the same mean.
  For an interior feasible total $m$ with success probabilities in $(0, 1)$, an exponential change of
  probabilities moves the mean to $m$. At either endpoint the total fixes every positive-weight contribution,
  and deterministic trials with probability $0$ or $1$ follow by continuity. So it is enough to treat
  weighted Bernoulli trials whose mean total is $m$.
- **Groups.** The trials are grouped by weight and by membership in $J$. Given the total, the counts of
  successes in the groups lie on a slice. Moving a point of the slice halfway to the mean shows that the
  means of $y^2/(v + |y|)$ add up to $O(r)$ over the groups, where $y$ is the signed deviation of the count of a
  group from its mean and $v$ is the variance of the count.
- **Translations.** If the mean slopes were large with both signs, a short translation preserving the
  total would give more weight than the entire slice carries, even after allowing for losses near the edges.
  Short translations come from sublists with sum zero and short closed walks in $\mathbb Z/N$.
- **Allocation.** The free count is a limit of sums of trials, so the bound applies to the hubs.
- **Lower bound.** With $n$ copies of valency $n$ and $n$ copies of valency $n + 1$, almost all weight of the
  exact equilibrium can sit on the outcome in which the first type holds $n^2$ hubs, while mass action puts
  almost none there.

The upper bound takes another route than the first written proof, `sources/proof.md`, which uses Fourier
analysis. The proof printed in the paper follows the route of the Lean proof and uses no Fourier analysis.
`sources/lean-proof.md` goes through the first written proof step by step. For each step it names the Lean
theorem that proves it or the one that replaces it.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements with placeholder proofs, the
  export of the proofs, and the comparator configuration.
- `SquareRootThresholdMassActionAccuracyShared/Defs.lean`: the definitions, identical to those in
  `Challenge.lean`.
- `Model.lean` (in the same folder, like all files below): `equilibrium_well_posed` and `misplaced_lt`.
- `PoissonBinomial.lean`, `Slope.lean`, `Contract.lean`: the number of successes in independent trials.
- `ZeroSum.lean`, `ShortCycle.lean`, `ShortZero.lean`: lists of integers with sum zero, and short closed
  walks.
- `Rounding.lean`, `Energy.lean`: the move halfway to the mean, and the means of $y^2/(v + |y|)$ on a slice.
- `Pressure.lean`, `Grouped.lean`, `GroupedBound.lean`: the translation argument, and the bound for groups.
- `Bernoulli.lean`, `Laws.lean`, `Conditioning.lean`: the bound for weighted trials, for laws on
  $\{0, \dots, r\}$ and for random variables.
- `Allocation.lean`: the upper bound for the misplaced hubs.
- `Lower.lean`, `Families.lean`: the lower bounds.
- `Main.lean`: `universal_quadratic_valency_law` and `conditioning_bound`.
- `Sanity.lean`, `Examples.lean`: tests of the definitions, and examples that meet the hypotheses of the
  compared theorems.
- `Verify.lean`: prints the axioms of the 4 compared theorems and of the other declarations listed in it.

## Prior Work and Antecedents

The question is self-posed. The search log is `sources/litsearch.md`. No theorem of the works below is
assumed in the Lean.

Two earlier works of ours already treat the case $r = 1$. Neither is public yet. AI systems checked their
written proofs, and no human mathematician has refereed them. The number of misplaced hubs is defined in
them as here.

- Tyler B. Hughes, *Sharp multi-partner equilibrium misallocation envelope for a shared hub protein* (not
  public yet). For partners with one site per copy the number of misplaced hubs is always below the sharp
  constant $c^* = \sup_{x > 0} x\,(1 - I_1(2x)/I_0(2x)) = 0.3044\ldots$, where $I_0$ and $I_1$ are modified
  Bessel functions. So $W(M, 1) \le c^*$ for all $M \ge 1$.
- Tyler B. Hughes, *Mass action misallocates at most 0.3045 shared protein molecules exactly up to twofold
  cooperativity* (not public yet). The same sharp bound holds for all mixtures of partners with at most two
  sites and cooperativity at most $2$, and it fails for every cooperativity above $2$. Partners with one site
  are included.

The upper bound in `universal_quadratic_valency_law` extends the existence of a constant bound from $r = 1$ to
the bound $\min(M, C r^2)$ for every $r \ge 1$. It is proved by another argument, and its constant is larger
and not optimized. Neither this Lean package nor the companion paper uses or proves the bound by $c^*$.

The quadratic scale has a precedent. The following paper states for one homogeneous nucleation model with
maximum cluster size $N$, in the limit of strong binding, that mass action is asymptotically accurate only in
the limit $M \gg N^2$. For arbitrary $r$ we found no earlier published upper bound that is uniform over all
mixtures of partner types in the searches we logged. This sentence does not concern the case $r = 1$, which
the two works above and, for one partner type, the paper of Song, Hong, and Kim below treat. Proved here are
an upper bound that holds for all mixtures of partner types, all copy numbers and all binding polynomials
with positive coefficients, and a lower bound of the same order for the worst system.

- M. R. D'Orsogna, G. Lakatos, and T. Chou, *Stochastic self-assembly of incommensurate clusters*, The
  Journal of Chemical Physics 136 (2012), [arXiv:1111.4612](https://arxiv.org/abs/1111.4612).

For one partner type with one site, a constant upper bound for the number of misplaced hubs also follows from
the bounds for one reversible reaction in the paper of Song, Hong, and Kim listed below.

One step of the proof is known in integer programming. Two multisets of integers from $1$ to $N$ with no
common nonempty subset sum, whose sums differ by less than $N$, have together at most $2N$ elements. This is
Lemma 3.2 of Ce Jin ([arXiv:2307.09454](https://arxiv.org/abs/2307.09454), listed below), which traces it to
the proximity bounds of Friedrich Eisenbrand and Robert Weismantel and of Adam Polak, Lars Rohwedder, and
Karol Węgrzycki. `ZeroSum.lean` proves a version of it for lists with any total and does not assume the lemma.

- Alexander Gnedin, *Cross Modality of the Extended Binomial Sums*,
  [arXiv:2408.06477](https://arxiv.org/abs/2408.06477). Theorem 2 gives a mean–mode rule (generalizing Darroch's rule) that yields the ratio inequalities `tiltMean_le` and `le_tiltMean` in `PoissonBinomial.lean` when applied to the two adjacent modes of the tilted law; Lean proves both directly from log-concavity and does not assume Theorem 2.
- Ce Jin, *Solving knapsack with small items via l0-proximity*,
  [arXiv:2307.09454](https://arxiv.org/abs/2307.09454).
- Adam Polak, Lars Rohwedder, and Karol Węgrzycki, *Knapsack and Subset Sum with Small Items*, 48th
  International Colloquium on Automata, Languages, and Programming (ICALP 2021), LIPIcs 198 (2021),
  106:1–106:19, [doi:10.4230/LIPIcs.ICALP.2021.106](https://doi.org/10.4230/LIPIcs.ICALP.2021.106).

The following works study related quantities. The works of Whitt, Zabell, Zangi, and Bellout,
Li, Bottino, and Piatkov were compared from their abstracts only; the initial comparison of Quine used the
abstract, and the separate novelty search reports a full-text comparison.

- Maria R. D'Orsogna, Bingyu Zhao, Bijan Berenji, and Tom Chou, *Combinatoric analysis of heterogeneous
  stochastic self-assembly*, The Journal of Chemical Physics 139 (2013), 121918,
  [doi:10.1063/1.4817202](https://doi.org/10.1063/1.4817202). It was read in the authors'
  [manuscript](https://csun.edu/~dorsogna/mwebsite/papers/hetero_TC16.pdf) of March 2013, which has a
  slightly different title.
- Maria R. D'Orsogna, Qi Lei, and Tom Chou, *First assembly times and equilibration in stochastic
  coagulation-fragmentation*, The Journal of Chemical Physics 143 (2015), 014112,
  [doi:10.1063/1.4923002](https://doi.org/10.1063/1.4923002).
- N. Cancrini and F. Martinelli, *Comparison of finite volume canonical and grand canonical Gibbs measures
  under a mixing condition*, [mp_arc 99-172](https://web.ma.utexas.edu/mp_arc/a/99-172).
- Younghak Kwon, Jaehun Lee, and Georg Menz, *Equivalence of the grand canonical ensemble and the canonical
  ensemble on 1d-lattice systems*, [arXiv:1910.07702](https://arxiv.org/abs/1910.07702).
- Stefan Grosskinsky, *Equivalence of ensembles for two-species zero-range invariant measures*,
  [arXiv:math-ph/0608029](https://arxiv.org/abs/math-ph/0608029).
- Simon Ruetz and Karin Schnass, *Bounds for matrices of inclusion probabilities in rejective sampling*,
  [arXiv:2212.09391](https://arxiv.org/abs/2212.09391).
- W. Whitt, *Open and closed models for networks of queues*, AT&T Bell Laboratories Technical Journal 63
  (1984), 1911–1979,
  [doi:10.1002/j.1538-7305.1984.tb00084.x](https://doi.org/10.1002/j.1538-7305.1984.tb00084.x).
- Sandy L. Zabell, *Rates of convergence for conditional expectations*, The Annals of Probability 8 (1980),
  928–941, [doi:10.1214/aop/1176994622](https://doi.org/10.1214/aop/1176994622).
- M. P. Quine, *Remainder term estimates in a conditional central limit theorem for integer-valued random
  variables*, Journal of the Australian Mathematical Society, Series A 39 (1985), 75–85,
  [doi:10.1017/s1446788700022187](https://doi.org/10.1017/s1446788700022187).
- Yun Min Song, Hyukpyo Hong, and Jae Kyoung Kim, *Universally valid reduction of multiscale stochastic
  biochemical systems using simple non-elementary propensities*, PLoS Computational Biology 17 (2021),
  e1008952, [doi:10.1371/journal.pcbi.1008952](https://doi.org/10.1371/journal.pcbi.1008952).
- Ronen Zangi, *Binding reactions at finite systems*, Physical Chemistry Chemical Physics 24 (2022),
  9921–9929, [doi:10.1039/D1CP05984J](https://doi.org/10.1039/D1CP05984J).
- Koon-Kiu Yan, Dylan Walker, and Sergei Maslov, *Fluctuations in Mass-Action Equilibrium of Protein
  Binding Networks*, [arXiv:0803.1471](https://arxiv.org/abs/0803.1471).
- David F. Anderson, Gheorghe Craciun, and Thomas G. Kurtz, *Product-form stationary distributions for
  deficiency zero chemical reaction networks*, [arXiv:0803.3042](https://arxiv.org/abs/0803.3042).
- Christine Fricker and Danielle Tibi, *Equivalence of ensembles for large vehicle-sharing models*,
  [arXiv:1507.07792](https://arxiv.org/abs/1507.07792).
- Eric Cator and Pablo A. Ferrari, *Gibbs conditioning principle for log-concave independent random
  variables*, [arXiv:2512.24910](https://arxiv.org/abs/2512.24910).
- Friedrich Eisenbrand and Robert Weismantel, *Proximity results and faster algorithms for Integer
  Programming using the Steinitz Lemma*, [arXiv:1707.00481](https://arxiv.org/abs/1707.00481).
- Hamid Bellout, Angela Li, Dean Bottino, and Konstantin Piatkov, *A Generalization of the Ternary Binding
  Model to Membrane-Confined Systems With Finite Copy Number*,
  [doi:10.1002/psp4.70323](https://doi.org/10.1002/psp4.70323).

The standard book for the term binding polynomial is the following. It was not opened, and no result is
taken from it.

- Jeffries Wyman and Stanley J. Gill, *Binding and Linkage: Functional Chemistry of Biological
  Macromolecules*, University Science Books, 1990, ISBN 978-0-935702-56-9.

## Verification

```sh
lake build SquareRootThresholdMassActionAccuracyShared Solution
lake env lean SquareRootThresholdMassActionAccuracyShared/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/how-many-protein-hubs-can-mass-action-misplace

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
