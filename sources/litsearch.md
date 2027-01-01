# Prior work

What earlier work gives, and where the search looked. Some of the works below were compared from their
abstracts only, as noted. No theorem of any of them is assumed in the Lean.

## The question in other terms

- **Probability.** Let `X` be Poisson with mean `x`, and let the `Y_i` be independent with values in
  `{0, …, d_i}`, where `d_i ≤ r`. Let the mean of the total be the integer `M`. The question compares the
  means of block sums given that the total is `M` with their unconditional means. Terms searched:
  conditional limit theorem, equivalence of ensembles, local limit theorem, conditional Poisson sampling.
- **Queueing networks and statistical mechanics.** The exact allocation is a canonical mean, and mass
  action is the grand canonical mean with the same total. Terms searched: fixed population mean method,
  closed product-form network, zero-range process, finite-size correction.

## The closest published work

*Stochastic self-assembly of incommensurate clusters*, by D'Orsogna, Lakatos and Chou (arXiv:1111.4612, full
text read). For one homogeneous nucleation model with maximum cluster size `N`, in the limit of strong
binding, "the mean-field result ... is asymptotically accurate only in the limit M >> N^2". So the quadratic
scale is known in a related model. The paper has no error of the total allocation, no upper bound for all
partner types, copy numbers and polynomials, and no two-sided bound for all `M` and `r`.

## Other works that were compared

| Work | What it gives |
|---|---|
| Zhao, Berenji, Chou and D'Orsogna, *Combinatoric and mean-field analysis of heterogeneous self-assembly* (https://csun.edu/~dorsogna/mwebsite/papers/hetero_TC16.pdf) | One partner type with a maximum number of bound particles. The error is a mean square over cluster sizes and is evaluated numerically. |
| D'Orsogna, Lei and Chou, *First assembly times and equilibration in stochastic coagulation-fragmentation*, 2015 (https://csun.edu/~dorsogna/mwebsite/papers/coagfrag_TC15.pdf) | A qualitative remark that the effect of a finite mass vanishes for a fixed cluster size as `M → ∞`. |
| Cancrini and Martinelli, *Comparison of finite volume canonical and grand canonical Gibbs measures under a mixing condition* (mp_arc 99-172) | A bound for the difference of the two means, with constants that need a condition on single spins. Sparse laws on `{0, …, r}` do not meet it. |
| Kwon, Lee and Menz, *Equivalence of the grand canonical ensemble and the canonical ensemble on 1d-lattice systems* (arXiv:1910.07702) | A bound for unbounded real spins with a perturbed quadratic potential. |
| Grosskinsky, *Equivalence of ensembles for two-species zero-range invariant measures* (arXiv:math-ph/0608029) | A limit at fixed density for identical sites. |
| Ruetz and Schnass, *Bounds for matrices of inclusion probabilities in rejective sampling* (arXiv:2212.09391) | Bounds for the ratio of each conditional probability to the unconditional one, for unit jumps only. |
| Whitt, *Open and closed models for networks of queues* (doi:10.1002/j.1538-7305.1984.tb00084.x, abstract only) | The same matching of means for closed queueing networks, with limit theorems under conditions. |
| Zabell, *Rates of convergence for conditional expectations* (doi:10.1214/aop/1176994622, start of the abstract only) | Independent variables with one fixed law. |
| Quine, *Remainder term estimates in a conditional central limit theorem for integer-valued random variables* (Journal of the Australian Mathematical Society) | A normal approximation for identically distributed variables given their sum. |
| Hughes, *Sharp multi-partner equilibrium misallocation envelope for a shared hub protein* (not public yet; AI systems checked the written proof, no human mathematician has refereed it) | The same number of misplaced hubs, for partners with one site per copy. It is always below the sharp constant `0.3044...`, for all copy numbers and affinities. So it bounds `W(M,1)` for all `M ≥ 1`. |
| Hughes, *Mass action misallocates at most 0.3045 shared protein molecules exactly up to twofold cooperativity* (not public yet; AI systems checked the written proof, no human mathematician has refereed it) | The sharp bound `0.3044...` for the same number of misplaced hubs, for partners with at most two sites and cooperativity at most 2 and all copy numbers. Partners with one site are included, so it bounds `W(M,1)` for all `M ≥ 1`. |
| Song, Hong and Kim, *Universally valid reduction of multiscale stochastic biochemical systems using simple non-elementary propensities*, 2021 (PMC8562860) | Bounds from both sides for the difference between the deterministic and the exact mean in one reaction `A + B = C`. This gives a constant upper bound for one partner type with one site. |
| Zangi, *Binding reactions at finite systems* (doi:10.1039/D1CP05984J, abstract only) | Averages of the binding of `A` and `B` in finite systems. |
| Yan, Walker and Maslov, *Fluctuations in mass-action equilibrium of protein binding networks* (arXiv:0803.1471) | The strength of the noise in networks of dimers. |
| Fricker and Tibi, *Equivalence of ensembles for large vehicle-sharing models* (arXiv:1507.07792) | A limit theorem for a conditioned product law with bounded and with Poisson coordinates, for bounded capacities. It has no error bound in terms of the capacity. |
| Eisenbrand and Weismantel, *Proximity results and faster algorithms for Integer Programming using the Steinitz Lemma* (arXiv:1707.00481) | A bound for the distance between an optimal integer solution and an optimal fractional one. It concerns one optimum and not a mean. |
| Anderson, Craciun and Kurtz, *Product-form stationary distributions for deficiency zero chemical reaction networks* (arXiv:0803.3042) | The product form of the equilibrium law. It has no bound for the distance to mass action. |
| Bellout, Li, Bottino and Piatkov, *A Generalization of the Ternary Binding Model to Membrane-Confined Systems With Finite Copy Number* (doi:10.1002/psp4.70323, abstract only) | A stochastic model of one ternary complex. |

## Where the searches looked

There were two searches on 2026-12-30. Both used arXiv, zbMATH, DataCite, CORE, OEIS and general web
search. The second also used Google Scholar, Stack Exchange and Europe PMC, and it looked for the question in
the terms of integer programming and of the equivalence of ensembles. They found no work that proves or
refutes a bound of the order `min(M, r²)` for all `M` and `r`, from above and below, for the worst number of
misplaced hubs over all partner types, copy numbers and positive binding polynomials. The case `r = 1` of the
upper bound is in the two works of Hughes above.

OpenAlex and DBLP could not be searched. Semantic Scholar answered only one request, so works that cite
arXiv:1111.4612 were looked for by web search only. Printed monographs on large deviations, sampling theory
and queueing were not searched.
