# Formalization Status (`SquareRootThresholdMassActionAccuracyShared`)

**Remaining barriers: 0 of 4 compared theorems. External hypotheses: 0.**

All 4 compared theorems declared in `Challenge.lean`, exported in `Solution.lean` and listed in
`comparator.json` are proved in the library, with no `sorry` and no `native_decide`.

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Status of the 4 compared theorems

`SquareRootThresholdMassActionAccuracyShared/Verify.lean` prints the axioms of the 4 compared theorems
and of the other declarations listed in it. Each of them depends on no axioms other than `propext`,
`Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Proof module |
|---|---|---|---|
| 1 | `universal_quadratic_valency_law` | proved | `Main` |
| 2 | `conditioning_bound` | proved | `Main` |
| 3 | `equilibrium_well_posed` | proved | `Model` |
| 4 | `misplaced_lt` | proved | `Model` |

## Antecedents

Four earlier lines of work are closest to the results and proof here; none of them is a Lean hypothesis. Two
works of Tyler B. Hughes, not public yet, whose written proofs were checked by AI systems and not refereed,
define the number of misplaced hubs as here and bound it by the sharp constant `0.3044…`: *Sharp
multi-partner equilibrium misallocation envelope for a shared hub protein* for partners with one site per
copy, and *Mass action misallocates at most 0.3045 shared protein molecules exactly up to twofold
cooperativity* for mixtures of partners with at most two sites and cooperativity at most 2. Each of them
bounds `W(M, 1)` for all `M ≥ 1`. M. R. D'Orsogna, G. Lakatos, and T. Chou (arXiv:1111.4612) give the related
quadratic scale in one homogeneous nucleation model with maximum cluster size `N` in the limit of strong
binding (`M ≫ N²`). Yun Min Song, Hyukpyo Hong, and Jae Kyoung Kim (doi:10.1371/journal.pcbi.1008952,
Methods, Eq. 16) give a single-reaction bound that yields a constant upper bound for one partner type with
one site. Ce Jin (arXiv:2307.09454, Lemma 3.2), tracing it to the proximity bounds of Friedrich Eisenbrand
and Robert Weismantel (arXiv:1707.00481) and of Adam Polak, Lars Rohwedder, and Karol Węgrzycki
(doi:10.4230/LIPIcs.ICALP.2021.106), gives the cancellation precedent for multisets without a common nonempty
subset sum; `ZeroSum.lean` proves its own version for lists with any total.

## What is not formalized

Every step of the first written proof (`sources/proof.md`) that a claim needs is proved in Lean or replaced
by another argument. `sources/lean-proof.md` lists the replaced steps. The Fourier estimates of the first
written proof (`sources/proof.md`) are replaced, so the bounds for local probabilities in its Section 2 have
no Lean counterpart. The paper's own proof follows the route of the Lean proof and has no Fourier estimates.

The model is a definition: the law of the exact equilibrium is taken as given, and it is not derived from a
master equation. The theorems do not give the best constant `C`. Neither the first written proof nor the
paper claims either.
