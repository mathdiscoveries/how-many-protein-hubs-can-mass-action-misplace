/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions

The systems, the mass-action prediction, the exact equilibrium and the worst number of misplaced hubs.
The definitions are identical to those in `Challenge.lean`.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open Filter MeasureTheory Polynomial Topology
open scoped BigOperators

/-! ## Systems -/

/-- A list of partner types that compete for the hubs of a closed cell. There are `types ≥ 1` partner
types. Type `j` has `copies j ≥ 1` copies, and one copy has the binding polynomial
`poly j = a_0 + a_1 z + ⋯ + a_d z ^ d`. Its degree `d` is the number of hubs that one copy can bind, and
`1 ≤ d ≤ r`. The constant term is `1`, and all coefficients `a_0, …, a_d` are positive. The number of
hubs is not part of the system: it is the argument `M` of the definitions below. -/
structure BindingSystem (r : ℕ) where
  /-- The number `k` of partner types. -/
  types : ℕ
  /-- The number `N_j` of copies of type `j`. -/
  copies : Fin types → ℕ
  /-- The binding polynomial `Q_j` of one copy of type `j`. -/
  poly : Fin types → ℝ[X]
  one_le_types : 1 ≤ types
  one_le_copies : ∀ j, 1 ≤ copies j
  one_le_natDegree : ∀ j, 1 ≤ (poly j).natDegree
  natDegree_le : ∀ j, (poly j).natDegree ≤ r
  coeff_zero : ∀ j, (poly j).coeff 0 = 1
  coeff_pos : ∀ j, ∀ l ≤ (poly j).natDegree, 0 < (poly j).coeff l

namespace BindingSystem

variable {r : ℕ}

/-! ## Mass action -/

/-- `b_j = N_j x Q_j'(x) / Q_j(x)`, the number of hubs on type `j` that mass action predicts when the
free hub count is `x`. -/
def predictedBound (s : BindingSystem r) (x : ℝ) (j : Fin s.types) : ℝ :=
  s.copies j * x * (derivative (s.poly j)).eval x / (s.poly j).eval x

/-- `x` is a positive solution of the mass balance equation `x + b_1 + ⋯ + b_k = M`. -/
def IsMassActionRoot (s : BindingSystem r) (M : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ x + ∑ j, s.predictedBound x j = M

/-- The free hub count that mass action predicts for `M` hubs: the positive solution of the mass
balance equation. The theorem `equilibrium_well_posed` says that there is exactly one for `M ≥ 1`. -/
def root (s : BindingSystem r) (M : ℕ) : ℝ :=
  Classical.epsilon (s.IsMassActionRoot M)

/-! ## The exact equilibrium -/

/-- An outcome `(X, Y)`: the number `X` of free hubs, and the number `Y_{jt}` of hubs on copy `t` of
type `j`, for every type `j` and every copy `t`. -/
abbrev Outcome (s : BindingSystem r) : Type :=
  ℕ × ((Σ j : Fin s.types, Fin (s.copies j)) → ℕ)

/-- The law of the number of hubs on one copy of type `j` when the free hub count is `x`: the value `l`
has probability `a_l x ^ l / Q_j(x)` for `l = 0, …, d`, where `d` is the degree of `Q_j`. -/
def occupancyLaw (s : BindingSystem r) (x : ℝ) (j : Fin s.types) : Measure ℕ :=
  ∑ l ∈ Finset.range ((s.poly j).natDegree + 1),
    ENNReal.ofReal ((s.poly j).coeff l * x ^ l / (s.poly j).eval x) • Measure.dirac l

/-- The joint law of independent variables `X` and `Y_{jt}`, where `X` is Poisson with mean `x` and
`Y_{jt}` has the law `occupancyLaw x j`. It is a product measure. -/
def independentLaw (s : BindingSystem r) (x : ℝ) : Measure s.Outcome :=
  (ProbabilityTheory.poissonMeasure x.toNNReal).prod
    (Measure.pi fun i : Σ j : Fin s.types, Fin (s.copies j) => s.occupancyLaw x i.1)

/-- The number `∑ₜ Y_{jt}` of hubs on all copies of type `j`. -/
def boundCount (s : BindingSystem r) (j : Fin s.types) (ω : s.Outcome) : ℕ :=
  ∑ t : Fin (s.copies j), ω.2 ⟨j, t⟩

/-- The number `X + ∑_{j,t} Y_{jt}` of all hubs. -/
def totalCount (s : BindingSystem r) (ω : s.Outcome) : ℕ :=
  ω.1 + ∑ j, s.boundCount j ω

/-- The exact equilibrium with `M` hubs: the law of the independent variables at the mass-action free
count, conditioned on the event that the number of all hubs is `M`. -/
def equilibrium (s : BindingSystem r) (M : ℕ) : Measure s.Outcome :=
  ProbabilityTheory.cond (s.independentLaw (s.root M)) {ω | s.totalCount ω = M}

/-- `E H`, the exact mean number of free hubs. -/
def freeMean (s : BindingSystem r) (M : ℕ) : ℝ :=
  ∫ ω, (ω.1 : ℝ) ∂s.equilibrium M

/-- `E C_j`, the exact mean number of hubs bound to type `j`. -/
def boundMean (s : BindingSystem r) (M : ℕ) (j : Fin s.types) : ℝ :=
  ∫ ω, (s.boundCount j ω : ℝ) ∂s.equilibrium M

/-- The number of hubs that mass action misplaces, `(|E H - x| + ∑ |E C_j - b_j|) / 2`, where `x` is the
mass-action free count for `M` hubs. -/
def misplaced (s : BindingSystem r) (M : ℕ) : ℝ :=
  (|s.freeMean M - s.root M| +
    ∑ j, |s.boundMean M j - s.predictedBound (s.root M) j|) / 2

end BindingSystem

/-- `W(M, r)`, the supremum of the number of misplaced hubs over all systems with `M` hubs and at most
`r` sites on each partner copy. For `M ≥ 1` and `r ≥ 1` systems exist, and by `misplaced_lt` the
supremum is over a set that is bounded above by `M`. -/
def worstMisplaced (M r : ℕ) : ℝ :=
  ⨆ s : BindingSystem r, s.misplaced M

end SquareRootThresholdMassActionAccuracyShared

end
