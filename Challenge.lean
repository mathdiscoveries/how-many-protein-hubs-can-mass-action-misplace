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
# The square-root threshold for mass action in shared protein allocation

Partner proteins of several types compete for the `M` copies of a hub protein in a closed cell. Each
partner copy has at most `r` binding sites. The file defines the exact equilibrium, the mass-action
prediction and the number of misplaced hubs, and states the results: for `M ≥ 1` and `r ≥ 1` the worst
number of misplaced hubs `W(M, r)` is between `min(M, r²) / 6` and `min(M, C r²)`, and the worst misplaced
fraction tends to `0` exactly when `r` grows more slowly than `√M`.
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

/-! ## The theorems -/

/-- **The square-root threshold for the accuracy of mass action.** `W(M, r)` is the worst number of
misplaced hubs.

* There is one constant `C ≥ 1` with `min(M, r²) / 6 ≤ W(M, r) ≤ min(M, C r²)` for all `M ≥ 1` and
  `r ≥ 1`.
* For `M ≥ 1` and `r ≥ 2` the lower bound can be replaced by `min(⌊√M⌋, r - 1)²`.
* `W(n², r) = n²` for all `n ≥ 1` and `r ≥ n + 1`: with `n²` hubs and up to `n + 1` sites per partner,
  the misplaced fraction can come arbitrarily close to one.
* For every sequence of site bounds `r_M ≥ 1`, the worst misplaced fraction `W(M, r_M) / M` tends to `0`
  as `M → ∞` if and only if `r_M / √M` tends to `0`. -/
theorem universal_quadratic_valency_law :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ M r : ℕ, 1 ≤ M → 1 ≤ r →
      (1 / 6 : ℝ) * min (M : ℝ) ((r : ℝ) ^ 2) ≤ worstMisplaced M r ∧
      worstMisplaced M r ≤ min (M : ℝ) (C * (r : ℝ) ^ 2)) ∧
    (∀ M r : ℕ, 1 ≤ M → 2 ≤ r →
      ((min (Nat.sqrt M) (r - 1) : ℕ) : ℝ) ^ 2 ≤ worstMisplaced M r) ∧
    (∀ n r : ℕ, 1 ≤ n → n + 1 ≤ r → worstMisplaced (n ^ 2) r = (n : ℝ) ^ 2) ∧
    (∀ r : ℕ → ℕ, (∀ M, 1 ≤ M → 1 ≤ r M) →
      (Tendsto (fun M : ℕ => worstMisplaced M (r M) / (M : ℝ)) atTop (𝓝 0) ↔
        Tendsto (fun M : ℕ => (r M : ℝ) / √(M : ℝ)) atTop (𝓝 0))) := by
  sorry

/-- **The conditioning bound.** One constant `C ≥ 1` serves for the upper bound of `W(M, r)` and for
the following bound. Let `Z_i`, for `i` in a finite index set, be independent integer-valued random
variables, where the values of each `Z_i` lie almost surely in an interval `[a_i, a_i + r]` with an
integer `a_i`, and `r ≥ 1`. Let `S` be the sum of all `Z_i`, and let `m` be an integer with
`P(S = m) > 0`. Then for every set `J` of indices, conditioning on `S = m` moves the mean of
`∑_{i ∈ J} Z_i` by at most `|m - E S| + C r²`. The index set may be empty, and `J` may be empty or the
full set. -/
theorem conditioning_bound.{u, v} :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ M r : ℕ, 1 ≤ M → 1 ≤ r → worstMisplaced M r ≤ min (M : ℝ) (C * (r : ℝ) ^ 2)) ∧
      ∀ r : ℕ, 1 ≤ r →
        ∀ (ι : Type u) [Fintype ι] (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
          [IsProbabilityMeasure μ] (Z : ι → Ω → ℤ),
          (∀ i, Measurable (Z i)) → ProbabilityTheory.iIndepFun Z μ →
          (∀ i, ∃ a : ℤ, ∀ᵐ ω ∂μ, a ≤ Z i ω ∧ Z i ω ≤ a + r) →
          ∀ m : ℤ, 0 < μ {ω | ∑ i, Z i ω = m} → ∀ J : Finset ι,
            |∫ ω, ((∑ i ∈ J, Z i ω : ℤ) : ℝ) ∂(ProbabilityTheory.cond μ {ω | ∑ i, Z i ω = m}) -
                ∑ i ∈ J, ∫ ω, (Z i ω : ℝ) ∂μ| ≤
              |(m : ℝ) - ∫ ω, ((∑ i, Z i ω : ℤ) : ℝ) ∂μ| + C * (r : ℝ) ^ 2 := by
  sorry

/-- **The model is well posed.** For `M ≥ 1` hubs the mass balance equation has exactly one positive
solution, namely `s.root M`. At this free count the independent variables have a probability law, the
event that the number of all hubs is `M` has positive probability, and so the exact equilibrium is a
probability law too. -/
theorem equilibrium_well_posed {r : ℕ} (s : BindingSystem r) (M : ℕ) (hM : 1 ≤ M) :
    (∃! x : ℝ, s.IsMassActionRoot M x) ∧ s.IsMassActionRoot M (s.root M) ∧
    IsProbabilityMeasure (s.independentLaw (s.root M)) ∧
    0 < s.independentLaw (s.root M) {ω | s.totalCount ω = M} ∧
    IsProbabilityMeasure (s.equilibrium M) := by
  sorry

/-- **No system misplaces all hubs.** For `M ≥ 1` hubs every single system misplaces fewer than `M`
hubs, so the value `W(n², r) = n²` in `universal_quadratic_valency_law` is a supremum that no system
attains. -/
theorem misplaced_lt {r : ℕ} (s : BindingSystem r) (M : ℕ) (hM : 1 ≤ M) :
    s.misplaced M < M := by
  sorry

end SquareRootThresholdMassActionAccuracyShared

end
