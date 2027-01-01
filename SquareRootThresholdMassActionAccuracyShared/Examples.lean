/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Model
public import Mathlib.Tactic.FinCases

/-!
# The example systems

The systems `demo` and `duo` and the fair coin that the tests in `Sanity.lean` use, with facts about their
binding polynomials and index sets.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared.Sanity

open SquareRootThresholdMassActionAccuracyShared
open MeasureTheory Polynomial
open scoped BigOperators

theorem linear_coeff (l : ℕ) : (1 + C 2 * X : ℝ[X]).coeff l = if l = 0 then 1 else if l = 1 then 2
    else 0 := by
  rw [coeff_add, coeff_C_mul, coeff_one, coeff_X]
  rcases l with _ | _ | l <;> simp

theorem linear_natDegree : (1 + C 2 * X : ℝ[X]).natDegree = 1 := by
  rw [add_comm, ← C_1]
  exact natDegree_linear two_ne_zero

theorem quadratic_coeff (l : ℕ) : (1 + X + X ^ 2 : ℝ[X]).coeff l = if l ≤ 2 then 1 else 0 := by
  rw [coeff_add, coeff_add, coeff_one, coeff_X, coeff_X_pow]
  rcases l with _ | _ | _ | l <;> simp

theorem quadratic_natDegree : (1 + X + X ^ 2 : ℝ[X]).natDegree = 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun l hl => ?_) ?_
  · rw [quadratic_coeff, ite_eq_right (by omega)]
  · rw [quadratic_coeff, ite_eq_left le_rfl]
    exact one_ne_zero

/-- One partner copy with binding polynomial `1 + 2 z`. It binds at most one hub. -/
def demo : BindingSystem 1 where
  types := 1
  copies := fun _ => 1
  poly := fun _ => 1 + C 2 * X
  one_le_types := le_rfl
  one_le_copies := fun _ => le_rfl
  one_le_natDegree := fun _ => linear_natDegree.ge
  natDegree_le := fun _ => linear_natDegree.le
  coeff_zero := fun _ => by rw [linear_coeff, ite_eq_left rfl]
  coeff_pos := fun _ l hl => by
    rw [linear_natDegree] at hl
    rw [linear_coeff]
    split_ifs
    · exact one_pos
    · exact two_pos
    · omega

/-- Two copies of a partner with binding polynomial `1 + 2 z`, and one copy of a partner with binding
polynomial `1 + z + z²`, which binds up to two hubs. -/
def duo : BindingSystem 2 where
  types := 2
  copies := ![2, 1]
  poly := ![1 + C 2 * X, 1 + X + X ^ 2]
  one_le_types := one_le_two
  one_le_copies := fun j => by fin_cases j <;> simp
  one_le_natDegree := fun j => by
    fin_cases j
    · exact linear_natDegree.ge
    · exact one_le_two.trans quadratic_natDegree.ge
  natDegree_le := fun j => by
    fin_cases j
    · exact linear_natDegree.le.trans one_le_two
    · exact quadratic_natDegree.le
  coeff_zero := fun j => by
    fin_cases j
    · exact (linear_coeff 0).trans (ite_eq_left rfl)
    · exact (quadratic_coeff 0).trans (ite_eq_left (Nat.zero_le _))
  coeff_pos := fun j l => by
    fin_cases j
    · intro hl
      exact demo.coeff_pos (0 : Fin 1) l hl
    · intro hl
      change l ≤ (1 + X + X ^ 2 : ℝ[X]).natDegree at hl
      change 0 < (1 + X + X ^ 2 : ℝ[X]).coeff l
      rw [quadratic_natDegree] at hl
      rw [quadratic_coeff, ite_eq_left hl]
      exact one_pos

theorem demo_eval (x : ℝ) (j : Fin demo.types) : (demo.poly j).eval x = 1 + 2 * x := by
  change (1 + C 2 * X : ℝ[X]).eval x = _
  simp

theorem demo_index (i : Σ j : Fin demo.types, Fin (demo.copies j)) :
    i = ⟨(0 : Fin 1), (0 : Fin 1)⟩ := by
  obtain ⟨j, t⟩ := i
  change Fin 1 at j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change Fin 1 at t
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rfl

/-- `X = a` and `Y = b` in `demo`. -/
def demoOutcome (a b : ℕ) : demo.Outcome := (a, fun _ => b)

theorem demo_outcome (ω : demo.Outcome) :
    ω = demoOutcome ω.1 (ω.2 ⟨(0 : Fin 1), (0 : Fin 1)⟩) := by
  refine Prod.ext rfl (funext fun i => ?_)
  rw [demo_index i]
  rfl

theorem demo_prod (f : (Σ j : Fin demo.types, Fin (demo.copies j)) → ENNReal) :
    ∏ i, f i = f ⟨(0 : Fin 1), (0 : Fin 1)⟩ := by
  refine Finset.prod_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi => ?_
  exact absurd (demo_index i) hi

/-- A fair coin with the values `0` and `1`. -/
def coin : Measure ℤ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

theorem isProbabilityMeasure_coin : IsProbabilityMeasure coin := by
  constructor
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end SquareRootThresholdMassActionAccuracyShared.Sanity

end
