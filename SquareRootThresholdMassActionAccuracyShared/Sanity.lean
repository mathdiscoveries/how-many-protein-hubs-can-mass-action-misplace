/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Examples
public import SquareRootThresholdMassActionAccuracyShared.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Tests of the definitions and witnesses for the hypotheses

For every definition of `Challenge.lean` there is a test that holds and one that fails. For every
hypothesis of a theorem there, also one inside a statement, there is an example that meets it.

The main example is `demo` with one hub: one partner copy with binding polynomial `1 + 2 z`. Mass action
gives `x + 2 x / (1 + 2 x) = 1`, so `x = 1/2` and the predicted bound count is `1/2`. In the exact
equilibrium the hub is free with probability `1/3` and bound with probability `2/3`. So `1/6` of a hub is
misplaced. The second example `duo` has two partner types, with two copies and one copy.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared.Sanity

open SquareRootThresholdMassActionAccuracyShared
open Filter MeasureTheory Polynomial Topology
open scoped BigOperators

/-! ## Systems -/

/-- There is a system with two partner types and at most two sites on each partner copy. -/
theorem bindingSystem_exists : ∃ s : BindingSystem 2, s.types = 2 := ⟨duo, rfl⟩

/-- Every partner copy has at least one site, so no system has the site bound `0`. -/
theorem bindingSystem_zero_empty : ¬ Nonempty (BindingSystem 0) := by
  rintro ⟨s⟩
  have h1 := s.one_le_natDegree ⟨0, s.one_le_types⟩
  have h2 := s.natDegree_le ⟨0, s.one_le_types⟩
  omega

/-- A binding polynomial has no missing term: `1 + z²` is not allowed. -/
theorem bindingSystem_no_gap (r : ℕ) :
    ¬ ∃ s : BindingSystem r, ∃ j, s.poly j = 1 + X ^ 2 := by
  rintro ⟨s, j, h⟩
  have hc : ∀ l, (1 + X ^ 2 : ℝ[X]).coeff l = (if l = 0 then 1 else 0) + if l = 2 then 1 else 0 :=
    fun l => by rw [coeff_add, coeff_one, coeff_X_pow]
  have hd : 2 ≤ (s.poly j).natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [h, hc]
    norm_num
  have h1 := s.coeff_pos j 1 (by omega)
  rw [h, hc] at h1
  norm_num at h1

/-! ## Mass action -/

theorem demo_predictedBound (x : ℝ) (j : Fin demo.types) :
    BindingSystem.predictedBound demo x j = 2 * x / (1 + 2 * x) := by
  rw [BindingSystem.predictedBound, demo_eval]
  change ((1 : ℕ) : ℝ) * x * (derivative (1 + C 2 * X : ℝ[X])).eval x / _ = _
  have h : (derivative (1 + C 2 * X : ℝ[X])).eval x = 2 := by simp
  rw [h, Nat.cast_one, one_mul, mul_comm x]

/-- The two copies of the first type of `duo` together bind `4 x / (1 + 2 x)` hubs. -/
theorem duo_predictedBound_zero : BindingSystem.predictedBound duo 1 (0 : Fin 2) = 4 / 3 := by
  change ((2 : ℕ) : ℝ) * 1 * (derivative (1 + C 2 * X : ℝ[X])).eval 1 /
    (1 + C 2 * X : ℝ[X]).eval 1 = _
  simp
  norm_num

/-- At `x = 1` the copy with polynomial `1 + z + z²` binds `(1 + 2) / 3 = 1` hub. -/
theorem duo_predictedBound_one : BindingSystem.predictedBound duo 1 (1 : Fin 2) = 1 := by
  change ((1 : ℕ) : ℝ) * 1 * (derivative (1 + X + X ^ 2 : ℝ[X])).eval 1 /
    (1 + X + X ^ 2 : ℝ[X]).eval 1 = _
  simp
  norm_num

/-- At `x = 1/2` half a hub is predicted on the partner, not a whole one. -/
theorem demo_predictedBound_ne (j : Fin demo.types) :
    BindingSystem.predictedBound demo (1 / 2) j ≠ 1 := by
  rw [demo_predictedBound]; norm_num

/-- `demo` has one partner type, so a sum over its types has one term. -/
theorem demo_sum (a : ℝ) : ∑ _j : Fin (BindingSystem.types demo), a = a :=
  Fin.sum_univ_one fun _ => a

theorem demo_root_iff (x : ℝ) : BindingSystem.IsMassActionRoot demo 1 x ↔ x = 1 / 2 := by
  have h : demo.IsMassActionRoot 1 x ↔ 0 < x ∧ x + 2 * x / (1 + 2 * x) = 1 := by
    simp only [BindingSystem.IsMassActionRoot, demo_predictedBound, demo_sum, Nat.cast_one]
  rw [h]
  constructor
  · rintro ⟨h0, h1⟩
    have h2 : 1 + 2 * x ≠ 0 := by positivity
    field_simp at h1
    have h3 : (2 * x - 1) * (x + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
  · rintro rfl
    norm_num

/-- `1/2` solves the mass balance equation of `demo` with one hub. -/
theorem demo_isMassActionRoot : BindingSystem.IsMassActionRoot demo 1 (1 / 2) :=
  (demo_root_iff _).2 rfl

/-- The exact mean `1/3` does not solve it. -/
theorem demo_not_isMassActionRoot : ¬ BindingSystem.IsMassActionRoot demo 1 (1 / 3) := by
  rw [demo_root_iff]; norm_num

theorem demo_root : BindingSystem.root demo 1 = 1 / 2 :=
  demo.root_eq le_rfl demo_isMassActionRoot

theorem demo_root_ne : BindingSystem.root demo 1 ≠ 1 / 3 := by
  rw [demo_root]; norm_num

/-! ## The exact equilibrium -/

/-- The partner copy of `demo` holds a hub with probability `2 x / (1 + 2 x) = 1/2` at `x = 1/2`. -/
theorem demo_occupancyLaw_one (j : Fin demo.types) :
    BindingSystem.occupancyLaw demo (1 / 2) j {1} = ENNReal.ofReal (1 / 2) := by
  rw [BindingSystem.occupancyLaw_singleton, demo_eval]
  change ENNReal.ofReal ((1 + C 2 * X : ℝ[X]).coeff 1 * _ / _) = _
  rw [linear_coeff]
  norm_num

theorem demo_occupancyLaw_zero (j : Fin demo.types) :
    BindingSystem.occupancyLaw demo (1 / 2) j {0} = ENNReal.ofReal (1 / 2) := by
  rw [BindingSystem.occupancyLaw_singleton, demo_eval]
  change ENNReal.ofReal ((1 + C 2 * X : ℝ[X]).coeff 0 * _ / _) = _
  rw [linear_coeff]
  norm_num

/-- The copy has one site, so it never holds two hubs. -/
theorem demo_occupancyLaw_two (j : Fin demo.types) :
    BindingSystem.occupancyLaw demo (1 / 2) j {2} = 0 := by
  rw [BindingSystem.occupancyLaw_singleton]
  change ENNReal.ofReal ((1 + C 2 * X : ℝ[X]).coeff 2 * _ / _) = _
  rw [linear_coeff]
  norm_num

theorem demo_occupancyLaw_ne (j : Fin demo.types) :
    BindingSystem.occupancyLaw demo (1 / 2) j {1} ≠ 0 := by
  rw [demo_occupancyLaw_one, Ne, ENNReal.ofReal_eq_zero]
  norm_num

/-- With three free hubs, one hub on the first copy and one on the second copy of the first type, and
two hubs on the copy of the second type, two hubs are bound to the first type. -/
theorem duo_boundCount : BindingSystem.boundCount duo (0 : Fin 2) (3, fun i => i.1.val + 1) = 2 := by
  change ∑ _t : Fin 2, 1 = 2
  rfl

theorem duo_boundCount_ne :
    BindingSystem.boundCount duo (0 : Fin 2) (3, fun i => i.1.val + 1) ≠ 1 := by
  rw [duo_boundCount]; decide

/-- The same outcome has `3 + (1 + 1) + 2 = 7` hubs. -/
theorem duo_totalCount : BindingSystem.totalCount duo (3, fun i => i.1.val + 1) = 7 := by
  change 3 + ∑ j : Fin 2, ∑ _t : Fin (![2, 1] j), (j.val + 1) = 7
  decide

/-- Each copy counts, not only each type. -/
theorem duo_totalCount_ne : BindingSystem.totalCount duo (3, fun i => i.1.val + 1) ≠ 6 := by
  rw [duo_totalCount]; decide

theorem demo_boundCount (j : Fin demo.types) (a b : ℕ) :
    BindingSystem.boundCount demo j (demoOutcome a b) = b :=
  Fin.sum_univ_one fun _ => b

theorem demo_totalCount (a b : ℕ) : BindingSystem.totalCount demo (demoOutcome a b) = a + b := by
  change a + ∑ _j : Fin 1, ∑ _t : Fin 1, b = a + b
  rw [Fin.sum_univ_one, Fin.sum_univ_one]

theorem demoOutcome_ne : (demoOutcome 1 0 : BindingSystem.Outcome demo) ≠ demoOutcome 0 1 := fun h =>
  one_ne_zero (congrArg Prod.fst h)

/-- One hub is free and none is bound, or none is free and one is bound. -/
theorem demo_event : {ω | BindingSystem.totalCount demo ω = 1} =
    (({demoOutcome 1 0, demoOutcome 0 1} : Finset demo.Outcome) : Set demo.Outcome) := by
  ext ω
  rw [demo_outcome ω]
  generalize ω.1 = a
  generalize ω.2 _ = b
  rw [Set.mem_ofPred_eq, demo_totalCount, Finset.coe_insert, Finset.coe_singleton]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · have h1 := demo_totalCount a b
      rw [h, demo_totalCount] at h1
      exact h1.symm
    · have h1 := demo_totalCount a b
      rw [Set.mem_singleton_iff.1 h, demo_totalCount] at h1
      exact h1.symm

/-- The outcome with one free hub has probability `e^(-1/2) (1/2) · (1/2)`. -/
theorem demo_independentLaw_free :
    BindingSystem.independentLaw demo (1 / 2) {demoOutcome 1 0} =
      ENNReal.ofReal (Real.exp (-(1 / 2)) / 4) := by
  rw [demo.independentLaw_singleton (by norm_num), demo_prod,
    ProbabilityTheory.poissonMeasure_singleton, Real.coe_toNNReal _ (by norm_num)]
  refine (congrArg (_ * ·) (demo_occupancyLaw_zero _)).trans ?_
  change ENNReal.ofReal (Real.exp (-(1 / 2)) * (1 / 2) ^ 1 / (Nat.factorial 1 : ℝ)) * _ = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- The outcome with one bound hub has probability `e^(-1/2) · (1/2)`. -/
theorem demo_independentLaw_bound :
    BindingSystem.independentLaw demo (1 / 2) {demoOutcome 0 1} =
      ENNReal.ofReal (Real.exp (-(1 / 2)) / 2) := by
  rw [demo.independentLaw_singleton (by norm_num), demo_prod,
    ProbabilityTheory.poissonMeasure_singleton, Real.coe_toNNReal _ (by norm_num)]
  refine (congrArg (_ * ·) (demo_occupancyLaw_one _)).trans ?_
  change ENNReal.ofReal (Real.exp (-(1 / 2)) * (1 / 2) ^ 0 / (Nat.factorial 0 : ℝ)) * _ = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

theorem demo_independentLaw_ne :
    BindingSystem.independentLaw demo (1 / 2) {demoOutcome 1 0} ≠ 0 := by
  rw [demo_independentLaw_free, Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- Means in the exact equilibrium of `demo` with one hub. The hub is free with probability `1/3` and
bound with probability `2/3`. -/
theorem demo_integral (f : demo.Outcome → ℝ) :
    ∫ ω, f ω ∂(BindingSystem.equilibrium demo 1) =
      1 / 3 * f (demoOutcome 1 0) + 2 / 3 * f (demoOutcome 0 1) := by
  have := demo.isProbabilityMeasure_independentLaw (x := 1 / 2) (by norm_num)
  rw [BindingSystem.equilibrium, demo_root, demo_event, integral_cond_finset,
    Finset.sum_pair demoOutcome_ne, Finset.sum_pair demoOutcome_ne, measureReal_def, measureReal_def,
    demo_independentLaw_free, demo_independentLaw_bound, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have h := Real.exp_pos (-(1 / 2))
  field_simp
  ring

/-- The exact equilibrium gives probability `1/3` to the outcome with one free hub. -/
theorem demo_equilibrium_free :
    (BindingSystem.equilibrium demo 1).real {demoOutcome 1 0} = 1 / 3 := by
  have h := demo_integral (Set.indicator {demoOutcome 1 0} 1)
  rw [integral_indicator_one (MeasurableSet.singleton _)] at h
  rw [h, Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (by exact demoOutcome_ne.symm)]
  norm_num

/-- Without the condition on the total this probability would be `e^(-1/2) / 4`. -/
theorem demo_equilibrium_ne :
    BindingSystem.equilibrium demo 1 ≠ BindingSystem.independentLaw demo (1 / 2) := by
  intro h
  have h1 := demo_equilibrium_free
  rw [h, measureReal_def, demo_independentLaw_free, ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

theorem demo_freeMean : BindingSystem.freeMean demo 1 = 1 / 3 := by
  rw [BindingSystem.freeMean, demo_integral]
  change 1 / 3 * ((1 : ℕ) : ℝ) + 2 / 3 * ((0 : ℕ) : ℝ) = _
  norm_num

theorem demo_freeMean_ne : BindingSystem.freeMean demo 1 ≠ 1 / 2 := by
  rw [demo_freeMean]; norm_num

theorem demo_boundMean (j : Fin demo.types) : BindingSystem.boundMean demo 1 j = 2 / 3 := by
  rw [BindingSystem.boundMean, demo_integral, demo_boundCount, demo_boundCount]
  norm_num

theorem demo_boundMean_ne (j : Fin demo.types) : BindingSystem.boundMean demo 1 j ≠ 1 / 2 := by
  rw [demo_boundMean]; norm_num

theorem demo_misplaced : BindingSystem.misplaced demo 1 = 1 / 6 := by
  simp only [BindingSystem.misplaced, demo_boundMean, demo_predictedBound, demo_sum, demo_root,
    demo_freeMean]
  norm_num [abs_of_pos, abs_of_neg]

/-- The sum of the absolute errors is halved. -/
theorem demo_misplaced_ne : BindingSystem.misplaced demo 1 ≠ 1 / 3 := by
  rw [demo_misplaced]; norm_num

/-- For one hub and one site the supremum is at least the value `1/6` of `demo`, and at most `1`. -/
theorem worstMisplaced_one_one : 1 / 6 ≤ worstMisplaced 1 1 ∧ worstMisplaced 1 1 ≤ 1 := by
  refine ⟨demo_misplaced ▸ misplaced_le_worst le_rfl demo, ?_⟩
  have : Nonempty (BindingSystem 1) := ⟨demo⟩
  exact ciSup_le fun s => by simpa using (misplaced_lt s 1 le_rfl).le

theorem worstMisplaced_one_one_ne : worstMisplaced 1 1 ≠ 0 := by
  have := worstMisplaced_one_one.1
  intro h
  rw [h] at this
  norm_num at this

/-! ## Witnesses for the hypotheses of the theorems -/

theorem equilibrium_well_posed_nonvacuous :
    ∃ r : ℕ, ∃ _s : BindingSystem r, ∃ M : ℕ, ∃ _ : 1 ≤ M, True :=
  ⟨2, duo, 3, by norm_num, trivial⟩

theorem misplaced_lt_nonvacuous :
    ∃ r : ℕ, ∃ _s : BindingSystem r, ∃ M : ℕ, ∃ _ : 1 ≤ M, True :=
  ⟨2, duo, 3, by norm_num, trivial⟩

/-- The conditions on `M`, `n` and `r` in the first three parts of `universal_quadratic_valency_law`
can be met, by `4 = 2²` hubs and the site bound `3`. There the worst number of misplaced hubs is `4`. -/
theorem quadratic_law_ranges : ∃ M n r : ℕ, 1 ≤ M ∧ 2 ≤ r ∧ 1 ≤ n ∧ n + 1 ≤ r ∧ M = n ^ 2 ∧
    worstMisplaced M r = 4 := by
  refine ⟨2 ^ 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl, ?_⟩
  rw [universal_quadratic_valency_law.2.2.1 2 3 (by norm_num) (by norm_num)]
  norm_num

/-- For a sequence of site bounds that grows more slowly than `√M` the worst misplaced fraction tends to
`0`. The example is the constant sequence `1`. -/
theorem quadratic_law_slow_sequence : ∃ r : ℕ → ℕ, (∀ M, 1 ≤ M → 1 ≤ r M) ∧
    Tendsto (fun M : ℕ => worstMisplaced M (r M) / (M : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun _ => 1, fun _ _ => le_rfl, ?_⟩
  refine (universal_quadratic_valency_law.2.2.2 _ fun _ _ => le_rfl).2 ?_
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- For the site bounds `r_M = M` it does not. -/
theorem quadratic_law_fast_sequence : ∃ r : ℕ → ℕ, (∀ M, 1 ≤ M → 1 ≤ r M) ∧
    ¬ Tendsto (fun M : ℕ => worstMisplaced M (r M) / (M : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun M => M, fun _ h => h, fun h' => ?_⟩
  have h := (universal_quadratic_valency_law.2.2.2 (fun M => M) fun _ h => h).1 h'
  have h1 : Tendsto (fun M : ℕ => √(M : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine not_tendsto_nhds_of_tendsto_atTop h1 0 (h.congr fun M => ?_)
  rw [Real.div_sqrt]

/-- Two independent fair coins `Z_1` and `Z_2`, the site bound `r = 1` and the total `m = 1` meet all
hypotheses of the second bound in `conditioning_bound`. -/
theorem conditioning_bound_nonvacuous :
    ∃ r : ℕ, ∃ _ : 1 ≤ r, ∃ μ : Measure (Fin 2 → ℤ), ∃ _ : IsProbabilityMeasure μ,
      ∃ Z : Fin 2 → (Fin 2 → ℤ) → ℤ, ∃ _ : ∀ i, Measurable (Z i),
        ∃ _ : ProbabilityTheory.iIndepFun Z μ,
          ∃ _ : ∀ i, ∃ a : ℤ, ∀ᵐ ω ∂μ, a ≤ Z i ω ∧ Z i ω ≤ a + r,
            ∃ m : ℤ, ∃ _ : 0 < μ {ω | ∑ i, Z i ω = m}, ∃ _J : Finset (Fin 2), True := by
  have hc := isProbabilityMeasure_coin
  have hs : ∀ᵐ z ∂coin, (0 : ℤ) ≤ z ∧ z ≤ 0 + (1 : ℕ) := by
    rw [coin, ae_add_measure_iff]
    constructor <;>
      exact Measure.ae_smul_measure (by rw [ae_dirac_eq, eventually_pure]; norm_num) _
  refine ⟨1, le_rfl, Measure.pi fun _ => coin, inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i => ⟨0, ?_⟩, 1, ?_, {0}, trivial⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ z => z) fun _ => aemeasurable_id
  · exact (measurePreserving_eval (fun _ : Fin 2 => coin) i).quasiMeasurePreserving.ae hs
  · have h : (![0, 1] : Fin 2 → ℤ) ∈ {ω : Fin 2 → ℤ | ∑ i, ω i = 1} := by
      simp [Fin.sum_univ_two]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 h))
    rw [Measure.pi_singleton, Fin.prod_univ_two]
    have hp : ENNReal.ofReal (1 / 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero]; norm_num
    refine ENNReal.mul_pos ?_ ?_ <;> simp [coin]

end SquareRootThresholdMassActionAccuracyShared.Sanity

end
