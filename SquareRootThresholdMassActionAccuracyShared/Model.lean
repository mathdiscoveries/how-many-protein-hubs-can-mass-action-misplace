/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The model is well posed

For `M ≥ 1` hubs the mass balance equation has exactly one positive solution, the independent variables have
a probability law, and the event that fixes the number of all hubs has positive probability. The exact
means are nonnegative and add up to the number of hubs, so every single system misplaces fewer than
all hubs.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open Filter MeasureTheory Polynomial Topology
open scoped BigOperators

/-! ## Means under a conditioned law -/

/-- The mean of `f` when a probability law is conditioned on a finite event. -/
theorem integral_cond_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.cond μ (S : Set α)) =
      (∑ x ∈ S, μ.real {x} * f x) / ∑ x ∈ S, μ.real {x} := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_finset S (IntegrableOn.finset (s := S)), ENNReal.toReal_inv, ← measureReal_def,
    ← sum_measureReal_singleton, smul_eq_mul, div_eq_inv_mul]
  simp only [smul_eq_mul]

/-! ## The mean of a tilted law is monotone -/

/-- Section 7 of the written proof uses here that a variance is nonnegative. This is a direct proof
with a double sum. -/
theorem mean_mono {P : ℝ[X]} (h : ∀ l, 0 ≤ P.coeff l) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (derivative P).eval x * P.eval y ≤ y * (derivative P).eval y * P.eval x := by
  have hy : 0 ≤ y := hx.trans hxy
  set N := P.natDegree + 1 with hN
  have e1 : ∀ z, P.eval z = ∑ i ∈ Finset.range N, P.coeff i * z ^ i := fun z => eval_eq_sum_range z
  have e2 : ∀ z, z * (derivative P).eval z = ∑ i ∈ Finset.range N, i * P.coeff i * z ^ i := by
    intro z
    rw [derivative_eval, sum_over_range _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  set S := ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
    P.coeff i * P.coeff k * (((k : ℝ) - i) * (x ^ i * y ^ k)) with hS
  have h1 : y * (derivative P).eval y * P.eval x - x * (derivative P).eval x * P.eval y = S := by
    rw [e1, e1, e2, e2, mul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : 2 * S = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
      P.coeff i * P.coeff k * (((k : ℝ) - i) * (x ^ i * y ^ k - x ^ k * y ^ i)) := by
    rw [two_mul]
    nth_rewrite 2 [hS]
    rw [Finset.sum_comm, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have aux : ∀ i k : ℕ, i ≤ k → 0 ≤ x ^ i * y ^ k - x ^ k * y ^ i := by
    intro i k hik
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
    have : x ^ i * y ^ (i + m) - x ^ (i + m) * y ^ i = x ^ i * y ^ i * (y ^ m - x ^ m) := by ring
    rw [this]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hx hxy m))
  have h3 : 0 ≤ 2 * S := by
    rw [h2]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (h i) (h k)) ?_
    rcases le_total i k with hik | hik
    · exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hik)) (aux i k hik)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by exact_mod_cast hik))
        (by linarith [aux k i hik])
  linarith

namespace BindingSystem

variable {r : ℕ} (s : BindingSystem r)

theorem coeff_nonneg (j : Fin s.types) (l : ℕ) : 0 ≤ (s.poly j).coeff l := by
  rcases le_or_gt l (s.poly j).natDegree with h | h
  · exact (s.coeff_pos j l h).le
  · exact (coeff_eq_zero_of_natDegree_lt h).ge

theorem poly_eval_pos (j : Fin s.types) {x : ℝ} (hx : 0 ≤ x) : 0 < (s.poly j).eval x := by
  rw [eval_eq_sum_range, Finset.sum_range_succ', s.coeff_zero, pow_zero, mul_one]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (s.coeff_nonneg j _) (pow_nonneg hx _)) one_pos

/-! ## The mass balance equation -/

theorem predictedBound_mono (j : Fin s.types) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    s.predictedBound x j ≤ s.predictedBound y j := by
  have h := mul_le_mul_of_nonneg_left (mean_mono (s.coeff_nonneg j) hx hxy)
    (Nat.cast_nonneg (α := ℝ) (s.copies j))
  rw [predictedBound, predictedBound, div_le_div_iff₀ (s.poly_eval_pos j hx)
    (s.poly_eval_pos j (hx.trans hxy))]
  linarith

theorem predictedBound_zero (j : Fin s.types) : s.predictedBound 0 j = 0 := by
  simp [predictedBound]

theorem predictedBound_nonneg (j : Fin s.types) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ s.predictedBound x j := by
  rw [← s.predictedBound_zero j]
  exact s.predictedBound_mono j le_rfl hx

theorem existsUnique_root {M : ℕ} (hM : 1 ≤ M) : ∃! x : ℝ, s.IsMassActionRoot M x := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : ContinuousOn (fun x => x + ∑ j, s.predictedBound x j) (Set.Icc 0 (M : ℝ)) := by
    refine continuousOn_id.add (continuousOn_finsetSum _ fun j _ => ?_)
    refine ContinuousOn.div ?_ (s.poly j).continuous.continuousOn
      fun x hx => (s.poly_eval_pos j hx.1).ne'
    exact ((continuous_const.mul continuous_id).mul
      (derivative (s.poly j)).continuous).continuousOn
  have hmem : (M : ℝ) ∈ Set.Icc ((0 : ℝ) + ∑ j, s.predictedBound 0 j)
      ((M : ℝ) + ∑ j, s.predictedBound M j) := by
    constructor
    · simp only [predictedBound_zero, Finset.sum_const_zero, add_zero]
      exact hM'.le
    · exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => s.predictedBound_nonneg j hM'.le)
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hM'.le hc hmem
  have hx0 : 0 < x := by
    refine lt_of_le_of_ne hx.1 fun h => ?_
    rw [← h] at hxe
    simp only [predictedBound_zero, Finset.sum_const_zero, add_zero] at hxe
    exact hM'.ne hxe
  have hlt : ∀ a b : ℝ, 0 < a → a < b →
      a + ∑ j, s.predictedBound a j < b + ∑ j, s.predictedBound b j := fun a b ha hab =>
    add_lt_add_of_lt_of_le hab (Finset.sum_le_sum fun j _ => s.predictedBound_mono j ha.le hab.le)
  refine ⟨x, ⟨hx0, hxe⟩, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · exact absurd (hy.2.trans hxe.symm) (hlt y x hy.1 h).ne
  · exact h
  · exact absurd (hxe.trans hy.2.symm) (hlt x y hx0 h).ne

theorem isMassActionRoot_root {M : ℕ} (hM : 1 ≤ M) : s.IsMassActionRoot M (s.root M) :=
  Classical.epsilon_spec (s.existsUnique_root hM).exists

theorem root_eq {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : s.IsMassActionRoot M x) : s.root M = x :=
  (s.existsUnique_root hM).unique (s.isMassActionRoot_root hM) hx

theorem root_pos {M : ℕ} (hM : 1 ≤ M) : 0 < s.root M := (s.isMassActionRoot_root hM).1

/-! ## The law of the independent variables -/

theorem occupancyLaw_singleton (x : ℝ) (j : Fin s.types) (l : ℕ) :
    s.occupancyLaw x j {l} = ENNReal.ofReal ((s.poly j).coeff l * x ^ l / (s.poly j).eval x) := by
  rw [occupancyLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton l),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem isProbabilityMeasure_occupancyLaw {x : ℝ} (hx : 0 ≤ x) (j : Fin s.types) :
    IsProbabilityMeasure (s.occupancyLaw x j) := by
  constructor
  rw [occupancyLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hQ := s.poly_eval_pos j hx
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ =>
    div_nonneg (mul_nonneg (s.coeff_nonneg j l) (pow_nonneg hx l)) hQ.le,
    ← Finset.sum_div, ← eval_eq_sum_range, div_self hQ.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_independentLaw {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (s.independentLaw x) := by
  have := fun j => s.isProbabilityMeasure_occupancyLaw hx j
  unfold independentLaw
  infer_instance

theorem independentLaw_singleton {x : ℝ} (hx : 0 ≤ x) (ω : s.Outcome) :
    s.independentLaw x {ω} = ProbabilityTheory.poissonMeasure x.toNNReal {ω.1} *
      ∏ i : Σ j : Fin s.types, Fin (s.copies j), s.occupancyLaw x i.1 {ω.2 i} := by
  have := fun j => s.isProbabilityMeasure_occupancyLaw hx j
  rw [independentLaw, show ({ω} : Set s.Outcome) = {ω.1} ×ˢ {ω.2} from
    Set.singleton_prod_singleton.symm, Measure.prod_prod, Measure.pi_singleton]

/-- The outcome in which all hubs are free. -/
def allFree (M : ℕ) : s.Outcome := (M, fun _ => 0)

theorem totalCount_allFree (M : ℕ) : s.totalCount (s.allFree M) = M := by
  simp [totalCount, boundCount, allFree]

theorem independentLaw_allFree_pos {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 < s.independentLaw x {s.allFree M} := by
  rw [s.independentLaw_singleton hx.le, ProbabilityTheory.poissonMeasure_singleton]
  refine ENNReal.mul_pos ?_ ?_
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    have : (0 : ℝ) < x.toNNReal := by rwa [Real.coe_toNNReal x hx.le]
    positivity
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [occupancyLaw_singleton, Ne, ENNReal.ofReal_eq_zero, not_le]
    change 0 < (s.poly i.1).coeff 0 * x ^ 0 / (s.poly i.1).eval x
    rw [s.coeff_zero, pow_zero, one_mul]
    exact one_div_pos.2 (s.poly_eval_pos i.1 hx.le)

theorem independentLaw_event_pos {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 < s.independentLaw x {ω | s.totalCount ω = M} :=
  (s.independentLaw_allFree_pos hx M).trans_le
    (measure_mono (Set.singleton_subset_iff.2 (s.totalCount_allFree M)))

theorem isProbabilityMeasure_equilibrium {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (s.equilibrium M) := by
  have := s.isProbabilityMeasure_independentLaw (s.root_pos hM).le
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (s.independentLaw_event_pos (s.root_pos hM) M).ne'

/-! ## The exact means -/

theorem ae_totalCount (M : ℕ) : ∀ᵐ ω ∂s.equilibrium M, s.totalCount ω = M :=
  ProbabilityTheory.ae_cond_mem (MeasurableSet.of_discrete (s := {ω | s.totalCount ω = M}))

theorem integrable_of_le_total {M : ℕ} (hM : 1 ≤ M) (f : s.Outcome → ℕ)
    (hf : ∀ ω, f ω ≤ s.totalCount ω) : Integrable (fun ω => (f ω : ℝ)) (s.equilibrium M) := by
  have := s.isProbabilityMeasure_equilibrium hM
  refine Integrable.of_bound (C := M) (Measurable.of_discrete.aestronglyMeasurable) ?_
  filter_upwards [s.ae_totalCount M] with ω hω
  rw [Real.norm_natCast]
  exact_mod_cast (hf ω).trans hω.le

theorem boundCount_le_total (j : Fin s.types) (ω : s.Outcome) : s.boundCount j ω ≤ s.totalCount ω :=
  (Finset.single_le_sum (f := fun j => s.boundCount j ω) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Nat.le_add_left _ _)

theorem freeMean_add_sum {M : ℕ} (hM : 1 ≤ M) : s.freeMean M + ∑ j, s.boundMean M j = M := by
  have := s.isProbabilityMeasure_equilibrium hM
  unfold freeMean boundMean
  rw [← integral_finsetSum _ fun j _ => s.integrable_of_le_total hM _ (s.boundCount_le_total j),
    ← integral_add (s.integrable_of_le_total hM _ fun ω => Nat.le_add_right _ _)
      (integrable_finsetSum _ fun j _ => s.integrable_of_le_total hM _ (s.boundCount_le_total j))]
  have h : (fun ω : s.Outcome => (ω.1 : ℝ) + ∑ j, (s.boundCount j ω : ℝ)) =ᵐ[s.equilibrium M]
      fun _ => (M : ℝ) := by
    filter_upwards [s.ae_totalCount M] with ω hω
    rw [← hω, totalCount]
    push_cast
    rfl
  rw [integral_congr_ae h]
  simp

theorem boundMean_nonneg (M : ℕ) (j : Fin s.types) : 0 ≤ s.boundMean M j :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem freeMean_pos {M : ℕ} (hM : 1 ≤ M) : 0 < s.freeMean M := by
  have hx := s.root_pos hM
  refine (integral_pos_iff_support_of_nonneg (fun _ => Nat.cast_nonneg _)
    (s.integrable_of_le_total hM _ fun ω => Nat.le_add_right _ _)).2 ?_
  have hm : s.allFree M ∈ Function.support fun ω : s.Outcome => (ω.1 : ℝ) := by
    rw [Function.mem_support]
    exact_mod_cast (show M ≠ 0 by omega)
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hm))
  have := s.isProbabilityMeasure_independentLaw hx.le
  refine ProbabilityTheory.cond_pos_of_inter_ne_zero MeasurableSet.of_discrete ?_
  have hsub : ({s.allFree M} : Set s.Outcome) ⊆ {ω | s.totalCount ω = M} :=
    Set.singleton_subset_iff.2 (s.totalCount_allFree M)
  rw [Set.inter_eq_right.2 hsub]
  exact (s.independentLaw_allFree_pos hx M).ne'

end BindingSystem

/-! ## The two theorems -/

theorem equilibrium_well_posed {r : ℕ} (s : BindingSystem r) (M : ℕ) (hM : 1 ≤ M) :
    (∃! x : ℝ, s.IsMassActionRoot M x) ∧ s.IsMassActionRoot M (s.root M) ∧
    IsProbabilityMeasure (s.independentLaw (s.root M)) ∧
    0 < s.independentLaw (s.root M) {ω | s.totalCount ω = M} ∧
    IsProbabilityMeasure (s.equilibrium M) :=
  ⟨s.existsUnique_root hM, s.isMassActionRoot_root hM,
    s.isProbabilityMeasure_independentLaw (s.root_pos hM).le,
    s.independentLaw_event_pos (s.root_pos hM) M, s.isProbabilityMeasure_equilibrium hM⟩

theorem misplaced_lt {r : ℕ} (s : BindingSystem r) (M : ℕ) (hM : 1 ≤ M) :
    s.misplaced M < M := by
  have hx := s.isMassActionRoot_root hM
  have hf := s.freeMean_pos hM
  have hs := s.freeMean_add_sum hM
  have h1 : |s.freeMean M - s.root M| < s.freeMean M + s.root M := by
    rw [abs_lt]
    constructor <;> linarith [hx.1]
  have h2 : ∑ j, |s.boundMean M j - s.predictedBound (s.root M) j| ≤
      ∑ j, (s.boundMean M j + s.predictedBound (s.root M) j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have a := s.boundMean_nonneg M j
    have b := s.predictedBound_nonneg j hx.1.le
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib] at h2
  rw [BindingSystem.misplaced]
  linarith [hx.2]

theorem bddAbove_misplaced {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    BddAbove (Set.range fun s : BindingSystem r => s.misplaced M) :=
  ⟨M, by rintro _ ⟨s, rfl⟩; exact (misplaced_lt s M hM).le⟩

theorem misplaced_le_worst {M r : ℕ} (hM : 1 ≤ M) (s : BindingSystem r) :
    s.misplaced M ≤ worstMisplaced M r :=
  le_ciSup (bddAbove_misplaced hM r) s

end SquareRootThresholdMassActionAccuracyShared

end
