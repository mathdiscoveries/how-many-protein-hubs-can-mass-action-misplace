/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The number of successes in independent trials

`PB s p c` is the probability that exactly `c` of the independent trials in the finite set `s` succeed,
where trial `j` succeeds with probability `p j`. This sequence is log-concave. For success probabilities
strictly between `0` and `1`, the ratio of two neighbouring positive terms is compared with the exponential
weight that moves the mean to `c`: the weight `x = PB (c - 1) / PB c` gives a tilted mean of at most `c`,
and `x = PB c / PB (c + 1)` one of at least `c`. These two facts replace the expansion of binomial
coefficients in Section 5 of the written proof.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- The probability that the trials in `A` succeed and those in `s \ A` fail. -/
noncomputable def trialWeight (s : Finset ι) (p : ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ j ∈ A, p j) * ∏ j ∈ s \ A, (1 - p j)

/-- The probability of exactly `c` successes among the trials in `s`. -/
noncomputable def PB (s : Finset ι) (p : ι → ℝ) (c : ℤ) : ℝ :=
  ∑ A ∈ s.powerset, if (A.card : ℤ) = c then trialWeight s p A else 0

theorem trialWeight_nonneg {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j) (h1 : ∀ j ∈ s, p j ≤ 1)
    {A : Finset ι} (hA : A ⊆ s) : 0 ≤ trialWeight s p A :=
  mul_nonneg (Finset.prod_nonneg fun j hj => h0 j (hA hj))
    (Finset.prod_nonneg fun j hj => sub_nonneg.2 (h1 j (Finset.mem_sdiff.1 hj).1))

theorem trialWeight_pos {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
    {A : Finset ι} (hA : A ⊆ s) : 0 < trialWeight s p A :=
  mul_pos (Finset.prod_pos fun j hj => h0 j (hA hj))
    (Finset.prod_pos fun j hj => sub_pos.2 (h1 j (Finset.mem_sdiff.1 hj).1))

theorem trialWeight_insert_left {s : Finset ι} {j : ι} (hj : j ∉ s) (p : ι → ℝ) {A : Finset ι}
    (hA : A ⊆ s) : trialWeight (insert j s) p A = (1 - p j) * trialWeight s p A := by
  have hjA : j ∉ A := fun h => hj (hA h)
  rw [trialWeight, trialWeight, Finset.insert_sdiff_of_notMem _ hjA,
    Finset.prod_insert (fun h => hj (Finset.mem_sdiff.1 h).1)]
  ring

theorem trialWeight_insert_right {s : Finset ι} {j : ι} (hj : j ∉ s) (p : ι → ℝ) {A : Finset ι}
    (hA : A ⊆ s) : trialWeight (insert j s) p (insert j A) = p j * trialWeight s p A := by
  have hjA : j ∉ A := fun h => hj (hA h)
  rw [trialWeight, trialWeight, Finset.prod_insert hjA, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hj]
  ring

theorem sum_trialWeight (s : Finset ι) (p : ι → ℝ) : ∑ A ∈ s.powerset, trialWeight s p A = 1 := by
  have := Finset.prod_add p (fun j => 1 - p j) s
  simp only [add_sub_cancel, Finset.prod_const_one] at this
  exact this.symm

theorem PB_empty (p : ι → ℝ) (c : ℤ) : PB ∅ p c = if c = 0 then 1 else 0 := by
  simp [PB, trialWeight, eq_comm]

theorem PB_insert {s : Finset ι} {j : ι} (hj : j ∉ s) (p : ι → ℝ) (c : ℤ) :
    PB (insert j s) p c = (1 - p j) * PB s p c + p j * PB s p (c - 1) := by
  rw [PB, Finset.sum_powerset_insert hj, PB, PB, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [trialWeight_insert_left hj p (Finset.mem_powerset.1 hA)]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.1 hA h)
    rw [trialWeight_insert_right hj p (Finset.mem_powerset.1 hA), Finset.card_insert_of_notMem hjA]
    have : ((A.card + 1 : ℕ) : ℤ) = c ↔ (A.card : ℤ) = c - 1 := by push_cast; omega
    simp only [this]
    split_ifs <;> simp

theorem PB_nonneg {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j) (h1 : ∀ j ∈ s, p j ≤ 1) (c : ℤ) :
    0 ≤ PB s p c :=
  Finset.sum_nonneg fun A hA => by
    split_ifs
    · exact trialWeight_nonneg h0 h1 (Finset.mem_powerset.1 hA)
    · exact le_rfl

theorem PB_eq_zero {s : Finset ι} (p : ι → ℝ) {c : ℤ} (h : c < 0 ∨ (s.card : ℤ) < c) :
    PB s p c = 0 :=
  Finset.sum_eq_zero fun A hA => by
    have := Finset.card_le_card (Finset.mem_powerset.1 hA)
    rw [ite_eq_right (by omega)]

theorem PB_pos {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1) {c : ℤ}
    (hc : 0 ≤ c) (hc' : c ≤ s.card) : 0 < PB s p c := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := s) (n := k) (by exact_mod_cast hc')
  refine Finset.sum_pos' (fun B hB => ?_) ⟨A, Finset.mem_powerset.2 hA, ?_⟩
  · split_ifs
    · exact (trialWeight_pos h0 h1 (Finset.mem_powerset.1 hB)).le
    · exact le_rfl
  · rw [ite_eq_left (by exact_mod_cast hAc)]
    exact trialWeight_pos h0 h1 hA

/-! ## Log-concavity -/

theorem PB_logConcave {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j) (h1 : ∀ j ∈ s, p j ≤ 1) :
    ∀ a b : ℤ, a ≤ b → PB s p (a - 1) * PB s p (b + 1) ≤ PB s p a * PB s p b := by
  induction s using Finset.induction_on with
  | empty =>
    intro a b hab
    simp only [PB_empty]
    split_ifs <;> first | omega | norm_num
  | insert j s hj ih =>
    have ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hp := h0 j (Finset.mem_insert_self _ _)
    have hq : 0 ≤ 1 - p j := sub_nonneg.2 (h1 j (Finset.mem_insert_self _ _))
    intro a b hab
    simp only [PB_insert hj]
    have e1 := ih a b hab
    have e2 := ih (a - 1) (b - 1) (by omega)
    rw [sub_add_cancel] at e2
    have e3 : PB s p (a - 1 - 1) * PB s p (b + 1) ≤ PB s p a * PB s p (b - 1) := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have := ih (a - 1) a (by omega)
        linarith [mul_comm (PB s p a) (PB s p (a - 1))]
      · refine (ih (a - 1) b (by omega)).trans ?_
        have := ih a (b - 1) (by omega)
        rwa [sub_add_cancel] at this
    rw [show b + 1 - 1 = b by ring]
    have t1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hq hq)
    have t2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hp hp)
    have t3 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hq hp)
    linarith

/-! ## The tilted mean -/

/-- The mean number of successes after the weight of a success is multiplied by `x`. -/
noncomputable def tiltMean (s : Finset ι) (p : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ s, p j * x / (1 - p j + p j * x)

/-- The mean number of successes. -/
def trialMean (s : Finset ι) (p : ι → ℝ) : ℝ := ∑ j ∈ s, p j

/-- The variance of the number of successes. -/
def trialVar (s : Finset ι) (p : ι → ℝ) : ℝ := ∑ j ∈ s, p j * (1 - p j)

theorem card_mul_PB (s : Finset ι) (p : ι → ℝ) (c : ℤ) :
    (c : ℝ) * PB s p c = ∑ j ∈ s, p j * PB (s.erase j) p (c - 1) := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    rw [PB_empty]
    split_ifs with h <;> simp [h]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.erase_insert hj]
    have : ∀ i ∈ s, p i * PB ((insert j s).erase i) p (c - 1) =
        (1 - p j) * (p i * PB (s.erase i) p (c - 1)) +
          p j * (p i * PB (s.erase i) p (c - 1 - 1)) := by
      intro i hi
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      rw [Finset.erase_insert_of_ne hij, PB_insert (fun h => hj (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ih,
      ← ih, PB_insert hj]
    push_cast
    ring

/-- With `le_tiltMean` this compares the ratio of neighbouring probabilities with the exponential
change that moves the mean to `c`. -/
theorem tiltMean_le {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1) {c : ℤ}
    (hc : 1 ≤ c) (hc' : c ≤ s.card) : tiltMean s p (PB s p (c - 1) / PB s p c) ≤ c := by
  have hP := PB_pos h0 h1 (by omega) hc'
  have hP' := PB_pos h0 h1 (c := c - 1) (by omega) (by omega)
  rw [← mul_le_mul_iff_left₀ hP, card_mul_PB, tiltMean, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hpj := h0 j hj
  have hqj : 0 < 1 - p j := sub_pos.2 (h1 j hj)
  have h0' : ∀ i ∈ s.erase j, 0 ≤ p i := fun i hi => (h0 i (Finset.mem_of_mem_erase hi)).le
  have h1' : ∀ i ∈ s.erase j, p i ≤ 1 := fun i hi => (h1 i (Finset.mem_of_mem_erase hi)).le
  have hr := PB_insert (Finset.notMem_erase j s) p
  rw [Finset.insert_erase hj] at hr
  have hlc := PB_logConcave h0' h1' (c - 1) (c - 1) le_rfl
  rw [sub_add_cancel] at hlc
  have e : p j * (PB s p (c - 1) / PB s p c) / (1 - p j + p j * (PB s p (c - 1) / PB s p c)) *
      PB s p c = p j * (PB s p (c - 1) * PB s p c /
        ((1 - p j) * PB s p c + p j * PB s p (c - 1))) := by
    have : (1 - p j) * PB s p c + p j * PB s p (c - 1) ≠ 0 := by positivity
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hpj.le
  rw [div_le_iff₀ (by positivity)]
  have key : PB s p (c - 1) * PB (s.erase j) p c ≤ PB (s.erase j) p (c - 1) * PB s p c := by
    rw [hr c, hr (c - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hlc hpj.le]
  have := mul_le_mul_of_nonneg_left key hqj.le
  nlinarith [hr c]

theorem le_tiltMean {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1) {c : ℤ}
    (hc : 0 ≤ c) (hc' : c < s.card) : c ≤ tiltMean s p (PB s p c / PB s p (c + 1)) := by
  have hP := PB_pos h0 h1 hc hc'.le
  have hP' := PB_pos h0 h1 (c := c + 1) (by omega) (by omega)
  rw [← mul_le_mul_iff_left₀ hP, card_mul_PB, tiltMean, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hpj := h0 j hj
  have hqj : 0 < 1 - p j := sub_pos.2 (h1 j hj)
  have h0' : ∀ i ∈ s.erase j, 0 ≤ p i := fun i hi => (h0 i (Finset.mem_of_mem_erase hi)).le
  have h1' : ∀ i ∈ s.erase j, p i ≤ 1 := fun i hi => (h1 i (Finset.mem_of_mem_erase hi)).le
  have hr := PB_insert (Finset.notMem_erase j s) p
  rw [Finset.insert_erase hj] at hr
  have hlc := PB_logConcave h0' h1' c c le_rfl
  have e : p j * (PB s p c / PB s p (c + 1)) / (1 - p j + p j * (PB s p c / PB s p (c + 1))) *
      PB s p c = p j * (PB s p c * PB s p c /
        ((1 - p j) * PB s p (c + 1) + p j * PB s p c)) := by
    have : (1 - p j) * PB s p (c + 1) + p j * PB s p c ≠ 0 := by positivity
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hpj.le
  rw [le_div_iff₀ (by positivity)]
  have key : PB (s.erase j) p (c - 1) * PB s p (c + 1) ≤ PB s p c * PB (s.erase j) p c := by
    rw [hr c, hr (c + 1), add_sub_cancel_right]
    nlinarith [mul_le_mul_of_nonneg_left hlc hqj.le]
  have := mul_le_mul_of_nonneg_left key hqj.le
  nlinarith [hr c]

/-! ## The tilted mean for a weight `exp l` -/

theorem tilt_term {p x : ℝ} (hp : 0 < p) (hp' : p < 1) (hx : 0 < x) :
    p * x / (1 - p + p * x) - p = p * (1 - p) * ((x - 1) / (1 - p + p * x)) := by
  have : 1 - p + p * x ≠ 0 := by nlinarith [mul_pos hp hx]
  field_simp
  ring

omit [DecidableEq ι] in
theorem tiltMean_sub (s : Finset ι) {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1) {x : ℝ}
    (hx : 0 < x) : tiltMean s p x - trialMean s p =
      ∑ j ∈ s, p j * (1 - p j) * ((x - 1) / (1 - p j + p j * x)) := by
  rw [tiltMean, trialMean, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj => tilt_term (h0 j hj) (h1 j hj) hx

omit [DecidableEq ι] in
/-- The bounds hold for `x ≥ 1` and for `x ≤ 1`. -/
theorem tiltMean_bounds (s : Finset ι) {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
    {x : ℝ} (hx : 0 < x) :
    trialVar s p * (1 - 1 / x) ≤ tiltMean s p x - trialMean s p ∧
      tiltMean s p x - trialMean s p ≤ trialVar s p * (x - 1) := by
  rw [tiltMean_sub s h0 h1 hx, trialVar, Finset.sum_mul, Finset.sum_mul]
  constructor <;> refine Finset.sum_le_sum fun j hj => ?_
  all_goals
    have hp := h0 j hj
    have hq : 0 < 1 - p j := sub_pos.2 (h1 j hj)
    have hD : 0 < 1 - p j + p j * x := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hp hq).le
  · rw [le_div_iff₀ hD, show (1 - 1 / x) = (x - 1) / x by field_simp, div_mul_eq_mul_div,
      div_le_iff₀ hx]
    nlinarith [mul_nonneg hq.le (sq_nonneg (x - 1))]
  · rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg hp.le (sq_nonneg (x - 1))]

omit [DecidableEq ι] in
/-- Turns a bound for the difference of the tilted means into a bound for the ratio of neighbouring
probabilities. -/
theorem tiltMean_growth (s : Finset ι) {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy2 : y ≤ 2) :
    trialVar s p * (y - x) / 4 ≤ tiltMean s p y - tiltMean s p x := by
  rw [tiltMean, tiltMean, ← Finset.sum_sub_distrib, trialVar, mul_div_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hp := h0 j hj
  have hq : 0 < 1 - p j := sub_pos.2 (h1 j hj)
  have hy := hx.trans_le hxy
  have hD : 0 < 1 - p j + p j * x := by positivity
  have hD' : 0 < 1 - p j + p j * y := by positivity
  have e : p j * y / (1 - p j + p j * y) - p j * x / (1 - p j + p j * x) =
      p j * (1 - p j) * ((y - x) / ((1 - p j + p j * y) * (1 - p j + p j * x))) := by
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hp hq).le
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  have a1 : 1 - p j + p j * y ≤ 2 := by nlinarith
  have a2 : 1 - p j + p j * x ≤ 2 := by nlinarith
  nlinarith

end SquareRootThresholdMassActionAccuracyShared
