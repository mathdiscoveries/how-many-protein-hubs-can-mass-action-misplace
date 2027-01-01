/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.GroupedBound
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted Bernoulli trials with a fixed total

Independent trials `j` with success probabilities `p j` and weights `w j ≤ r`, where `r ≥ 1`. Conditional on
the total weight of the successes being `m`, the mean weight of the successes in a set `J` differs from its
unconditional mean by at most the distance of `m` from the mean total plus `2 ^ 33 r²`.

The trials are grouped by their weight and by membership in `J`, which gives the case in which `m` is the
mean total. For success probabilities in `(0, 1)`, strictly interior totals follow by an exponential change
of the probabilities and endpoint totals directly; probabilities `0` and `1` follow by continuity.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators
open Filter Topology

variable {ι : Type*} [DecidableEq ι]

/-! ## The joint law of the counts -/

section Counts

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The number of elements with the label `i`. -/
def cnt (g : ι → Option K) (A : Finset ι) (i : K) : ℤ := (A.filter fun j => g j = some i).card

theorem sum_counts_eq (g : ι → Option K) (p : ι → ℝ) (S : Finset ι) (c : K → ℤ) :
    ∑ A ∈ S.powerset, (if cnt g A = c then trialWeight S p A else 0) =
      ∏ i, PB (S.filter fun j => g j = some i) p (c i) := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.filter_empty, PB_empty]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, trialWeight, Finset.prod_empty, Finset.sdiff_self, mul_one]
    congr 1
    simp only [eq_iff_iff, funext_iff, cnt, Finset.filter_empty, Finset.card_empty, Finset.mem_univ,
      true_implies]
    exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  | insert j S hj ih =>
    rw [Finset.sum_powerset_insert hj]
    let e : K → ℤ := fun i => if g j = some i then 1 else 0
    have hcnt : ∀ A ∈ S.powerset, cnt g (insert j A) = fun i => cnt g A i + e i := by
      intro A hA
      have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.1 hA h)
      funext i
      simp only [cnt, e, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem fun h' => hjA (Finset.mem_filter.1 h').1]; push_cast; ring
      · simp
    have h1 : ∑ A ∈ S.powerset, (if cnt g A = c then trialWeight (insert j S) p A else 0) =
        (1 - p j) * ∏ i, PB (S.filter fun j => g j = some i) p (c i) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [trialWeight_insert_left hj p (Finset.mem_powerset.1 hA)]
      split_ifs <;> simp
    have h2 : ∑ A ∈ S.powerset, (if cnt g (insert j A) = c then
        trialWeight (insert j S) p (insert j A) else 0) =
        p j * ∏ i, PB (S.filter fun j => g j = some i) p (c i - e i) := by
      rw [← ih fun i => c i - e i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [trialWeight_insert_right hj p (Finset.mem_powerset.1 hA), hcnt A hA]
      have h3 : ((fun i => cnt g A i + e i) = c) ↔ cnt g A = fun i => c i - e i := by
        simp only [funext_iff]
        exact ⟨fun h i => by linarith [h i], fun h i => by linarith [h i]⟩
      simp only [h3]
      split_ifs <;> simp
    rw [h1, h2]
    rcases hg : g j with _ | i0
    · have h3 : ∀ i, e i = 0 := fun i => by simp [e, hg]
      have h4 : ∀ i, (insert j S).filter (fun j => g j = some i) = S.filter fun j => g j = some i :=
        fun i => by rw [Finset.filter_insert, ite_eq_right (by simp [hg])]
      simp only [h3, h4, sub_zero]
      ring
    · have h3 : e i0 = 1 := by simp [e, hg]
      have h3' : ∀ i, i ≠ i0 → e i = 0 := fun i hi => by
        simp only [e, hg]
        rw [ite_eq_right]
        intro h
        exact hi (Option.some.inj h).symm
      have h4 : (insert j S).filter (fun j => g j = some i0) =
          insert j (S.filter fun j => g j = some i0) := by
        rw [Finset.filter_insert, ite_eq_left hg]
      have h4' : ∀ i, i ≠ i0 →
          (insert j S).filter (fun j => g j = some i) = S.filter fun j => g j = some i := by
        intro i hi
        rw [Finset.filter_insert, ite_eq_right]
        rw [hg]
        intro h
        exact hi (Option.some.inj h).symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ (fun i => PB (S.filter fun j => g j = some i) p (c i - e i))
          (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ (fun i => PB ((insert j S).filter fun j => g j = some i) p (c i))
          (Finset.mem_univ i0), h3, h4, PB_insert fun h => hj (Finset.mem_filter.1 h).1]
      have h5 : ∏ i ∈ Finset.univ.erase i0, PB (S.filter fun j => g j = some i) p (c i - e i) =
          ∏ i ∈ Finset.univ.erase i0, PB (S.filter fun j => g j = some i) p (c i) :=
        Finset.prod_congr rfl fun i hi => by rw [h3' i (Finset.ne_of_mem_erase hi), sub_zero]
      have h6 : ∏ i ∈ Finset.univ.erase i0, PB ((insert j S).filter fun j => g j = some i) p (c i) =
          ∏ i ∈ Finset.univ.erase i0, PB (S.filter fun j => g j = some i) p (c i) :=
        Finset.prod_congr rfl fun i hi => by rw [h4' i (Finset.ne_of_mem_erase hi)]
      rw [h5, h6]
      ring

/-- The sum over all patterns of successes, arranged by the counts in the groups. -/
theorem sum_by_counts (g : ι → Option K) (p : ι → ℝ) (S : Finset ι) (d : K → ℕ) (m : ℤ)
    (h : (K → ℤ) → ℝ) :
    ∑ A ∈ S.powerset.filter (fun A => ∑ i, (d i : ℤ) * cnt g A i = m),
        trialWeight S p A * h (cnt g A) =
      ∑ c ∈ slice (fun i => S.filter fun j => g j = some i) d m,
        countWeight (fun i => S.filter fun j => g j = some i) p c * h c := by
  have h1 : ∀ c ∈ slice (fun i => S.filter fun j => g j = some i) d m,
      countWeight (fun i => S.filter fun j => g j = some i) p c * h c =
      ∑ A ∈ S.powerset, if cnt g A = c then trialWeight S p A * h (cnt g A) else 0 := by
    intro c _
    rw [countWeight, ← sum_counts_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with h'
    · rw [h']
    · rw [zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_ite_eq]
  refine if_congr ?_ rfl rfl
  rw [mem_slice]
  refine ⟨fun h => ⟨fun i => ⟨by unfold cnt; positivity, ?_⟩, h⟩, fun h => h.2⟩
  unfold cnt
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.mem_powerset.1 hA))

end Counts

/-! ## The mean total -/

/-- The weight of a set of trials. -/
def wt (w : ι → ℕ) (A : Finset ι) : ℕ := ∑ j ∈ A, w j

/-- The outcomes in which the successes have total weight `m`. -/
def level (S : Finset ι) (w : ι → ℕ) (m : ℤ) : Finset (Finset ι) :=
  S.powerset.filter fun A => (wt w A : ℤ) = m

/-- The trials are grouped by weight and by membership in `J`, and `grouped_bound` is applied.
Trials of weight zero belong to no group. -/
theorem bernoulli_at_mean {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 < p j) (h1 : ∀ j ∈ S, p j < 1)
    {w : ι → ℕ} {r : ℕ} (hr : 1 ≤ r) (hw : ∀ j ∈ S, w j ≤ r) {J : Finset ι} (hJ : J ⊆ S) {m : ℤ}
    (hm : (m : ℝ) = ∑ j ∈ S, p j * w j) :
    |∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j)| ≤
      2 ^ 33 * (r : ℝ) ^ 2 * ∑ A ∈ level S w m, trialWeight S p A := by
  let g : ι → Option (Fin r × Bool) := fun j =>
    if h : 1 ≤ w j ∧ w j ≤ r then some (⟨w j - 1, by omega⟩, decide (j ∈ J)) else none
  let d : Fin r × Bool → ℕ := fun i => i.1 + 1
  let s : Fin r × Bool → Finset ι := fun i => S.filter fun j => g j = some i
  have hg : ∀ j i, g j = some i → w j = d i ∧ (j ∈ J ↔ i.2 = true) := by
    intro j i h
    simp only [g] at h
    split_ifs at h with h'
    · obtain rfl := Option.some.inj h
      refine ⟨?_, by simp⟩
      simp only [d]
      omega
  have hgn : ∀ j ∈ S, g j = none → w j = 0 := by
    intro j hj h
    simp only [g] at h
    split_ifs at h with h'
    have := hw j hj
    omega
  -- sums over trials as sums over groups
  have hfib : ∀ (F : Finset ι) (f : ι → ℝ), F ⊆ S → (∀ j ∈ S, w j = 0 → f j = 0) →
      ∑ j ∈ F, f j = ∑ i, ∑ j ∈ F.filter (fun j => g j = some i), f j := by
    intro F f hF hf
    rw [← Finset.sum_fiberwise F g f, Fintype.sum_option]
    have : ∑ j ∈ F.filter (fun j => g j = none), f j = 0 := Finset.sum_eq_zero fun j hj => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact hf j (hF h2) (hgn j (hF h2) h3)
    rw [this, zero_add]
  have hwt : ∀ A ⊆ S, ((wt w A : ℕ) : ℝ) = ∑ i, (d i : ℝ) * (cnt g A i : ℝ) := by
    intro A hA
    rw [wt, Nat.cast_sum, hfib A (fun j => (w j : ℝ)) hA fun j _ h => by rw [h, Nat.cast_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(hg j i (Finset.mem_filter.1 hj).2).1], Finset.sum_const,
      nsmul_eq_mul, cnt]
    push_cast; ring
  have hwtJ : ∀ A ⊆ S, ((wt w (A ∩ J) : ℕ) : ℝ) =
      ∑ i, if i.2 = true then (d i : ℝ) * (cnt g A i : ℝ) else 0 := by
    intro A hA
    rw [wt, Nat.cast_sum, hfib (A ∩ J) (fun j => (w j : ℝ)) (Finset.inter_subset_left.trans hA)
      fun j _ h => by rw [h, Nat.cast_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have h2 : (A ∩ J).filter (fun j => g j = some i) = A.filter fun j => g j = some i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hg j i h.2).2.2 hi⟩, h.2⟩⟩
      rw [h2, Finset.sum_congr rfl fun j hj => by rw [(hg j i (Finset.mem_filter.1 hj).2).1],
        Finset.sum_const, nsmul_eq_mul, cnt]
      push_cast; ring
    · refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact absurd ((hg j i h3).2.1 (Finset.mem_inter.1 h2).2) hi
  have hmS : ∑ j ∈ S, p j * w j = ∑ i, (d i : ℝ) * trialMean (s i) p := by
    rw [hfib S (fun j => p j * w j) subset_rfl fun j _ h => by rw [h, Nat.cast_zero, mul_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trialMean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(hg j i (Finset.mem_filter.1 hj).2).1]; ring
  have hmJ : ∑ j ∈ J, p j * w j = ∑ i, if i.2 = true then (d i : ℝ) * trialMean (s i) p else 0 := by
    rw [hfib J (fun j => p j * w j) hJ fun j _ h => by rw [h, Nat.cast_zero, mul_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have h2 : J.filter (fun j => g j = some i) = s i := by
        ext j
        simp only [s, Finset.mem_filter]
        exact ⟨fun h => ⟨hJ h.1, h.2⟩, fun h => ⟨(hg j i h.2).2.2 hi, h.2⟩⟩
      rw [h2, trialMean, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(hg j i (Finset.mem_filter.1 hj).2).1]; ring
    · refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact absurd ((hg j i h3).2.1 h2) hi
  have hlev : level S w m = S.powerset.filter fun A => ∑ i, (d i : ℤ) * cnt g A i = m := by
    refine Finset.filter_congr fun A hA => ?_
    have h2 := hwt A (Finset.mem_powerset.1 hA)
    have h3 : ((wt w A : ℕ) : ℤ) = ∑ i, (d i : ℤ) * cnt g A i := by exact_mod_cast h2
    rw [h3]
  have e1 : ∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j) =
      ∑ c ∈ slice s d m, countWeight s p c *
        ∑ i, if i.2 = true then (d i : ℝ) * dev s p c i else 0 := by
    rw [hlev, ← sum_by_counts g p S d m]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [hwtJ A (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1), hmJ, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [dev]; ring
    · ring
  have e2 : ∑ A ∈ level S w m, trialWeight S p A = ∑ c ∈ slice s d m, countWeight s p c := by
    have := sum_by_counts g p S d m fun _ => 1
    simp only [mul_one] at this
    rw [hlev, this]
  rw [e1, e2]
  have hmain := grouped_bound (s := s) (p := p) (d := d) (r := r) (m := m)
    (fun i j hj => h0 j (Finset.mem_filter.1 hj).1) (fun i j hj => h1 j (Finset.mem_filter.1 hj).1) hr
    (fun i => by simp [d]) (fun i => by have := i.1.2; simp only [d]; omega) (by simp [mul_comm]) ?_
    (hm.trans hmS)
  · refine le_trans ?_ hmain
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : i.2 = true
    · simp only [hi, ite_true]
      rw [Finset.sum_congr rfl fun c _ => show countWeight s p c * ((d i : ℝ) * dev s p c i) =
        d i * (countWeight s p c * dev s p c i) by ring, ← Finset.mul_sum, abs_mul, Nat.abs_cast]
    · simp only [hi]
      simp only [Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero, abs_zero]
      positivity
  · intro v
    refine (Finset.card_le_card_of_injOn (fun i => i.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans (by simp)
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, d] at hi hj
    refine Prod.ext (Fin.ext ?_) h
    omega

/-! ## Any total -/

theorem trialWeight_nonneg' {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 ≤ p j) (h1 : ∀ j ∈ S, p j ≤ 1)
    {w : ι → ℕ} {m : ℤ} : 0 ≤ ∑ A ∈ level S w m, trialWeight S p A :=
  Finset.sum_nonneg fun _ hA =>
    trialWeight_nonneg h0 h1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)

/-- The probability after the exponential change with the parameter `x`. -/
def tiltProb (p : ι → ℝ) (w : ι → ℕ) (x : ℝ) (j : ι) : ℝ :=
  p j * x ^ w j / (1 - p j + p j * x ^ w j)

/-- The exponential change does not alter the conditional law, because its factor depends only on
the total. -/
theorem tilt_trialWeight {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 < p j) (h1 : ∀ j ∈ S, p j < 1)
    (w : ι → ℕ) {x : ℝ} (hx : 0 < x) {A : Finset ι} (hA : A ⊆ S) :
    trialWeight S (tiltProb p w x) A =
      x ^ wt w A / (∏ j ∈ S, (1 - p j + p j * x ^ w j)) * trialWeight S p A := by
  have hD : ∀ j ∈ S, 1 - p j + p j * x ^ w j ≠ 0 := fun j hj => by
    have := h0 j hj; have := sub_pos.2 (h1 j hj); positivity
  have e1 : ∏ j ∈ A, tiltProb p w x j =
      (∏ j ∈ A, p j) * x ^ wt w A / ∏ j ∈ A, (1 - p j + p j * x ^ w j) := by
    simp only [tiltProb]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, wt, Finset.prod_pow_eq_pow_sum]
  have e2 : ∏ j ∈ S \ A, (1 - tiltProb p w x j) =
      (∏ j ∈ S \ A, (1 - p j)) / ∏ j ∈ S \ A, (1 - p j + p j * x ^ w j) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := hD j (Finset.mem_sdiff.1 hj).1
    rw [tiltProb]
    field_simp
    ring
  rw [trialWeight, trialWeight, e1, e2, ← Finset.prod_sdiff hA]
  have h2 : ∏ j ∈ A, (1 - p j + p j * x ^ w j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => hD j (hA hj)
  have h3 : ∏ j ∈ S \ A, (1 - p j + p j * x ^ w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj => hD j (Finset.mem_sdiff.1 hj).1
  field_simp

omit [DecidableEq ι] in
/-- The exponential change of the probabilities in Section 6 of the written proof, for a total
strictly between the extreme ones. -/
theorem exists_tilt {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 < p j) (h1 : ∀ j ∈ S, p j < 1)
    (w : ι → ℕ) {m : ℤ} (hm0 : 0 < m) (hm1 : m < wt w S) :
    ∃ x : ℝ, 0 < x ∧ ∑ j ∈ S, tiltProb p w x j * w j = m := by
  set f : ℝ → ℝ := fun x => ∑ j ∈ S, tiltProb p w x j * w j with hf
  set X : ℝ := ∑ j ∈ S, (w j : ℝ) * ((1 - p j) / p j) + 1 with hX
  have hterm : ∀ j ∈ S, 0 ≤ (w j : ℝ) * ((1 - p j) / p j) := fun j hj => by
    have := h0 j hj; have := sub_pos.2 (h1 j hj); positivity
  have hX1 : 1 ≤ X := by have := Finset.sum_nonneg hterm; rw [hX]; linarith
  have hcont : ContinuousOn f (Set.Icc 0 X) := by
    refine continuousOn_finsetSum _ fun j hj => ContinuousOn.mul ?_ continuousOn_const
    unfold tiltProb
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have := h0 j hj; have := sub_pos.2 (h1 j hj); have := hx.1; positivity
  have hf0 : f 0 = 0 := Finset.sum_eq_zero fun j _ => by
    rcases Nat.eq_zero_or_pos (w j) with h | h
    · rw [h, Nat.cast_zero, mul_zero]
    · rw [tiltProb, zero_pow (by omega), mul_zero, zero_div, zero_mul]
  have hfX : (m : ℝ) ≤ f X := by
    have h2 : ∀ j ∈ S, (w j : ℝ) - w j * ((1 - p j) / p j) / X ≤ tiltProb p w X j * w j := by
      intro j hj
      have hp := h0 j hj
      have hq := sub_pos.2 (h1 j hj)
      rcases Nat.eq_zero_or_pos (w j) with h | h
      · simp [h]
      · have hX0 : 0 < X := by linarith
        have h3 : X ≤ X ^ w j := le_self_pow₀ hX1 (by omega)
        have h4 : 1 - (1 - p j) / p j / X ≤ tiltProb p w X j := by
          have h5 : tiltProb p w X j = 1 - (1 - p j) / (1 - p j + p j * X ^ w j) := by
            rw [tiltProb]
            have : 1 - p j + p j * X ^ w j ≠ 0 := by positivity
            field_simp
            ring
          rw [h5, div_div]
          have h6 : (1 - p j) / (1 - p j + p j * X ^ w j) ≤ (1 - p j) / (p j * X) := by
            refine div_le_div_of_nonneg_left hq.le (by positivity) ?_
            nlinarith
          linarith
        have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (w j) : (0 : ℝ) ≤ w j)
        refine le_trans (le_of_eq ?_) this
        ring
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h3
    have h4 : (∑ j ∈ S, (w j : ℝ) * ((1 - p j) / p j)) / X ≤ 1 := by
      rw [div_le_one (by linarith), hX]; linarith
    have h5 : (m : ℝ) + 1 ≤ ∑ j ∈ S, (w j : ℝ) := by
      have : m + 1 ≤ wt w S := hm1
      rw [wt] at this
      exact_mod_cast this
    change (m : ℝ) ≤ ∑ j ∈ S, tiltProb p w X j * w j
    linarith
  obtain ⟨x, hx, hxm⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ X) hcont
    (show (m : ℝ) ∈ Set.Icc (f 0) (f X) from ⟨by rw [hf0]; exact_mod_cast hm0.le, hfX⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, hxm⟩
  rw [← h, hf0] at hxm
  have : m = 0 := by exact_mod_cast hxm.symm
  omega

/-- The step from the mean total to other totals in Section 6 of the written proof. The extreme
totals are treated directly. -/
theorem bernoulli_open {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 < p j) (h1 : ∀ j ∈ S, p j < 1)
    {w : ι → ℕ} {r : ℕ} (hr : 1 ≤ r) (hw : ∀ j ∈ S, w j ≤ r) {J : Finset ι} (hJ : J ⊆ S) (m : ℤ) :
    |∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j)| ≤
      (|(m : ℝ) - ∑ j ∈ S, p j * w j| + 2 ^ 33 * (r : ℝ) ^ 2) *
        ∑ A ∈ level S w m, trialWeight S p A := by
  set Z := ∑ A ∈ level S w m, trialWeight S p A with hZ
  have h0' : ∀ j ∈ S, 0 ≤ p j := fun j hj => (h0 j hj).le
  have h1' : ∀ j ∈ S, p j ≤ 1 := fun j hj => (h1 j hj).le
  have hZ0 : 0 ≤ Z := trialWeight_nonneg' h0' h1'
  have hR : 0 ≤ 2 ^ 33 * (r : ℝ) ^ 2 := by positivity
  -- a constant deviation
  have hconst : ∀ a : ℝ, |a| ≤ |(m : ℝ) - ∑ j ∈ S, p j * w j| →
      (∀ A ∈ level S w m, (wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j = a) →
      |∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j)| ≤
        (|(m : ℝ) - ∑ j ∈ S, p j * w j| + 2 ^ 33 * (r : ℝ) ^ 2) * Z := by
    intro a ha h
    rw [Finset.sum_congr rfl fun A hA => by rw [h A hA], ← Finset.sum_mul, ← hZ, abs_mul,
      abs_of_nonneg hZ0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hZ0
  have hsub : ∀ F G : Finset ι, F ⊆ G → wt w F ≤ wt w G := fun F G h => Finset.sum_le_sum_of_subset h
  by_cases hne : (level S w m).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hZ, hne]; simp
  obtain ⟨A0, hA0⟩ := hne
  obtain ⟨hA0S, hA0m⟩ := Finset.mem_filter.1 hA0
  have hA0S := Finset.mem_powerset.1 hA0S
  have hle := hsub A0 S hA0S
  rcases Nat.eq_zero_or_pos (wt w A0) with hz | hz
  · refine hconst (-∑ j ∈ J, p j * w j) ?_ fun A hA => ?_
    · have : m = 0 := by omega
      rw [this, abs_neg, Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg, abs_of_nonneg]
      · exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j hj _ =>
          mul_nonneg (h0' j hj) (Nat.cast_nonneg _)
      · exact Finset.sum_nonneg fun j hj => mul_nonneg (h0' j hj) (Nat.cast_nonneg _)
      · exact Finset.sum_nonneg fun j hj => mul_nonneg (h0' j (hJ hj)) (Nat.cast_nonneg _)
    · have h2 := (Finset.mem_filter.1 hA).2
      have h3 := hsub (A ∩ J) A Finset.inter_subset_left
      have h4 : wt w (A ∩ J) = 0 := by omega
      rw [h4]; simp
  rcases hle.eq_or_lt with hf | hlt
  · refine hconst (∑ j ∈ J, (1 - p j) * w j) ?_ fun A hA => ?_
    · have h2 : (m : ℝ) - ∑ j ∈ S, p j * w j = ∑ j ∈ S, (1 - p j) * w j := by
        have h3 : (m : ℝ) = ∑ j ∈ S, (w j : ℝ) := by
          rw [← hA0m, hf, wt]; push_cast; rfl
        rw [h3, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, abs_of_nonneg, abs_of_nonneg]
      · exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j hj _ =>
          mul_nonneg (sub_nonneg.2 (h1' j hj)) (Nat.cast_nonneg _)
      · exact Finset.sum_nonneg fun j hj => mul_nonneg (sub_nonneg.2 (h1' j hj)) (Nat.cast_nonneg _)
      · exact Finset.sum_nonneg fun j hj =>
          mul_nonneg (sub_nonneg.2 (h1' j (hJ hj))) (Nat.cast_nonneg _)
    · obtain ⟨hAS, h2⟩ := Finset.mem_filter.1 hA
      have hAS := Finset.mem_powerset.1 hAS
      have h3 : wt w A = wt w S := by omega
      have h4 := Finset.sum_sdiff (f := w) hAS
      have h5 : ∑ j ∈ S \ A, w j = 0 := by unfold wt at h3; omega
      have h6 : wt w (A ∩ J) = wt w J := by
        refine Finset.sum_subset Finset.inter_subset_right fun j hj hjA => ?_
        refine Finset.sum_eq_zero_iff.1 h5 j (Finset.mem_sdiff.2 ⟨hJ hj, fun h => hjA ?_⟩)
        exact Finset.mem_inter.2 ⟨h, hj⟩
      rw [h6, wt]
      push_cast
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨x, hx, hxm⟩ := exists_tilt h0 h1 w (m := m) (by omega) (by omega)
  set q := tiltProb p w x with hq
  have hD : ∀ j ∈ S, 0 < 1 - p j + p j * x ^ w j := fun j hj => by
    have := h0 j hj; have := sub_pos.2 (h1 j hj); positivity
  have hq0 : ∀ j ∈ S, 0 < q j := fun j hj => by
    have := h0 j hj; have := hD j hj
    simp only [hq, tiltProb]; positivity
  have hq1 : ∀ j ∈ S, q j < 1 := fun j hj => by
    simp only [hq, tiltProb]
    rw [div_lt_one (hD j hj)]
    linarith [h1 j hj]
  have hmain := bernoulli_at_mean hq0 hq1 hr hw hJ hxm.symm
  set k : ℝ := x ^ m.toNat / ∏ j ∈ S, (1 - p j + p j * x ^ w j) with hk
  have hk0 : 0 < k := div_pos (pow_pos hx _) (Finset.prod_pos hD)
  have htw : ∀ A ∈ level S w m, trialWeight S q A = k * trialWeight S p A := by
    intro A hA
    obtain ⟨hAS, h2⟩ := Finset.mem_filter.1 hA
    rw [hq, tilt_trialWeight h0 h1 w hx (Finset.mem_powerset.1 hAS), hk]
    congr 3
    omega
  have e1 : ∑ A ∈ level S w m, trialWeight S q A = k * Z := by
    rw [hZ, Finset.mul_sum]; exact Finset.sum_congr rfl htw
  have e2 : ∑ A ∈ level S w m, trialWeight S q A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, q j * w j) =
      k * (∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j) -
        (∑ j ∈ J, q j * w j - ∑ j ∈ J, p j * w j) * Z) := by
    rw [hZ, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [htw A hA]; ring
  rw [e1, e2, abs_mul, abs_of_pos hk0] at hmain
  have h3 : |∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j) -
      (∑ j ∈ J, q j * w j - ∑ j ∈ J, p j * w j) * Z| ≤ 2 ^ 33 * (r : ℝ) ^ 2 * Z :=
    le_of_mul_le_mul_left (by linarith) hk0
  -- all probabilities move in the same direction
  have h4 : |∑ j ∈ J, q j * w j - ∑ j ∈ J, p j * w j| ≤ |(m : ℝ) - ∑ j ∈ S, p j * w j| := by
    rw [← hxm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hmove : ∀ j ∈ S, q j - p j = p j * (1 - p j) * ((x ^ w j - 1) / (1 - p j + p j * x ^ w j)) := by
      intro j hj
      have := (hD j hj).ne'
      simp only [hq, tiltProb]
      field_simp
      ring
    have hsame : ∀ F : ι → ℝ, (∀ j ∈ S, 0 ≤ F j) → |∑ j ∈ J, F j| ≤ |∑ j ∈ S, F j| := by
      intro F hF
      rw [abs_of_nonneg (Finset.sum_nonneg fun j hj => hF j (hJ hj)),
        abs_of_nonneg (Finset.sum_nonneg hF)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun j hj _ => hF j hj
    rcases le_total 1 x with hx1 | hx1
    · refine hsame _ fun j hj => ?_
      rw [← sub_mul, hmove j hj]
      have h5 : 1 ≤ x ^ w j := one_le_pow₀ hx1
      have := h0 j hj; have := sub_pos.2 (h1 j hj); have := hD j hj
      have h6 : 0 ≤ x ^ w j - 1 := by linarith
      positivity
    · have h7 := hsame (fun j => -(q j * w j - p j * w j)) fun j hj => by
        rw [← sub_mul, hmove j hj]
        have h5 : x ^ w j ≤ 1 := pow_le_one₀ hx.le hx1
        have := h0 j hj; have := sub_pos.2 (h1 j hj); have := hD j hj
        have h6 : 0 ≤ 1 - x ^ w j := by linarith
        have h8 : -(p j * (1 - p j) * ((x ^ w j - 1) / (1 - p j + p j * x ^ w j)) * (w j : ℝ)) =
            p j * (1 - p j) * ((1 - x ^ w j) / (1 - p j + p j * x ^ w j)) * w j := by ring
        rw [h8]; positivity
      rwa [Finset.sum_neg_distrib, Finset.sum_neg_distrib, abs_neg, abs_neg] at h7
  have h5 := abs_add_le (∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) -
    ∑ j ∈ J, p j * w j) - (∑ j ∈ J, q j * w j - ∑ j ∈ J, p j * w j) * Z)
    ((∑ j ∈ J, q j * w j - ∑ j ∈ J, p j * w j) * Z)
  rw [sub_add_cancel, abs_mul _ Z, abs_of_nonneg hZ0] at h5
  have h6 := mul_le_mul_of_nonneg_right h4 hZ0
  linarith

/-- The probabilities `0` and `1` are reached by continuity from `bernoulli_open`. -/
theorem bernoulli_bound {S : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ S, 0 ≤ p j) (h1 : ∀ j ∈ S, p j ≤ 1)
    {w : ι → ℕ} {r : ℕ} (hr : 1 ≤ r) (hw : ∀ j ∈ S, w j ≤ r) {J : Finset ι} (hJ : J ⊆ S) (m : ℤ) :
    |∑ A ∈ level S w m, trialWeight S p A * ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, p j * w j)| ≤
      (|(m : ℝ) - ∑ j ∈ S, p j * w j| + 2 ^ 33 * (r : ℝ) ^ 2) *
        ∑ A ∈ level S w m, trialWeight S p A := by
  let P : ℝ → ι → ℝ := fun e j => (1 - e) * p j + e / 2
  have hP0 : P 0 = p := by funext j; simp [P]
  have hcP : ∀ j, Continuous fun e => P e j := fun j => by simp only [P]; fun_prop
  have hcw : ∀ A, Continuous fun e => trialWeight S (P e) A := fun A => by
    unfold trialWeight
    exact (continuous_finsetProd _ fun j _ => hcP j).mul
      (continuous_finsetProd _ fun j _ => continuous_const.sub (hcP j))
  have hcs : ∀ F : Finset ι, Continuous fun e => ∑ j ∈ F, P e j * (w j : ℝ) := fun F =>
    continuous_finsetSum _ fun j _ => (hcP j).mul continuous_const
  have hL : Continuous fun e => |∑ A ∈ level S w m, trialWeight S (P e) A *
      ((wt w (A ∩ J) : ℝ) - ∑ j ∈ J, P e j * w j)| :=
    (continuous_finsetSum _ fun A _ => (hcw A).mul (continuous_const.sub (hcs J))).abs
  have hR : Continuous fun e => (|(m : ℝ) - ∑ j ∈ S, P e j * w j| + 2 ^ 33 * (r : ℝ) ^ 2) *
      ∑ A ∈ level S w m, trialWeight S (P e) A :=
    ((continuous_const.sub (hcs S)).abs.add continuous_const).mul
      (continuous_finsetSum _ fun A _ => hcw A)
  have h2 := hL.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have h3 := hR.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have h4 := le_of_tendsto_of_tendsto h2.tendsto h3.tendsto (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
    refine bernoulli_open (fun j hj => ?_) (fun j hj => ?_) hr hw hJ m
    · have := h0 j hj
      have := mul_nonneg (sub_nonneg.2 he.2.le) this
      simp only [P]; linarith [he.1]
    · have := h1 j hj
      have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 he.2.le)
      simp only [P]; linarith [he.1])
  simpa only [hP0] using h4

end SquareRootThresholdMassActionAccuracyShared

end
