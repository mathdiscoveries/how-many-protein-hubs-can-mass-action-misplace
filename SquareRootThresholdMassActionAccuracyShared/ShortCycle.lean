/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# A short closed walk with distinct steps

In `ZMod N` every point `x` has a set `D x` of allowed steps, at least `N / k` of them. If `N` is large in
terms of `k`, then there is a closed walk of at most `16 k²` steps in which no step value is used twice.
Among `16 k²` points chosen at random, every point has an allowed step to another chosen point, and the
differences of the chosen points are distinct, with positive probability. The proof counts the choices.
This replaces the Fourier part of the written proof when many weights are active.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {N q : ℕ} [NeZero N]

/-- The choices for which no other chosen point is one allowed step away from the point `i`. -/
theorem card_isolated_le (D : ZMod N → Finset (ZMod N)) {a : ℕ} (hD : ∀ x, a ≤ (D x).card)
    (i : Fin q) :
    (Finset.univ.filter fun f : Fin q → ZMod N => ∀ j, j ≠ i → f j - f i ∉ D (f i)).card ≤
      N * (N - a) ^ (q - 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin q → ZMod N => f i) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have hN : (Finset.univ : Finset (ZMod N)).card = N := by rw [Finset.card_univ, ZMod.card]
  refine (Finset.sum_le_card_nsmul _ _ ((N - a) ^ (q - 1)) fun v _ => ?_).trans (by simp [hN])
  have hsub : (Finset.univ.filter fun f : Fin q → ZMod N => ∀ j, j ≠ i → f j - f i ∉ D (f i)).filter
      (fun f => f i = v) ⊆ Fintype.piFinset fun j => if j = i then {v} else
        Finset.univ.filter fun w => w - v ∉ D v := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simp [hf.2]
    · have := hf.1 j hj
      rw [hf.2] at this
      simp [hj, this]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]]
  simp only [ite_true, Finset.card_singleton, one_mul, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left ?_ _
  have h1 : (Finset.univ.filter fun w => w - v ∉ D v).card + (D v).card ≤ N := by
    have h2 : (Finset.univ.filter fun w => w - v ∈ D v).card = (D v).card := by
      refine Finset.card_bij (fun w _ => w - v) (by simp) (fun a _ b _ h => by simpa using h) ?_
      intro b hb
      exact ⟨b + v, by simpa using hb, by simp⟩
    rw [← h2, add_comm, Finset.card_filter_add_card_filter_not, hN]
  have := hD v
  omega

/-- If the value at `k` is one of two once the other values are known, then the set is small. -/
theorem card_two_valued_le (S : Finset (Fin q → ZMod N)) (k : Fin q)
    (h : ∀ f : Fin q → ZMod N, (Finset.univ.filter fun v => Function.update f k v ∈ S).card ≤ 2) :
    S.card ≤ 2 * N ^ (q - 1) := by
  classical
  let R : (Fin q → ZMod N) → ({j : Fin q // j ≠ k} → ZMod N) := fun f j => f j
  have h1 := Finset.card_le_mul_card_image (f := R) S 2 fun g hg => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    refine (Finset.card_le_card_of_injOn (fun f' => f' k) ?_ ?_).trans (h f)
    · intro f' hf'
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hf'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      convert hf'.1
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simpa [hj] using (congrFun hf'.2 ⟨j, hj⟩).symm
    · intro f1 hf1 f2 hf2 h12
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hf1 hf2
      funext j
      by_cases hj : j = k
      · subst hj; exact h12
      · exact congrFun (hf1.2.trans hf2.2.symm) ⟨j, hj⟩
  refine h1.trans (Nat.mul_le_mul_left 2 ((Finset.card_le_univ _).trans (le_of_eq ?_)))
  simp [ZMod.card]

theorem card_double_le (c : ZMod N) : (Finset.univ.filter fun v : ZMod N => v + v = c).card ≤ 2 := by
  classical
  by_cases hne : (Finset.univ.filter fun v : ZMod N => v + v = c).Nonempty
  · obtain ⟨w, hw⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine (Finset.card_le_card_of_injOn (fun v => (v - w).val) (t := {0, N / 2}) ?_ ?_).trans
      Finset.card_le_two
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      have h0 : (v - w) + (v - w) = 0 := by rw [← sub_eq_zero.2 (hv.trans hw.symm)]; ring
      have h1 : (((v - w).val + (v - w).val : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact h0
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 := ZMod.val_lt (v - w)
      obtain ⟨m, hm⟩ := h1
      have hm2 : m < 2 := by
        by_contra hcon
        push Not at hcon
        have := Nat.mul_le_mul_left N hcon
        omega
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      interval_cases m <;> omega
    · intro v _ v' _ h
      have := ZMod.val_injective N h
      simpa using this
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- The choices with two equal differences. -/
theorem card_collision_le {i i' j j' : Fin q} (h1 : i ≠ i') (h2 : i ≠ j) (h3 : i' ≠ j') :
    (Finset.univ.filter fun f : Fin q → ZMod N => f j - f i = f j' - f i').card ≤
      2 * N ^ (q - 1) := by
  classical
  have hone : ∀ (P : ZMod N → Prop) [DecidablePred P] (c : ZMod N), (∀ v, P v → v = c) →
      (Finset.univ.filter P).card ≤ 2 := by
    intro P _ c h
    refine (Finset.card_le_card (t := {c}) fun v hv => ?_).trans (by simp)
    simpa using h v (Finset.mem_filter.1 hv).2
  by_cases hj : j' = j
  · subst hj
    refine card_two_valued_le _ i fun f => hone _ (f i') fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
      Function.update_of_ne h1.symm, Function.update_of_ne h2.symm] at hv
    exact sub_right_injective hv
  · by_cases hji : j' = i
    · subst hji
      by_cases hij : j = i'
      · subst hij
        refine card_two_valued_le _ j fun f => ?_
        refine (Finset.card_le_card fun v hv => ?_).trans (card_double_le (f j' + f j'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
          Function.update_of_ne h1] at hv ⊢
        linear_combination hv
      · refine card_two_valued_le _ j fun f => hone _ (f j' + f j' - f i') fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
          Function.update_of_ne h2, Function.update_of_ne (Ne.symm hij)] at hv
        linear_combination hv
    · refine card_two_valued_le _ j' fun f => hone _ (f j - f i + f i') fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        Function.update_of_ne h3, Function.update_of_ne (Ne.symm hj),
        Function.update_of_ne (Ne.symm hji)] at hv
      linear_combination -hv

/-- The closed walk, from the count of the choices. -/
theorem exists_closed_walk (D : ZMod N → Finset (ZMod N)) {a : ℕ} (hD : ∀ x, a ≤ (D x).card)
    (hq : 1 ≤ q) (hcount : q * (N * (N - a) ^ (q - 1)) + q ^ 4 * (2 * N ^ (q - 1)) < N ^ q) :
    ∃ (n : ℕ) (x : ℕ → ZMod N), 1 ≤ n ∧ n ≤ q ∧ x n = x 0 ∧
      (∀ t, x (t + 1) - x t ∈ D (x t)) ∧
      ∀ s < n, ∀ t < n, x (s + 1) - x s = x (t + 1) - x t → s = t := by
  classical
  let B1 : Finset (Fin q → ZMod N) := Finset.univ.biUnion fun i : Fin q =>
    Finset.univ.filter fun f => ∀ j, j ≠ i → f j - f i ∉ D (f i)
  let I : Finset (Fin q × Fin q × Fin q × Fin q) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2
  let B2 : Finset (Fin q → ZMod N) := I.biUnion fun t =>
    Finset.univ.filter fun f => f t.2.2.1 - f t.1 = f t.2.2.2 - f t.2.1
  have hB1 : B1.card ≤ q * (N * (N - a) ^ (q - 1)) := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => card_isolated_le D hD i).trans ?_
    simp
  have hB2 : B2.card ≤ q ^ 4 * (2 * N ^ (q - 1)) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (2 * N ^ (q - 1)) fun t ht => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 ht).2
      exact card_collision_le h1 h2 h3
    · refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (le_of_eq ?_))
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
  have hex : ∃ f : Fin q → ZMod N, f ∉ B1 ∪ B2 := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun f _ => hcon f : (Finset.univ : Finset (Fin q → ZMod N)) ⊆ _)
    have h2 := Finset.card_union_le B1 B2
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    omega
  obtain ⟨f, hf⟩ := hex
  rw [Finset.mem_union, not_or] at hf
  have hnext : ∀ i : Fin q, ∃ j, j ≠ i ∧ f j - f i ∈ D (f i) := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hf.1 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hcon⟩⟩)
  have hcol : ∀ i i' j j', i ≠ i' → i ≠ j → i' ≠ j' → f j - f i ≠ f j' - f i' := by
    intro i i' j j' h1 h2 h3 h
    exact hf.2 (Finset.mem_biUnion.2 ⟨(i, i', j, j'), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      h1, h2, h3⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  choose next hne hstep using hnext
  let i0 : Fin q := ⟨0, hq⟩
  obtain ⟨s, t, hst, heq⟩ : ∃ s t : ℕ, s < t ∧ next^[s] i0 = next^[t] i0 := by
    obtain ⟨s, t, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => next^[n] i0
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨s, t, h', h⟩
    · exact ⟨t, s, h', h.symm⟩
  set y := next^[s] i0 with hy
  have hper : Function.IsPeriodicPt next (t - s) y := by
    change next^[t - s] y = y
    rw [hy, ← Function.iterate_add_apply, Nat.sub_add_cancel hst.le, ← heq]
  have hpos : 0 < Function.minimalPeriod next y := hper.minimalPeriod_pos (by omega)
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := next) (x := y)
  refine ⟨Function.minimalPeriod next y, fun t => f (next^[t] y), hpos, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod next y))
      (t := Finset.univ) (fun n => next^[n] y) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (by simpa using hinj)
    simpa using this
  · change f (next^[Function.minimalPeriod next y] y) = f y
    rw [Function.iterate_minimalPeriod]
  · intro t
    change f (next^[t + 1] y) - f (next^[t] y) ∈ _
    rw [Function.iterate_succ_apply']
    exact hstep _
  · intro s hs t ht h
    change f (next^[s + 1] y) - f (next^[s] y) = f (next^[t + 1] y) - f (next^[t] y) at h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    by_contra hcon
    exact hcol _ _ _ _ (fun h' => hcon (hinj hs ht h')) (hne _).symm (hne _).symm h

/-- The count for `16 k²` points. -/
theorem count_lt {N k a : ℕ} (hk : 1 ≤ k) (ha : N ≤ k * a) (haN : a ≤ N)
    (hN : 8 * (16 * k ^ 2) ^ 4 ≤ N) :
    16 * k ^ 2 * (N * (N - a) ^ (16 * k ^ 2 - 1)) +
      (16 * k ^ 2) ^ 4 * (2 * N ^ (16 * k ^ 2 - 1)) < N ^ (16 * k ^ 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : 1 ≤ 16 * k ^ 2 := by nlinarith
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  set m := 16 * k ^ 2 - 1 with hm
  have hqm : 16 * k ^ 2 = m + 1 := by omega
  have hmR : (m : ℝ) = 16 * (k : ℝ) ^ 2 - 1 := by
    rw [hm, Nat.cast_sub hq1]; push_cast; ring
  have h1 : ((N - a : ℕ) : ℝ) ≤ N * Real.exp (-(1 / k)) := by
    rw [Nat.cast_sub haN]
    have h2 : (N : ℝ) ≤ k * a := by exact_mod_cast ha
    have h3 : (N : ℝ) / k ≤ a := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 := Real.add_one_le_exp (-(1 / (k : ℝ)))
    have h5 : (N : ℝ) * (-(1 / k) + 1) ≤ N * Real.exp (-(1 / k)) := by gcongr
    have h6 : (N : ℝ) * (-(1 / k) + 1) = N - N / k := by ring
    linarith
  have h2 : ((N - a : ℕ) : ℝ) ^ m ≤ N ^ m * Real.exp (-(15 * k)) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [hmR]
    have : (16 * (k : ℝ) ^ 2 - 1) * -(1 / k) = -(16 * k) + 1 / k := by field_simp; ring
    have h7 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    linarith
  have h3 : 16 * (k : ℝ) ^ 2 * Real.exp (-(15 * k)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := Real.quadratic_le_exp_of_nonneg (x := 15 * (k : ℝ)) (by positivity)
    nlinarith
  have h4 : (8 : ℝ) * (16 * k ^ 2) ^ 4 ≤ N := by exact_mod_cast hN
  have hgoal : (16 * k ^ 2 * (N * (N - a : ℕ) ^ m) + (16 * k ^ 2) ^ 4 * (2 * N ^ m) : ℝ) <
      N ^ (m + 1) := by
    have h5 : (16 * k ^ 2 * (N * (N - a : ℕ) ^ m) : ℝ) ≤ 1 / 2 * N ^ (m + 1) := by
      calc (16 * k ^ 2 * (N * (N - a : ℕ) ^ m) : ℝ)
          ≤ 16 * k ^ 2 * (N * (N ^ m * Real.exp (-(15 * k)))) := by gcongr
        _ = 16 * k ^ 2 * Real.exp (-(15 * k)) * N ^ (m + 1) := by ring
        _ ≤ 1 / 2 * N ^ (m + 1) := by gcongr
    have h6 : ((16 * k ^ 2) ^ 4 * (2 * N ^ m) : ℝ) ≤ 1 / 4 * N ^ (m + 1) := by
      have h7 := mul_le_mul_of_nonneg_right h4 (pow_pos hN0 m).le
      have h8 : (N : ℝ) ^ (m + 1) = N * N ^ m := by rw [pow_succ]; ring
      rw [h8]
      linarith
    have := pow_pos hN0 (m + 1)
    linarith
  have hgoal' : 16 * k ^ 2 * (N * (N - a) ^ m) + (16 * k ^ 2) ^ 4 * (2 * N ^ m) < N ^ (m + 1) := by
    exact_mod_cast hgoal
  rwa [← hqm] at hgoal'

/-- The main result of this module. A point of the walk is a residue, and a step is the residue of a
weight. -/
theorem exists_short_closed_walk {k : ℕ} (hk : 1 ≤ k) (hN : 8 * (16 * k ^ 2) ^ 4 ≤ N)
    (D : ZMod N → Finset (ZMod N)) (hD : ∀ x, N ≤ k * (D x).card) :
    ∃ (n : ℕ) (x : ℕ → ZMod N), 1 ≤ n ∧ n ≤ 16 * k ^ 2 ∧ x n = x 0 ∧
      (∀ t, x (t + 1) - x t ∈ D (x t)) ∧
      ∀ s < n, ∀ t < n, x (s + 1) - x s = x (t + 1) - x t → s = t := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ (fun x => (D x).card)
    ⟨0, Finset.mem_univ _⟩
  refine exists_closed_walk D (a := (D x0).card) (fun x => hx0 x (Finset.mem_univ x)) (by nlinarith) ?_
  refine count_lt hk (hD x0) ?_ hN
  simpa [ZMod.card] using Finset.card_le_univ (D x0)

end SquareRootThresholdMassActionAccuracyShared
