/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Rounding with a cost

Numbers in `[0, 1]` are rounded to `0` or `1` so that one weighted sum changes by at most the largest
absolute value of its weights and a second weighted sum, the cost, whose weights are nonnegative, does not
grow. Two fractional numbers are moved along the line
that keeps the first sum, in the direction in which the cost does not grow, until one of them is `0` or `1`.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

/-- A number in `[0, 1]` that moves with speed `u ≠ 0` reaches `0` or `1`. -/
theorem exists_hit {x u : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hu : u ≠ 0) :
    ∃ s, 0 ≤ s ∧ (x + s * u = 0 ∨ x + s * u = 1) ∧ ∀ t, 0 ≤ t → t ≤ s → 0 ≤ x + t * u ∧ x + t * u ≤ 1 := by
  rcases lt_or_gt_of_ne hu with h | h
  · refine ⟨x / -u, div_nonneg h0 (by linarith), Or.inl (by field_simp; ring), fun t ht hts => ?_⟩
    rw [le_div_iff₀ (by linarith)] at hts
    exact ⟨by linarith, by nlinarith⟩
  · refine ⟨(1 - x) / u, div_nonneg (by linarith) h.le, Or.inr (by field_simp; ring),
      fun t ht hts => ?_⟩
    rw [le_div_iff₀ h] at hts
    exact ⟨by nlinarith [mul_nonneg ht h.le], by linarith⟩

/-- Two fractional numbers become one. -/
theorem merge_two {x y a b c e : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hc : 0 ≤ c)
    (he : 0 ≤ e) : ∃ x' y' : ℝ, (0 ≤ x' ∧ x' ≤ 1) ∧ (0 ≤ y' ∧ y' ≤ 1) ∧
      a * x' + b * y' = a * x + b * y ∧ c * x' + e * y' ≤ c * x + e * y ∧
      ((x' = 0 ∨ x' = 1) ∨ (y' = 0 ∨ y' = 1)) := by
  by_cases ha : a = 0
  · exact ⟨0, y, by norm_num, hy, by simp [ha], by nlinarith [mul_nonneg hc hx.1], by simp⟩
  by_cases hb : b = 0
  · exact ⟨x, 0, hx, by norm_num, by simp [hb], by nlinarith [mul_nonneg he hy.1], by simp⟩
  have key : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → a * u + b * v = 0 → c * u + e * v ≤ 0 →
      ∃ x' y' : ℝ, (0 ≤ x' ∧ x' ≤ 1) ∧ (0 ≤ y' ∧ y' ≤ 1) ∧
      a * x' + b * y' = a * x + b * y ∧ c * x' + e * y' ≤ c * x + e * y ∧
      ((x' = 0 ∨ x' = 1) ∨ (y' = 0 ∨ y' = 1)) := by
    intro u v hu hv h1 h2
    obtain ⟨s, hs, hs1, hs2⟩ := exists_hit hx.1 hx.2 hu
    obtain ⟨t, ht, ht1, ht2⟩ := exists_hit hy.1 hy.2 hv
    rcases le_total s t with h | h
    · exact ⟨x + s * u, y + s * v, hs2 s hs le_rfl, ht2 s hs h, by linear_combination s * h1,
        by nlinarith, Or.inl hs1⟩
    · exact ⟨x + t * u, y + t * v, hs2 t ht h, ht2 t ht le_rfl, by linear_combination t * h1,
        by nlinarith, Or.inr ht1⟩
  rcases le_total (c * b + e * (-a)) 0 with h | h
  · exact key b (-a) hb (neg_ne_zero.2 ha) (by ring) h
  · exact key (-b) a (neg_ne_zero.2 hb) ha (by ring) (by linarith)

/-- All but one of the numbers are rounded. -/
theorem round_all_but_one {K : Type*} [DecidableEq K] (s : Finset K) (x a c : K → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hc : ∀ i, 0 ≤ c i) (i0 : K) (hi0 : i0 ∉ s) (x0 : ℝ)
    (hx0 : 0 ≤ x0 ∧ x0 ≤ 1) :
    ∃ (y : K → ℝ) (i : K), i ∈ insert i0 s ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      (∀ j ∈ insert i0 s, j ≠ i → y j = 0 ∨ y j = 1) ∧
      ∑ j ∈ insert i0 s, a j * y j = a i0 * x0 + ∑ j ∈ s, a j * x j ∧
      ∑ j ∈ insert i0 s, c j * y j ≤ c i0 * x0 + ∑ j ∈ s, c j * x j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => x0, i0, by simp, fun _ => hx0, ?_, by simp, by simp⟩
    intro j hj hne
    simp at hj
    exact absurd hj hne
  | insert k s hk ih =>
    have hki0 : k ≠ i0 := fun h => hi0 (by simp [h])
    obtain ⟨y, i, hi, hy, hy1, hy2, hy3⟩ := ih fun h => hi0 (Finset.mem_insert_of_mem h)
    have hkS : k ∉ insert i0 s := by simp [hki0, hk]
    have hik : i ≠ k := fun h => hkS (h ▸ hi)
    obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := merge_two (a := a i) (b := a k) (hy i) (hx k) (hc i) (hc k)
    let w : K → ℝ := Function.update (Function.update y i u) k v
    have hwk : w k = v := by simp [w]
    have hwi : w i = u := by simp [w, hik]
    have hwj : ∀ j, j ≠ k → j ≠ i → w j = y j := fun j h h' => by simp [w, h, h']
    have hsum : ∀ b : K → ℝ, ∑ j ∈ insert i0 (insert k s), b j * w j =
        (b i * u + b k * v) + (∑ j ∈ insert i0 s, b j * y j - b i * y i) := by
      intro b
      rw [Finset.insert_comm, Finset.sum_insert hkS, hwk, ← Finset.add_sum_erase _ _ hi, hwi,
        ← Finset.add_sum_erase _ (fun j => b j * y j) hi,
        Finset.sum_congr rfl fun j hj => by
          rw [hwj j (fun h => hkS (h ▸ Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)]]
      ring
    have hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := by
      intro j
      by_cases h : j = k
      · rw [h, hwk]; exact hv
      · by_cases h' : j = i
        · rw [h', hwi]; exact hu
        · rw [hwj j h h']; exact hy j
    have hsk : ∀ b : K → ℝ, ∑ j ∈ insert k s, b j * x j = b k * x k + ∑ j ∈ s, b j * x j :=
      fun b => Finset.sum_insert hk
    rcases h3 with h3 | h3
    · refine ⟨w, k, by simp, hw, ?_, ?_, ?_⟩
      · intro j hj hne
        by_cases h' : j = i
        · rw [h', hwi]; exact h3
        · rw [hwj j hne h']
          refine hy1 j ?_ h'
          simp only [Finset.mem_insert] at hj ⊢
          tauto
      · rw [hsum, hsk]; linarith
      · rw [hsum, hsk]; linarith
    · refine ⟨w, i, ?_, hw, ?_, ?_, ?_⟩
      · rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi
      · intro j hj hne
        by_cases h' : j = k
        · rw [h', hwk]; exact h3
        · rw [hwj j h' hne]
          refine hy1 j ?_ hne
          simp only [Finset.mem_insert] at hj ⊢
          tauto
      · rw [hsum, hsk]; linarith
      · rw [hsum, hsk]; linarith

/-- Used in `exists_contraction`: the first sum is the weighted total, and the cost is the loss of
probability near the mean. -/
theorem exists_rounding {K : Type*} [Fintype K] [DecidableEq K] (x a c : K → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hc : ∀ i, 0 ≤ c i) (ha : ∀ i, |a i| ≤ r) :
    ∃ e : K → ℤ, (∀ i, e i = 0 ∨ e i = 1) ∧ |∑ i, a i * e i - ∑ i, a i * x i| ≤ r ∧
      ∑ i, c i * e i ≤ ∑ i, c i * x i := by
  classical
  rcases isEmpty_or_nonempty K with h | ⟨⟨i0⟩⟩
  · exact ⟨0, by simp, by simpa using hr, by simp⟩
  obtain ⟨y, i, -, hy, hy1, hy2, hy3⟩ := round_all_but_one (Finset.univ.erase i0) x a c hx hc i0
    (by simp) (x i0) (hx i0)
  rw [Finset.insert_erase (Finset.mem_univ i0)] at hy1 hy2 hy3
  rw [Finset.add_sum_erase _ (fun j => a j * x j) (Finset.mem_univ i0)] at hy2
  rw [Finset.add_sum_erase _ (fun j => c j * x j) (Finset.mem_univ i0)] at hy3
  let e : K → ℤ := fun j => if j = i then 0 else if y j = 1 then 1 else 0
  have hei : e i = 0 := by simp [e]
  have hej : ∀ j, j ≠ i → (e j : ℝ) = y j := by
    intro j hj
    rcases hy1 j (Finset.mem_univ j) hj with h | h <;> simp [e, hj, h]
  have hsum : ∀ b : K → ℝ, ∑ j, b j * e j = ∑ j, b j * y j - b i * y i := by
    intro b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => b j * y j) (Finset.mem_univ i), hei,
      Finset.sum_congr rfl fun j hj => by rw [hej j (Finset.ne_of_mem_erase hj)]]
    push_cast
    ring
  refine ⟨e, fun j => ?_, ?_, ?_⟩
  · simp only [e]; split_ifs <;> simp
  · rw [hsum, hy2, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (hy i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hy i).2).trans (ha i)
  · rw [hsum]
    have := mul_nonneg (hc i) (hy i).1
    linarith

end SquareRootThresholdMassActionAccuracyShared
