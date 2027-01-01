/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lists of signed integers without a zero-sum sublist

The cancellation fact of Section 5 of the written proof. In a list of signed integers of absolute value
between `1` and `r` without a nonempty sublist of sum zero, the positive or the negative elements have
total at most `2 r²`. The list is given by the absolute values `d i` and the signed multiplicities `a i`.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {K : Type*} [Fintype K]

/-- `z` takes some of the copies that `a` has, with the signs of `a`. -/
def Within (a z : K → ℤ) : Prop :=
  ∀ i, (0 ≤ z i ∧ z i ≤ a i) ∨ (a i ≤ z i ∧ z i ≤ 0)

omit [Fintype K] in
theorem Within.neg {a z : K → ℤ} (h : Within a z) : Within (-a) (-z) := fun i => by
  have := h i
  simp only [Pi.neg_apply]
  omega

/-- One step of the walk towards zero, for a walk that is not positive. -/
theorem walk_step [DecidableEq K] {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    {a : K → ℤ} (hfree : ∀ z, Within a z → ∑ i, (d i : ℤ) * z i = 0 → z = 0) {t : ℕ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (-(r : ℤ)) r) (hc : S.card = t + 1) {z : K → ℤ} (hz : Within a z)
    (hzS : ∑ i, (d i : ℤ) * z i ∈ S) (hzt : ∑ i, |z i| ≤ t)
    (hall : ∀ s ∈ S, ∃ z', Within a z' ∧ ∑ i, (d i : ℤ) * z' i = s ∧ ∀ i, |z' i| ≤ |z i|)
    (hx : ∑ i, (d i : ℤ) * z i ≤ 0) :
    (∃ S' : Finset ℤ, S' ⊆ Finset.Icc (-(r : ℤ)) r ∧ S'.card = t + 1 + 1 ∧ ∃ z, Within a z ∧
      ∑ i, (d i : ℤ) * z i ∈ S' ∧ ∑ i, |z i| ≤ (t + 1 : ℕ) ∧
      ∀ s ∈ S', ∃ z', Within a z' ∧ ∑ i, (d i : ℤ) * z' i = s ∧ ∀ i, |z' i| ≤ |z i|) ∨
    (∑ i, max (a i) 0 ≤ t ∧ ∑ i, |a i| ≤ t + |∑ i, (d i : ℤ) * a i|) := by
  by_cases hex : ∃ i, 0 < a i ∧ z i < a i
  · left
    obtain ⟨i, hi, hzi⟩ := hex
    have hzi0 : 0 ≤ z i := by have := hz i; omega
    set y : K → ℤ := Function.update z i (z i + 1) with hy
    have hyi : y i = z i + 1 := by simp [hy]
    have hyj : ∀ j, j ≠ i → y j = z j := fun j hj => by simp [hy, hj]
    have hyW : Within a y := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [hyi]; omega
      · rw [hyj j hj]; exact hz j
    have hle : ∀ j, |z j| ≤ |y j| := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [hyi, abs_of_nonneg hzi0, abs_of_nonneg (by omega)]; omega
      · rw [hyj j hj]
    have hsum : ∑ j, (d j : ℤ) * y j = ∑ j, (d j : ℤ) * z j + d i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (a := i) _ (fun j => (d j : ℤ) * z j) (Finset.mem_univ i), hyi,
        Finset.sum_congr rfl fun j hj => by rw [hyj j (Finset.ne_of_mem_erase hj)]]
      ring
    have hsum' : ∑ j, |y j| = ∑ j, |z j| + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (a := i) _ (fun j => |z j|) (Finset.mem_univ i), hyi,
        Finset.sum_congr rfl fun j hj => by rw [hyj j (Finset.ne_of_mem_erase hj)],
        abs_of_nonneg hzi0, abs_of_nonneg (by omega : 0 ≤ z i + 1)]
      ring
    have hd1 : (1 : ℤ) ≤ d i := by exact_mod_cast hd i
    have hd2 : (d i : ℤ) ≤ r := by exact_mod_cast hdr i
    have hzr := Finset.mem_Icc.1 (hS hzS)
    have hnot : ∑ j, (d j : ℤ) * y j ∉ S := by
      intro hmem
      obtain ⟨z', hz'W, hz's, hz'le⟩ := hall _ hmem
      have h0 : y - z' = 0 := by
        refine hfree _ (fun j => ?_) ?_
        · have h1 := hyW j
          have h2 := hz'W j
          have h3 := (hz'le j).trans (hle j)
          simp only [Pi.sub_apply]
          rcases le_total 0 (a j) with h | h
          · rw [abs_of_nonneg (by omega : 0 ≤ z' j), abs_of_nonneg (by omega : 0 ≤ y j)] at h3
            omega
          · rw [abs_of_nonpos (by omega : z' j ≤ 0), abs_of_nonpos (by omega : y j ≤ 0)] at h3
            omega
        · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hz's, sub_self]
      have h4 := congrFun h0 i
      have h5 := hz'le i
      simp only [Pi.sub_apply, Pi.zero_apply, hyi] at h4
      rw [abs_of_nonneg hzi0, abs_of_nonneg (by omega : 0 ≤ z' i)] at h5
      omega
    refine ⟨insert (∑ j, (d j : ℤ) * y j) S, ?_, ?_, y, hyW, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · rw [Finset.mem_Icc, hsum]; omega
      · exact hS hs
    · rw [Finset.card_insert_of_notMem hnot, hc]
    · rw [hsum']; push_cast; linarith
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨y, hyW, rfl, fun _ => le_rfl⟩
      · obtain ⟨z', h1, h2, h3⟩ := hall s hs
        exact ⟨z', h1, h2, fun j => (h3 j).trans (hle j)⟩
  · right
    push Not at hex
    have hle : ∀ i, a i ≤ z i := fun i => by
      rcases le_or_gt (a i) 0 with h | h
      · have := hz i; omega
      · exact hex i h
    constructor
    · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hzt
      exact max_le ((hle i).trans (le_abs_self _)) (abs_nonneg _)
    · have h1 : ∑ i, |a i| ≤ ∑ i, |z i| + ∑ i, (d i : ℤ) * (z i - a i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 : |a i| ≤ |z i| + (z i - a i) := by
          have := abs_sub_abs_le_abs_sub (a i) (z i)
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle i))] at this
          linarith
        have h3 : (1 : ℤ) ≤ d i := by exact_mod_cast hd i
        nlinarith [hle i]
      have h4 : ∑ i, (d i : ℤ) * (z i - a i) = ∑ i, (d i : ℤ) * z i - ∑ i, (d i : ℤ) * a i := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      have h5 := neg_abs_le (∑ i, (d i : ℤ) * a i)
      linarith

/-- The cancellation fact of Section 5 of the written proof, by its walk towards zero. The count of
the elements on the other side is needed for the contraction in `Energy.lean`. -/
theorem zero_free_min [DecidableEq K] {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    {a : K → ℤ} (hfree : ∀ z, Within a z → ∑ i, (d i : ℤ) * z i = 0 → z = 0) :
    (∑ i, max (a i) 0 ≤ 2 * r ∨ ∑ i, max (-a i) 0 ≤ 2 * r) ∧
      ∑ i, |a i| ≤ 2 * r + |∑ i, (d i : ℤ) * a i| := by
  by_contra hcon
  have hfree' : ∀ z, Within (-a) z → ∑ i, (d i : ℤ) * z i = 0 → z = 0 := by
    intro z hz h0
    have := hfree (-z) (by simpa using hz.neg) (by simpa using h0)
    simpa using this
  have key : ∀ t : ℕ, t ≤ 2 * r + 1 → ∃ S : Finset ℤ, S ⊆ Finset.Icc (-(r : ℤ)) r ∧
      S.card = t + 1 ∧ ∃ z, Within a z ∧ ∑ i, (d i : ℤ) * z i ∈ S ∧
      ∑ i, |z i| ≤ t ∧
      ∀ s ∈ S, ∃ z', Within a z' ∧ ∑ i, (d i : ℤ) * z' i = s ∧ ∀ i, |z' i| ≤ |z i| := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : Within a 0 := fun i => by simp only [Pi.zero_apply]; omega
      exact ⟨{0}, by simp, rfl, 0, h0, by simp, by simp,
        fun s hs => ⟨0, h0, by simp [Finset.mem_singleton.1 hs], fun _ => le_rfl⟩⟩
    | succ t ih =>
      intro ht
      obtain ⟨S, hS, hc, z, hz, hzS, hzt, hall⟩ := ih (by omega)
      have hb : (t : ℤ) ≤ 2 * r := by omega
      rcases le_total (∑ i, (d i : ℤ) * z i) 0 with hx | hx
      · rcases walk_step hd hdr hfree hS hc hz hzS hzt hall hx with h | h
        · exact h
        · exact absurd ⟨Or.inl (h.1.trans hb), h.2.trans (by linarith)⟩ hcon
      · have hneg : ∀ z : K → ℤ, ∑ i, (d i : ℤ) * (-z) i = -∑ i, (d i : ℤ) * z i := by
          intro z; simp
        have hstep := walk_step (S := S.image Neg.neg) (z := -z) (t := t) hd hdr hfree' ?_ ?_ hz.neg
          ?_ ?_ ?_ ?_
        · rcases hstep with ⟨S', hS', hc', y, hy, hyS, hyt, hally⟩ | h
          · refine ⟨S'.image Neg.neg, ?_, ?_, -y, by simpa using hy.neg, ?_, by simpa using hyt, ?_⟩
            · intro s hs
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
              have := Finset.mem_Icc.1 (hS' hu)
              rw [Finset.mem_Icc]; omega
            · rw [Finset.card_image_of_injective _ neg_injective, hc']
            · rw [hneg]; exact Finset.mem_image_of_mem _ hyS
            · intro s hs
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
              obtain ⟨z', h1, h2, h3⟩ := hally u hu
              exact ⟨-z', by simpa using h1.neg, by rw [hneg, h2], fun i => by simpa using h3 i⟩
          · refine absurd ⟨Or.inr (h.1.trans hb), ?_⟩ hcon
            have h2 := h.2
            rw [hneg, abs_neg] at h2
            simp only [Pi.neg_apply, abs_neg] at h2
            linarith
        · intro s hs
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
          have := Finset.mem_Icc.1 (hS hu)
          rw [Finset.mem_Icc]; omega
        · rw [Finset.card_image_of_injective _ neg_injective, hc]
        · rw [hneg]; exact Finset.mem_image_of_mem _ hzS
        · simpa using hzt
        · intro s hs
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
          obtain ⟨z', h1, h2, h3⟩ := hall u hu
          exact ⟨-z', h1.neg, by rw [hneg, h2], fun i => by simpa using h3 i⟩
        · rw [hneg]; omega
  obtain ⟨S, hS, hc, -⟩ := key (2 * r + 1) le_rfl
  have := Finset.card_le_card hS
  rw [hc, Int.card_Icc] at this
  omega

/-- The size of a list, as a natural number. -/
theorem sum_natAbs_sub_lt {a z : K → ℤ} (hz : Within a z) (hne : z ≠ 0) :
    ∑ i, (a i - z i).natAbs < ∑ i, (a i).natAbs := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  simp only [Pi.zero_apply] at hi
  exact Finset.sum_lt_sum (fun j _ => by have := hz j; omega)
    ⟨i, Finset.mem_univ i, by have := hz i; omega⟩

/-- Repeated cancelling, as in the proof of (11) in the written proof. `exists_contraction` uses it
to bring a rounded move back to the slice. -/
theorem exists_zero_sum_near [DecidableEq K] {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i)
    (hdr : ∀ i, d i ≤ r) (a : K → ℤ) :
    ∃ z, Within a z ∧ ∑ i, (d i : ℤ) * z i = 0 ∧
      ∑ i, |a i - z i| ≤ 2 * r + |∑ i, (d i : ℤ) * a i| := by
  induction hn : ∑ i, (a i).natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hfree : ∀ z, Within a z → ∑ i, (d i : ℤ) * z i = 0 → z = 0
    · refine ⟨0, fun i => by simp only [Pi.zero_apply]; omega, by simp, ?_⟩
      simpa using (zero_free_min hd hdr hfree).2
    · push Not at hfree
      obtain ⟨y, hy, hy0, hne⟩ := hfree
      obtain ⟨z, hz, hz0, hle⟩ := ih _ (hn ▸ sum_natAbs_sub_lt hy hne) (fun i => a i - y i) rfl
      refine ⟨fun i => y i + z i, fun i => ?_, ?_, ?_⟩
      · have h1 := hy i
        have h2 := hz i
        simp only at h2 ⊢
        omega
      · simp only [mul_add, Finset.sum_add_distrib, hy0, hz0, add_zero]
      · simp only [mul_sub, Finset.sum_sub_distrib, hy0, sub_zero] at hle
        simpa only [sub_sub] using hle

/-- Used for large multiplicities, where the length may depend on `r`. -/
theorem exists_short_zero_sum [DecidableEq K] {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i)
    (hdr : ∀ i, d i ≤ r) {a : K → ℤ} (h : ∃ z, Within a z ∧ ∑ i, (d i : ℤ) * z i = 0 ∧ z ≠ 0) :
    ∃ z, Within a z ∧ ∑ i, (d i : ℤ) * z i = 0 ∧ z ≠ 0 ∧ ∑ i, |z i| ≤ 3 * r + 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ z, Within a z ∧ ∑ i, (d i : ℤ) * z i = 0 ∧ z ≠ 0 ∧
      ∑ i, (z i).natAbs = n := by
    obtain ⟨z, h1, h2, h3⟩ := h
    exact ⟨_, z, h1, h2, h3, rfl⟩
  obtain ⟨z, hz, hz0, hne, hn⟩ := Nat.find_spec hex
  refine ⟨z, hz, hz0, hne, ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  simp only [Pi.zero_apply] at hi
  set e : K → ℤ := Pi.single i (z i).sign with he
  have hei : e i = (z i).sign := by simp [he]
  have hej : ∀ j, j ≠ i → e j = 0 := fun j hj => by simp [he, hj]
  have hsign : (0 < z i ∧ (z i).sign = 1) ∨ (z i < 0 ∧ (z i).sign = -1) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩
    · exact Or.inl ⟨h, Int.sign_eq_one_of_pos h⟩
  have hfree : ∀ y, Within (fun j => z j - e j) y → ∑ j, (d j : ℤ) * y j = 0 → y = 0 := by
    intro y hy hy0
    by_contra hyne
    have hyz : Within z y := fun j => by
      have h1 := hy j
      by_cases hj : j = i
      · subst hj; simp only [hei] at h1; omega
      · simpa only [hej j hj, sub_zero] using h1
    have hya : Within a y := fun j => by
      have h1 := hyz j
      have h2 := hz j
      omega
    have hmin := Nat.find_min' hex ⟨y, hya, hy0, hyne, rfl⟩
    rw [← hn] at hmin
    refine absurd hmin (not_le.2 (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
    · have := hyz j; omega
    · have h1 := hy i
      simp only [hei] at h1
      omega
  have h1 := (zero_free_min hd hdr hfree).2
  have h2 : ∑ j, (d j : ℤ) * (z j - e j) = -((d i : ℤ) * (z i).sign) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hz0, zero_sub]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hej j hj, mul_zero]) (by simp), hei]
  have h3 : |(d i : ℤ) * (z i).sign| ≤ r := by
    have : (d i : ℤ) ≤ r := by exact_mod_cast hdr i
    rcases hsign with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [this]
  have h4 : ∑ j, |z j| ≤ ∑ j, |z j - e j| + 1 := by
    have h5 : ∑ j ∈ Finset.univ.erase i, |z j - e j| = ∑ j ∈ Finset.univ.erase i, |z j| :=
      Finset.sum_congr rfl fun j hj => by rw [hej j (Finset.ne_of_mem_erase hj), sub_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => |z j - e j|) (Finset.mem_univ i), hei, h5]
    have : |z i| ≤ |z i - (z i).sign| + 1 := by
      have h6 := abs_sub_abs_le_abs_sub (z i) (z i - (z i).sign)
      have h7 : |z i - (z i - (z i).sign)| = 1 := by
        rw [sub_sub_cancel]
        rcases hsign with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp
      linarith
    linarith
  rw [h2, abs_neg] at h1
  linarith

end SquareRootThresholdMassActionAccuracyShared
