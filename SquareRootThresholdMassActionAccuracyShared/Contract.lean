/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Slope
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

/-!
# Moving a number of successes halfway to its mean

The success probabilities are strictly between `0` and `1`. If a value `c` of the number of successes, between
`0` and the number of trials, is moved by about half its distance to the mean, then its probability grows by
the factor `exp (energy / 4)`, up to a constant factor and a factor that depends only on the error of the
move. Values closer than `1` to the mean need care: one step past the mean can lower the probability, and
the logarithm of the loss is at most `4 / y` for a value at distance `y`.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-! ## Sums over the values and reflection -/

theorem sum_PB_mul (s : Finset ι) (p : ι → ℝ) (h : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) s.card, h k * PB s p k =
      ∑ A ∈ s.powerset, h A.card * trialWeight s p A := by
  simp only [PB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_eq_single (A.card : ℤ)]
  · simp
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), mul_zero]
  · intro hk
    have := Finset.card_le_card (Finset.mem_powerset.1 hA)
    exact absurd (Finset.mem_Icc.2 ⟨by omega, by exact_mod_cast this⟩) hk

theorem sum_card_mul_trialWeight (s : Finset ι) (p : ι → ℝ) :
    ∑ A ∈ s.powerset, (A.card : ℝ) * trialWeight s p A = trialMean s p := by
  induction s using Finset.induction_on with
  | empty => simp [trialMean]
  | insert j s hj ih =>
    have hm : trialMean (insert j s) p = p j + trialMean s p := Finset.sum_insert hj
    rw [Finset.sum_powerset_insert hj, hm, ← ih]
    have h1 : ∀ A ∈ s.powerset, (A.card : ℝ) * trialWeight (insert j s) p A =
        (1 - p j) * (A.card * trialWeight s p A) := fun A hA => by
      rw [trialWeight_insert_left hj p (Finset.mem_powerset.1 hA)]; ring
    have h2 : ∀ A ∈ s.powerset, ((insert j A).card : ℝ) * trialWeight (insert j s) p (insert j A) =
        p j * (A.card * trialWeight s p A) + p j * trialWeight s p A := fun A hA => by
      rw [trialWeight_insert_right hj p (Finset.mem_powerset.1 hA),
        Finset.card_insert_of_notMem fun h => hj (Finset.mem_powerset.1 hA h)]
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_trialWeight]
    ring

theorem PB_le_one {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 ≤ p j) (h1 : ∀ j ∈ s, p j ≤ 1) (c : ℤ) :
    PB s p c ≤ 1 := by
  rw [← sum_trialWeight s p]
  refine Finset.sum_le_sum fun A hA => ?_
  split_ifs
  · exact le_rfl
  · exact trialWeight_nonneg h0 h1 (Finset.mem_powerset.1 hA)

theorem PB_reflect (s : Finset ι) (p : ι → ℝ) (c : ℤ) :
    PB s (fun j => 1 - p j) (s.card - c) = PB s p c := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp only [PB_empty, Finset.card_empty, Nat.cast_zero, zero_sub, neg_eq_zero]
  | insert j s hj ih =>
    rw [PB_insert hj, PB_insert hj, Finset.card_insert_of_notMem hj, ← ih c, ← ih (c - 1)]
    push_cast
    rw [show (s.card : ℤ) + 1 - c = s.card - (c - 1) by ring,
      show (s.card : ℤ) - (c - 1) - 1 = s.card - c by ring]
    ring

omit [DecidableEq ι] in
theorem trialMean_reflect (s : Finset ι) (p : ι → ℝ) :
    trialMean s (fun j => 1 - p j) = s.card - trialMean s p := by simp [trialMean]

omit [DecidableEq ι] in
theorem trialVar_reflect (s : Finset ι) (p : ι → ℝ) :
    trialVar s (fun j => 1 - p j) = trialVar s p :=
  Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem trialMean_nonneg {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) : 0 ≤ trialMean s p :=
  Finset.sum_nonneg fun j hj => (h0 j hj).le

/-! ## Steps towards the mean from above -/

section

variable {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)

include h0 h1 in
theorem ratio_above {c : ℤ} (hc1 : 1 ≤ c) (hc2 : c ≤ s.card) :
    (c : ℝ) - trialMean s p - 1 ≤ trialVar s p * (PB s p (c - 1) / PB s p c - 1) := by
  have hx : 0 < PB s p (c - 1) / PB s p c :=
    div_pos (PB_pos h0 h1 (by omega) (by omega)) (PB_pos h0 h1 (by omega) hc2)
  have a := (tiltMean_bounds s h0 h1 hx).2
  have b := le_tiltMean h0 h1 (c := c - 1) (by omega) (by omega)
  rw [sub_add_cancel] at b
  push_cast at b
  linarith

include h0 h1 in
/-- The steps down that stay above the mean, for `contract_above`. The product of the ratios of
neighbouring probabilities replaces the telescoping sum of logarithms in the proof of (11). -/
theorem PB_descend {c : ℤ} (hc : c ≤ s.card) (z : ℕ) (hz : (z : ℝ) ≤ c - trialMean s p) :
    0 ≤ c - z ∧ PB s p c * Real.exp ((z * (c - trialMean s p) - z * (z + 1) / 2) /
      (trialVar s p + (c - trialMean s p))) ≤ PB s p (c - z) := by
  have hm := trialMean_nonneg h0
  have hc0 : 0 ≤ c - z := by
    have : (0 : ℝ) ≤ ((c - z : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨hc0, ?_⟩
  clear hc0
  induction z with
  | zero => simp
  | succ z ih =>
    push_cast at hz ⊢
    have ih := ih (by linarith)
    have hc1 : 1 ≤ c - z := by
      have : (1 : ℝ) ≤ ((c - z : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hc
      omega
    have hv := trialVar_pos h0 h1 hne
    have a := ratio_above h0 h1 hc1 (by omega)
    have hP := PB_pos h0 h1 (c := c - z) (by omega) (by omega)
    set v := trialVar s p
    set y := (c : ℝ) - trialMean s p with hy
    push_cast at a
    rw [show (c : ℝ) - z - trialMean s p - 1 = y - z - 1 by rw [hy]; ring] at a
    set X := PB s p (c - z - 1) / PB s p (c - z) with hX
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    set w := (y - z - 1) / (v + y) with hw
    have hD : 0 < v + y := by linarith
    have hw1 : 0 < 1 - w := by
      rw [sub_pos, hw, div_lt_one hD]; linarith
    have hexp : Real.exp w ≤ X := by
      have h2 := Real.add_one_le_exp (-w)
      have h3 : Real.exp w * (1 - w) ≤ 1 := by
        calc Real.exp w * (1 - w) ≤ Real.exp w * Real.exp (-w) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h4 : 1 ≤ X * (1 - w) := by
        have h5 : 1 - w = (v + z + 1) / (v + y) := by rw [hw]; field_simp; ring
        rw [h5, mul_div_assoc', le_div_iff₀ hD]
        have h6 : 1 + (y - z - 1) / v ≤ X := by
          have : (y - z - 1) / v ≤ X - 1 := by rw [div_le_iff₀ hv]; linarith
          linarith
        have h7 : (1 + (y - z - 1) / v) * (v + z + 1) ≤ X * (v + z + 1) := by gcongr
        have h8 : (1 + (y - z - 1) / v) * (v + z + 1) =
            v + y + (y - z - 1) * (z + 1) / v := by field_simp; ring
        have h9 : 0 ≤ (y - z - 1) * (z + 1) / v := by
          have : 0 ≤ y - z - 1 := by linarith
          positivity
        linarith
      exact le_of_mul_le_mul_right (h3.trans h4) hw1
    have hstep : PB s p (c - (z + 1)) = PB s p (c - z) * X := by
      rw [hX, show c - ((z : ℤ) + 1) = c - z - 1 by ring]; field_simp
    rw [hstep]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih hexp (Real.exp_pos _).le hP.le)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hw]
    field_simp
    ring

/-! ## The step past the mean -/

theorem sum_geometric_weighted (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2) ^ j ≤ 2 := by
  have : ∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2) ^ j = 2 - (2 * n + 2) * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [this]
  have : (0 : ℝ) ≤ (2 * n + 2) * (1 / 2) ^ n := by positivity
  linarith

include h0 h1 in
/-- Used in `stepCost_le`. It bounds only how far the count lies above the mean. The count may also be
far below the mean. -/
theorem dist_le_ratio {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ s.card)
    (hX : PB s p (c - 1) / PB s p c ≤ 1 / 2) :
    (c : ℝ) - trialMean s p ≤ 4 * (PB s p (c - 1) / PB s p c) := by
  have h0' : ∀ j ∈ s, 0 ≤ p j := fun j hj => (h0 j hj).le
  have h1' : ∀ j ∈ s, p j ≤ 1 := fun j hj => (h1 j hj).le
  have hP := PB_pos h0 h1 (c := c) (by omega) (by exact_mod_cast hc2)
  have hP' := PB_pos h0 h1 (c := (c : ℤ) - 1) (by omega) (by omega)
  set X := PB s p (c - 1) / PB s p c with hXd
  have hX0 : 0 < X := div_pos hP' hP
  have hone : PB s p (c - 1) = X * PB s p c := by rw [hXd]; field_simp
  have hdec : ∀ j : ℕ, PB s p (c - (j + 1 : ℕ)) ≤ X * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [zero_add, Nat.cast_one, pow_zero, mul_one]
      rw [hone]
      exact mul_le_of_le_one_right hX0.le (PB_le_one h0' h1' _)
    | succ j ih =>
      have h2 := PB_logConcave h0' h1' (c - (j + 1 : ℕ)) (c - 1) (by push_cast; omega)
      rw [sub_add_cancel, hone] at h2
      have h3 : PB s p (c - (j + 1 : ℕ) - 1) ≤ PB s p (c - (j + 1 : ℕ)) * X :=
        le_of_mul_le_mul_right (by linarith) hP
      rw [show (c : ℤ) - ((j + 1 + 1 : ℕ) : ℤ) = c - (j + 1 : ℕ) - 1 by push_cast; ring]
      have h4 := PB_nonneg h0' h1' (c - (j + 1 : ℕ))
      calc _ ≤ PB s p (c - (j + 1 : ℕ)) * X := h3
        _ ≤ PB s p (c - (j + 1 : ℕ)) * (1 / 2) := by gcongr
        _ ≤ X * (1 / 2) ^ j * (1 / 2) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hmean : (c : ℝ) - trialMean s p =
      ∑ k ∈ Finset.Icc (0 : ℤ) s.card, ((c : ℝ) - k) * PB s p k := by
    rw [sum_PB_mul s p fun k => (c : ℝ) - k]
    simp only [Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, sum_card_mul_trialWeight,
      ← Finset.mul_sum, sum_trialWeight, mul_one]
  rw [hmean]
  have himg : ∑ k ∈ Finset.Icc (0 : ℤ) s.card, ((c : ℝ) - k) * PB s p k ≤
      ∑ j ∈ Finset.range (c + 1), (j : ℝ) * PB s p (c - j) := by
    have e1 : ∑ j ∈ Finset.range (c + 1), (j : ℝ) * PB s p (c - j) =
        ∑ k ∈ (Finset.range (c + 1)).image fun j : ℕ => (c : ℤ) - j, ((c : ℝ) - k) * PB s p k := by
      rw [Finset.sum_image fun a _ b _ h => by simpa using h]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e1, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (0 : ℤ) s.card) (fun k : ℤ => k ≤ c)]
    have e2 : ∑ k ∈ (Finset.Icc (0 : ℤ) s.card).filter (fun k : ℤ => ¬ k ≤ c),
        ((c : ℝ) - k) * PB s p k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg ?_ (PB_nonneg h0' h1' k)
      have : (c : ℤ) < k := not_le.1 (Finset.mem_filter.1 hk).2
      have : (c : ℝ) < k := by exact_mod_cast this
      linarith
    have e3 : ∑ k ∈ (Finset.Icc (0 : ℤ) s.card).filter (fun k : ℤ => k ≤ c),
        ((c : ℝ) - k) * PB s p k ≤
        ∑ k ∈ (Finset.range (c + 1)).image fun j : ℕ => (c : ℤ) - j, ((c : ℝ) - k) * PB s p k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        rw [Finset.mem_Icc] at hk1
        refine Finset.mem_image.2 ⟨(c - k).toNat, Finset.mem_range.2 (by omega), by omega⟩
      · intro k hk _
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
        refine mul_nonneg ?_ (PB_nonneg h0' h1' _)
        push_cast
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith
  refine himg.trans ?_
  have hterm : ∀ j ∈ Finset.range (c + 1), (j : ℝ) * PB s p (c - j) ≤
      2 * X * ((j : ℝ) * (1 / 2) ^ j) := by
    intro j _
    rcases j with _ | j
    · simp
    · have := hdec j
      have h5 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc _ ≤ ((j + 1 : ℕ) : ℝ) * (X * (1 / 2) ^ j) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [sum_geometric_weighted (c + 1)]

/-- The logarithm of the loss for one step down. -/
def stepCost (s : Finset ι) (p : ι → ℝ) (c : ℤ) : ℝ := max 0 (Real.log (PB s p c / PB s p (c - 1)))

include h0 h1 in
/-- The cost enters the rounding only with a factor that is at most the distance from the mean. -/
theorem stepCost_le {c : ℤ} (hc1 : 1 ≤ c) (hc2 : c ≤ s.card) (hy0 : 0 < (c : ℝ) - trialMean s p)
    (hy1 : (c : ℝ) - trialMean s p < 1) : stepCost s p c * (c - trialMean s p) ≤ 4 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c)
  have hP := PB_pos h0 h1 (c := (k : ℤ)) (by omega) hc2
  have hP' := PB_pos h0 h1 (c := (k : ℤ) - 1) (by omega) (by omega)
  set y := ((k : ℤ) : ℝ) - trialMean s p with hy
  rw [stepCost]
  rcases le_total (Real.log (PB s p k / PB s p (k - 1))) 0 with h | h
  · rw [max_eq_left h]; norm_num
  rw [max_eq_right h]
  have hX : 0 < PB s p (k - 1) / PB s p k := div_pos hP' hP
  have hinv : PB s p k / PB s p (k - 1) = (PB s p (k - 1) / PB s p k)⁻¹ := (inv_div _ _).symm
  rcases le_total (PB s p (k - 1) / PB s p k) (1 / 2) with h' | h'
  · have h2 := dist_le_ratio h0 h1 (c := k) (by omega) (by exact_mod_cast hc2) h'
    have h3 : PB s p k / PB s p (k - 1) ≤ 4 / y := by
      rw [hinv, le_div_iff₀ hy0, inv_mul_le_iff₀ hX]
      rw [hy]; push_cast; linarith
    have h4 := (Real.log_le_sub_one_of_pos (div_pos hP hP')).trans (sub_le_sub_right h3 1)
    calc _ ≤ (4 / y - 1) * y := by gcongr
      _ = 4 - y := by field_simp
      _ ≤ 4 := by linarith
  · have h3 : PB s p k / PB s p (k - 1) ≤ 2 := by
      rw [hinv, inv_le_comm₀ hX two_pos]; linarith
    have h4 := (Real.log_le_sub_one_of_pos (div_pos hP hP')).trans (sub_le_sub_right h3 1)
    nlinarith

/-! ## Half of the way to the mean -/

include h0 h1 in
/-- The case of `contract` in which the count is above the mean. The other case follows by
exchanging successes and failures. -/
theorem contract_above {c : ℤ} (hc2 : c ≤ s.card) (hy : 0 < (c : ℝ) - trialMean s p) :
    ∃ (b : ℤ) (t k : ℝ), 0 ≤ b ∧ (0 ≤ t ∧ t ≤ 1) ∧ 0 ≤ k ∧ k * t ≤ 2 ∧
      (c - trialMean s p) / 2 = b + t ∧ ∀ e : ℤ, (e = 0 ∨ e = 1) → ∀ z : ℤ, 0 ≤ z → z ≤ b + e →
        0 ≤ c - z ∧ PB s p c * Real.exp (energy (trialVar s p) (c - trialMean s p) / 4 - 2 -
          ((b + e : ℤ) - z) - k * e) ≤ PB s p (c - z) := by
  have hm := trialMean_nonneg h0
  have hv := trialVar_nonneg h0 h1
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) < c := by linarith
    have : 0 < c := by exact_mod_cast this
    omega
  have hP0 := PB_nonneg (fun j hj => (h0 j hj).le) (fun j hj => (h1 j hj).le) c
  set y := (c : ℝ) - trialMean s p with hyd
  rcases le_or_gt 1 y with h | h
  · refine ⟨⌊y / 2⌋, Int.fract (y / 2), 0, Int.floor_nonneg.2 (by linarith),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, le_rfl, by norm_num,
      (Int.floor_add_fract _).symm, fun e he z hz hze => ?_⟩
    have hb1 := Int.floor_le (y / 2)
    have hb2 := Int.lt_floor_add_one (y / 2)
    set b := ⌊y / 2⌋
    have hzy : (z : ℝ) ≤ y := by
      rcases le_or_gt 2 y with h2 | h2
      · have h3 : (z : ℝ) ≤ b + e := by exact_mod_cast hze
        have h4 : (e : ℝ) ≤ 1 := by rcases he with rfl | rfl <;> norm_num
        linarith
      · have h3 : b = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
        have h4 : z ≤ 1 := by omega
        have h5 : (z : ℝ) ≤ 1 := by exact_mod_cast h4
        linarith
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    obtain ⟨h5, h6⟩ := PB_descend h0 h1 hc2 n (by simpa using hzy)
    refine ⟨h5, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP0) h6⟩
    have hD : 0 < trialVar s p + y := by linarith
    rw [energy, abs_of_pos hy, zero_mul, sub_zero, le_div_iff₀ hD]
    have h7 : (y ^ 2 / (trialVar s p + y) / 4 - 2 - (((b + e : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
        (trialVar s p + y) = y ^ 2 / 4 - (2 + (((b + e : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
          (trialVar s p + y) := by field_simp; ring
    rw [h7]
    have h8 : (0 : ℝ) ≤ ((b + e : ℤ) : ℝ) - ((n : ℤ) : ℝ) := by
      have : (((n : ℤ)) : ℝ) ≤ ((b + e : ℤ) : ℝ) := by exact_mod_cast hze
      linarith
    have h9 : y / 2 - 1 ≤ ((b + e : ℤ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ e := by rcases he with rfl | rfl <;> norm_num
      linarith
    set E := ((b + e : ℤ) : ℝ) - ((n : ℤ) : ℝ) with hE
    have hn : y / 2 - 1 - E ≤ (n : ℝ) := by rw [hE]; push_cast at h9 ⊢; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hzy' : (n : ℝ) ≤ y := by simpa using hzy
    have h10 : (n : ℝ) * (y - 1) / 2 ≤ n * y - n * (n + 1) / 2 := by nlinarith
    have h11 : (y / 2 - 1 - E) * (y - 1) ≤ n * (y - 1) := by
      exact mul_le_mul_of_nonneg_right hn (by linarith)
    have h12 : 0 ≤ (2 + E) * trialVar s p := by positivity
    have h13 : 0 ≤ E * y := by positivity
    nlinarith
  · refine ⟨0, y / 2, stepCost s p c, le_rfl, ⟨by linarith, by linarith⟩, le_max_left _ _, ?_,
      by simp, fun e he z hz hze => ?_⟩
    · have := stepCost_le h0 h1 hc1 hc2 hy h
      rw [← hyd] at this
      linarith
    · have hG : energy (trialVar s p) y ≤ 1 := by
        have := energy_le_abs hv y
        rw [abs_of_pos hy] at this
        linarith
      have hk : 0 ≤ stepCost s p c := le_max_left _ _
      have he0 : (0 : ℝ) ≤ e := by rcases he with rfl | rfl <;> norm_num
      have h2 : (z : ℝ) ≤ ((0 + e : ℤ) : ℝ) := by exact_mod_cast hze
      have h3 : 0 ≤ stepCost s p c * e := by positivity
      have hz1 : z = 0 ∨ (z = 1 ∧ e = 1) := by omega
      rcases hz1 with rfl | ⟨rfl, rfl⟩
      · refine ⟨by omega, ?_⟩
        rw [sub_zero]
        refine mul_le_of_le_one_right hP0 (Real.exp_le_one_iff.2 ?_)
        push_cast at h2 ⊢
        linarith
      · refine ⟨by omega, ?_⟩
        have hP := PB_pos h0 h1 (c := c) (by omega) hc2
        have hP' := PB_pos h0 h1 (c := c - 1) (by omega) (by omega)
        have h4 : Real.exp (-stepCost s p c) ≤ PB s p (c - 1) / PB s p c := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hP' hP), inv_div,
            ← Real.log_le_iff_le_exp (div_pos hP hP')]
          exact le_max_right _ _
        rw [le_div_iff₀ hP] at h4
        refine le_trans ?_ h4
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hP0
        push_cast
        linarith

include h0 h1 in
/-- Half of the way to the mean, from either side. The direction is `g` and the rounding is `e`. -/
theorem contract {c : ℤ} (hc0 : 0 ≤ c) (hc2 : c ≤ s.card) :
    ∃ (b g : ℤ) (t k : ℝ), |g| ≤ 1 ∧ (0 ≤ t ∧ t ≤ 1) ∧ 0 ≤ k ∧ k * t ≤ 2 ∧
      (c - trialMean s p) / 2 = b + g * t ∧ ∀ e : ℤ, (e = 0 ∨ e = 1) → ∀ z : ℤ,
        ((0 ≤ z ∧ z ≤ b + g * e) ∨ (b + g * e ≤ z ∧ z ≤ 0)) →
        (0 ≤ c - z ∧ c - z ≤ s.card) ∧
          PB s p c * Real.exp (energy (trialVar s p) (c - trialMean s p) / 4 - 2 -
          |((b + g * e : ℤ) : ℝ) - z| - k * e) ≤ PB s p (c - z) := by
  rcases lt_trichotomy ((c : ℝ) - trialMean s p) 0 with h | h | h
  · obtain ⟨b, t, k, hb, ht, hk, hkt, hy, hz⟩ := contract_above (s := s) (p := fun j => 1 - p j)
      (fun j hj => sub_pos.2 (h1 j hj)) (fun j hj => by linarith [h0 j hj]) (c := s.card - c)
      (by omega) (by rw [trialMean_reflect]; push_cast; linarith)
    rw [trialMean_reflect, trialVar_reflect] at hz
    rw [trialMean_reflect] at hy
    push_cast at hy
    refine ⟨-b, -1, t, k, by simp, ht, hk, hkt, by push_cast; linarith, fun e he z hz' => ?_⟩
    have he0 : 0 ≤ e := by omega
    obtain ⟨h2, h3⟩ := hz e he (-z) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    rw [PB_reflect, show (s.card : ℤ) - c - -z = s.card - (c - z) by ring, PB_reflect] at h3
    refine le_trans (le_of_eq ?_) h3
    have h4 : |((-b + -1 * e : ℤ) : ℝ) - z| = ((b + e : ℤ) : ℝ) - ((-z : ℤ) : ℝ) := by
      rw [abs_of_nonpos]
      · push_cast; ring
      · have : (-b + -1 * e : ℤ) ≤ z := by omega
        have : ((-b + -1 * e : ℤ) : ℝ) ≤ z := by exact_mod_cast this
        linarith
    have h5 : energy (trialVar s p) (((s.card - c : ℤ) : ℝ) - (s.card - trialMean s p)) =
        energy (trialVar s p) (c - trialMean s p) := by
      rw [← energy_neg]; congr 1; push_cast; ring
    rw [h4, h5]
  · refine ⟨0, 0, 0, 0, by simp, by simp, le_rfl, by simp, by simp [h], fun e _ z hz => ?_⟩
    have : z = 0 := by omega
    subst this
    refine ⟨by omega, ?_⟩
    rw [h, sub_zero]
    refine mul_le_of_le_one_right (PB_nonneg (fun j hj => (h0 j hj).le) (fun j hj => (h1 j hj).le) _)
      (Real.exp_le_one_iff.2 ?_)
    simp [energy]
  · obtain ⟨b, t, k, hb, ht, hk, hkt, hy, hz⟩ := contract_above h0 h1 hc2 h
    refine ⟨b, 1, t, k, by simp, ht, hk, hkt, by push_cast; linarith, fun e he z hz' => ?_⟩
    have he0 : 0 ≤ e := by omega
    obtain ⟨h2, h3⟩ := hz e he z (by omega) (by omega)
    refine ⟨by omega, le_trans (le_of_eq ?_) h3⟩
    rw [one_mul, abs_of_nonneg]
    have : z ≤ b + e := by omega
    have : (z : ℝ) ≤ ((b + e : ℤ) : ℝ) := by exact_mod_cast this
    linarith

end

end SquareRootThresholdMassActionAccuracyShared

end
