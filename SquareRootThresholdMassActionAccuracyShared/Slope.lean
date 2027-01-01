/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.PoissonBinomial
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithmic slope of the number of successes

Forms of the estimates (13) and (14) of the written proof, for the number of successes in independent trials
with any probabilities strictly between `0` and `1`, when the variance `v` is at least `64`. Let `y` be `c`
minus the mean. The form of (14) is for `|y| ≤ v / 8` and translations by at most `v / 16`. For
`|y| ≤ v / 4`, the logarithm of `PB (c - 1) / PB c` is `y / v` up to an error of order `(1 + y² / v) / v`. A
smooth cutoff makes the weights with `|y| > v / 8` exponentially small in `v`. The decay of the weights far
from the mean is proved in `Contract.lean` (`PB_descend` for counts above the mean, `contract` for both
sides).
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-! ## The energy of a displacement -/

/-- `y² / (v + |y|)`, which is of order `y² / v` for `|y| ≤ v` and of order `|y|` beyond. -/
def energy (v y : ℝ) : ℝ := y ^ 2 / (v + |y|)

theorem energy_nonneg {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : 0 ≤ energy v y := by
  unfold energy; positivity

theorem energy_neg (v y : ℝ) : energy v (-y) = energy v y := by simp [energy]

theorem energy_le_abs {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : energy v y ≤ |y| := by
  unfold energy
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have : 0 < |y| := abs_pos.2 hy
    rw [div_le_iff₀ (by positivity), ← sq_abs]
    nlinarith

theorem abs_le_energy_add {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : |y| ≤ 2 * energy v y + v := by
  unfold energy
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hv
  · have h : 0 < |y| := abs_pos.2 hy
    have hD : 0 < v + |y| := by positivity
    have : 2 * (y ^ 2 / (v + |y|)) + v - |y| = (y ^ 2 + v ^ 2) / (v + |y|) := by
      rw [← sq_abs]
      field_simp
      ring
    have h2 : 0 ≤ (y ^ 2 + v ^ 2) / (v + |y|) := by positivity
    linarith

theorem abs_le_mul_energy {v y k : ℝ} (hv : 0 ≤ v) (hk : 0 < k) (h : v ≤ k * |y|) :
    |y| ≤ (k + 1) * energy v y := by
  unfold energy
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h' : 0 < |y| := abs_pos.2 hy
    rw [mul_div_assoc', le_div_iff₀ (by positivity), ← sq_abs]
    nlinarith

theorem sq_div_le_energy {v y : ℝ} (hv : 0 < v) (h : |y| ≤ v / 8) :
    y ^ 2 / v ≤ 9 / 8 * energy v y := by
  unfold energy
  rw [mul_div_assoc', div_le_div_iff₀ hv (by positivity)]
  nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.2 h)]

/-! ## The variance and the range -/

omit [DecidableEq ι] in
theorem trialVar_nonneg {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1) :
    0 ≤ trialVar s p :=
  Finset.sum_nonneg fun j hj => mul_nonneg (h0 j hj).le (sub_nonneg.2 (h1 j hj).le)

omit [DecidableEq ι] in
theorem trialVar_le_mean {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) :
    trialVar s p ≤ trialMean s p :=
  Finset.sum_le_sum fun j hj => by nlinarith [h0 j hj]

omit [DecidableEq ι] in
theorem trialVar_le_card_sub {s : Finset ι} (p : ι → ℝ) :
    trialVar s p ≤ s.card - trialMean s p := by
  have : (s.card : ℝ) - trialMean s p = ∑ j ∈ s, (1 - p j) := by simp [trialMean]
  rw [this]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (1 - p j)]

omit [DecidableEq ι] in
theorem trialVar_pos {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
    (hs : s.Nonempty) : 0 < trialVar s p :=
  Finset.sum_pos (fun j hj => mul_pos (h0 j hj) (sub_pos.2 (h1 j hj))) hs

/-! ## The slope near the mean -/

/-- The logarithm of `PB (c - 1) / PB c`. -/
def logSlope (s : Finset ι) (p : ι → ℝ) (c : ℤ) : ℝ := Real.log (PB s p (c - 1) / PB s p c)

section Window

variable {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
  (hv : 64 ≤ trialVar s p)

omit [DecidableEq ι] in
include h0 hv in
theorem window_range {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4) :
    1 ≤ c ∧ c < s.card := by
  have a := abs_le.1 hc
  have b := trialVar_le_mean h0
  have d := trialVar_le_card_sub (s := s) p
  constructor
  · have : (0 : ℝ) < c := by linarith
    have : (0 : ℤ) < c := by exact_mod_cast this
    omega
  · have : (c : ℝ) < s.card := by linarith
    exact_mod_cast this

include h0 h1 hv in
/-- The ratio of neighbouring weights, before the logarithm is taken. -/
theorem ratio_bounds {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4) :
    0 < PB s p (c - 1) / PB s p c ∧
    1 - 1 / (PB s p (c - 1) / PB s p c) ≤ (c - trialMean s p) / trialVar s p ∧
    ((c : ℝ) - trialMean s p - 1) / trialVar s p ≤ PB s p (c - 1) / PB s p c - 1 := by
  obtain ⟨hc1, hc2⟩ := window_range h0 hv hc
  have hV : 0 < trialVar s p := by linarith
  have hx : 0 < PB s p (c - 1) / PB s p c :=
    div_pos (PB_pos h0 h1 (by omega) (by omega)) (PB_pos h0 h1 (by omega) hc2.le)
  refine ⟨hx, ?_, ?_⟩
  · have a := (tiltMean_bounds s h0 h1 hx).1
    have b := tiltMean_le h0 h1 hc1 hc2.le
    rw [le_div_iff₀ hV]
    linarith
  · have a := (tiltMean_bounds s h0 h1 hx).2
    have b := le_tiltMean h0 h1 (c := c - 1) (by omega) (by omega)
    rw [sub_add_cancel] at b
    push_cast at b
    rw [div_le_iff₀ hV]
    linarith

include h0 h1 hv in
theorem ratio_range {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4) :
    7 / 10 ≤ PB s p (c - 1) / PB s p c ∧ PB s p (c - 1) / PB s p c ≤ 2 := by
  obtain ⟨hx, a, b⟩ := ratio_bounds h0 h1 hv hc
  have hV : 0 < trialVar s p := by linarith
  have hc' := abs_le.1 hc
  constructor
  · have : -(3 / 10 : ℝ) ≤ ((c : ℝ) - trialMean s p - 1) / trialVar s p := by
      rw [le_div_iff₀ hV]; linarith
    linarith
  · have h : ((c : ℝ) - trialMean s p) / trialVar s p ≤ 1 / 4 := by
      rw [div_le_iff₀ hV]; linarith
    have h2 : 1 / 2 ≤ 1 / (PB s p (c - 1) / PB s p c) := by linarith
    rwa [div_le_div_iff_of_pos_left one_pos two_pos hx] at h2

include h0 h1 hv in
theorem logSlope_approx {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4) :
    |trialVar s p * logSlope s p c - (c - trialMean s p)| ≤
      2 + 3 * ((c - trialMean s p) ^ 2 / trialVar s p) := by
  obtain ⟨hx, a, b⟩ := ratio_bounds h0 h1 hv hc
  have hV : 0 < trialVar s p := by linarith
  have hc' := abs_le.1 hc
  set v := trialVar s p with hvdef
  set y := (c : ℝ) - trialMean s p with hy
  set x := PB s p (c - 1) / PB s p c with hxdef
  have hl : logSlope s p c = Real.log x := rfl
  set u := y / v with hu
  have hyu : y = v * u := by rw [hu]; field_simp
  have hu1 : u ≤ 1 / 4 := by rw [hu, div_le_iff₀ hV]; linarith
  have hu2 : -(1 / 4) ≤ u := by rw [hu, le_div_iff₀ hV]; linarith
  have hsq : y ^ 2 / v = v * u ^ 2 := by rw [hyu]; field_simp
  rw [hl, hsq, hyu, abs_le]
  constructor
  · have hb : (y - 1) / v = u - 1 / v := by rw [hu]; ring
    rw [hb] at b
    have hv1 : 1 / v ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) hv
    have hv0 : 0 < 1 / v := by positivity
    set w := u - 1 / v with hw
    have hw1 : 0 < 1 + w := by linarith
    have h2 : 1 - 1 / (1 + w) ≤ Real.log x := by
      have := Real.one_sub_inv_le_log_of_pos hx
      have h3 : 1 / x ≤ 1 / (1 + w) := one_div_le_one_div_of_le hw1 (by linarith)
      rw [← one_div] at this
      linarith
    have h3 : w - 3 / 2 * w ^ 2 ≤ 1 - 1 / (1 + w) := by
      rw [show 1 - 1 / (1 + w) = w / (1 + w) by field_simp; ring, le_div_iff₀ hw1]
      nlinarith [mul_nonneg (sq_nonneg w) (by linarith : (0 : ℝ) ≤ 1 + 3 * w)]
    have h4 : w ^ 2 ≤ 2 * u ^ 2 + 2 * (1 / v) ^ 2 := by rw [hw]; nlinarith [sq_nonneg (u + 1 / v)]
    have h5 : u - 1 / v - 3 * u ^ 2 - 3 * (1 / v) ^ 2 ≤ Real.log x := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hV.le
    have h7 : v * (u - 1 / v - 3 * u ^ 2 - 3 * (1 / v) ^ 2) =
        v * u - 1 - 3 * (v * u ^ 2) - 3 * (1 / v) := by field_simp
    rw [h7] at h6
    linarith
  · have h1' : 0 < 1 - u := by linarith
    have h2 : x ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ h1']
      have : x * (1 - 1 / x) ≤ x * u := mul_le_mul_of_nonneg_left a hx.le
      rw [mul_sub, mul_one_div, div_self hx.ne'] at this
      linarith
    have h3 : Real.log x ≤ 1 / (1 - u) - 1 := by
      have := Real.log_le_sub_one_of_pos hx
      linarith
    have h4 : 1 / (1 - u) - 1 ≤ u + 3 * u ^ 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1']
      nlinarith [mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 2 - 3 * u)]
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hV.le
    linarith

include h0 h1 hv in
theorem logSlope_increment {c c' : ℤ} (hcc : c ≤ c')
    (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4)
    (hc' : |(c' : ℝ) - trialMean s p| ≤ trialVar s p / 4) :
    logSlope s p c' - logSlope s p c ≤ 6 * (c' - c + 1) / trialVar s p := by
  have hV : 0 < trialVar s p := by linarith
  have hpos : (0 : ℝ) ≤ c' - c + 1 := by
    have : (c : ℝ) ≤ c' := by exact_mod_cast hcc
    linarith
  obtain ⟨hx1, hx2⟩ := ratio_range h0 h1 hv hc
  obtain ⟨hy1, hy2⟩ := ratio_range h0 h1 hv hc'
  have hR := window_range h0 hv hc
  have hR' := window_range h0 hv hc'
  set x := PB s p (c - 1) / PB s p c with hxdef
  set y := PB s p (c' - 1) / PB s p c' with hydef
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  change Real.log y - Real.log x ≤ _
  rcases le_total y x with h | h
  · have := Real.log_le_log hy0 h
    have h2 : 0 ≤ 6 * ((c' : ℝ) - c + 1) / trialVar s p := by positivity
    linarith
  · have a := tiltMean_growth s h0 h1 hx0 h hy2
    have b := tiltMean_le h0 h1 hR'.1 hR'.2.le
    have d := le_tiltMean h0 h1 (c := c - 1) (by omega) (by omega)
    rw [sub_add_cancel] at d
    push_cast at d
    rw [← Real.log_div hy0.ne' hx0.ne']
    have e := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    refine e.trans ?_
    rw [div_sub_one hx0.ne', div_le_div_iff₀ hx0 hV]
    have f : trialVar s p * (y - x) ≤ 4 * ((c' : ℝ) - c + 1) := by
      simp only [← hxdef, ← hydef] at b d
      linarith
    nlinarith

include h0 h1 hv in
theorem PB_shift_down {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8) (k : ℕ)
    (hk : (k : ℝ) ≤ trialVar s p / 16) :
    PB s p c * Real.exp (k * logSlope s p c - 12 * (k : ℝ) ^ 2 / trialVar s p) ≤ PB s p (c - k) := by
  have hV : 0 < trialVar s p := by linarith
  have hc0 := abs_le.1 hc
  suffices h : PB s p c * Real.exp (k * logSlope s p c - 3 * ((k : ℝ) * (k + 1)) / trialVar s p) ≤
      PB s p (c - k) by
    have hP := PB_nonneg (fun j hj => (h0 j hj).le) (fun j hj => (h1 j hj).le) c
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP) h
    have : 3 * ((k : ℝ) * (k + 1)) / trialVar s p ≤ 12 * (k : ℝ) ^ 2 / trialVar s p := by
      refine div_le_div_of_nonneg_right ?_ hV.le
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ih := ih (by linarith)
    have hw : |((c - k : ℤ) : ℝ) - trialMean s p| ≤ trialVar s p / 4 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have hw0 : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4 := by linarith
    have hinc := logSlope_increment h0 h1 hv (c := c - k) (c' := c) (by omega) hw hw0
    push_cast at hinc
    have hR := window_range h0 hv hw
    have hP := PB_pos h0 h1 (c := c - k) (by omega) (by omega)
    have hP' := PB_pos h0 h1 (c := c - k - 1) (by omega) (by omega)
    have hstep : PB s p (c - (k + 1)) = PB s p (c - k) * Real.exp (logSlope s p (c - k)) := by
      rw [logSlope, Real.exp_log (div_pos hP' hP), show c - (↑k + 1) = c - ↑k - 1 by ring]
      field_simp
    rw [hstep]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih (Real.exp_le_exp.2
      (show logSlope s p c - 6 * ((c : ℝ) - (c - k) + 1) / trialVar s p ≤ _ by linarith))
      (Real.exp_pos _).le hP.le)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring

include h0 h1 hv in
theorem PB_shift_up {c : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8) (k : ℕ)
    (hk : (k : ℝ) ≤ trialVar s p / 16) :
    PB s p c * Real.exp (-(k * logSlope s p c) - 12 * (k : ℝ) ^ 2 / trialVar s p) ≤
      PB s p (c + k) := by
  have hV : 0 < trialVar s p := by linarith
  have hc0 := abs_le.1 hc
  suffices h : PB s p c * Real.exp (-(k * logSlope s p c) -
      3 * ((k : ℝ) * (k + 3)) / trialVar s p) ≤ PB s p (c + k) by
    have hP := PB_nonneg (fun j hj => (h0 j hj).le) (fun j hj => (h1 j hj).le) c
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP) h
    have : 3 * ((k : ℝ) * (k + 3)) / trialVar s p ≤ 12 * (k : ℝ) ^ 2 / trialVar s p := by
      refine div_le_div_of_nonneg_right ?_ hV.le
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ih := ih (by linarith)
    have hw : |((c + k : ℤ) : ℝ) - trialMean s p| ≤ trialVar s p / 4 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have hw1 : |((c + k + 1 : ℤ) : ℝ) - trialMean s p| ≤ trialVar s p / 4 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have hw0 : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 4 := by linarith
    have hinc := logSlope_increment h0 h1 hv (c := c) (c' := c + k + 1) (by omega) hw0 hw1
    push_cast at hinc
    have hR := window_range h0 hv hw
    have hP := PB_pos h0 h1 (c := c + k) (by omega) (by omega)
    have hP' := PB_pos h0 h1 (c := c + k + 1) (by omega) (by omega)
    have hstep : PB s p (c + (k + 1)) = PB s p (c + k) * Real.exp (-logSlope s p (c + k + 1)) := by
      rw [logSlope, add_sub_cancel_right, Real.exp_neg, Real.exp_log (div_pos hP hP'), ← add_assoc]
      field_simp
    rw [hstep]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih (Real.exp_le_exp.2
      (show -logSlope s p c - 6 * ((c : ℝ) + k + 1 - c + 1) / trialVar s p ≤ _ by linarith))
      (Real.exp_pos _).le hP.le)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring

include h0 h1 hv in
/-- A form of the slope inequality (14) before the cutoff, in a smaller range. -/
theorem PB_shift {c z : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8)
    (hz : |(z : ℝ)| ≤ trialVar s p / 16) :
    PB s p c * Real.exp (z * logSlope s p c - 12 * (z : ℝ) ^ 2 / trialVar s p) ≤ PB s p (c - z) := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using PB_shift_down h0 h1 hv hc k (by simpa using hz)
  · simpa using PB_shift_up h0 h1 hv hc k (by simpa using hz)

end Window

/-! ## The cutoff -/

/-- The part of `y` outside `[-v/16, v/16]`. -/
def excess (v y : ℝ) : ℝ := y - max (-(v / 16)) (min (v / 16) y)

theorem excess_abs_le (v y : ℝ) (hv : 0 ≤ v) {q : ℝ} (h1 : -(v / 16) ≤ q) (h2 : q ≤ v / 16) :
    |excess v y| ≤ |y - q| := by
  unfold excess
  rcases le_total y (v / 16) with h | h
  · rcases le_total (-(v / 16)) y with h' | h'
    · rw [min_eq_right h, max_eq_right h', sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

theorem excess_sq_le {v : ℝ} (hv : 0 ≤ v) (y z : ℝ) :
    excess v (y - z) ^ 2 ≤ (excess v y - z) ^ 2 := by
  have h := excess_abs_le v (y - z) hv (q := max (-(v / 16)) (min (v / 16) y)) (le_max_left _ _)
    (max_le (by linarith) (min_le_left _ _))
  refine (sq_le_sq.2 h).trans (le_of_eq ?_)
  unfold excess
  ring

theorem excess_abs_le_self {v : ℝ} (hv : 0 ≤ v) (y : ℝ) : |excess v y| ≤ |y| := by
  simpa using excess_abs_le v y hv (q := 0) (by linarith) (by linarith)

theorem excess_eq_zero {v y : ℝ} (h : |y| ≤ v / 16) : excess v y = 0 := by
  have := abs_le.1 h
  unfold excess
  rw [min_eq_right this.2, max_eq_right this.1, sub_self]

theorem le_excess {v y : ℝ} (hv : 0 ≤ v) (h : v / 8 < |y|) : v / 16 ≤ |excess v y| := by
  unfold excess
  rcases le_total 0 y with h' | h'
  · rw [abs_of_nonneg h'] at h
    rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos h'] at h
    rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- The cutoff factor: `1` for `|y| ≤ v / 16` and a Gaussian decay beyond. -/
def cut (v y : ℝ) : ℝ := Real.exp (-(excess v y ^ 2) / v)

theorem cut_pos (v y : ℝ) : 0 < cut v y := Real.exp_pos _

theorem cut_le_one {v : ℝ} (hv : 0 < v) (y : ℝ) : cut v y ≤ 1 := by
  refine Real.exp_le_one_iff.2 ?_
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

theorem cut_le_exp {v y : ℝ} (hv : 0 < v) (h : v / 8 < |y|) : cut v y ≤ Real.exp (-(v / 256)) := by
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ hv]
  have h1 := le_excess hv.le h
  have h2 : (v / 16) ^ 2 ≤ excess v y ^ 2 := by
    rw [← sq_abs (excess v y)]
    exact pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

theorem abs_le_of_cut_ne_one {v y : ℝ} (hv : 0 < v) (h : cut v y ≠ 1) : |y| ≤ 17 * energy v y := by
  have : v ≤ 16 * |y| := by
    by_contra hcon
    push Not at hcon
    exact h (by simp [cut, excess_eq_zero (v := v) (y := y) (by linarith)])
  have := abs_le_mul_energy hv.le (by norm_num) this
  norm_num at this
  exact this

/-- The slope of the logarithm of the weight with its cutoff, set to `0` beyond `v / 8`. -/
def slope (s : Finset ι) (p : ι → ℝ) (c : ℤ) : ℝ :=
  if |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8 then
    logSlope s p c + 2 * excess (trialVar s p) (c - trialMean s p) / trialVar s p else 0

section Cut

variable {s : Finset ι} {p : ι → ℝ} (h0 : ∀ j ∈ s, 0 < p j) (h1 : ∀ j ∈ s, p j < 1)
  (hv : 64 ≤ trialVar s p)

include h0 h1 hv in
/-- A form of the slope inequality (14) of the written proof, in a smaller range. -/
theorem cut_shift {c z : ℤ} (hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8)
    (hz : |(z : ℝ)| ≤ trialVar s p / 16) :
    PB s p c * cut (trialVar s p) (c - trialMean s p) *
        Real.exp (z * slope s p c - 13 * (z : ℝ) ^ 2 / trialVar s p) ≤
      PB s p (c - z) * cut (trialVar s p) ((c - z : ℤ) - trialMean s p) := by
  have hV : 0 < trialVar s p := by linarith
  have a := PB_shift h0 h1 hv hc hz
  have b : cut (trialVar s p) (c - trialMean s p) * Real.exp (z * (2 * excess (trialVar s p)
      (c - trialMean s p) / trialVar s p) - (z : ℝ) ^ 2 / trialVar s p) ≤
      cut (trialVar s p) ((c - z : ℤ) - trialMean s p) := by
    rw [cut, cut, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := excess_sq_le hV.le (c - trialMean s p) z
    rw [show (c : ℝ) - trialMean s p - z = (c - z : ℤ) - trialMean s p by push_cast; ring] at this
    have h2 := div_le_div_of_nonneg_right this hV.le
    refine le_trans (le_of_eq ?_) (le_trans (neg_le_neg h2) (le_of_eq (neg_div _ _).symm))
    field_simp
    ring
  have hP := PB_nonneg (fun j hj => (h0 j hj).le) (fun j hj => (h1 j hj).le) (c - z)
  refine le_trans (le_of_eq ?_) (mul_le_mul a b (by unfold cut; positivity) hP)
  rw [slope, ite_eq_left hc]
  rw [show PB s p c * Real.exp (z * logSlope s p c - 12 * (z : ℝ) ^ 2 / trialVar s p) *
    (cut (trialVar s p) (c - trialMean s p) * Real.exp (z * (2 * excess (trialVar s p)
      (c - trialMean s p) / trialVar s p) - (z : ℝ) ^ 2 / trialVar s p)) =
    PB s p c * cut (trialVar s p) (c - trialMean s p) *
      (Real.exp (z * logSlope s p c - 12 * (z : ℝ) ^ 2 / trialVar s p) *
      Real.exp (z * (2 * excess (trialVar s p) (c - trialMean s p) / trialVar s p) -
        (z : ℝ) ^ 2 / trialVar s p)) by ring, ← Real.exp_add]
  congr 2
  field_simp
  ring

include h0 h1 hv in
/-- A form of the second estimate in (13) of the written proof, with explicit constants. -/
theorem slope_approx (c : ℤ) : |trialVar s p * slope s p c - (c - trialMean s p)| ≤
    2 + 38 * energy (trialVar s p) (c - trialMean s p) := by
  have hV : 0 < trialVar s p := by linarith
  have hG := energy_nonneg hV.le ((c : ℝ) - trialMean s p)
  rw [slope]
  split_ifs with hc
  · have a := logSlope_approx h0 h1 hv (c := c) (by linarith)
    have b := sq_div_le_energy hV hc
    have d : |2 * excess (trialVar s p) (c - trialMean s p)| ≤
        34 * energy (trialVar s p) (c - trialMean s p) := by
      rw [abs_mul, abs_two]
      by_cases h : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 16
      · rw [excess_eq_zero h]; simpa using hG
      · push Not at h
        have := abs_le_mul_energy hV.le (k := 16) (by norm_num) (y := (c : ℝ) - trialMean s p)
          (by linarith)
        have := excess_abs_le_self hV.le ((c : ℝ) - trialMean s p)
        linarith
    rw [show trialVar s p * (logSlope s p c + 2 * excess (trialVar s p) (c - trialMean s p) /
      trialVar s p) - (c - trialMean s p) = (trialVar s p * logSlope s p c - (c - trialMean s p)) +
        2 * excess (trialVar s p) (c - trialMean s p) by field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  · push Not at hc
    have := abs_le_mul_energy hV.le (k := 8) (by norm_num) (y := (c : ℝ) - trialMean s p)
      (by linarith)
    rw [mul_zero, zero_sub, abs_neg]
    linarith

include h0 h1 hv in
/-- A form of (13) for the square of the slope, used for the error terms of the translation
argument. -/
theorem slope_sq_le (c : ℤ) : slope s p c ^ 2 ≤
    1000 * (1 + energy (trialVar s p) (c - trialMean s p)) / trialVar s p := by
  have hV : 0 < trialVar s p := by linarith
  have hG := energy_nonneg hV.le ((c : ℝ) - trialMean s p)
  by_cases hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8
  · have a := slope_approx h0 h1 hv c
    have b := sq_div_le_energy hV hc
    have e := (energy_le_abs hV.le ((c : ℝ) - trialMean s p)).trans hc
    rw [div_le_iff₀ hV] at b
    set v := trialVar s p with hvd
    set G := energy v (c - trialMean s p) with hGd
    set L := slope s p c with hLd
    rw [le_div_iff₀ hV]
    have h2 : (v * L) ^ 2 ≤ 2 * ((c : ℝ) - trialMean s p) ^ 2 + 2 * (2 + 38 * G) ^ 2 := by
      have h3 : (v * L - (c - trialMean s p)) ^ 2 ≤ (2 + 38 * G) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
      nlinarith [sq_nonneg (v * L - 2 * ((c : ℝ) - trialMean s p))]
    have h4 : G ^ 2 ≤ v / 8 * G := by nlinarith
    have h5 : v * (L ^ 2 * v) ≤ v * (1000 * (1 + G)) := by nlinarith
    exact le_of_mul_le_mul_left h5 hV
  · rw [slope, ite_eq_right hc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

include h0 h1 hv in
/-- A form of the first estimate in (13) of the written proof. -/
theorem abs_slope_le (c : ℤ) : |slope s p c| ≤ 200 := by
  have hV : 0 < trialVar s p := by linarith
  by_cases hc : |(c : ℝ) - trialMean s p| ≤ trialVar s p / 8
  · have a := slope_sq_le h0 h1 hv c
    have e := (energy_le_abs hV.le ((c : ℝ) - trialMean s p)).trans hc
    have : slope s p c ^ 2 ≤ 200 ^ 2 := by
      refine a.trans ?_
      rw [div_le_iff₀ hV]
      linarith
    exact abs_le_of_sq_le_sq this (by norm_num)
  · rw [slope, ite_eq_right hc]; norm_num

end Cut

end SquareRootThresholdMassActionAccuracyShared

end
