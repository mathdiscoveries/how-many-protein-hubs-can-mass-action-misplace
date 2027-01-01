/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Grouped

/-!
# The bound for groups of trials

The estimates for one set `H` of groups with the cutoff are added over all `H`. Let `r ≥ 1`. Take at most
`2 r` groups of independent trials with success probabilities strictly between `0` and `1`, with weights
between `1` and `r`, and with at most two groups of the same weight. On the slice where the weighted total
equals its mean, the result is the bound `C r²` for the total weighted distance between the mean counts on
the slice and the unconditional means.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Fintype K] [DecidableEq K]

section

variable {s : K → Finset ι} {p : ι → ℝ} (h0 : ∀ i, ∀ j ∈ s i, 0 < p j) (h1 : ∀ i, ∀ j ∈ s i, p j < 1)

include h0 h1 in
theorem partSum_mono (d : K → ℕ) (m : ℤ) (H : Finset K) {f g : (K → ℤ) → ℝ}
    (hfg : ∀ c ∈ slice s d m, f c ≤ g c) : partSum s p d m H f ≤ partSum s p d m H g :=
  Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hfg c hc) (part_nonneg h0 h1 H c)

theorem partSum_add (d : K → ℕ) (m : ℤ) (H : Finset K) (f g : (K → ℤ) → ℝ) :
    partSum s p d m H (fun c => f c + g c) = partSum s p d m H f + partSum s p d m H g := by
  simp only [partSum, mul_add, Finset.sum_add_distrib]

theorem partSum_mul (d : K → ℕ) (m : ℤ) (H : Finset K) (a : ℝ) (f : (K → ℤ) → ℝ) :
    partSum s p d m H (fun c => a * f c) = a * partSum s p d m H f := by
  rw [partSum, partSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem partSum_sum (d : K → ℕ) (m : ℤ) (H : Finset K) (F : Finset K) (f : K → (K → ℤ) → ℝ) :
    partSum s p d m H (fun c => ∑ i ∈ F, f i c) = ∑ i ∈ F, partSum s p d m H (f i) := by
  simp only [partSum, Finset.mul_sum]
  exact Finset.sum_comm

include h0 h1 in
theorem abs_partSum_le (d : K → ℕ) (m : ℤ) (H : Finset K) (f : (K → ℤ) → ℝ) :
    |partSum s p d m H f| ≤ partSum s p d m H fun c => |f c| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
  rw [abs_mul, abs_of_nonneg (part_nonneg h0 h1 H c)]

include h0 h1 in
/-- This replaces (12) of the written proof: the groups without the cutoff play the part of the
revealed coordinates. -/
theorem abs_dev_outside (d : K → ℕ) (m : ℤ) {H : Finset K} {i : K} (hi : i ∉ H) :
    |partSum s p d m H fun c => dev s p c i| ≤
      17 * partSum s p d m H (fun c => en s p c i) + 64 * partSum s p d m H fun _ => 1 := by
  refine (abs_partSum_le h0 h1 d m H _).trans ?_
  rw [← partSum_mul, ← partSum_mul, ← partSum_add]
  refine Finset.sum_le_sum fun c _ => ?_
  have hv := trialVar_nonneg (h0 i) (h1 i)
  have hG := en_nonneg h0 h1 c i
  have hw := part_nonneg h0 h1 H c
  by_cases hb : i ∈ big s p
  · by_cases hc : cut (trialVar (s i) p) (dev s p c i) = 1
    · have : part s p H c = 0 := by
        rw [part, Finset.prod_eq_zero (s := big s p \ H) (Finset.mem_sdiff.2 ⟨hb, hi⟩)
          (by rw [hc, sub_self, mul_zero]), mul_zero, zero_mul]
      rw [this, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hw
      have h2 := abs_le_of_cut_ne_one (by linarith [mem_big.1 hb]) hc
      have h3 : en s p c i = energy (trialVar (s i) p) (dev s p c i) := rfl
      rw [← h3] at h2
      change |dev s p c i| ≤ 17 * en s p c i + 64 * 1
      linarith
  · refine mul_le_mul_of_nonneg_left ?_ hw
    have h2 := abs_le_energy_add hv (dev s p c i)
    have h3 : en s p c i = energy (trialVar (s i) p) (dev s p c i) := rfl
    have h4 : trialVar (s i) p < 64 := not_le.1 fun h => hb (mem_big.2 h)
    rw [← h3] at h2
    change |dev s p c i| ≤ 17 * en s p c i + 64 * 1
    linarith

include h0 h1 in
/-- The estimate for one set `H`, before the sum over all sets. It corresponds to the bound on a
good record in Section 5. -/
theorem part_bound {d : K → ℕ} {r : ℕ} (hr : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hK : Fintype.card K ≤ 2 * r) (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {m : ℤ}
    {H : Finset K} (hH : H ⊆ big s p) :
    ∑ i ∈ H, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| ≤
      |∑ i ∈ H, (d i : ℝ) * partSum s p d m H fun c => dev s p c i| +
      (36 * stepScale + 8) * (r : ℝ) ^ 2 * (partSum s p d m H fun _ => 1) +
      78 * r * ∑ i ∈ H, partSum s p d m H (fun c => en s p c i) +
      6000 * ∑ i ∈ H, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
        partSum s p d m H (edge s p i))) := by
  set M := partSum s p d m H fun _ => 1 with hMd
  have hD : (0 : ℝ) < stepScale := by unfold stepScale; positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hvpos : ∀ i ∈ H, 64 ≤ trialVar (s i) p := fun i hi => mem_big.1 (hH hi)
  have hpn := fun c => part_nonneg h0 h1 H c
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => mul_nonneg (hpn c) zero_le_one
  have hG0 : ∀ i, 0 ≤ partSum s p d m H (fun c => en s p c i) := fun i =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hpn c) (en_nonneg h0 h1 c i)
  have hE0 : ∀ i, 0 ≤ partSum s p d m H (edge s p i) := fun i =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hpn c) (by unfold edge; split_ifs <;> norm_num)
  have hdR : ∀ i, (0 : ℝ) ≤ d i ∧ (d i : ℝ) ≤ r := fun i =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hdr i⟩
  have hsd : ∑ i ∈ H, (d i : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (r : ℝ) fun i _ => (hdR i).2).trans ?_
    rw [nsmul_eq_mul]
    have h2 : (H.card : ℝ) ≤ 2 * r := by exact_mod_cast (Finset.card_le_univ H).trans hK
    nlinarith
  rcases hM0.eq_or_lt with hM | hM
  · have hzero : ∀ f : (K → ℤ) → ℝ, partSum s p d m H f = 0 := by
      intro f
      have h2 : ∀ c ∈ slice s d m, part s p H c * 1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hpn c) zero_le_one).1 hM.symm
      refine Finset.sum_eq_zero fun c hc => ?_
      have h3 := h2 c hc
      rw [mul_one] at h3
      rw [h3, zero_mul]
    simp only [hzero, abs_zero, mul_zero, Finset.sum_const_zero, ← hM]
    norm_num
  set u : K → ℝ := fun i => trialVar (s i) p *
    (partSum s p d m H (fun c => slope (s i) p (c i)) / M) with hu
  have hnb := not_both_large h0 h1 hr hd hdr hfib hH hM (u := u) fun i => rfl
  set A := heavy s p d m r H u with hA
  have hAH : A ⊆ H := Finset.filter_subset _ _
  have hms := fun i (hi : i ∈ A) => mult_spec (fun i hi => (Finset.mem_filter.1 hi).2.1) hi (u := u)
  -- variance times mean slope against mean signed deviation
  have happ : ∀ i ∈ H, |M * u i - partSum s p d m H fun c => dev s p c i| ≤
      2 * M + 38 * partSum s p d m H (fun c => en s p c i) := by
    intro i hi
    have h2 : M * u i - (partSum s p d m H fun c => dev s p c i) =
        partSum s p d m H fun c => trialVar (s i) p * slope (s i) p (c i) + (-1) * dev s p c i := by
      rw [partSum_add, partSum_mul, partSum_mul, hu]
      field_simp
      ring
    rw [h2]
    refine (abs_partSum_le h0 h1 d m H _).trans ?_
    rw [hMd, ← partSum_mul, ← partSum_mul, ← partSum_add]
    refine partSum_mono h0 h1 d m H fun c _ => ?_
    have h3 := slope_approx (h0 i) (h1 i) (hvpos i hi) (c i)
    rw [mul_one, neg_one_mul, ← sub_eq_add_neg]
    exact h3
  set X : ℝ := ∑ i ∈ H, partSum s p d m H (fun c => en s p c i) with hX
  set W : ℝ := ∑ i ∈ H, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
        partSum s p d m H (edge s p i))) with hW
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => hG0 i
  have herr : ∑ i ∈ H, (d i : ℝ) * (2 * M + 38 * partSum s p d m H (fun c => en s p c i)) ≤
      4 * (r : ℝ) ^ 2 * M + 38 * r * X := by
    have h2 : ∀ i ∈ H, (d i : ℝ) * (2 * M + 38 * partSum s p d m H (fun c => en s p c i)) ≤
        d i * (2 * M) + 38 * r * partSum s p d m H (fun c => en s p c i) := fun i _ => by
      have := mul_le_mul_of_nonneg_right (hdR i).2 (hG0 i)
      nlinarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hX]
    nlinarith
  -- the groups that are not heavy
  have hlight : ∑ i ∈ H \ A, (d i : ℝ) * (M * |u i|) ≤
      2 * stepScale * (r : ℝ) ^ 2 * M + r * X + 3000 * W := by
    have h2 : ∀ i ∈ H \ A, (d i : ℝ) * (M * |u i|) ≤ d i * (stepScale * M) +
        r * partSum s p d m H (fun c => en s p c i) + 3000 * (d i * (Real.exp (trialVar (s i) p / 512) *
          (trialVar (s i) p * partSum s p d m H (edge s p i)))) := by
      intro i hi
      obtain ⟨hiH, hiA⟩ := Finset.mem_sdiff.1 hi
      have hv := hvpos i hiH
      have hd0 := (hdR i).1
      have t1 : 0 ≤ (d i : ℝ) * (stepScale * M) := by positivity
      have t2 : 0 ≤ r * partSum s p d m H (fun c => en s p c i) := mul_nonneg hr0.le (hG0 i)
      have t3 : 0 ≤ 3000 * (d i * (Real.exp (trialVar (s i) p / 512) *
          (trialVar (s i) p * partSum s p d m H (edge s p i)))) := by
        have := hE0 i
        have : 0 ≤ trialVar (s i) p := by linarith
        positivity
      by_contra hcon
      push Not at hcon
      refine hiA (Finset.mem_filter.2 ⟨hiH, ?_, ?_, ?_⟩)
      · by_contra h
        push Not at h
        have : (d i : ℝ) * (M * |u i|) ≤ d i * (stepScale * M) := by
          rw [mul_comm M]; gcongr
        linarith
      · by_contra h
        push Not at h
        have h3 := mul_lt_mul_of_pos_left h hM
        have h4 : M * (r * (partSum s p d m H (fun c => en s p c i) / M)) =
            r * partSum s p d m H (fun c => en s p c i) := by field_simp
        rw [h4] at h3
        have h5 : M * (d i * |u i|) = d i * (M * |u i|) := by ring
        rw [h5] at h3
        linarith
      · by_contra h
        push Not at h
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le hM.le) hd0
        have h4 : (d i : ℝ) * (M * (3000 * Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
            (partSum s p d m H (edge s p i) / M)))) = 3000 * (d i * (Real.exp (trialVar (s i) p / 512) *
          (trialVar (s i) p * partSum s p d m H (edge s p i)))) := by field_simp
        rw [h4] at h3
        linarith
    refine (Finset.sum_le_sum h2).trans ?_
    have hsub : H \ A ⊆ H := Finset.sdiff_subset
    have t0 : ∀ i ∈ H, 0 ≤ (d i : ℝ) * (stepScale * M) + r * partSum s p d m H (fun c => en s p c i) +
        3000 * (d i * (Real.exp (trialVar (s i) p / 512) *
          (trialVar (s i) p * partSum s p d m H (edge s p i)))) := by
      intro i hi
      have := hE0 i
      have := hG0 i
      have : 0 ≤ trialVar (s i) p := by linarith [hvpos i hi]
      positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => t0 i hi).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hX, ← hW]
    have h3 : (∑ i ∈ H, (d i : ℝ)) * (stepScale * M) ≤ 2 * (r : ℝ) ^ 2 * (stepScale * M) := by gcongr
    linarith
  -- the heavy groups
  have hheavy : ∑ i ∈ A, (d i : ℝ) * |u i| ≤
      32 * stepScale * (r : ℝ) ^ 2 + |∑ i ∈ A, (d i : ℝ) * u i| := by
    have hside : ∀ (F : Finset K) (F' : Finset K), F ⊆ A → F ⊆ F' →
        ∑ i ∈ F', d i * (mult A u i).natAbs < 8 * r ^ 2 →
        ∑ i ∈ F, (d i : ℝ) * |u i| ≤ 16 * stepScale * (r : ℝ) ^ 2 := by
      intro F F' hF hF' h
      have h2 : ∑ i ∈ F, d i * (mult A u i).natAbs ≤ 8 * r ^ 2 :=
        (Finset.sum_le_sum_of_subset hF').trans h.le
      have h3 : ∑ i ∈ F, (d i : ℝ) * (mult A u i).natAbs ≤ 8 * (r : ℝ) ^ 2 := by exact_mod_cast h2
      calc _ ≤ ∑ i ∈ F, 2 * stepScale * ((d i : ℝ) * (mult A u i).natAbs) :=
            Finset.sum_le_sum fun i hi => by
              have := mul_le_mul_of_nonneg_left (hms i (hF hi)).2.2.1 (hdR i).1
              linarith
        _ ≤ 2 * stepScale * (8 * (r : ℝ) ^ 2) := by rw [← Finset.mul_sum]; gcongr
        _ = _ := by ring
    have e1 := Finset.sum_filter_add_sum_filter_not A (fun i => 0 < u i) fun i => (d i : ℝ) * |u i|
    have e2 := Finset.sum_filter_add_sum_filter_not A (fun i => 0 < u i) fun i => (d i : ℝ) * u i
    have e3 : ∑ i ∈ A.filter (fun i => 0 < u i), (d i : ℝ) * u i =
        ∑ i ∈ A.filter (fun i => 0 < u i), (d i : ℝ) * |u i| :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_pos (Finset.mem_filter.1 hi).2]
    have e4 : ∑ i ∈ A.filter (fun i => ¬ 0 < u i), (d i : ℝ) * u i =
        -∑ i ∈ A.filter (fun i => ¬ 0 < u i), (d i : ℝ) * |u i| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [abs_of_nonpos (not_lt.1 (Finset.mem_filter.1 hi).2)]; ring
    rw [e3, e4] at e2
    rw [← e1, ← e2]
    set P := ∑ i ∈ A.filter (fun i => 0 < u i), (d i : ℝ) * |u i|
    set N := ∑ i ∈ A.filter (fun i => ¬ 0 < u i), (d i : ℝ) * |u i|
    rw [not_and_or, not_le, not_le] at hnb
    rcases hnb with h | h
    · have := hside (A.filter fun i => 0 < u i) _ (Finset.filter_subset _ _) (fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, (hms i (Finset.mem_filter.1 hi).1).2.2.2.2
          (Finset.mem_filter.1 hi).2⟩) h
      have h5 := neg_abs_le (P + -N)
      linarith
    · have := hside (A.filter fun i => ¬ 0 < u i) _ (Finset.filter_subset _ _) (fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ i, by
          obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hi
          have h8 := hms i h6
          have h9 : ¬ 0 < mult A u i := fun h' => h7 (h8.2.2.2.1 h')
          have h10 := h8.1
          omega⟩) h
      have h5 := le_abs_self (P + -N)
      linarith
  -- assembly
  have s1 : ∑ i ∈ H, (d i : ℝ) * (M * |u i|) =
      ∑ i ∈ H \ A, (d i : ℝ) * (M * |u i|) + M * ∑ i ∈ A, (d i : ℝ) * |u i| := by
    rw [← Finset.sum_sdiff hAH, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have s2 : M * |∑ i ∈ A, (d i : ℝ) * u i| ≤ |∑ i ∈ H, (d i : ℝ) * (M * u i)| +
      ∑ i ∈ H \ A, (d i : ℝ) * (M * |u i|) := by
    have h2 : M * ∑ i ∈ A, (d i : ℝ) * u i = ∑ i ∈ H, (d i : ℝ) * (M * u i) -
        ∑ i ∈ H \ A, (d i : ℝ) * (M * u i) := by
      rw [← Finset.sum_sdiff hAH, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : M * |∑ i ∈ A, (d i : ℝ) * u i| = |M * ∑ i ∈ A, (d i : ℝ) * u i| := by
      rw [abs_mul, abs_of_pos hM]
    rw [h3, h2]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))))
    rw [abs_mul, abs_mul, abs_of_pos hM, abs_of_nonneg (hdR i).1]
  have s3 : |∑ i ∈ H, (d i : ℝ) * (M * u i)| ≤
      |∑ i ∈ H, (d i : ℝ) * partSum s p d m H fun c => dev s p c i| +
      ∑ i ∈ H, (d i : ℝ) * (2 * M + 38 * partSum s p d m H (fun c => en s p c i)) := by
    have h2 : ∑ i ∈ H, (d i : ℝ) * (M * u i) =
        ∑ i ∈ H, (d i : ℝ) * (partSum s p d m H fun c => dev s p c i) +
        ∑ i ∈ H, (d i : ℝ) * (M * u i - partSum s p d m H fun c => dev s p c i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => ?_)))
    rw [abs_mul, abs_of_nonneg (hdR i).1]
    exact mul_le_mul_of_nonneg_left (happ i hi) (hdR i).1
  have s4 : ∑ i ∈ H, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| ≤
      ∑ i ∈ H, (d i : ℝ) * (M * |u i|) +
      ∑ i ∈ H, (d i : ℝ) * (2 * M + 38 * partSum s p d m H (fun c => en s p c i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hdR i).1
    have h2 := abs_sub_abs_le_abs_sub (partSum s p d m H fun c => dev s p c i) (M * u i)
    rw [abs_sub_comm, abs_mul M, abs_of_pos hM] at h2
    linarith [happ i hi]
  have s5 := mul_le_mul_of_nonneg_left hheavy hM.le
  nlinarith

include h0 h1 in
/-- The case of (8) of the written proof in which the total equals its mean, for groups of trials with
any success probabilities strictly between `0` and `1`. -/
theorem grouped_bound {d : K → ℕ} {r : ℕ} (hr : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hK : Fintype.card K ≤ 2 * r) (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {m : ℤ}
    (hm : (m : ℝ) = ∑ i, (d i : ℝ) * trialMean (s i) p) :
    ∑ i, (d i : ℝ) * |∑ c ∈ slice s d m, countWeight s p c * dev s p c i| ≤
      2 ^ 33 * (r : ℝ) ^ 2 * ∑ c ∈ slice s d m, countWeight s p c := by
  set Z := ∑ c ∈ slice s d m, countWeight s p c with hZ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hW0 := fun c => countWeight_nonneg h0 h1 c
  have hdR : ∀ i, (0 : ℝ) ≤ d i ∧ (d i : ℝ) ≤ r := fun i =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hdr i⟩
  have hKr : (Fintype.card K : ℝ) ≤ 2 * r := by exact_mod_cast hK
  have hall : ∀ f : (K → ℤ) → ℝ, ∑ H ∈ (big s p).powerset, partSum s p d m H f =
      ∑ c ∈ slice s d m, countWeight s p c * f c := by
    intro f
    simp only [partSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, sum_part]
  have hone : ∀ H ∈ (big s p).powerset,
      ∑ i, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| ≤
        (36 * stepScale + 264) * (r : ℝ) ^ 2 * (partSum s p d m H fun _ => 1) +
        112 * r * (partSum s p d m H fun c => ∑ i, en s p c i) +
        6000 * ∑ i ∈ H, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
          partSum s p d m H (edge s p i))) := by
    intro H hHp
    have hH := Finset.mem_powerset.1 hHp
    have hpn := fun c => part_nonneg h0 h1 H c
    have hM0 : 0 ≤ partSum s p d m H fun _ => 1 :=
      Finset.sum_nonneg fun c _ => mul_nonneg (hpn c) zero_le_one
    have hG0 : ∀ i, 0 ≤ partSum s p d m H (fun c => en s p c i) := fun i =>
      Finset.sum_nonneg fun c _ => mul_nonneg (hpn c) (en_nonneg h0 h1 c i)
    have h2 := part_bound h0 h1 hr hd hdr hK hfib (m := m) hH
    have h3 : ∑ i ∈ Finset.univ \ H, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| ≤
        17 * r * (partSum s p d m H fun c => ∑ i, en s p c i) +
          128 * (r : ℝ) ^ 2 * partSum s p d m H fun _ => 1 := by
      have h4 : ∀ i ∈ Finset.univ \ H, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| ≤
          17 * r * partSum s p d m H (fun c => en s p c i) +
            64 * r * partSum s p d m H fun _ => 1 := by
        intro i hi
        have h5 := abs_dev_outside h0 h1 d m (Finset.mem_sdiff.1 hi).2
        calc _ ≤ (r : ℝ) * (17 * partSum s p d m H (fun c => en s p c i) +
              64 * partSum s p d m H fun _ => 1) :=
              mul_le_mul (hdR i).2 h5 (abs_nonneg _) hr0.le
          _ = _ := by ring
      refine (Finset.sum_le_sum h4).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        Finset.sdiff_subset fun i _ _ => ?_).trans ?_)
      · have := hG0 i; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, partSum_sum, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
        have : (Fintype.card K : ℝ) * (64 * r * partSum s p d m H fun _ => 1) ≤
            2 * r * (64 * r * partSum s p d m H fun _ => 1) := by gcongr
        linarith
    have h4 : |∑ i ∈ H, (d i : ℝ) * partSum s p d m H fun c => dev s p c i| ≤
        ∑ i ∈ Finset.univ \ H, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| := by
      have h5 : ∑ i, (d i : ℝ) * (partSum s p d m H fun c => dev s p c i) = 0 := by
        simp only [← partSum_mul]
        rw [← partSum_sum]
        refine Finset.sum_eq_zero fun c hc => ?_
        have h6 : ∑ i, (d i : ℝ) * (c i : ℝ) = m := by exact_mod_cast (mem_slice.1 hc).2
        have h7 : ∑ i, (d i : ℝ) * dev s p c i = 0 := by
          simp only [dev, mul_sub, Finset.sum_sub_distrib]
          rw [h6, hm, sub_self]
        change part s p H c * ∑ i, (d i : ℝ) * dev s p c i = 0
        rw [h7, mul_zero]
      rw [← Finset.sum_sdiff (Finset.subset_univ H)] at h5
      rw [show ∑ i ∈ H, (d i : ℝ) * (partSum s p d m H fun c => dev s p c i) =
        -∑ i ∈ Finset.univ \ H, (d i : ℝ) * (partSum s p d m H fun c => dev s p c i) by linarith, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [abs_mul, abs_of_nonneg (hdR i).1]
    have h5 : ∑ i ∈ H, partSum s p d m H (fun c => en s p c i) ≤
        partSum s p d m H fun c => ∑ i, en s p c i := by
      rw [partSum_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => hG0 i
    have h6 : 78 * (r : ℝ) * ∑ i ∈ H, partSum s p d m H (fun c => en s p c i) ≤
        78 * r * partSum s p d m H fun c => ∑ i, en s p c i := by gcongr
    rw [← Finset.sum_sdiff (Finset.subset_univ H)]
    linarith
  have hedge : ∑ H ∈ (big s p).powerset, ∑ i ∈ H, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) *
      (trialVar (s i) p * partSum s p d m H (edge s p i))) ≤ 1024 * (r : ℝ) ^ 2 * Z := by
    have h2 : ∀ H ∈ (big s p).powerset, ∑ i ∈ H, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) *
        (trialVar (s i) p * partSum s p d m H (edge s p i))) =
        ∑ i ∈ big s p, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
          ∑ c ∈ slice s d m, (if i ∈ H then part s p H c else 0) * edge s p i c)) := by
      intro H hH
      rw [← Finset.sum_subset (Finset.mem_powerset.1 hH)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hi, ite_true, partSum]
      · intro i _ hi
        simp [hi]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    have h3 : ∀ i ∈ big s p, ∑ H ∈ (big s p).powerset, (d i : ℝ) * (Real.exp (trialVar (s i) p / 512) *
        (trialVar (s i) p * ∑ c ∈ slice s d m, (if i ∈ H then part s p H c else 0) * edge s p i c)) ≤
        512 * r * Z := by
      intro i hi
      have hv := mem_big.1 hi
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      have h4 : ∑ c ∈ slice s d m, ∑ H ∈ (big s p).powerset,
          (if i ∈ H then part s p H c else 0) * edge s p i c ≤ Real.exp (-(trialVar (s i) p / 256)) * Z := by
        rw [hZ, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← Finset.sum_mul, sum_part_mem s p c hi]
        unfold edge
        split_ifs with h
        · rw [mul_one]
          exact mul_le_mul_of_nonneg_right (cut_le_exp (by linarith) h) (hW0 c)
        · rw [mul_zero]; exact mul_nonneg (Real.exp_pos _).le (hW0 c)
      have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun c _ => hW0 c
      set v := trialVar (s i) p with hvd
      have hv0 : 0 ≤ v := by linarith
      have h5 : Real.exp (v / 512) * (v * (Real.exp (-(v / 256)) * Z)) ≤ 512 * Z := by
        have h6 : Real.exp (v / 512) * Real.exp (-(v / 256)) = Real.exp (-(v / 512)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h7 : v / 512 * Real.exp (-(v / 512)) ≤ 1 := by
          have h8 := Real.add_one_le_exp (v / 512)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith
        calc _ = v * (Real.exp (v / 512) * Real.exp (-(v / 256))) * Z := by ring
          _ = 512 * (v / 512 * Real.exp (-(v / 512))) * Z := by rw [h6]; ring
          _ ≤ 512 * 1 * Z := by gcongr
          _ = _ := by ring
      calc _ ≤ (r : ℝ) * (Real.exp (v / 512) * (v * (Real.exp (-(v / 256)) * Z))) := by
            refine mul_le_mul (hdR i).2 ?_ ?_ hr0.le
            · gcongr
            · refine mul_nonneg (Real.exp_pos _).le (mul_nonneg hv0 (Finset.sum_nonneg fun c _ =>
                Finset.sum_nonneg fun H _ => mul_nonneg ?_ ?_))
              · split_ifs
                · exact part_nonneg h0 h1 H c
                · exact le_rfl
              · unfold edge; split_ifs <;> norm_num
        _ ≤ r * (512 * Z) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun c _ => hW0 c
    rw [nsmul_eq_mul]
    have h4 : ((big s p).card : ℝ) ≤ 2 * r := le_trans (by exact_mod_cast Finset.card_le_univ _) hKr
    calc _ ≤ 2 * (r : ℝ) * (512 * r * Z) := by gcongr
      _ = _ := by ring
  have hen := sum_energy_le h0 h1 hr hd hdr hK hm
  rw [← hZ] at hen
  have hstart : ∑ i, (d i : ℝ) * |∑ c ∈ slice s d m, countWeight s p c * dev s p c i| ≤
      ∑ H ∈ (big s p).powerset, ∑ i, (d i : ℝ) * |partSum s p d m H fun c => dev s p c i| := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hall, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hdR i).1
  refine (hstart.trans (Finset.sum_le_sum hone)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hall, hall]
  simp only [mul_one]
  rw [← hZ]
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun c _ => hW0 c
  have h7 : 112 * (r : ℝ) * ∑ c ∈ slice s d m, countWeight s p c * ∑ i, en s p c i ≤
      112 * r * (112 * r * Z) := by gcongr
  have h8 : 0 ≤ (r : ℝ) ^ 2 * Z := by positivity
  unfold stepScale
  nlinarith

end

end SquareRootThresholdMassActionAccuracyShared

end
