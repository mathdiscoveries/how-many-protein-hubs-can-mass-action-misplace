/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Energy
public import SquareRootThresholdMassActionAccuracyShared.Pressure
public import SquareRootThresholdMassActionAccuracyShared.ShortZero

/-!
# The mean counts on a slice

Preparation of the main estimate of the upper bound, which is `grouped_bound` in `GroupedBound.lean`.
Independent trials with success probabilities strictly between `0` and `1` are divided into at most `2 r`
groups, a success in the group `i` counts `d i` with `1 ≤ d i ≤ r`, and at most two groups share a value of
`d`, where `r ≥ 1`. Conditional on the weighted total being equal to its mean, the mean counts move by a
total weighted distance of at most `C r²`. This module proves that the mean slopes of the groups cannot be
large with both signs.

The weight of a group with variance at least `64` is split into a part with a smooth cutoff and the rest.
Expanding the product gives one weight for every set `H` of groups that carry the cutoff. A group outside
`H` is either small or far from its mean, so its energy controls its distance. For the groups in `H` the
mean slopes are compared by translations along a cheap zero-sum sublist.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Fintype K] [DecidableEq K]

/-- The groups with variance at least `64`. -/
def big (s : K → Finset ι) (p : ι → ℝ) : Finset K := Finset.univ.filter fun i => 64 ≤ trialVar (s i) p

/-- The part of the weight of `c` in which the groups of `H` carry the cutoff. -/
def part (s : K → Finset ι) (p : ι → ℝ) (H : Finset K) (c : K → ℤ) : ℝ :=
  (∏ i ∈ H, PB (s i) p (c i) * cut (trialVar (s i) p) (dev s p c i)) *
    (∏ i ∈ big s p \ H, PB (s i) p (c i) * (1 - cut (trialVar (s i) p) (dev s p c i))) *
    ∏ i ∈ Finset.univ \ big s p, PB (s i) p (c i)

/-- The indicator of the edge of a group. -/
def edge (s : K → Finset ι) (p : ι → ℝ) (i : K) (c : K → ℤ) : ℝ :=
  if trialVar (s i) p / 8 < |dev s p c i| then 1 else 0

theorem sum_part (s : K → Finset ι) (p : ι → ℝ) (c : K → ℤ) :
    ∑ H ∈ (big s p).powerset, part s p H c = countWeight s p c := by
  simp only [part]
  rw [← Finset.sum_mul, ← Finset.prod_add, countWeight, ← Finset.prod_sdiff (Finset.subset_univ (big s p)),
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by ring

theorem sum_part_mem (s : K → Finset ι) (p : ι → ℝ) (c : K → ℤ) {i : K} (hi : i ∈ big s p) :
    ∑ H ∈ (big s p).powerset, (if i ∈ H then part s p H c else 0) =
      cut (trialVar (s i) p) (dev s p c i) * countWeight s p c := by
  have h := Finset.prod_add (fun j => PB (s j) p (c j) * cut (trialVar (s j) p) (dev s p c j))
    (fun j => if j = i then 0 else PB (s j) p (c j) * (1 - cut (trialVar (s j) p) (dev s p c j)))
    (big s p)
  have h1 : ∏ j ∈ big s p, (PB (s j) p (c j) * cut (trialVar (s j) p) (dev s p c j) +
      if j = i then 0 else PB (s j) p (c j) * (1 - cut (trialVar (s j) p) (dev s p c j))) =
      cut (trialVar (s i) p) (dev s p c i) * ∏ j ∈ big s p, PB (s j) p (c j) := by
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ (fun j => PB (s j) p (c j)) hi,
      ite_eq_left rfl, Finset.prod_congr rfl fun j hj => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hj)]]
    have h2 : ∏ j ∈ (big s p).erase i, (PB (s j) p (c j) * cut (trialVar (s j) p) (dev s p c j) +
        PB (s j) p (c j) * (1 - cut (trialVar (s j) p) (dev s p c j))) =
        ∏ j ∈ (big s p).erase i, PB (s j) p (c j) := Finset.prod_congr rfl fun j _ => by ring
    rw [h2]; ring
  rw [h1] at h
  rw [countWeight, ← Finset.prod_sdiff (Finset.subset_univ (big s p)),
    mul_comm (∏ j ∈ Finset.univ \ big s p, PB (s j) p (c j)), ← mul_assoc, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  split_ifs with hH
  · rw [part]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right]
    rintro rfl
    exact (Finset.mem_sdiff.1 hj).2 hH
  · rw [Finset.prod_eq_zero (i := i) (Finset.mem_sdiff.2 ⟨hi, hH⟩) (by simp), mul_zero,
      zero_mul]

section

variable {s : K → Finset ι} {p : ι → ℝ} (h0 : ∀ i, ∀ j ∈ s i, 0 < p j) (h1 : ∀ i, ∀ j ∈ s i, p j < 1)

omit [DecidableEq K] [DecidableEq ι] in
theorem mem_big {i : K} : i ∈ big s p ↔ 64 ≤ trialVar (s i) p := by simp [big]

include h0 h1 in
theorem part_nonneg (H : Finset K) (c : K → ℤ) : 0 ≤ part s p H c := by
  have hP := fun i => PB_nonneg (fun j hj => (h0 i j hj).le) (fun j hj => (h1 i j hj).le) (c i)
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun i _ => mul_nonneg (hP i) (cut_pos _ _).le
  · refine Finset.prod_nonneg fun i hi => mul_nonneg (hP i) (sub_nonneg.2 (cut_le_one ?_ _))
    have := mem_big.1 (Finset.mem_sdiff.1 hi).1
    linarith
  · exact Finset.prod_nonneg fun i _ => hP i

theorem part_eq_zero {H : Finset K} {c : K → ℤ} (hc : ∃ i, c i < 0 ∨ ((s i).card : ℤ) < c i) :
    part s p H c = 0 := by
  obtain ⟨i, hi⟩ := hc
  have hP := PB_eq_zero p hi
  rw [part]
  by_cases h : i ∈ H
  · rw [Finset.prod_eq_zero h (by rw [hP, zero_mul]), zero_mul, zero_mul]
  · by_cases h' : i ∈ big s p
    · rw [Finset.prod_eq_zero (s := big s p \ H) (Finset.mem_sdiff.2 ⟨h', h⟩) (by rw [hP, zero_mul]),
        mul_zero, zero_mul]
    · rw [Finset.prod_eq_zero (s := Finset.univ \ big s p)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, h'⟩) hP, mul_zero]

include h0 h1 in
/-- The slope inequality `cut_shift` for all coordinates of a translation together. -/
theorem part_shift {H : Finset K} (hH : H ⊆ big s p) {c z : K → ℤ} (hz : ∀ i, i ∉ H → z i = 0)
    (hzv : ∀ i, |(z i : ℝ)| ≤ trialVar (s i) p / 16)
    (hc : ∀ i, z i ≠ 0 → |dev s p c i| ≤ trialVar (s i) p / 8) :
    part s p H c * Real.exp (∑ i ∈ H, (z i * slope (s i) p (c i) -
      13 * (z i : ℝ) ^ 2 / trialVar (s i) p)) ≤ part s p H (fun i => c i - z i) := by
  have hP := fun i (k : ℤ) =>
    PB_nonneg (fun j hj => (h0 i j hj).le) (fun j hj => (h1 i j hj).le) k
  have hoff : ∀ i, i ∉ H → c i - z i = c i := fun i hi => by rw [hz i hi, sub_zero]
  have e1 : ∏ i ∈ big s p \ H, PB (s i) p (c i - z i) *
      (1 - cut (trialVar (s i) p) (dev s p (fun i => c i - z i) i)) =
      ∏ i ∈ big s p \ H, PB (s i) p (c i) * (1 - cut (trialVar (s i) p) (dev s p c i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [dev]
    rw [hoff i (Finset.mem_sdiff.1 hi).2]
  have e2 : ∏ i ∈ Finset.univ \ big s p, PB (s i) p (c i - z i) =
      ∏ i ∈ Finset.univ \ big s p, PB (s i) p (c i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hoff i fun h => (Finset.mem_sdiff.1 hi).2 (hH h)]
  rw [part, part, e1, e2]
  have e3 : (∏ i ∈ H, PB (s i) p (c i) * cut (trialVar (s i) p) (dev s p c i)) *
      Real.exp (∑ i ∈ H, (z i * slope (s i) p (c i) - 13 * (z i : ℝ) ^ 2 / trialVar (s i) p)) ≤
      ∏ i ∈ H, PB (s i) p (c i - z i) * cut (trialVar (s i) p) (dev s p (fun i => c i - z i) i) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg (hP i _) (cut_pos _ _).le)
      (Real.exp_pos _).le) fun i hi => ?_
    by_cases hzi : z i = 0
    · simp [hzi, dev]
    · exact cut_shift (h0 i) (h1 i) (mem_big.1 (hH hi)) (hc i hzi) (hzv i)
  have h2 : 0 ≤ ∏ i ∈ big s p \ H, PB (s i) p (c i) * (1 - cut (trialVar (s i) p) (dev s p c i)) := by
    refine Finset.prod_nonneg fun i hi => mul_nonneg (hP i _) (sub_nonneg.2 (cut_le_one ?_ _))
    have := mem_big.1 (Finset.mem_sdiff.1 hi).1
    linarith
  have h3 : 0 ≤ ∏ i ∈ Finset.univ \ big s p, PB (s i) p (c i) :=
    Finset.prod_nonneg fun i _ => hP i _
  calc _ = (∏ i ∈ H, PB (s i) p (c i) * cut (trialVar (s i) p) (dev s p c i)) *
      Real.exp (∑ i ∈ H, (z i * slope (s i) p (c i) - 13 * (z i : ℝ) ^ 2 / trialVar (s i) p)) *
      (∏ i ∈ big s p \ H, PB (s i) p (c i) * (1 - cut (trialVar (s i) p) (dev s p c i))) *
      ∏ i ∈ Finset.univ \ big s p, PB (s i) p (c i) := by ring
    _ ≤ _ := by gcongr

include h0 h1 in
/-- The injectivity of the translation in Section 5 of the written proof. -/
theorem sum_translate_le (H : Finset K) {d : K → ℕ} {m : ℤ} {z : K → ℤ}
    (hz : ∑ i, (d i : ℤ) * z i = 0) :
    ∑ c ∈ slice s d m, part s p H (fun i => c i - z i) ≤ ∑ c ∈ slice s d m, part s p H c := by
  have hinj : Set.InjOn (fun (c : K → ℤ) i => c i - z i) (slice s d m) := by
    intro c _ c' _ h
    funext i
    have := congrFun h i
    simp only at this
    omega
  rw [← Finset.sum_image (f := fun c => part s p H c) hinj,
    ← Finset.sum_filter_add_sum_filter_not _ (fun c => c ∈ slice s d m)]
  have h2 : ∑ c ∈ ((slice s d m).image fun (c : K → ℤ) i => c i - z i).filter
      (fun c => ¬ c ∈ slice s d m), part s p H c = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 h3
    refine part_eq_zero ?_
    by_contra hcon
    push Not at hcon
    refine h4 (mem_slice.2 ⟨fun i => ⟨(hcon i).1, (hcon i).2⟩, ?_⟩)
    simp only [mul_sub, Finset.sum_sub_distrib, hz, (mem_slice.1 hc').2, sub_zero]
  rw [h2, add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => (Finset.mem_filter.1 hc).2)
    fun c _ _ => part_nonneg h0 h1 H c

/-- The mean of `h` for the part `H`, before division by the total weight. -/
def partSum (s : K → Finset ι) (p : ι → ℝ) (d : K → ℕ) (m : ℤ) (H : Finset K) (h : (K → ℤ) → ℝ) : ℝ :=
  ∑ c ∈ slice s d m, part s p H c * h c

/-- The scale of the multiplicities. -/
def stepScale : ℝ := 2 ^ 26

/-- The groups of `H` whose mean slope is large enough to matter. -/
def heavy (s : K → Finset ι) (p : ι → ℝ) (d : K → ℕ) (m : ℤ) (r : ℕ) (H : Finset K) (u : K → ℝ) :
    Finset K :=
  H.filter fun i => stepScale ≤ |u i| ∧
    r * (partSum s p d m H (fun c => en s p c i) / partSum s p d m H fun _ => 1) ≤ d i * |u i| ∧
    3000 * Real.exp (trialVar (s i) p / 512) * (trialVar (s i) p *
      (partSum s p d m H (edge s p i) / partSum s p d m H fun _ => 1)) ≤ |u i|

/-- The signed multiplicity of a heavy group. -/
def mult (A : Finset K) (u : K → ℝ) (i : K) : ℤ :=
  if i ∈ A then (if 0 < u i then ⌊|u i| / stepScale⌋ else -⌊|u i| / stepScale⌋) else 0

omit [Fintype K] in
theorem mult_spec {A : Finset K} {u : K → ℝ} (hA : ∀ i ∈ A, stepScale ≤ |u i|) {i : K} (hi : i ∈ A) :
    1 ≤ (mult A u i).natAbs ∧ stepScale * (mult A u i).natAbs ≤ |u i| ∧
      |u i| ≤ 2 * stepScale * (mult A u i).natAbs ∧ (0 < mult A u i ↔ 0 < u i) := by
  have hD : (0 : ℝ) < stepScale := by unfold stepScale; positivity
  have h1 : 1 ≤ |u i| / stepScale := by rw [le_div_iff₀ hD, one_mul]; exact hA i hi
  have h2 : 1 ≤ ⌊|u i| / stepScale⌋ := Int.le_floor.2 (by exact_mod_cast h1)
  have h3 := Int.floor_le (|u i| / stepScale)
  have h4 := Int.lt_floor_add_one (|u i| / stepScale)
  have h5 : ((mult A u i).natAbs : ℤ) = ⌊|u i| / stepScale⌋ := by
    simp only [mult, hi, ite_true]; split_ifs <;> omega
  have h5' : ((mult A u i).natAbs : ℝ) = ⌊|u i| / stepScale⌋ := by
    have h6 := congrArg (Int.cast : ℤ → ℝ) h5
    rwa [Int.cast_natCast] at h6
  have h2' : (1 : ℝ) ≤ ⌊|u i| / stepScale⌋ := by exact_mod_cast h2
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [h5']; rw [le_div_iff₀ hD] at h3; linarith
  · rw [h5']; rw [div_lt_iff₀ hD] at h4; nlinarith
  · simp only [mult, hi, ite_true]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by omega⟩
    · exact ⟨fun h' => by omega, fun h' => absurd h' h⟩

include h0 h1 in
/-- This replaces the statement in Section 5 that (9) is impossible. If both signs were large,
`exists_cheap_zero_sum` would give a translation that `no_favoured_translation` excludes. -/
theorem not_both_large {d : K → ℕ} {r : ℕ} (hr : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {m : ℤ} {H : Finset K}
    (hH : H ⊆ big s p) (hM : 0 < partSum s p d m H fun _ => 1) {u : K → ℝ}
    (hu : ∀ i, u i = trialVar (s i) p *
      (partSum s p d m H (fun c => slope (s i) p (c i)) / partSum s p d m H fun _ => 1)) :
    ¬ (8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < mult (heavy s p d m r H u) u i),
        d i * (mult (heavy s p d m r H u) u i).natAbs ∧
      8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => mult (heavy s p d m r H u) u i < 0),
        d i * (mult (heavy s p d m r H u) u i).natAbs) := by
  rintro ⟨hpos, hneg⟩
  set A := heavy s p d m r H u with hA
  set a := mult A u with ha
  set M := partSum s p d m H fun _ => 1 with hMd
  have hAH : A ⊆ H := Finset.filter_subset _ _
  have hAspec := fun i (hi : i ∈ A) => (Finset.mem_filter.1 hi).2
  have hms := fun i (hi : i ∈ A) => mult_spec (fun i hi => (hAspec i hi).1) hi
  have ha0 : ∀ i, i ∉ A → a i = 0 := fun i hi => by simp [ha, mult, hi]
  obtain ⟨t, z, hza, hzne, hz0, hzt, hzl⟩ := exists_cheap_zero_sum hr hd hdr hfib hpos hneg
  have hz0' : ∀ i, i ∉ A → z i = 0 := fun i hi => by
    have h2 := hza i; have h3 := ha0 i hi; omega
  have hD : (0 : ℝ) < stepScale := by unfold stepScale; positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hvpos : ∀ i ∈ H, 64 ≤ trialVar (s i) p := fun i hi => mem_big.1 (hH hi)
  have hpn := fun c => part_nonneg h0 h1 H c
  have hW : ∑ c ∈ slice s d m, part s p H c / M = 1 := by
    rw [← Finset.sum_div]
    have : ∑ c ∈ slice s d m, part s p H c = M := by simp [hMd, partSum]
    rw [this, div_self hM.ne']
  have hav : ∀ h : (K → ℤ) → ℝ, ∑ c ∈ slice s d m, part s p H c / M * h c = partSum s p d m H h / M := by
    intro h
    rw [partSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hule : ∀ i ∈ H, |u i| ≤ 200 * trialVar (s i) p := by
    intro i hi
    have hv := hvpos i hi
    rw [hu i, abs_mul, abs_of_nonneg (by linarith : 0 ≤ trialVar (s i) p), mul_comm (200 : ℝ), ← hav]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ c ∈ slice s d m, part s p H c / M * 200 := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h2 : 0 ≤ part s p H c / M := div_nonneg (hpn c) hM.le
          rw [abs_mul, abs_of_nonneg h2]
          exact mul_le_mul_of_nonneg_left (abs_slope_le (h0 i) (h1 i) hv _) h2
      _ = 200 := by rw [← Finset.sum_mul, hW, one_mul]
  have hzle : ∀ i, (z i).natAbs ≤ (a i).natAbs := fun i => by have := hza i; omega
  have hzR : ∀ i, |(z i : ℝ)| = (z i).natAbs := fun i => by rw [Nat.cast_natAbs]; push_cast; rfl
  have hzu : ∀ i ∈ A, stepScale * |(z i : ℝ)| ≤ |u i| := by
    intro i hi
    refine le_trans ?_ (hms i hi).2.1
    rw [hzR]
    have : ((z i).natAbs : ℝ) ≤ (a i).natAbs := by exact_mod_cast hzle i
    gcongr
  have hzv : ∀ i, |(z i : ℝ)| ≤ trialVar (s i) p / 16 := by
    intro i
    by_cases hi : i ∈ A
    · have h2 := hzu i hi
      have h3 := hule i (hAH hi)
      have h4 := hvpos i (hAH hi)
      have h5 : (3200 : ℝ) ≤ stepScale := by unfold stepScale; norm_num
      have h6 : 3200 * |(z i : ℝ)| ≤ stepScale * |(z i : ℝ)| := by gcongr
      linarith
    · rw [hz0' i hi]
      have := trialVar_nonneg (h0 i) (h1 i)
      simp only [Int.cast_zero, abs_zero]
      linarith
  set I := Finset.univ.filter fun i => z i ≠ 0 with hI
  have hIA : I ⊆ A := fun i hi => by
    by_contra h
    exact (Finset.mem_filter.1 hi).2 (hz0' i h)
  have hsumI : ∀ f : K → ℝ, (∀ i, z i = 0 → f i = 0) → ∑ i ∈ H, f i = ∑ i ∈ I, f i := by
    intro f hf
    refine (Finset.sum_subset (hIA.trans hAH) fun i _ hi => hf i ?_).symm
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have hz1 : ∀ i ∈ I, 1 ≤ |(z i : ℝ)| := by
    intro i hi
    have h2 : z i ≠ 0 := (Finset.mem_filter.1 hi).2
    rw [hzR]
    have : 1 ≤ (z i).natAbs := by omega
    exact_mod_cast this
  set ℓ : ℝ := (lengthBase : ℝ) ^ t with hℓ
  have hℓle : ∀ i ∈ I, ℓ ≤ Real.exp (trialVar (s i) p / 512) := by
    intro i hi
    have h2 : t ≤ (a i).natAbs := hzt i (Finset.mem_filter.1 hi).2
    have h3 : (t : ℝ) ≤ (a i).natAbs := by exact_mod_cast h2
    have h4 := (hms i (hIA hi)).2.1
    have h5 := hule i (hAH (hIA hi))
    have h6 : (lengthBase : ℝ) ≤ Real.exp 600 := by
      have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (lengthBase : ℝ) = 2 ^ 600 := by unfold lengthBase; exact Nat.cast_pow 2 600
        _ ≤ Real.exp 1 ^ 600 := pow_le_pow_left₀ two_pos.le h7 600
        _ = Real.exp 600 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    calc ℓ ≤ Real.exp 600 ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) h6 t
      _ = Real.exp (t * 600) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h8 : stepScale * t ≤ 200 * trialVar (s i) p :=
          ((mul_le_mul_of_nonneg_left h3 hD.le).trans h4).trans h5
        unfold stepScale at h8
        have := hvpos i (hAH (hIA hi))
        linarith
  refine no_favoured_translation (T := slice s d m) (w := fun c => part s p H c / M) (I := I)
    (z := fun i => (z i : ℝ)) (v := fun i => trialVar (s i) p) (d := fun i => (d i : ℝ)) (u := u)
    (L := fun i c => slope (s i) p (c i)) (G := fun i c => en s p c i) (E := edge s p) (r := r) (ℓ := ℓ)
    (fun c _ => div_nonneg (hpn c) hM.le) hW ?_ hr0 (fun i hi => ?_) (fun i _ c _ => ?_)
    (fun i _ c _ => en_nonneg h0 h1 c i) ?_ (fun i hi c _ => ?_) (fun i _ => ?_) (fun i hi => ?_) hz1
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hzne
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  · have := hvpos i (hAH (hIA hi)); linarith
  · unfold edge; split_ifs <;> simp
  · have h2 := sum_translate_le (m := m) h0 h1 H hz0
    have h3 : ∑ c ∈ slice s d m, part s p H c = M := by simp [hMd, partSum]
    rw [h3] at h2
    have h4 : ∀ c ∈ slice s d m, part s p H c / M * ((if ∃ i ∈ I, edge s p i c = 1 then 0 else 1) *
        (1 + ∑ i ∈ I, (z i : ℝ) * slope (s i) p (c i) - ∑ i ∈ I, 13 * (z i : ℝ) ^ 2 / trialVar (s i) p)) ≤
        part s p H (fun i => c i - z i) / M := by
      intro c _
      split_ifs with h
      · rw [zero_mul, mul_zero]; exact div_nonneg (hpn _) hM.le
      · push Not at h
        have h5 := part_shift h0 h1 hH (c := c) (z := z) (fun i hi => hz0' i fun h => hi (hAH h)) hzv
          fun i hi => by
            have h6 := h i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
            by_contra h7
            exact h6 (by unfold edge; rw [ite_eq_left (not_le.1 h7)])
        rw [hsumI _ (fun i hi => by simp [hi]), Finset.sum_sub_distrib] at h5
        have h6 := Real.add_one_le_exp (∑ i ∈ I, (z i : ℝ) * slope (s i) p (c i) -
          ∑ i ∈ I, 13 * (z i : ℝ) ^ 2 / trialVar (s i) p)
        rw [one_mul, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left ?_ (hpn c)) h5) hM.le
        linarith
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.sum_div, div_le_one hM]
    exact h2
  · exact slope_sq_le (h0 i) (h1 i) (hvpos i (hAH (hIA hi))) _
  · rw [hu i, hav]
  · have h2 := hms i (hIA hi)
    have h3 := hza i
    rw [← abs_mul]
    refine (abs_of_nonneg ?_).symm
    by_cases h : 0 < u i
    · have h4 : 0 < a i := h2.2.2.2.2 h
      have h5 : 0 ≤ z i := by omega
      exact mul_nonneg (by exact_mod_cast h5) h.le
    · have h4 : ¬ 0 < a i := fun h' => h (h2.2.2.2.1 h')
      have h5 : z i ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast h5) (not_lt.1 h)
  · have h2 := hzu i (hIA hi)
    have h5 : (100 : ℝ) ≤ stepScale := by unfold stepScale; norm_num
    have h6 : 100 * |(z i : ℝ)| ≤ stepScale * |(z i : ℝ)| := by gcongr
    linarith
  · rw [hav]; exact (hAspec i (hIA hi)).2.1
  · rw [hav]
    refine le_trans ?_ (hAspec i (hIA hi)).2.2
    have h2 := hvpos i (hAH (hIA hi))
    have h3 : 0 ≤ partSum s p d m H (edge s p i) / M := div_nonneg (Finset.sum_nonneg fun c _ =>
      mul_nonneg (hpn c) (by unfold edge; split_ifs <;> norm_num)) hM.le
    have h4 := hℓle i hi
    gcongr
  · have h2 : (r : ℝ) * I.card + ∑ i, (d i : ℝ) * (z i).natAbs ≤ r * ℓ := by
      rw [hℓ]; exact_mod_cast hzl
    have h3 : ∑ i ∈ I, |(z i : ℝ)| * d i / r ≤ (∑ i, (d i : ℝ) * (z i).natAbs) / r := by
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun i _ => le_of_eq ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => by positivity)
      rw [hzR]; ring
    have h4 : (I.card : ℝ) + (∑ i, (d i : ℝ) * (z i).natAbs) / r ≤ ℓ := by
      rw [← mul_le_mul_iff_right₀ hr0, mul_add, mul_div_cancel₀ _ hr0.ne']
      exact h2
    linarith

end

end SquareRootThresholdMassActionAccuracyShared

end
