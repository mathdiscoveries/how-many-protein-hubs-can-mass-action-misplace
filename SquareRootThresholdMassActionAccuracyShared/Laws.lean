/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Bernoulli
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent variables with values in `{0, …, r}`

Every probability law on `{0, …, r}` is a mixture of laws with at most two values that have the same mean.
Hence the bound for weighted Bernoulli trials gives the same bound for independent variables with any laws
on `{0, …, r}`. This is the mixture step in Section 6 of the written proof. The symmetrization
of that section is not needed, because `Bernoulli.lean` treats all success probabilities.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

/-! ## Two-point laws with a given mean -/

section Mixture

variable {n : ℕ} (ν : Fin n → ℝ)

/-- The mean of a law on `{0, …, n - 1}`. -/
def lawMean : ℝ := ∑ l : Fin n, ν l * ((l : ℕ) : ℝ)

/-- The mean distance below the mean. -/
def lawGap : ℝ := ∑ l : Fin n, if ((l : ℕ) : ℝ) < lawMean ν then ν l * (lawMean ν - (l : ℕ)) else 0

/-- The weight in the mixture of the law on the pair of values `t`. -/
def pairWeight (t : Fin n × Fin n) : ℝ :=
  if ((t.1 : ℕ) : ℝ) < lawMean ν ∧ lawMean ν < (t.2 : ℕ) then
    ν t.1 * ν t.2 * ((t.2 : ℕ) - (t.1 : ℕ)) / lawGap ν
  else if t.1 = t.2 ∧ ((t.1 : ℕ) : ℝ) = lawMean ν then ν t.1 else 0

/-- The probability of the larger value of the pair `t`. -/
def pairProb (t : Fin n × Fin n) : ℝ :=
  if ((t.1 : ℕ) : ℝ) < lawMean ν ∧ lawMean ν < (t.2 : ℕ) then
    (lawMean ν - (t.1 : ℕ)) / ((t.2 : ℕ) - (t.1 : ℕ)) else 0

variable {ν} (h0 : ∀ l, 0 ≤ ν l) (h1 : ∑ l, ν l = 1)

include h1 in
theorem lawGap_eq : lawGap ν =
    ∑ l : Fin n, if lawMean ν < ((l : ℕ) : ℝ) then ν l * ((l : ℕ) - lawMean ν) else 0 := by
  have h2 : ∑ l : Fin n, ν l * (lawMean ν - (l : ℕ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    exact sub_self _
  rw [← sub_eq_zero, lawGap, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h2
  rcases lt_trichotomy (((l : ℕ) : ℝ)) (lawMean ν) with h | h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, sub_zero]
  · rw [ite_eq_right h.not_lt, ite_eq_right h.not_gt, h, sub_self, sub_self, mul_zero]
  · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring

include h0 in
theorem lawGap_nonneg : 0 ≤ lawGap ν :=
  Finset.sum_nonneg fun l _ => by
    split_ifs with h
    · exact mul_nonneg (h0 l) (by linarith)
    · exact le_rfl

include h0 in
theorem pairWeight_nonneg (t : Fin n × Fin n) : 0 ≤ pairWeight ν t := by
  unfold pairWeight
  split_ifs with h h'
  · exact div_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (by linarith [h.1, h.2])) (lawGap_nonneg h0)
  · exact h0 _
  · exact le_rfl

theorem pairProb_mem (t : Fin n × Fin n) : 0 ≤ pairProb ν t ∧ pairProb ν t ≤ 1 := by
  unfold pairProb
  split_ifs with h
  · have h2 : (0 : ℝ) < (t.2 : ℕ) - (t.1 : ℕ) := by linarith [h.1, h.2]
    exact ⟨div_nonneg (by linarith [h.1]) h2.le, (div_le_one h2).2 (by linarith [h.2])⟩
  · norm_num

/-- Used in `law_bound` to see that the mixture keeps the means and that the weights of the trials
are at most `r`. -/
theorem pair_spec {t : Fin n × Fin n} (ht : pairWeight ν t ≠ 0) :
    t.1 ≤ t.2 ∧ ((t.1 : ℕ) : ℝ) + pairProb ν t * ((t.2 : ℕ) - (t.1 : ℕ)) = lawMean ν := by
  unfold pairWeight at ht
  unfold pairProb
  split_ifs at ht ⊢ with h h'
  · have h2 : ((t.1 : ℕ) : ℝ) < (t.2 : ℕ) := h.1.trans h.2
    refine ⟨Fin.le_def.2 (by exact_mod_cast h2.le), ?_⟩
    have h3 : ((t.2 : ℕ) : ℝ) - (t.1 : ℕ) ≠ 0 := by linarith
    field_simp
    ring
  · exact ⟨h'.1.le, by rw [zero_mul, add_zero]; exact h'.2⟩
  · exact absurd rfl ht

include h0 h1 in
/-- The mixture of laws with at most two values in Section 6 of the written proof, with explicit weights in
place of a recursion. -/
theorem mixture (l : Fin n) : ν l = ∑ t : Fin n × Fin n, pairWeight ν t *
    ((if l = t.2 then pairProb ν t else 0) + if l = t.1 then 1 - pairProb ν t else 0) := by
  have hgap0 := lawGap_nonneg h0
  rw [Fintype.sum_prod_type]
  rcases lt_trichotomy (((l : ℕ) : ℝ)) (lawMean ν) with h | h | h
  · -- a value below the mean
    have e1 : ∀ x y : Fin n, pairWeight ν (x, y) * ((if l = y then pairProb ν (x, y) else 0) +
        if l = x then 1 - pairProb ν (x, y) else 0) =
        if l = x then ν l / lawGap ν *
          (if lawMean ν < ((y : ℕ) : ℝ) then ν y * ((y : ℕ) - lawMean ν) else 0) else 0 := by
      intro x y
      by_cases hx : l = x
      · subst hx
        by_cases hy : lawMean ν < ((y : ℕ) : ℝ)
        · have h2 : l ≠ y := fun h' => by rw [← h'] at hy; linarith
          have h3 : ((y : ℕ) : ℝ) - (l : ℕ) ≠ 0 := by linarith
          simp only [pairWeight, pairProb, h, hy, and_self, ite_true, h2, ite_false, zero_add]
          field_simp
          ring
        · have h2 : pairWeight ν (l, y) = 0 := by
            simp only [pairWeight, hy, and_false, ite_false, h.ne, and_false]
          simp only [h2, hy, ite_true, ite_false, zero_mul, mul_zero]
      · simp only [hx, ite_false, add_zero]
        by_cases hy : l = y
        · subst hy
          have h2 : pairWeight ν (x, l) = 0 := by
            simp only [pairWeight, h.not_gt, and_false, ite_false, Ne.symm hx, false_and]
          rw [h2, zero_mul]
        · simp only [hy, ite_false, mul_zero]
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, ← lawGap_eq h1]
    by_cases hD : lawGap ν = 0
    · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        split_ifs with h'
        · exact mul_nonneg (h0 i) (by linarith)
        · exact le_rfl).1 hD l (Finset.mem_univ l)
      rw [ite_eq_left h] at h2
      have h3 : ν l = 0 := (mul_eq_zero.1 h2).resolve_right (by linarith)
      rw [h3, zero_div, zero_mul]
    · field_simp
  · -- the mean itself
    have e1 : ∀ x y : Fin n, pairWeight ν (x, y) * ((if l = y then pairProb ν (x, y) else 0) +
        if l = x then 1 - pairProb ν (x, y) else 0) = if l = x then (if l = y then ν l else 0) else 0 := by
      intro x y
      by_cases hx : l = x
      · subst hx
        by_cases hy : l = y
        · subst hy
          simp only [pairWeight, pairProb, h, lt_irrefl, and_self, ite_false, ite_true]
          ring
        · have h2 : pairWeight ν (l, y) = 0 := by
            simp only [pairWeight, h, lt_irrefl, false_and, ite_false, hy]
          simp only [h2, hy, ite_true, ite_false, zero_mul]
      · by_cases hy : l = y
        · subst hy
          have h2 : pairWeight ν (x, l) = 0 := by
            simp only [pairWeight, h, lt_irrefl, and_false, ite_false, Ne.symm hx, false_and]
          simp only [h2, hx, ite_false, zero_mul]
        · simp only [hx, hy, ite_false, add_zero, mul_zero]
    simp only [e1]
    rw [Finset.sum_comm]
    simp
  · -- a value above the mean
    have e1 : ∀ x y : Fin n, pairWeight ν (x, y) * ((if l = y then pairProb ν (x, y) else 0) +
        if l = x then 1 - pairProb ν (x, y) else 0) =
        if l = y then ν l / lawGap ν *
          (if ((x : ℕ) : ℝ) < lawMean ν then ν x * (lawMean ν - (x : ℕ)) else 0) else 0 := by
      intro x y
      by_cases hy : l = y
      · subst hy
        by_cases hx : ((x : ℕ) : ℝ) < lawMean ν
        · have h2 : l ≠ x := fun h' => by rw [← h'] at hx; linarith
          have h3 : ((l : ℕ) : ℝ) - (x : ℕ) ≠ 0 := by linarith
          simp only [pairWeight, pairProb, h, hx, and_self, ite_true, h2, ite_false, add_zero]
          field_simp
        · have h2 : pairWeight ν (x, l) = 0 := by
            simp only [pairWeight, hx, false_and, ite_false]
            rw [ite_eq_right]
            rintro ⟨rfl, h'⟩
            linarith
          simp only [h2, hx, ite_true, ite_false, zero_mul, mul_zero]
      · simp only [hy, ite_false, zero_add]
        by_cases hx : l = x
        · subst hx
          have h2 : pairWeight ν (l, y) = 0 := by
            simp only [pairWeight, h.not_gt, false_and, ite_false, hy]
          rw [h2, zero_mul]
        · simp only [hx, ite_false, mul_zero]
    simp only [e1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    change ν l = ν l / lawGap ν * lawGap ν
    by_cases hD : lawGap ν = 0
    · have hD' := hD
      rw [lawGap_eq h1] at hD'
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        split_ifs with h'
        · exact mul_nonneg (h0 i) (by linarith)
        · exact le_rfl).1 hD' l (Finset.mem_univ l)
      rw [ite_eq_left h] at h2
      have h3 : ν l = 0 := (mul_eq_zero.1 h2).resolve_right (by linarith)
      rw [h3, zero_div, zero_mul]
    · field_simp

end Mixture

/-! ## Independent variables -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The part with total `m` of the mean of `h` under independent variables with the laws `ν i`. -/
def levelSum (ν : ι → Fin (r + 1) → ℝ) (m : ℤ) (h : (ι → Fin (r + 1)) → ℝ) : ℝ :=
  ∑ z : ι → Fin (r + 1), (∏ i, ν i (z i)) * if ∑ i, ((z i : ℕ) : ℤ) = m then h z else 0

/-- The bound of `bernoulli_bound` for laws with at most two values each. The proof writes `levelSum` as
a sum over sets of successes, which is the form in `Bernoulli.lean`. -/
theorem levelSum_two_point {t : ι → Fin (r + 1) × Fin (r + 1)} {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (ht : ∀ i, (t i).1 ≤ (t i).2) (hr : 1 ≤ r) (J : Finset ι) (m : ℤ) {μ : ι → ℝ}
    (hμ : ∀ i, (((t i).1 : ℕ) : ℝ) + q i * (((t i).2 : ℕ) - ((t i).1 : ℕ)) = μ i) :
    |levelSum (fun i l => (if l = (t i).2 then q i else 0) + if l = (t i).1 then 1 - q i else 0) m
      fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) - ∑ i ∈ J, μ i| ≤
      (|(m : ℝ) - ∑ i, μ i| + 2 ^ 33 * (r : ℝ) ^ 2) *
      levelSum (fun i l => (if l = (t i).2 then q i else 0) + if l = (t i).1 then 1 - q i else 0) m
        fun _ => 1 := by
  let w : ι → ℕ := fun i => ((t i).2 : ℕ) - ((t i).1 : ℕ)
  have hle : ∀ i, ((t i).1 : ℕ) ≤ ((t i).2 : ℕ) := fun i => ht i
  have hwR : ∀ i, (w i : ℝ) = ((t i).2 : ℕ) - ((t i).1 : ℕ) := fun i => by
    simp only [w]; rw [Nat.cast_sub (hle i)]
  let val : Finset ι → ι → Fin (r + 1) := fun A i => if i ∈ A then (t i).2 else (t i).1
  have hval : ∀ A i, ((val A i : ℕ) : ℤ) = ((t i).1 : ℕ) + if i ∈ A then (w i : ℤ) else 0 := by
    intro A i
    simp only [val, w]
    have := hle i
    split_ifs <;> omega
  have hsum : ∀ A F : Finset ι, ∑ i ∈ F, ((val A i : ℕ) : ℤ) =
      ∑ i ∈ F, (((t i).1 : ℕ) : ℤ) + (wt w (A ∩ F) : ℕ) := by
    intro A F
    simp only [hval, Finset.sum_add_distrib]
    rw [Finset.sum_ite_mem, Finset.inter_comm, wt]
    push_cast; rfl
  have hexp : ∀ h : (ι → Fin (r + 1)) → ℝ,
      levelSum (fun i l => (if l = (t i).2 then q i else 0) + if l = (t i).1 then 1 - q i else 0) m h =
      ∑ A ∈ level Finset.univ w (m - ∑ i, (((t i).1 : ℕ) : ℤ)), trialWeight Finset.univ q A * h (val A) := by
    intro h
    rw [level, Finset.sum_filter, levelSum]
    have e1 : ∀ z : ι → Fin (r + 1), ∏ i, ((if z i = (t i).2 then q i else 0) +
        if z i = (t i).1 then 1 - q i else 0) =
        ∑ A ∈ (Finset.univ : Finset ι).powerset, if z = val A then trialWeight Finset.univ q A else 0 := by
      intro z
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.prod_ite_zero, Finset.prod_ite_zero]
      by_cases hz : z = val A
      · rw [ite_eq_left hz, ite_eq_left, ite_eq_left, trialWeight]
        · intro i hi; rw [hz]; simp only [val, (Finset.mem_sdiff.1 hi).2, ite_false]
        · intro i hi; rw [hz]; simp only [val, hi, ite_true]
      · rw [ite_eq_right hz]
        by_cases h2 : ∀ i ∈ A, z i = (t i).2
        · rw [ite_eq_right (c := ∀ i ∈ Finset.univ \ A, z i = (t i).1), mul_zero]
          intro h3
          refine hz (funext fun i => ?_)
          simp only [val]
          split_ifs with hi
          · exact h2 i hi
          · exact h3 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
        · rw [ite_eq_right h2, zero_mul]
    simp only [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hsum A Finset.univ, Finset.inter_univ]
    have h3 : (∑ i, (((t i).1 : ℕ) : ℤ) + (wt w A : ℕ) = m) ↔
        ((wt w A : ℕ) : ℤ) = m - ∑ i, (((t i).1 : ℕ) : ℤ) := by omega
    simp only [h3]
    split_ifs <;> simp
  rw [hexp, hexp]
  have hmain := bernoulli_bound (S := Finset.univ) (fun i _ => h0 i) (fun i _ => h1 i) hr
    (w := w) (fun i _ => by have := (t i).2.2; simp only [w]; omega) (Finset.subset_univ J)
    (m - ∑ i, (((t i).1 : ℕ) : ℤ))
  have hμF : ∀ F : Finset ι, ∑ i ∈ F, μ i = ∑ i ∈ F, (((t i).1 : ℕ) : ℝ) + ∑ i ∈ F, q i * w i := by
    intro F
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hμ i, hwR]
  have e2 : ((m - ∑ i, (((t i).1 : ℕ) : ℤ) : ℤ) : ℝ) - ∑ i, q i * w i = m - ∑ i, μ i := by
    rw [hμF]; push_cast; ring
  rw [e2] at hmain
  simp only [mul_one]
  refine le_trans (le_of_eq ?_) hmain
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  have h2 : ∑ i ∈ J, ((val A i : ℕ) : ℝ) = ∑ i ∈ J, (((t i).1 : ℕ) : ℝ) + (wt w (A ∩ J) : ℕ) := by
    exact_mod_cast hsum A J
  rw [h2, hμF]
  ring

/-- The bound of `bernoulli_bound` for each component of the mixture, added up. -/
theorem law_bound {ν : ι → Fin (r + 1) → ℝ} (h0 : ∀ i l, 0 ≤ ν i l) (h1 : ∀ i, ∑ l, ν i l = 1)
    (hr : 1 ≤ r) (J : Finset ι) (m : ℤ) :
    |levelSum ν m fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) - ∑ i ∈ J, lawMean (ν i)| ≤
      (|(m : ℝ) - ∑ i, lawMean (ν i)| + 2 ^ 33 * (r : ℝ) ^ 2) * levelSum ν m fun _ => 1 := by
  have hexp : ∀ h : (ι → Fin (r + 1)) → ℝ, levelSum ν m h =
      ∑ t : ι → Fin (r + 1) × Fin (r + 1), (∏ i, pairWeight (ν i) (t i)) *
        levelSum (fun i l => (if l = (t i).2 then pairProb (ν i) (t i) else 0) +
          if l = (t i).1 then 1 - pairProb (ν i) (t i) else 0) m h := by
    intro h
    have e1 : ∀ z : ι → Fin (r + 1), ∏ i, ν i (z i) =
        ∑ t : ι → Fin (r + 1) × Fin (r + 1), (∏ i, pairWeight (ν i) (t i)) *
          ∏ i, ((if z i = (t i).2 then pairProb (ν i) (t i) else 0) +
            if z i = (t i).1 then 1 - pairProb (ν i) (t i) else 0) := by
      intro z
      rw [Finset.prod_congr rfl fun i _ => mixture (h0 i) (h1 i) (z i), Finset.prod_univ_sum,
        Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun t _ => Finset.prod_mul_distrib
    simp only [levelSum, e1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hexp, hexp, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  have hw : 0 ≤ ∏ i, pairWeight (ν i) (t i) := Finset.prod_nonneg fun i _ => pairWeight_nonneg (h0 i) _
  rw [abs_mul, abs_of_nonneg hw]
  by_cases hz : ∏ i, pairWeight (ν i) (t i) = 0
  · rw [hz, zero_mul, zero_mul, mul_zero]
  · have hz' := fun i => Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ i)
    have := levelSum_two_point (t := t) (q := fun i => pairProb (ν i) (t i))
      (fun i => (pairProb_mem _).1) (fun i => (pairProb_mem _).2) (fun i => (pair_spec (hz' i)).1) hr J m
      (μ := fun i => lawMean (ν i)) fun i => (pair_spec (hz' i)).2
    calc _ ≤ (∏ i, pairWeight (ν i) (t i)) * _ := mul_le_mul_of_nonneg_left this hw
      _ = _ := by ring

end SquareRootThresholdMassActionAccuracyShared

end
