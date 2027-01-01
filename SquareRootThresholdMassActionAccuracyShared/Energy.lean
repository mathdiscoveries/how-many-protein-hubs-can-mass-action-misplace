/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Contract
public import SquareRootThresholdMassActionAccuracyShared.Rounding
public import SquareRootThresholdMassActionAccuracyShared.ZeroSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The mean energy on a level set of the weighted total

Groups of independent trials with success probabilities strictly between `0` and `1` are given, and every
success in the group `i` counts `d i`. The counts with a fixed weighted total equal to its mean form the
slice. If there are at most `2 r` groups and `1 ≤ d i ≤ r` for all of them, where `r ≥ 1`, then the mean
total energy on the slice is at most `112 r`, as this module proves. The proof moves every point of the
slice about halfway to the mean within the slice. The move multiplies the weight by at least
`exp (energy / 4)`, up to a factor `exp (O (r))`, and at most `exp (O (r))` points have the same image. This
replaces the comparison with the most likely point of the slice in the proof of (11), in Section 5 of the
written proof.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Fintype K] [DecidableEq K]

/-- The vectors of possible counts with weighted total `m`. -/
def slice (s : K → Finset ι) (d : K → ℕ) (m : ℤ) : Finset (K → ℤ) :=
  (Fintype.piFinset fun i => Finset.Icc (0 : ℤ) (s i).card).filter fun c => ∑ i, (d i : ℤ) * c i = m

/-- The probability of a vector of counts. -/
def countWeight (s : K → Finset ι) (p : ι → ℝ) (c : K → ℤ) : ℝ := ∏ i, PB (s i) p (c i)

omit [DecidableEq ι] in
theorem mem_slice {s : K → Finset ι} {d : K → ℕ} {m : ℤ} {c : K → ℤ} :
    c ∈ slice s d m ↔ (∀ i, 0 ≤ c i ∧ c i ≤ (s i).card) ∧ ∑ i, (d i : ℤ) * c i = m := by
  simp [slice, Fintype.mem_piFinset]

/-- The signed deviation of a count from its mean. -/
def dev (s : K → Finset ι) (p : ι → ℝ) (c : K → ℤ) (i : K) : ℝ := c i - trialMean (s i) p

/-- The energy of one count. -/
def en (s : K → Finset ι) (p : ι → ℝ) (c : K → ℤ) (i : K) : ℝ :=
  energy (trialVar (s i) p) (dev s p c i)

section

variable {s : K → Finset ι} {p : ι → ℝ} (h0 : ∀ i, ∀ j ∈ s i, 0 < p j) (h1 : ∀ i, ∀ j ∈ s i, p j < 1)

include h0 h1 in
omit [DecidableEq K] in
theorem countWeight_nonneg (c : K → ℤ) : 0 ≤ countWeight s p c :=
  Finset.prod_nonneg fun i _ =>
    PB_nonneg (fun j hj => (h0 i j hj).le) (fun j hj => (h1 i j hj).le) _

include h0 h1 in
omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
theorem en_nonneg (c : K → ℤ) (i : K) : 0 ≤ en s p c i :=
  energy_nonneg (trialVar_nonneg (h0 i) (h1 i)) _

include h0 h1 in
/-- The move halfway to the mean, within the slice. The fractional parts are rounded, and a zero-sum
sublist is taken out so that the weighted total does not change. -/
theorem exists_contraction {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hK : Fintype.card K ≤ 2 * r) {m : ℤ} (hm : (m : ℝ) = ∑ i, (d i : ℝ) * trialMean (s i) p)
    {c : K → ℤ} (hc : c ∈ slice s d m) :
    ∃ c' ∈ slice s d m, countWeight s p c * Real.exp ((∑ i, en s p c i) / 4 - 11 * r) ≤
      countWeight s p c' ∧ ∑ i, |2 * (c' i : ℝ) - trialMean (s i) p - c i| ≤ 10 * r := by
  obtain ⟨hcr, hcm⟩ := mem_slice.1 hc
  choose b g t k hg ht hk hkt hy hz using fun i => contract (h0 i) (h1 i) (hcr i).1 (hcr i).2
  obtain ⟨e, he, hed, hek⟩ := exists_rounding t (fun i => (d i : ℝ) * g i) k (r := r)
    (Nat.cast_nonneg r) ht hk fun i => by
      rw [abs_mul, Nat.abs_cast]
      have h2 : (|(g i : ℝ)|) ≤ 1 := by exact_mod_cast hg i
      have h3 : (d i : ℝ) ≤ r := by exact_mod_cast hdr i
      calc (d i : ℝ) * |(g i : ℝ)| ≤ r * 1 := by gcongr
        _ = r := mul_one _
  set w : K → ℤ := fun i => b i + g i * e i with hw
  have hsum : |∑ i, (d i : ℤ) * w i| ≤ r := by
    have h2 : ∑ i, (d i : ℝ) * (((c i : ℝ) - trialMean (s i) p) / 2) = 0 := by
      have h3 : ∑ i, (d i : ℝ) * (c i : ℝ) = m := by exact_mod_cast hcm
      have h4 : ∑ i, (d i : ℝ) * (((c i : ℝ) - trialMean (s i) p) / 2) =
          (∑ i, (d i : ℝ) * (c i : ℝ) - ∑ i, (d i : ℝ) * trialMean (s i) p) / 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4, h3, hm, sub_self, zero_div]
    have h3 : ((∑ i, (d i : ℤ) * w i : ℤ) : ℝ) =
        ∑ i, (d i : ℝ) * g i * e i - ∑ i, (d i : ℝ) * g i * t i := by
      rw [← sub_zero ((∑ i, (d i : ℤ) * w i : ℤ) : ℝ), ← h2]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy i, hw]
      push_cast
      ring
    rw [← h3] at hed
    exact_mod_cast hed
  obtain ⟨z, hzw, hz0, hzn⟩ := exists_zero_sum_near hd hdr w
  have hzn' : ∑ i, |(w i : ℝ) - z i| ≤ 3 * r := by
    have : ∑ i, |w i - z i| ≤ 3 * r := by linarith
    exact_mod_cast this
  have hzi := fun i => hz i (e i) (he i) (z i) (hzw i)
  have hKr : (Fintype.card K : ℝ) ≤ 2 * r := by exact_mod_cast hK
  refine ⟨fun i => c i - z i, mem_slice.2 ⟨fun i => (hzi i).1, ?_⟩, ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, hz0, hcm, sub_zero]
  · have h2 : countWeight s p c * Real.exp (∑ i, (en s p c i / 4 - 2 -
        |((b i + g i * e i : ℤ) : ℝ) - z i| - k i * e i)) ≤ countWeight s p fun i => c i - z i := by
      rw [Real.exp_sum, countWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg
        (PB_nonneg (fun j hj => (h0 i j hj).le) (fun j hj => (h1 i j hj).le) _)
        (Real.exp_pos _).le) fun i _ => (hzi i).2
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (countWeight_nonneg h0 h1 c)) h2
    have h3 : ∑ i, k i * (e i : ℝ) ≤ 2 * Fintype.card K := by
      refine hek.trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => hkt i).trans ?_)
      simp [mul_comm]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div]
    have h4 : ∑ i, |((b i + g i * e i : ℤ) : ℝ) - z i| ≤ 3 * r := hzn'
    linarith
  · have h2 : ∀ i, |2 * ((c i - z i : ℤ) : ℝ) - trialMean (s i) p - c i| ≤
        2 * |(w i : ℝ) - z i| + 2 := by
      intro i
      have h3 : 2 * ((c i - z i : ℤ) : ℝ) - trialMean (s i) p - c i =
          2 * ((w i : ℝ) - z i) + 2 * (g i * (t i - e i)) := by
        have := hy i
        rw [hw]
        push_cast
        linarith
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, abs_mul, abs_two, abs_mul]
      have h4 : (|(g i : ℝ)|) ≤ 1 := by exact_mod_cast hg i
      have h5 : |t i - e i| ≤ 1 := by
        have := ht i
        rw [abs_le]
        rcases he i with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
      have h6 : |(g i : ℝ)| * |t i - e i| ≤ 1 := by
        calc _ ≤ (1 : ℝ) * 1 := by gcongr
          _ = 1 := one_mul 1
      linarith
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith

omit [DecidableEq ι] in
/-- Bounds, for one coordinate, the preimages of a point under the move of `exists_contraction`. -/
theorem sum_exp_abs_le (F : Finset ℤ) (x : ℝ) : ∑ c ∈ F, Real.exp (-|x - c|) ≤ Real.exp 3 := by
  have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ)) ≤ 2 := by
    intro n
    have h2 : ∀ j ∈ Finset.range n, Real.exp (-(j : ℝ)) ≤ (1 / 2) ^ j := by
      intro j _
      rw [show -(j : ℝ) = j * (-1) by ring, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ j
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    refine (Finset.sum_le_sum h2).trans ?_
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hstep : ∀ c : ℤ, Real.exp (-|x - c|) ≤ Real.exp 1 * Real.exp (-((c - ⌊x⌋).natAbs : ℝ)) := by
    intro c
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (((c - ⌊x⌋).natAbs : ℕ) : ℝ) = |(c : ℝ) - ⌊x⌋| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [h2]
    have h3 := abs_sub_abs_le_abs_sub ((c : ℝ) - ⌊x⌋) (x - ⌊x⌋)
    have h4 : |x - ⌊x⌋| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
    rw [show (c : ℝ) - ⌊x⌋ - (x - ⌊x⌋) = -(x - c) by ring, abs_neg] at h3
    linarith
  refine (Finset.sum_le_sum fun c _ => hstep c).trans ?_
  rw [← Finset.mul_sum]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ c ∈ F, (c - ⌊x⌋).natAbs < N := by
    refine ⟨F.sup (fun c => (c - ⌊x⌋).natAbs) + 1, fun c hc => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := fun c : ℤ => (c - ⌊x⌋).natAbs) hc
  have h5 : ∑ c ∈ F, Real.exp (-((c - ⌊x⌋).natAbs : ℝ)) ≤ 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun c => ⌊x⌋ ≤ c)]
    have hpart : ∀ G : Finset ℤ, (∀ c ∈ G, (c - ⌊x⌋).natAbs < N) →
        Set.InjOn (fun c : ℤ => (c - ⌊x⌋).natAbs) G →
        ∑ c ∈ G, Real.exp (-((c - ⌊x⌋).natAbs : ℝ)) ≤ 2 := by
      intro G hG hinj
      rw [← Finset.sum_image (f := fun j : ℕ => Real.exp (-(j : ℝ))) hinj]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range N) ?_ fun _ _ _ =>
        (Real.exp_pos _).le).trans (hnat N)
      intro j hj
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (hG c hc)
    have ha := hpart (F.filter fun c => ⌊x⌋ ≤ c) (fun c hc => hN c (Finset.mem_filter.1 hc).1)
      (fun c hc c' hc' h => by
        have h6 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
        have h7 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).2
        simp only at h; omega)
    have hb := hpart (F.filter fun c => ¬ ⌊x⌋ ≤ c) (fun c hc => hN c (Finset.mem_filter.1 hc).1)
      (fun c hc c' hc' h => by
        have h6 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
        have h7 := (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).2
        simp only at h; omega)
    linarith
  have h6 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  calc _ ≤ Real.exp 1 * Real.exp 2 := by gcongr; exact h5.trans h6
    _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num

include h0 h1 in
/-- The exponential moment replaces the comparison with the most likely point and the entropy in the
proof of (11). -/
theorem exp_energy_le {d : K → ℕ} {r : ℕ} (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hK : Fintype.card K ≤ 2 * r) {m : ℤ} (hm : (m : ℝ) = ∑ i, (d i : ℝ) * trialMean (s i) p) :
    ∑ c ∈ slice s d m, countWeight s p c * Real.exp ((∑ i, en s p c i) / 4) ≤
      Real.exp (27 * r) * ∑ c ∈ slice s d m, countWeight s p c := by
  have hstep : ∀ c ∈ slice s d m, countWeight s p c * Real.exp ((∑ i, en s p c i) / 4) ≤
      ∑ c' ∈ slice s d m, Real.exp (21 * r) * (countWeight s p c' *
        ∏ i, Real.exp (-|(2 * (c' i : ℝ) - trialMean (s i) p) - c i|)) := by
    intro c hc
    obtain ⟨c', hc', h2, h3⟩ := exists_contraction h0 h1 hd hdr hK hm hc
    refine le_trans ?_ (Finset.single_le_sum (f := fun c' : K → ℤ => Real.exp (21 * r) *
      (countWeight s p c' * ∏ i, Real.exp (-|(2 * (c' i : ℝ) - trialMean (s i) p) - c i|)))
      (fun x _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (countWeight_nonneg h0 h1 x)
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))) hc')
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have h4 : countWeight s p c * Real.exp ((∑ i, en s p c i) / 4) =
        countWeight s p c * Real.exp ((∑ i, en s p c i) / 4 - 11 * r) * Real.exp (11 * r) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h4]
    have h5 : Real.exp (11 * r) ≤ Real.exp (21 * r) *
        Real.exp (-∑ i, |(2 * (c' i : ℝ) - trialMean (s i) p) - c i|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ countWeight s p c' * (Real.exp (21 * r) *
          Real.exp (-∑ i, |(2 * (c' i : ℝ) - trialMean (s i) p) - c i|)) :=
        mul_le_mul h2 h5 (Real.exp_pos _).le (countWeight_nonneg h0 h1 c')
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ c ∈ slice s d m, ∏ i, Real.exp (-|(2 * (c' i : ℝ) - trialMean (s i) p) - c i|) ≤
      Real.exp (6 * r) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.prod_nonneg fun i _ => (Real.exp_pos _).le).trans ?_
    rw [← Finset.prod_univ_sum (fun i => Finset.Icc (0 : ℤ) (s i).card)
      (fun i (x : ℤ) => Real.exp (-|(2 * (c' i : ℝ) - trialMean (s i) p) - x|))]
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      fun i _ => sum_exp_abs_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hKr : (Fintype.card K : ℝ) ≤ 2 * r := by exact_mod_cast hK
    linarith
  calc _ ≤ Real.exp (21 * r) * (countWeight s p c' * Real.exp (6 * r)) := by
        gcongr
        exact countWeight_nonneg h0 h1 c'
    _ = Real.exp (21 * r) * Real.exp (6 * r) * countWeight s p c' := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

include h0 h1 in
/-- This replaces (11) of the written proof. It follows from the exponential moment by `1 + u ≤ exp
u`. -/
theorem sum_energy_le {d : K → ℕ} {r : ℕ} (hr : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hK : Fintype.card K ≤ 2 * r) {m : ℤ} (hm : (m : ℝ) = ∑ i, (d i : ℝ) * trialMean (s i) p) :
    ∑ c ∈ slice s d m, countWeight s p c * ∑ i, en s p c i ≤
      112 * r * ∑ c ∈ slice s d m, countWeight s p c := by
  have h2 := exp_energy_le h0 h1 hd hdr hK hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set Z := ∑ c ∈ slice s d m, countWeight s p c with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun c _ => countWeight_nonneg h0 h1 c
  have h3 : ∀ c ∈ slice s d m, countWeight s p c * ∑ i, en s p c i ≤
      4 * (Real.exp (-(27 * r)) * (countWeight s p c * Real.exp ((∑ i, en s p c i) / 4))) +
        108 * r * countWeight s p c := by
    intro c _
    have h4 := Real.add_one_le_exp ((∑ i, en s p c i) / 4 - 27 * r)
    have h5 : Real.exp ((∑ i, en s p c i) / 4 - 27 * r) =
        Real.exp (-(27 * r)) * Real.exp ((∑ i, en s p c i) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5] at h4
    have h6 := countWeight_nonneg h0 h1 c
    have h7 := mul_le_mul_of_nonneg_left h4 h6
    nlinarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hZ]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(27 * (r : ℝ)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
  nlinarith

end

end SquareRootThresholdMassActionAccuracyShared

end
