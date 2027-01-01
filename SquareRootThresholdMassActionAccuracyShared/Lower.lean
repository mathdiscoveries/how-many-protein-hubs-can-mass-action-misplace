/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Allocation

/-!
# Lower bounds for the worst number of misplaced hubs

Any positive laws on `{0, …, d}` are the occupancy laws of a binding system at a given free count. This
reduces the constructions of Section 7 of the written proof to the choice of laws. The exact equilibrium is
compared with one outcome: if every other outcome with the right total is unlikely, then the exact mean
counts are close to the counts of that outcome.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators
open Polynomial

/-- The data from which a system is built: laws `law j` on `{0, …, deg j}` with positive weights, copy
numbers, and the free count `free`. -/
structure LawData (r : ℕ) where
  /-- The number of partner types. -/
  types : ℕ
  /-- The numbers of copies. -/
  copies : Fin types → ℕ
  /-- The numbers of sites. -/
  deg : Fin types → ℕ
  /-- The occupancy laws at the free count `free`. -/
  law : Fin types → ℕ → ℝ
  /-- The free count. -/
  free : ℝ
  one_le_types : 1 ≤ types
  one_le_copies : ∀ j, 1 ≤ copies j
  one_le_deg : ∀ j, 1 ≤ deg j
  deg_le : ∀ j, deg j ≤ r
  law_pos : ∀ j, ∀ l ≤ deg j, 0 < law j l
  law_sum : ∀ j, ∑ l ∈ Finset.range (deg j + 1), law j l = 1
  free_pos : 0 < free

namespace LawData

variable {r : ℕ} (D : LawData r)

/-- The binding polynomial with the coefficients `P l / (P 0 x ^ l)`. -/
def bindPoly (j : Fin D.types) : ℝ[X] :=
  ∑ l ∈ Finset.range (D.deg j + 1), C (D.law j l / (D.law j 0 * D.free ^ l)) * X ^ l

theorem coeff_bindPoly (j : Fin D.types) (l : ℕ) :
    (D.bindPoly j).coeff l = if l ≤ D.deg j then D.law j l / (D.law j 0 * D.free ^ l) else 0 := by
  rw [bindPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem coeff_bindPoly_pos (j : Fin D.types) {l : ℕ} (hl : l ≤ D.deg j) : 0 < (D.bindPoly j).coeff l := by
  rw [coeff_bindPoly, ite_eq_left hl]
  exact div_pos (D.law_pos j l hl) (mul_pos (D.law_pos j 0 (Nat.zero_le _)) (pow_pos D.free_pos l))

theorem natDegree_bindPoly (j : Fin D.types) : (D.bindPoly j).natDegree = D.deg j := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (D.coeff_bindPoly_pos j le_rfl).ne'
  rw [natDegree_le_iff_coeff_eq_zero]
  intro l hl
  rw [coeff_bindPoly, ite_eq_right (by omega)]

/-- The system with the given occupancy laws. -/
def system : BindingSystem r where
  types := D.types
  copies := D.copies
  poly := D.bindPoly
  one_le_types := D.one_le_types
  one_le_copies := D.one_le_copies
  one_le_natDegree j := by rw [natDegree_bindPoly]; exact D.one_le_deg j
  natDegree_le j := by rw [natDegree_bindPoly]; exact D.deg_le j
  coeff_zero j := by
    rw [coeff_bindPoly, ite_eq_left (Nat.zero_le _), pow_zero, mul_one,
      div_self (D.law_pos j 0 (Nat.zero_le _)).ne']
  coeff_pos j l hl := D.coeff_bindPoly_pos j (by rwa [natDegree_bindPoly] at hl)

theorem eval_bindPoly (j : Fin D.types) : (D.bindPoly j).eval D.free = 1 / D.law j 0 := by
  have h0 := D.law_pos j 0 (Nat.zero_le _)
  have hx := D.free_pos
  rw [bindPoly, eval_finsetSum, ← D.law_sum j, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  field_simp

/-- The law `law j`, extended by zero. -/
theorem occ_system (i : D.system.Copy) (l : Fin (r + 1)) :
    D.system.occ D.free i l = if (l : ℕ) ≤ D.deg i.1 then D.law i.1 l else 0 := by
  have key : ∀ (j : Fin D.types) (l : ℕ), (D.bindPoly j).coeff l * D.free ^ l /
      (D.bindPoly j).eval D.free = if l ≤ D.deg j then D.law j l else 0 := by
    intro j l
    rw [eval_bindPoly, coeff_bindPoly]
    have h0 := D.law_pos j 0 (Nat.zero_le _)
    have hx := D.free_pos
    split_ifs
    · field_simp
    · simp
  exact key i.1 l

/-- The mean of the law `j`. -/
def mean (j : Fin D.types) : ℝ := ∑ l ∈ Finset.range (D.deg j + 1), D.law j l * l

theorem sum_occ_mul (i : D.system.Copy) (f : ℕ → ℝ) :
    ∑ l : Fin (r + 1), D.system.occ D.free i l * f l =
      ∑ l ∈ Finset.range (D.deg i.1 + 1), D.law i.1 l * f l := by
  simp only [occ_system]
  rw [Fin.sum_univ_eq_sum_range (fun l => (if l ≤ D.deg i.1 then D.law i.1 l else 0) * f l)]
  have h := D.deg_le i.1
  rw [← Finset.sum_subset (Finset.range_mono (by omega : D.deg i.1 + 1 ≤ r + 1))]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [ite_eq_left (by have := Finset.mem_range.1 hl; omega)]
  · intro l _ hl
    rw [ite_eq_right (by rw [Finset.mem_range] at hl; omega), zero_mul]

theorem predictedBound_system (j : Fin D.types) :
    D.system.predictedBound D.free j = D.copies j * D.mean j := by
  refine (D.system.predictedBound_eq _ _).trans ?_
  have : ∀ t : Fin (D.system.copies j), lawMean (D.system.occ D.free ⟨j, t⟩) = D.mean j :=
    fun t => D.sum_occ_mul ⟨j, t⟩ fun l => (l : ℝ)
  rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

/-- The mass balance for the chosen laws makes the chosen free count the mass-action one. -/
theorem root_system {M : ℕ} (hM : 1 ≤ M) (hbal : D.free + ∑ j, D.copies j * D.mean j = M) :
    D.system.root M = D.free := by
  refine D.system.root_eq hM ⟨D.free_pos, ?_⟩
  rw [← hbal]
  congr 1
  exact Finset.sum_congr rfl fun j _ => D.predictedBound_system j

end LawData

/-! ## Comparison with one outcome -/

/-- The probability that one coordinate takes a value in `N`. -/
theorem sum_prod_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {ν : ι → α → ℝ}
    (h1 : ∀ i, ∑ l, ν i l = 1) (i0 : ι) (N : α → Prop) [DecidablePred N] :
    ∑ z : ι → α, (∏ i, ν i (z i)) * (if N (z i0) then 1 else 0) = ∑ l, if N l then ν i0 l else 0 := by
  classical
  have h2 : ∀ z : ι → α, (∏ i, ν i (z i)) * (if N (z i0) then 1 else 0) =
      ∏ i, (if i = i0 then (if N (z i) then ν i (z i) else 0) else ν i (z i)) := by
    intro z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ (fun i => if i = i0 then (if N (z i) then ν i (z i) else 0) else ν i (z i))
        (Finset.mem_univ i0), ite_eq_left rfl]
    rw [Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.ne_of_mem_erase hi) :
      (if i = i0 then (if N (z i) then ν i (z i) else 0) else ν i (z i)) = ν i (z i))]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun z _ => h2 z, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun i l => if i = i0 then (if N l then ν i l else 0) else ν i l),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  rw [Finset.prod_eq_one, mul_one]
  · simp
  · intro i hi
    simp only [Finset.ne_of_mem_erase hi, ite_false, h1]

/-- Reduces the lower bounds to one partner type. -/
theorem le_half_abs_sum {ι : Type*} [Fintype ι] (δ : ι → ℝ) (j0 : ι) :
    δ j0 ≤ (|∑ j, δ j| + ∑ j, |δ j|) / 2 := by
  classical
  have e2 : ∑ j, δ j = δ j0 + ∑ j ∈ Finset.univ.erase j0, δ j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have e3 : ∑ j, |δ j| = |δ j0| + ∑ j ∈ Finset.univ.erase j0, |δ j| :=
    (Finset.add_sum_erase _ (fun j => |δ j|) (Finset.mem_univ j0)).symm
  have e4 := Finset.abs_sum_le_sum_abs δ (Finset.univ.erase j0)
  have e5 := le_abs_self (∑ j, δ j)
  have e6 := neg_abs_le (∑ j ∈ Finset.univ.erase j0, δ j)
  have e7 := le_abs_self (δ j0)
  linarith

theorem pois_zero (x : ℝ) : BindingSystem.pois x 0 = Real.exp (-x) := by simp [BindingSystem.pois]

theorem pois_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    BindingSystem.pois x k ≤ Real.exp (-x) * x := by
  rw [BindingSystem.pois, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : x ^ k ≤ x := pow_le_of_le_one hx0 hx1 (by omega)
  have h2 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  exact (div_le_self (pow_nonneg hx0 k) h2).trans h1

namespace LawData

variable {r : ℕ} (D : LawData r)

/-- One outcome dominates. The outcome puts `v j` hubs on every copy of type `j`. A value of a copy of
type `j` that does not satisfy `core j` has probability at most `η j`. -/
theorem worst_ge {M : ℕ} (hM : 1 ≤ M) (hbal : D.free + ∑ j, D.copies j * D.mean j = M)
    (hfree : D.free ≤ 1) (v : Fin D.types → ℕ) (hv : ∀ j, v j ≤ D.deg j)
    (hvM : ∑ j, D.copies j * v j = M) (core : Fin D.types → ℕ → Prop) [∀ j, DecidablePred (core j)]
    (huniq : ∀ y : (Σ j : Fin D.types, Fin (D.copies j)) → ℕ, (∀ i, core i.1 (y i)) → ∑ i, y i = M →
      ∀ i, y i = v i.1) (η : Fin D.types → ℝ)
    (hη : ∀ j, ∑ l ∈ Finset.range (D.deg j + 1), (if core j l then 0 else D.law j l) ≤ η j)
    (j0 : Fin D.types) {G : ℝ} (hG : G = ∏ j, D.law j (v j) ^ D.copies j) :
    D.copies j0 * v j0 * (G / (G + D.free * (1 - G) + ∑ j, D.copies j * η j)) -
      D.copies j0 * D.mean j0 ≤ worstMisplaced M r := by
  classical
  set s := D.system with hs
  have hroot : s.root M = D.free := D.root_system hM hbal
  set x := D.free with hx
  have hx0 : 0 < x := D.free_pos
  have hocc0 := s.occ_nonneg hx0.le
  have hocc1 := s.sum_occ hx0.le
  -- the outcome
  let z0 : s.Copy → Fin (r + 1) := fun i => ⟨v i.1, Nat.lt_succ_of_le ((hv i.1).trans (D.deg_le i.1))⟩
  have hz0 : ∑ i, (z0 i : ℕ) = M := by
    rw [← hvM, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  let Q : (s.Copy → Fin (r + 1)) → ℝ := fun z => ∏ i, s.occ x i (z i)
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => Finset.prod_nonneg fun i _ => hocc0 i _
  have hQ1 : ∑ z, Q z = 1 := by
    have := Finset.prod_univ_sum (fun _ : s.Copy => (Finset.univ : Finset (Fin (r + 1)))) (s.occ x)
    rw [Fintype.piFinset_univ, Finset.prod_congr rfl fun i _ => hocc1 i, Finset.prod_const_one] at this
    exact this.symm
  have hQz0 : Q z0 = G := by
    simp only [Q]
    rw [Fintype.prod_sigma, hG]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : ∀ t : Fin (s.copies j), s.occ x ⟨j, t⟩ (z0 ⟨j, t⟩) = D.law j (v j) := fun t =>
      (D.occ_system ⟨j, t⟩ _).trans (ite_eq_left (hv j))
    rw [Finset.prod_congr rfl fun t _ => this t, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hGpos : 0 < G := by rw [hG]; exact Finset.prod_pos fun j _ => pow_pos (D.law_pos j _ (hv j)) _
  have hη0 : ∀ j, 0 ≤ η j := fun j => le_trans (Finset.sum_nonneg fun l hl => by
    split_ifs
    · exact le_rfl
    · exact (D.law_pos j l (by have := Finset.mem_range.1 hl; omega)).le) (hη j)
  -- the other outcomes with the same total
  have hnoise : ∑ z ∈ Finset.univ.erase z0, (if ∑ i, (z i : ℕ) = M then Q z else 0) ≤
      ∑ j, D.copies j * η j := by
    have h1 : ∀ z ∈ Finset.univ.erase z0, (if ∑ i, (z i : ℕ) = M then Q z else 0) ≤
        ∑ i : s.Copy, Q z * (if ¬ core i.1 (z i) then 1 else 0) := by
      intro z hz
      have hterm : ∀ i ∈ (Finset.univ : Finset s.Copy), 0 ≤ Q z * (if ¬ core i.1 (z i) then 1 else 0) :=
        fun i _ => mul_nonneg (hQ0 z) (by split_ifs <;> norm_num)
      split_ifs with h
      · obtain ⟨i, hi⟩ : ∃ i : s.Copy, ¬ core i.1 (z i) := by
          by_contra hcon
          push Not at hcon
          refine Finset.ne_of_mem_erase hz (funext fun i => Fin.ext ?_)
          exact huniq (fun i => (z i : ℕ)) hcon h i
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hterm (Finset.mem_univ i))
        rw [ite_eq_left hi, mul_one]
      · exact Finset.sum_nonneg hterm
    refine (Finset.sum_le_sum h1).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun z _ _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (hQ0 z) (by split_ifs <;> norm_num)).trans ?_)
    rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ∀ t : Fin (s.copies j), ∑ z, Q z * (if ¬ core j (z ⟨j, t⟩) then 1 else 0) ≤ η j := by
      intro t
      have h3 := sum_prod_coord hocc1 ⟨j, t⟩ fun l : Fin (r + 1) => ¬ core j l
      refine (le_of_eq h3).trans (le_trans (le_of_eq ?_) (hη j))
      have h4 := D.sum_occ_mul ⟨j, t⟩ fun l => if core j l then 0 else 1
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (h4.trans (Finset.sum_congr rfl fun l _ => ?_))
      · by_cases h : core j l
        · simp [h]
        · simp only [h, not_false_eq_true, ite_true, ite_false, mul_one]
          rfl
      · split_ifs <;> simp
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => h2 t).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  -- the total weight of the event
  let W : (s.Copy → Fin (r + 1)) → ℝ := fun z => Q z *
    if ∑ i, (z i : ℕ) ≤ M then BindingSystem.pois x (M - ∑ i, (z i : ℕ)) * 1 else 0
  have hpois0 : ∀ k, 0 ≤ BindingSystem.pois x k := fun k => by unfold BindingSystem.pois; positivity
  have hWz0 : W z0 = Real.exp (-x) * G := by
    simp only [W]
    rw [hz0, ite_eq_left le_rfl, Nat.sub_self, pois_zero, hQz0]; ring
  have hWle : ∑ z, W z ≤ Real.exp (-x) * (G + x * (1 - G) + ∑ j, D.copies j * η j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hWz0]
    have h1 : ∀ z ∈ Finset.univ.erase z0, W z ≤
        Real.exp (-x) * (x * Q z + if ∑ i, (z i : ℕ) = M then Q z else 0) := by
      intro z _
      simp only [W]
      have hq := hQ0 z
      have he := Real.exp_pos (-x)
      rcases lt_trichotomy (∑ i, (z i : ℕ)) M with h | h | h
      · rw [ite_eq_left h.le, ite_eq_right h.ne, mul_one, add_zero]
        have := mul_le_mul_of_nonneg_left (pois_le hx0.le hfree (k := M - ∑ i, (z i : ℕ)) (by omega)) hq
        linarith
      · rw [ite_eq_left h.le, ite_eq_left h, h, Nat.sub_self, pois_zero, mul_one]
        have : 0 ≤ Real.exp (-x) * (x * Q z) := by positivity
        linarith
      · rw [ite_eq_right h.not_ge, ite_eq_right h.ne', mul_zero]
        positivity
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 : ∑ z ∈ Finset.univ.erase z0, Q z = 1 - G := by
      rw [← hQ1, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hQz0]; ring
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left hnoise (Real.exp_pos (-x)).le
    linarith
  -- the mean number of hubs on the type `j0`
  have hmean : D.copies j0 * v j0 * (G / (G + x * (1 - G) + ∑ j, D.copies j * η j)) ≤
      s.boundMean M j0 := by
    have h1 := s.integral_equilibrium hM fun y => ∑ t : Fin (s.copies j0), (y ⟨j0, t⟩ : ℝ)
    have h2 : s.boundMean M j0 = ∫ ω, ∑ t : Fin (s.copies j0), (ω.2 ⟨j0, t⟩ : ℝ) ∂s.equilibrium M := by
      change ∫ ω, (s.boundCount j0 ω : ℝ) ∂s.equilibrium M = _
      congr 1
      funext ω
      change ((∑ t : Fin (s.copies j0), ω.2 ⟨j0, t⟩ : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [h2, h1, hroot]
    have h3 : s.split x M (BindingSystem.pois x) (fun _ => 1) = ∑ z, W z := rfl
    have h4 : Real.exp (-x) * G * (D.copies j0 * v j0) ≤ s.split x M (BindingSystem.pois x)
        fun z => ∑ t : Fin (s.copies j0), ((z ⟨j0, t⟩ : ℕ) : ℝ) := by
      rw [BindingSystem.split]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => mul_nonneg (hQ0 z) ?_)
        (Finset.mem_univ z0))
      · change _ = Q z0 * _
        rw [hz0, ite_eq_left le_rfl, Nat.sub_self, pois_zero, hQz0]
        have : ∑ t : Fin (s.copies j0), ((z0 ⟨j0, t⟩ : ℕ) : ℝ) = D.copies j0 * v j0 := by
          simp only [z0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
        rw [this]; ring
      · split_ifs
        · exact mul_nonneg (hpois0 _) (Finset.sum_nonneg fun t _ => Nat.cast_nonneg _)
        · exact le_rfl
    have hpos := s.split_pos hx0 M
    rw [h3] at hpos ⊢
    have hden : 0 < G + x * (1 - G) + ∑ j, D.copies j * η j :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 (hpos.trans_le hWle)
    rw [le_div_iff₀ hpos]
    calc _ ≤ D.copies j0 * v j0 * (G / (G + x * (1 - G) + ∑ j, D.copies j * η j)) *
          (Real.exp (-x) * (G + x * (1 - G) + ∑ j, D.copies j * η j)) := by gcongr
      _ = Real.exp (-x) * G * (D.copies j0 * v j0) := by field_simp
      _ ≤ _ := h4
  -- the number of misplaced hubs
  have hpred : s.predictedBound (s.root M) j0 = D.copies j0 * D.mean j0 := by
    rw [hroot]; exact D.predictedBound_system j0
  refine le_trans ?_ (misplaced_le_worst hM s)
  have h1 := s.freeMean_add_sum hM
  have h2 := (s.isMassActionRoot_root hM).2
  have h3 : s.boundMean M j0 - s.predictedBound (s.root M) j0 ≤ s.misplaced M := by
    rw [BindingSystem.misplaced]
    set δ : Fin s.types → ℝ := fun j => s.boundMean M j - s.predictedBound (s.root M) j with hδ
    have e1 : s.freeMean M - s.root M = -∑ j, δ j := by
      simp only [hδ, Finset.sum_sub_distrib]; linarith
    change δ j0 ≤ (|s.freeMean M - s.root M| + ∑ j, |δ j|) / 2
    rw [e1, abs_neg]
    exact le_half_abs_sum δ j0
  rw [hpred] at h3
  linarith

end LawData

end SquareRootThresholdMassActionAccuracyShared

end
