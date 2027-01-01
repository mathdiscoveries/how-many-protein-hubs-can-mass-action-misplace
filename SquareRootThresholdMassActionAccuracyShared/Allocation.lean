/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Laws
public import SquareRootThresholdMassActionAccuracyShared.Model
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# The upper bound for the number of misplaced hubs

The free hub count is a Poisson variable, which is not bounded. It is the limit of sums of `L` independent
variables with values in `{0, 1}` and success probability `x / L`. For every integer `L > M` (more
generally, for every integer `L ≥ 1` with `x ≤ L`) the bound for independent variables applies, the mean
total is exactly `M`, and then we pass to the limit `L → ∞`.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators
open Filter Topology MeasureTheory Polynomial

/-! ## Sums of trials with values in `{0, 1}` -/

/-- The law of one trial, as a law on `{0, …, r}`. -/
def trialLaw (r : ℕ) (p : ℝ) (l : Fin (r + 1)) : ℝ :=
  if (l : ℕ) = 0 then 1 - p else if (l : ℕ) = 1 then p else 0

theorem sum_trialLaw {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (f : ℕ → ℝ) :
    ∑ l, trialLaw r p l * f l = (1 - p) * f 0 + p * f 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [trialLaw]

/-- The point masses of the binomial law, for the approximation of the Poisson law. -/
theorem sum_trials {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (L k : ℕ) :
    ∑ b : Fin L → Fin (r + 1), (∏ i, trialLaw r p (b i)) * (if ∑ i, (b i : ℕ) = k then 1 else 0) =
      L.choose k * p ^ k * (1 - p) ^ (L - k) := by
  have h1 : (∑ l : Fin (r + 1), C (trialLaw r p l) * X ^ (l : ℕ) : ℝ[X]) = C p * X + C (1 - p) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [trialLaw]
    ring
  have h2 : ((C p * X + C (1 - p)) ^ L : ℝ[X]) =
      ∑ b : Fin L → Fin (r + 1), C (∏ i, trialLaw r p (b i)) * X ^ (∑ i, (b i : ℕ)) := by
    rw [← h1, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  have h3 := congrArg (fun P : ℝ[X] => P.coeff k) h2
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h3
  have h4 : ((C p * X + C (1 - p)) ^ L : ℝ[X]).coeff k = L.choose k * p ^ k * (1 - p) ^ (L - k) := by
    rw [add_pow, finsetSum_coeff]
    have h5 : ∀ m ∈ Finset.range (L + 1), (((C p * X) ^ m * C (1 - p) ^ (L - m) * (L.choose m : ℝ[X]))
        : ℝ[X]).coeff k = if m = k then L.choose k * p ^ k * (1 - p) ^ (L - k) else 0 := by
      intro m _
      have h6 : ((C p * X) ^ m * C (1 - p) ^ (L - m) * (L.choose m : ℝ[X]) : ℝ[X]) =
          C (p ^ m * (1 - p) ^ (L - m) * L.choose m) * X ^ m := by
        simp only [map_mul, map_pow, map_natCast, mul_pow]; ring
      rw [h6, coeff_C_mul, coeff_X_pow]
      split_ifs with h h' h'
      · subst h; ring
      · exact absurd h.symm h'
      · exact absurd h'.symm h
      · ring
    rw [Finset.sum_congr rfl h5, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h4] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [eq_comm]

/-! ## The equilibrium as a finite sum -/

namespace BindingSystem

variable {r : ℕ} (s : BindingSystem r)

/-- The index set of all partner copies. -/
abbrev Copy : Type := Σ j : Fin s.types, Fin (s.copies j)

/-- The occupancy law of one copy as a law on `{0, …, r}`. -/
def occ (x : ℝ) (i : s.Copy) (l : Fin (r + 1)) : ℝ :=
  (s.poly i.1).coeff l * x ^ (l : ℕ) / (s.poly i.1).eval x

theorem occ_nonneg {x : ℝ} (hx : 0 ≤ x) (i : s.Copy) (l : Fin (r + 1)) : 0 ≤ s.occ x i l :=
  div_nonneg (mul_nonneg (s.coeff_nonneg _ _) (pow_nonneg hx _)) (s.poly_eval_pos _ hx).le

theorem sum_occ {x : ℝ} (hx : 0 ≤ x) (i : s.Copy) : ∑ l, s.occ x i l = 1 := by
  simp only [occ]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun l => (s.poly i.1).coeff l * x ^ l),
    ← eval_eq_sum_range' (Nat.lt_succ_of_le (s.natDegree_le i.1)), div_self (s.poly_eval_pos _ hx).ne']

theorem lawMean_occ (x : ℝ) (i : s.Copy) :
    lawMean (s.occ x i) = x * (derivative (s.poly i.1)).eval x / (s.poly i.1).eval x := by
  have e2 : x * (derivative (s.poly i.1)).eval x =
      ∑ l ∈ Finset.range (r + 1), (s.poly i.1).coeff l * x ^ l * l := by
    rw [derivative_eval, sum_over_range' _ (by simp) (r + 1) (Nat.lt_succ_of_le (s.natDegree_le i.1)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases l with _ | l
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  rw [e2, lawMean, ← Fin.sum_univ_eq_sum_range (fun l => (s.poly i.1).coeff l * x ^ l * l),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by rw [occ]; ring

theorem predictedBound_eq (x : ℝ) (j : Fin s.types) :
    s.predictedBound x j = ∑ t : Fin (s.copies j), lawMean (s.occ x ⟨j, t⟩) := by
  simp only [lawMean_occ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [predictedBound]; ring

/-- The part with total `M` of the mean of `h`, when the free count has the point masses `f`. -/
def split (x : ℝ) (M : ℕ) (f : ℕ → ℝ) (h : (s.Copy → Fin (r + 1)) → ℝ) : ℝ :=
  ∑ z : s.Copy → Fin (r + 1), (∏ i, s.occ x i (z i)) *
    if ∑ i, (z i : ℕ) ≤ M then f (M - ∑ i, (z i : ℕ)) * h z else 0

/-- The point masses of the Poisson law. -/
def pois (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / k.factorial

/-- Means of functions of the bound hubs, as quotients of finite sums. The free count is determined
by the total. -/
theorem integral_equilibrium {M : ℕ} (hM : 1 ≤ M) (h : (s.Copy → ℕ) → ℝ) :
    ∫ ω, h ω.2 ∂s.equilibrium M =
      s.split (s.root M) M (pois (s.root M)) (fun z => h fun i => z i) /
        s.split (s.root M) M (pois (s.root M)) fun _ => 1 := by
  classical
  have hx := s.root_pos hM
  set x := s.root M with hxd
  have hprob := s.isProbabilityMeasure_independentLaw hx.le
  have htot : ∀ ω : s.Outcome, s.totalCount ω = ω.1 + ∑ i : s.Copy, ω.2 i := by
    intro ω
    rw [totalCount, Fintype.sum_sigma]
    rfl
  have hfin : {ω : s.Outcome | s.totalCount ω = M}.Finite := by
    refine ((Finset.range (M + 1) ×ˢ Fintype.piFinset fun _ : s.Copy =>
      Finset.range (M + 1)).finite_toSet).subset fun ω hω => ?_
    have h1 : ω.1 + ∑ i : s.Copy, ω.2 i = M := (htot ω).symm.trans hω
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_⟩)
    have := Finset.single_le_sum (f := ω.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let e : (s.Copy → Fin (r + 1)) → s.Outcome := fun z => (M - ∑ i, (z i : ℕ), fun i => z i)
  have hreal : ∀ ω : s.Outcome, (s.independentLaw x).real {ω} = pois x ω.1 *
      ∏ i : s.Copy, ((s.poly i.1).coeff (ω.2 i) * x ^ ω.2 i / (s.poly i.1).eval x) := by
    intro ω
    rw [measureReal_def, s.independentLaw_singleton hx.le, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ProbabilityTheory.poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
      Real.coe_toNNReal x hx.le]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [occupancyLaw_singleton, ENNReal.toReal_ofReal]
    exact div_nonneg (mul_nonneg (s.coeff_nonneg _ _) (pow_nonneg hx.le _)) (s.poly_eval_pos _ hx.le).le
  have hsum : ∀ g : (s.Copy → ℕ) → ℝ, ∑ ω ∈ hfin.toFinset, (s.independentLaw x).real {ω} * g ω.2 =
      s.split x M (pois x) fun z => g fun i => z i := by
    intro g
    have h1 : s.split x M (pois x) (fun z => g fun i => z i) =
        ∑ z ∈ Finset.univ.filter (fun z : s.Copy → Fin (r + 1) => ∑ i, (z i : ℕ) ≤ M),
          (s.independentLaw x).real {e z} * g (e z).2 := by
      rw [Finset.sum_filter, split]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · rw [hreal]; simp only [e, occ]; ring
      · rw [mul_zero]
    have hinj : Set.InjOn e
        (Finset.univ.filter fun z : s.Copy → Fin (r + 1) => ∑ i, (z i : ℕ) ≤ M) := by
      intro z _ z' _ h'
      funext i
      exact Fin.ext (congrFun (congrArg Prod.snd h') i)
    rw [h1, ← Finset.sum_image (f := fun ω => (s.independentLaw x).real {ω} * g ω.2) hinj]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro ω hω
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hω
      have := (Finset.mem_filter.1 hz).2
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, htot]
      simp only [e]
      omega
    · intro ω hω hω'
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, htot] at hω
      have h2 : ∃ i, r < ω.2 i := by
        by_contra hcon
        push Not at hcon
        refine hω' (Finset.mem_image.2 ⟨fun i => ⟨ω.2 i, Nat.lt_succ_of_le (hcon i)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
        · simp only; omega
        · refine Prod.ext ?_ rfl
          simp only [e]; omega
      obtain ⟨i, hi⟩ := h2
      rw [hreal, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero, zero_mul]
      rw [coeff_eq_zero_of_natDegree_lt ((s.natDegree_le i.1).trans_lt hi), zero_mul, zero_div]
  have h2 := integral_cond_finset (s.independentLaw x) hfin.toFinset fun ω => h ω.2
  rw [Set.Finite.coe_toFinset] at h2
  rw [equilibrium, ← hxd, h2, hsum]
  have h3 := hsum fun _ => 1
  simp only [mul_one] at h3
  rw [h3]

theorem split_pos {x : ℝ} (hx : 0 < x) (M : ℕ) : 0 < s.split x M (pois x) fun _ => 1 := by
  have hp : ∀ k, 0 < pois x k := fun k => by unfold pois; positivity
  refine Finset.sum_pos' (fun z _ => mul_nonneg (Finset.prod_nonneg fun i _ => s.occ_nonneg hx.le i _) ?_)
    ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
  · split_ifs
    · rw [mul_one]; exact (hp _).le
    · exact le_rfl
  · simp only [Fin.val_zero, Finset.sum_const_zero, Nat.zero_le, ite_true, mul_one]
    refine mul_pos (Finset.prod_pos fun i _ => ?_) (hp _)
    rw [occ, Fin.val_zero, s.coeff_zero, pow_zero, one_mul]
    exact one_div_pos.2 (s.poly_eval_pos _ hx.le)

/-! ## The bound with trials in place of the Poisson variable -/

/-- The conditioning bound when the free count is replaced by `L` trials. The mean total is exactly
`M`. -/
theorem split_trials_bound (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) {L : ℕ} (hL : 1 ≤ L)
    (hxL : s.root M ≤ L) (J : Finset s.Copy) :
    |s.split (s.root M) M (fun k => L.choose k * (s.root M / L) ^ k * (1 - s.root M / L) ^ (L - k))
      fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) - ∑ i ∈ J, lawMean (s.occ (s.root M) i)| ≤
    2 ^ 33 * (r : ℝ) ^ 2 *
      s.split (s.root M) M (fun k => L.choose k * (s.root M / L) ^ k * (1 - s.root M / L) ^ (L - k))
        fun _ => 1 := by
  have hroot := s.isMassActionRoot_root hM
  set x := s.root M
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hp0 : 0 ≤ x / L := div_nonneg hroot.1.le hL0.le
  have hp1 : x / L ≤ 1 := (div_le_one hL0).2 hxL
  let ν : Fin L ⊕ s.Copy → Fin (r + 1) → ℝ := Sum.elim (fun _ => trialLaw r (x / L)) (s.occ x)
  have h0 : ∀ i l, 0 ≤ ν i l := by
    rintro (i | i) l
    · change 0 ≤ trialLaw r (x / L) l
      unfold trialLaw
      split_ifs
      · linarith
      · exact hp0
      · exact le_rfl
    · exact s.occ_nonneg hroot.1.le i l
  have h1 : ∀ i, ∑ l, ν i l = 1 := by
    rintro (i | i)
    · have := sum_trialLaw hr (x / L) fun _ => 1
      simp only [mul_one, sub_add_cancel] at this
      exact this
    · exact s.sum_occ hroot.1.le i
  have hmeanl : ∀ i : Fin L, lawMean (ν (Sum.inl i)) = x / L := by
    intro i
    have := sum_trialLaw hr (x / L) fun l => (l : ℝ)
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one] at this
    exact this
  have hmain := law_bound h0 h1 hr (J.map Function.Embedding.inr) (M : ℤ)
  have htotal : ((M : ℤ) : ℝ) - ∑ i, lawMean (ν i) = 0 := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => hmeanl i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hL0.ne']
    have h2 : ∑ i : s.Copy, lawMean (ν (Sum.inr i)) = ∑ j, s.predictedBound x j := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => (s.predictedBound_eq x j).symm
    rw [h2, hroot.2]
    simp
  rw [htotal, abs_zero, zero_add] at hmain
  have hred : ∀ h : (s.Copy → Fin (r + 1)) → ℝ, levelSum ν M (fun z => h fun i => z (Sum.inr i)) =
      s.split x M (fun k => L.choose k * (x / L) ^ k * (1 - x / L) ^ (L - k)) h := by
    intro h
    rw [levelSum, ← (Equiv.sumArrowEquivProdArrow (Fin L) s.Copy (Fin (r + 1))).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm, split]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 : ∀ b : Fin L → Fin (r + 1),
        (∏ i, ν i ((Equiv.sumArrowEquivProdArrow (Fin L) s.Copy (Fin (r + 1))).symm (b, z) i)) *
          (if ∑ i, (((Equiv.sumArrowEquivProdArrow (Fin L) s.Copy (Fin (r + 1))).symm (b, z) i : ℕ) : ℤ) = M
            then h (fun i => (Equiv.sumArrowEquivProdArrow (Fin L) s.Copy (Fin (r + 1))).symm (b, z)
              (Sum.inr i)) else 0) =
        (∏ i, s.occ x i (z i)) * if ∑ i, (z i : ℕ) ≤ M then ((∏ i, trialLaw r (x / L) (b i)) *
          (if ∑ i, (b i : ℕ) = M - ∑ i, (z i : ℕ) then 1 else 0)) * h z else 0 := by
      intro b
      rw [Fintype.prod_sum_type, Fintype.sum_sum_type]
      simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
        ν, Sum.elim_inl, Sum.elim_inr]
      have h2 : (∑ i, ((b i : ℕ) : ℤ) + ∑ i, ((z i : ℕ) : ℤ) = M) ↔
          (∑ i, (z i : ℕ) ≤ M ∧ ∑ i, (b i : ℕ) = M - ∑ i, (z i : ℕ)) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum]; omega
      simp only [h2]
      by_cases h3 : ∑ i, (z i : ℕ) ≤ M
      · simp only [h3, true_and, ite_true]
        split_ifs <;> ring
      · simp only [h3, false_and, ite_false, mul_zero]
    rw [Finset.sum_congr rfl fun b _ => e1 b, ← Finset.mul_sum]
    congr 1
    split_ifs
    · rw [← Finset.sum_mul, sum_trials hr]
    · simp
  have e2 := hred fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) - ∑ i ∈ J, lawMean (s.occ x i)
  have e3 := hred fun _ => 1
  rw [← e2, ← e3]
  refine le_trans (le_of_eq ?_) hmain
  congr 2
  funext z
  rw [Finset.sum_map, Finset.sum_map]
  rfl

/-- The passage from the binomial to the Poisson law. Only finitely many point masses enter. -/
theorem tendsto_split (x : ℝ) (M : ℕ) (h : (s.Copy → Fin (r + 1)) → ℝ) :
    Tendsto (fun L : ℕ => s.split x M (fun k => L.choose k * (x / L) ^ k * (1 - x / L) ^ (L - k)) h)
      atTop (𝓝 (s.split x M (pois x) h)) := by
  refine tendsto_finsetSum _ fun z _ => Tendsto.const_mul _ ?_
  split_ifs
  · refine Tendsto.mul_const _ ?_
    refine ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop _ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  · exact tendsto_const_nhds

/-- The bound for a union of partner types, in the limit of many trials. -/
theorem abs_sum_boundMean_le (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) (F : Finset (Fin s.types)) :
    |∑ j ∈ F, (s.boundMean M j - s.predictedBound (s.root M) j)| ≤ 2 ^ 33 * (r : ℝ) ^ 2 := by
  classical
  have hx := s.root_pos hM
  let J : Finset s.Copy := F.sigma fun _ => Finset.univ
  have hlim := le_of_tendsto_of_tendsto (s.tendsto_split (s.root M) M _).abs
    ((s.tendsto_split (s.root M) M _).const_mul _) (by
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈s.root M⌉₊] with L h1 h2
      exact s.split_trials_bound hr hM h1 (Nat.ceil_le.1 h2) J)
  have hpos := s.split_pos hx M
  set W := s.split (s.root M) M (pois (s.root M)) fun _ => 1 with hW
  have h1 : ∑ j ∈ F, s.boundMean M j =
      s.split (s.root M) M (pois (s.root M)) (fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ)) / W := by
    rw [hW, ← s.integral_equilibrium hM fun y => ∑ i ∈ J, (y i : ℝ)]
    simp only [boundMean]
    rw [← integral_finsetSum _ fun j _ => s.integrable_of_le_total hM _ (s.boundCount_le_total j)]
    congr 1
    funext ω
    simp only [J]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [boundCount]
    push_cast
    rfl
  have h2 : ∑ j ∈ F, s.predictedBound (s.root M) j = ∑ i ∈ J, lawMean (s.occ (s.root M) i) := by
    simp only [J]
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => s.predictedBound_eq _ j
  have h3 : s.split (s.root M) M (pois (s.root M)) (fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) -
      ∑ i ∈ J, lawMean (s.occ (s.root M) i)) =
      s.split (s.root M) M (pois (s.root M)) (fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ)) -
        (∑ i ∈ J, lawMean (s.occ (s.root M) i)) * W := by
    rw [hW]
    simp only [split]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_sub_distrib, h1, h2, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [h3] at hlim
  rwa [mul_comm W]

/-- The differences of the means add up to zero, so half their absolute sum is the sum over the
types with a positive difference, or minus the sum over the types with a negative difference. -/
theorem misplaced_le (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) : s.misplaced M ≤ 2 ^ 33 * (r : ℝ) ^ 2 := by
  classical
  set D : Fin s.types → ℝ := fun j => s.boundMean M j - s.predictedBound (s.root M) j with hD
  have h0 : s.freeMean M - s.root M = -∑ j, D j := by
    have h1 := s.freeMean_add_sum hM
    have h2 := (s.isMassActionRoot_root hM).2
    simp only [hD, Finset.sum_sub_distrib]
    linarith
  have hp := s.abs_sum_boundMean_le hr hM (Finset.univ.filter fun j => 0 ≤ D j)
  have hn := s.abs_sum_boundMean_le hr hM (Finset.univ.filter fun j => ¬ 0 ≤ D j)
  change |∑ j ∈ Finset.univ.filter (fun j => 0 ≤ D j), D j| ≤ _ at hp
  change |∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ D j), D j| ≤ _ at hn
  have e1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 ≤ D j) D
  have e2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 ≤ D j) fun j => |D j|
  have e3 : ∑ j ∈ Finset.univ.filter (fun j => 0 ≤ D j), |D j| =
      ∑ j ∈ Finset.univ.filter (fun j => 0 ≤ D j), D j :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.1 hj).2
  have e4 : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ D j), |D j| =
      -∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ D j), D j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => abs_of_neg (not_le.1 (Finset.mem_filter.1 hj).2)
  rw [misplaced, h0, abs_neg]
  change (|∑ j, D j| + ∑ j, |D j|) / 2 ≤ _
  rw [← e1, ← e2, e3, e4]
  have h1 := abs_le.1 hp
  have h2 := abs_le.1 hn
  set a := ∑ j ∈ Finset.univ.filter (fun j => 0 ≤ D j), D j
  set b := ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 ≤ D j), D j
  have h3 : |a + b| ≤ 2 * (2 ^ 33 * (r : ℝ) ^ 2) - (a - b) := by
    rw [abs_le]; constructor <;> linarith
  linarith

end BindingSystem

end SquareRootThresholdMassActionAccuracyShared

end
