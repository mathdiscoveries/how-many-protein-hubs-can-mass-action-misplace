/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Conditioning
public import SquareRootThresholdMassActionAccuracyShared.Families

/-!
# The square-root threshold and the conditioning bound

The two main theorems. The upper bounds for `W(M, r)` come from `misplaced_lt` and
`BindingSystem.misplaced_le`, the bound for random variables from `conditional_mean_bound`, and the lower
bounds from the two families of `Families.lean`. The other two compared declarations,
`equilibrium_well_posed` and `misplaced_lt`, are proved in `Model.lean`.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open Filter MeasureTheory Polynomial Topology
open scoped BigOperators

/-- Both upper bounds for the supremum. The real supremum of an empty family is zero, so no system has to
be exhibited here. -/
theorem worst_le {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    worstMisplaced M r ≤ min (M : ℝ) (2 ^ 33 * (r : ℝ) ^ 2) :=
  Real.iSup_le (fun s => le_min (misplaced_lt s M hM).le (s.misplaced_le hr hM)) (by positivity)

/-- The lower bound with the constant `1 / 6`, from the two families. -/
theorem worst_ge {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    (1 / 6 : ℝ) * min (M : ℝ) ((r : ℝ) ^ 2) ≤ worstMisplaced M r := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    refine le_trans ?_ (worst_ge_sixth hM le_rfl)
    have := min_le_right (M : ℝ) (((1 : ℕ) : ℝ) ^ 2)
    norm_num at this ⊢
  · set n := min (Nat.sqrt M) (r - 1) with hn
    have h1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.2 hM
    have h2 : n * n ≤ M := (Nat.mul_self_le_mul_self (min_le_left _ _)).trans (Nat.sqrt_le M)
    refine le_trans ?_ (worst_ge_square (n := n) (by omega) (by omega) h2)
    rcases le_total (Nat.sqrt M) (r - 1) with h3 | h3
    · have h4 : n = Nat.sqrt M := min_eq_left h3
      have h5 : M < (n + 1) * (n + 1) := h4 ▸ Nat.lt_succ_sqrt M
      have h6 : (M : ℝ) < (n + 1) * (n + 1) := by exact_mod_cast h5
      have h7 : (1 : ℝ) ≤ n := by exact_mod_cast (h4 ▸ h1)
      have := min_le_left (M : ℝ) ((r : ℝ) ^ 2)
      nlinarith
    · have h4 : n = r - 1 := min_eq_right h3
      have h5 : (r : ℝ) = n + 1 := by exact_mod_cast (by omega : r = n + 1)
      have h7 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have := min_le_right (M : ℝ) ((r : ℝ) ^ 2)
      rw [h5] at this ⊢
      nlinarith

/-- **The square-root threshold for the accuracy of mass action.** `W(M, r)` is the worst number of
misplaced hubs.

* There is one constant `C ≥ 1` with `min(M, r²) / 6 ≤ W(M, r) ≤ min(M, C r²)` for all `M ≥ 1` and
  `r ≥ 1`.
* For `M ≥ 1` and `r ≥ 2` the lower bound can be replaced by `min(⌊√M⌋, r - 1)²`.
* `W(n², r) = n²` for all `n ≥ 1` and `r ≥ n + 1`: with `n²` hubs and up to `n + 1` sites per partner,
  the misplaced fraction can come arbitrarily close to one.
* For every sequence of site bounds `r_M ≥ 1`, the worst misplaced fraction `W(M, r_M) / M` tends to `0`
  as `M → ∞` if and only if `r_M / √M` tends to `0`. -/
theorem universal_quadratic_valency_law :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ M r : ℕ, 1 ≤ M → 1 ≤ r →
      (1 / 6 : ℝ) * min (M : ℝ) ((r : ℝ) ^ 2) ≤ worstMisplaced M r ∧
      worstMisplaced M r ≤ min (M : ℝ) (C * (r : ℝ) ^ 2)) ∧
    (∀ M r : ℕ, 1 ≤ M → 2 ≤ r →
      ((min (Nat.sqrt M) (r - 1) : ℕ) : ℝ) ^ 2 ≤ worstMisplaced M r) ∧
    (∀ n r : ℕ, 1 ≤ n → n + 1 ≤ r → worstMisplaced (n ^ 2) r = (n : ℝ) ^ 2) ∧
    (∀ r : ℕ → ℕ, (∀ M, 1 ≤ M → 1 ≤ r M) →
      (Tendsto (fun M : ℕ => worstMisplaced M (r M) / (M : ℝ)) atTop (𝓝 0) ↔
        Tendsto (fun M : ℕ => (r M : ℝ) / √(M : ℝ)) atTop (𝓝 0))) := by
  refine ⟨⟨2 ^ 33, by norm_num, fun M r hM hr => ⟨worst_ge hM hr, worst_le hM hr⟩⟩, ?_, ?_, ?_⟩
  · intro M r hM hr
    have h1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.2 hM
    exact worst_ge_square (by omega) (by omega)
      ((Nat.mul_self_le_mul_self (min_le_left _ _)).trans (Nat.sqrt_le M))
  · intro n r hn hr
    refine le_antisymm ?_ (worst_ge_square hn hr (by rw [pow_two]))
    have h := (worst_le (M := n ^ 2) (Nat.one_le_pow _ _ hn) (by omega : 1 ≤ r)).trans (min_le_left _ _)
    exact_mod_cast h
  · intro r hr
    have hsq : ∀ᶠ M : ℕ in atTop, ((r M : ℝ) / √(M : ℝ)) ^ 2 = (r M : ℝ) ^ 2 / M :=
      Eventually.of_forall fun M => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    constructor
    · intro h
      -- the square of the ratio is small, because its minimum with one is
      have h6 : Tendsto (fun M : ℕ => 6 * (worstMisplaced M (r M) / (M : ℝ))) atTop (𝓝 0) := by
        simpa using h.const_mul 6
      have h2 : Tendsto (fun M : ℕ => ((r M : ℝ) / √(M : ℝ)) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun M => sq_nonneg _) ?_ h6
        filter_upwards [hsq, eventually_ge_atTop 1, h6.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
          with M h1 hM hlt
        have hM' : (0 : ℝ) < M := by exact_mod_cast hM
        have h3 := worst_ge hM (hr M hM)
        have h4 : min 1 ((r M : ℝ) ^ 2 / M) ≤ 6 * (worstMisplaced M (r M) / (M : ℝ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hM', min_mul_of_nonneg _ _ hM'.le, one_mul,
            div_mul_cancel₀ _ hM'.ne']
          linarith
        rw [h1]
        rcases min_le_iff.1 h4 with h5 | h5
        · linarith
        · exact h5
      have h3 := h2.sqrt
      rw [Real.sqrt_zero] at h3
      exact h3.congr fun M => Real.sqrt_sq (by positivity)
    · intro h
      have h2 : Tendsto (fun M : ℕ => 2 ^ 33 * ((r M : ℝ) / √(M : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using (h.pow 2).const_mul (2 ^ 33)
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_ge_atTop 1] with M hM
        refine div_nonneg (le_trans ?_ (worst_ge hM (hr M hM))) (Nat.cast_nonneg M)
        positivity
      · filter_upwards [hsq, eventually_ge_atTop 1] with M h1 hM
        rw [h1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((worst_le hM (hr M hM)).trans (min_le_right _ _))
          (Nat.cast_nonneg M)

/-- **The conditioning bound.** One constant `C ≥ 1` serves for the upper bound of `W(M, r)` and for
the following bound. Let `Z_i`, for `i` in a finite index set, be independent integer-valued random
variables, where the values of each `Z_i` lie almost surely in an interval `[a_i, a_i + r]` with an
integer `a_i`, and `r ≥ 1`. Let `S` be the sum of all `Z_i`, and let `m` be an integer with
`P(S = m) > 0`. Then for every set `J` of indices, conditioning on `S = m` moves the mean of
`∑_{i ∈ J} Z_i` by at most `|m - E S| + C r²`. The index set may be empty, and `J` may be empty or the
full set. -/
theorem conditioning_bound.{u, v} :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ M r : ℕ, 1 ≤ M → 1 ≤ r → worstMisplaced M r ≤ min (M : ℝ) (C * (r : ℝ) ^ 2)) ∧
      ∀ r : ℕ, 1 ≤ r →
        ∀ (ι : Type u) [Fintype ι] (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
          [IsProbabilityMeasure μ] (Z : ι → Ω → ℤ),
          (∀ i, Measurable (Z i)) → ProbabilityTheory.iIndepFun Z μ →
          (∀ i, ∃ a : ℤ, ∀ᵐ ω ∂μ, a ≤ Z i ω ∧ Z i ω ≤ a + r) →
          ∀ m : ℤ, 0 < μ {ω | ∑ i, Z i ω = m} → ∀ J : Finset ι,
            |∫ ω, ((∑ i ∈ J, Z i ω : ℤ) : ℝ) ∂(ProbabilityTheory.cond μ {ω | ∑ i, Z i ω = m}) -
                ∑ i ∈ J, ∫ ω, (Z i ω : ℝ) ∂μ| ≤
              |(m : ℝ) - ∫ ω, ((∑ i, Z i ω : ℤ) : ℝ) ∂μ| + C * (r : ℝ) ^ 2 := by
  refine ⟨2 ^ 33, by norm_num, fun M r hM hr => worst_le hM hr, ?_⟩
  intro r hr ι _ Ω _ μ _ Z hZ hind hb m hm J
  exact conditional_mean_bound hZ hind hr hb hm J

end SquareRootThresholdMassActionAccuracyShared

end
