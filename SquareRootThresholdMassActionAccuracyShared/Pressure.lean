/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A translation that all slopes favour is impossible

Finitely many points carry weights of total `1`. A translation `z` in the coordinates of a set `I` cannot
raise the total weight. If the logarithm of the weight has slope at least `L i c` in the coordinate `i`, up
to a quadratic error, then the mean slopes `u i / v i` cannot all be large in the direction of `z`. The
points at which some coordinate is at the edge, where the slope inequality fails, enter with their total
weight times the length of `z`. For the weights `d i` of the coordinates this length is the size of `I` plus
the sum of `|z i| d i / r` over `I`. This is the argument of Section 5 of the written proof, with an error
term that depends on the length of the translation only.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {K γ : Type*}

/-- The weighted form of `2 x y ≤ x² + y²` for one coordinate. -/
theorem young_edge {z L u v G g B : ℝ} (hv : 0 < v) (hz : 1 ≤ |z|) (hu : 0 < |u|) (hG : 0 ≤ G)
    (hg : 0 ≤ g) (hB : B = 0 ∨ B = 1) (hL : L ^ 2 ≤ 1000 * (1 + G) / v) :
    B * (|z| * |L|) ≤ |z| * |u| / (4 * v) * ((1 + G) / (1 + g)) + 1000 * (|z| * (1 + g) / |u|) * B := by
  have hz0 : 0 < |z| := by linarith
  rcases hB with rfl | rfl
  · rw [zero_mul, mul_zero, add_zero]; positivity
  · rw [one_mul, mul_one]
    set θ := |u| / (4000 * |z| * (1 + g)) with hθ
    have hθ0 : 0 < θ := by positivity
    have h1 : |z| * |L| ≤ θ * (|z| ^ 2 * |L| ^ 2) + 1 / (4 * θ) := by
      have h2 : 0 ≤ (2 * θ * (|z| * |L|) - 1) ^ 2 / (4 * θ) := by positivity
      have h3 : (2 * θ * (|z| * |L|) - 1) ^ 2 / (4 * θ) =
          θ * (|z| ^ 2 * |L| ^ 2) + 1 / (4 * θ) - |z| * |L| := by field_simp; ring
      linarith
    have h4 : θ * (|z| ^ 2 * |L| ^ 2) ≤ θ * (|z| ^ 2 * (1000 * (1 + G) / v)) := by
      rw [sq_abs L]; gcongr
    have h5 : θ * (|z| ^ 2 * (1000 * (1 + G) / v)) = |z| * |u| / (4 * v) * ((1 + G) / (1 + g)) := by
      rw [hθ]; field_simp; ring
    have h6 : 1 / (4 * θ) = 1000 * (|z| * (1 + g) / |u|) := by
      rw [hθ]; field_simp; ring
    linarith

/-- The translation argument of Section 5 in abstract form. The points are those of the slice, `G`
is the energy, `E` marks the edges, and `ℓ` bounds the length of the translation, as
defined in the header. -/
theorem no_favoured_translation [DecidableEq K] {T : Finset γ} {w : γ → ℝ} (hw : ∀ c ∈ T, 0 ≤ w c)
    (hw1 : ∑ c ∈ T, w c = 1) {I : Finset K} (hI : I.Nonempty) {z v d u : K → ℝ} {L G E : K → γ → ℝ}
    {r ℓ : ℝ} (hr : 0 < r) (hv : ∀ i ∈ I, 0 < v i) (hE : ∀ i ∈ I, ∀ c ∈ T, E i c = 0 ∨ E i c = 1)
    (hG : ∀ i ∈ I, ∀ c ∈ T, 0 ≤ G i c)
    (hshift : ∑ c ∈ T, w c * ((if ∃ i ∈ I, E i c = 1 then 0 else 1) *
      (1 + ∑ i ∈ I, z i * L i c - ∑ i ∈ I, 13 * z i ^ 2 / v i)) ≤ 1)
    (hL : ∀ i ∈ I, ∀ c ∈ T, L i c ^ 2 ≤ 1000 * (1 + G i c) / v i)
    (hu : ∀ i ∈ I, u i = v i * ∑ c ∈ T, w c * L i c) (hsign : ∀ i ∈ I, z i * u i = |z i| * |u i|)
    (hz1 : ∀ i ∈ I, 1 ≤ |z i|) (hzu : ∀ i ∈ I, 100 * |z i| ≤ |u i|)
    (hgu : ∀ i ∈ I, r * ∑ c ∈ T, w c * G i c ≤ d i * |u i|)
    (heu : ∀ i ∈ I, 3000 * ℓ * (v i * ∑ c ∈ T, w c * E i c) ≤ |u i|)
    (hℓ : (I.card : ℝ) + ∑ i ∈ I, |z i| * d i / r ≤ ℓ) : False := by
  classical
  set B : γ → ℝ := fun c => if ∃ i ∈ I, E i c = 1 then 1 else 0 with hB
  set g : K → ℝ := fun i => ∑ c ∈ T, w c * G i c with hg
  set e : K → ℝ := fun i => ∑ c ∈ T, w c * E i c with he
  set Y := ∑ i ∈ I, |z i| * |u i| / v i with hY
  have hB01 : ∀ c, B c = 0 ∨ B c = 1 := fun c => by simp only [hB]; split_ifs <;> simp
  have hg0 : ∀ i ∈ I, 0 ≤ g i := fun i hi =>
    Finset.sum_nonneg fun c hc => mul_nonneg (hw c hc) (hG i hi c hc)
  have hu0 : ∀ i ∈ I, 0 < |u i| := fun i hi => by linarith [hz1 i hi, hzu i hi]
  have hYterm : ∀ i ∈ I, 0 < |z i| * |u i| / v i := fun i hi => by
    have := hz1 i hi; have := hu0 i hi; have := hv i hi; positivity
  have hY0 : 0 < Y := Finset.sum_pos hYterm hI
  have hℓ1 : 1 ≤ ℓ := by
    have h2 : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.card_pos
    have h3 : 0 ≤ ∑ i ∈ I, |z i| * d i / r := Finset.sum_nonneg fun i hi => by
      have h4 : 0 ≤ d i * |u i| := le_trans (mul_nonneg hr.le (hg0 i hi)) (hgu i hi)
      have h5 : 0 ≤ d i := nonneg_of_mul_nonneg_left h4 (hu0 i hi)
      positivity
    linarith
  -- the mean of the linear term
  have hX : ∑ c ∈ T, w c * ∑ i ∈ I, z i * L i c = Y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : ∑ c ∈ T, w c * (z i * L i c) = z i * ∑ c ∈ T, w c * L i c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [h2, ← hsign i hi, hu i hi]
    have := hv i hi
    field_simp
  -- the quadratic error
  have hQ : ∑ i ∈ I, 13 * z i ^ 2 / v i ≤ 13 / 100 * Y := by
    rw [hY, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := hv i hi
    rw [← sq_abs, show 13 / 100 * (|z i| * |u i| / v i) = 13 / 100 * (|z i| * |u i|) / v i by ring]
    refine div_le_div_of_nonneg_right ?_ h2.le
    nlinarith [hzu i hi, hz1 i hi]
  -- the edge
  have hBe : ∑ c ∈ T, w c * B c ≤ ∑ i ∈ I, e i := by
    rw [he, Finset.sum_comm]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw c hc)
    have h2 : ∀ i ∈ I, 0 ≤ E i c := fun i hi => by rcases hE i hi c hc with h | h <;> simp [h]
    simp only [hB]
    split_ifs with h
    · obtain ⟨i, hi, h3⟩ := h
      rw [← h3]
      exact Finset.single_le_sum h2 hi
    · exact Finset.sum_nonneg h2
  have hB0 : 0 ≤ ∑ c ∈ T, w c * B c := Finset.sum_nonneg fun c hc =>
    mul_nonneg (hw c hc) (by rcases hB01 c with h | h <;> simp [h])
  have hBX : ∑ c ∈ T, w c * (B c * |∑ i ∈ I, z i * L i c|) ≤
      Y / 4 + 1000 * ℓ * ∑ c ∈ T, w c * B c := by
    have h2 : ∀ c ∈ T, w c * (B c * |∑ i ∈ I, z i * L i c|) ≤
        ∑ i ∈ I, (|z i| * |u i| / (4 * v i) * (w c * (1 + G i c) / (1 + g i)) +
          1000 * (|z i| * (1 + g i) / |u i|) * (w c * B c)) := by
      intro c hc
      have h3 : B c * |∑ i ∈ I, z i * L i c| ≤ ∑ i ∈ I, (|z i| * |u i| / (4 * v i) *
          ((1 + G i c) / (1 + g i)) + 1000 * (|z i| * (1 + g i) / |u i|) * B c) := by
        have h4 : 0 ≤ B c := by rcases hB01 c with h | h <;> simp [h]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h4).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact young_edge (hv i hi) (hz1 i hi) (hu0 i hi) (hG i hi c hc) (hg0 i hi) (hB01 c)
          (hL i hi c hc)
      refine (mul_le_mul_of_nonneg_left h3 (hw c hc)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_comm]
    have h5 : ∀ i ∈ I, ∑ c ∈ T, (|z i| * |u i| / (4 * v i) * (w c * (1 + G i c) / (1 + g i)) +
        1000 * (|z i| * (1 + g i) / |u i|) * (w c * B c)) ≤
        |z i| * |u i| / v i / 4 + 1000 * (1 + |z i| * d i / r) * ∑ c ∈ T, w c * B c := by
      intro i hi
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
      have h6 : ∑ c ∈ T, w c * (1 + G i c) = 1 + g i := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hw1, hg]
      have h7 := hg0 i hi
      have h8 := hu0 i hi
      have h9 := hv i hi
      rw [h6, div_self (by linarith), mul_one]
      have h10 : |z i| * (1 + g i) / |u i| ≤ 1 + |z i| * d i / r := by
        rw [div_le_iff₀ h8]
        have h11 : g i ≤ d i * |u i| / r := by
          rw [le_div_iff₀ hr]; linarith [hgu i hi]
        have h12 : |z i| * g i ≤ |z i| * (d i * |u i| / r) := by gcongr
        have h13 : |z i| ≤ |u i| := by linarith [hzu i hi, abs_nonneg (z i)]
        have h14 : (1 + |z i| * d i / r) * |u i| = |u i| + |z i| * (d i * |u i| / r) := by ring
        linarith
      have h15 : |z i| * |u i| / (4 * v i) = |z i| * |u i| / v i / 4 := by field_simp
      rw [h15]
      gcongr
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    gcongr
  -- the translation inequality
  have hmain : Y - ∑ i ∈ I, 13 * z i ^ 2 / v i ≤ ∑ c ∈ T, w c * B c +
      ∑ c ∈ T, w c * (B c * |∑ i ∈ I, z i * L i c|) := by
    set Q := ∑ i ∈ I, 13 * z i ^ 2 / v i with hQd
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i hi => by have := hv i hi; positivity
    have h2 : ∑ c ∈ T, w c * (1 + ∑ i ∈ I, z i * L i c - Q) = 1 + Y - Q := by
      simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, hw1, hX,
        ← Finset.sum_mul, one_mul]
    have h3 : ∑ c ∈ T, w c * (1 + ∑ i ∈ I, z i * L i c - Q) ≤
        ∑ c ∈ T, w c * ((if ∃ i ∈ I, E i c = 1 then 0 else 1) * (1 + ∑ i ∈ I, z i * L i c - Q)) +
        (∑ c ∈ T, w c * B c + ∑ c ∈ T, w c * (B c * |∑ i ∈ I, z i * L i c|)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw c hc)
      simp only [hB]
      split_ifs
      · linarith [le_abs_self (∑ i ∈ I, z i * L i c)]
      · linarith
    linarith
  have hfin : Y ≤ 2500 * ℓ * ∑ i ∈ I, e i := by
    have h2 : (1 + 1000 * ℓ) * ∑ c ∈ T, w c * B c ≤ 1001 * ℓ * ∑ i ∈ I, e i :=
      mul_le_mul (by linarith) hBe hB0 (by linarith)
    have h3 : 0 ≤ ℓ * ∑ i ∈ I, e i := mul_nonneg (by linarith) (hB0.trans hBe)
    nlinarith
  have hlow : 3000 * ℓ * ∑ i ∈ I, e i ≤ Y := by
    rw [hY, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := hv i hi
    rw [le_div_iff₀ h2]
    calc 3000 * ℓ * e i * v i = 3000 * ℓ * (v i * e i) := by ring
      _ ≤ |u i| := heu i hi
      _ ≤ |z i| * |u i| := le_mul_of_one_le_left (abs_nonneg _) (hz1 i hi)
  nlinarith

end SquareRootThresholdMassActionAccuracyShared
