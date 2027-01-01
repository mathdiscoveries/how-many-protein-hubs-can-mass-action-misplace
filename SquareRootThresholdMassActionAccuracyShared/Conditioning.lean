/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Laws
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditioning independent bounded integer variables on their sum

The bound for laws on `{0, …, r}` is carried over to random variables: the variables are shifted by the
left ends of their intervals, and means and conditional means are written as finite sums.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators
open MeasureTheory

/-- The mean of a function of a random variable with finitely many values. -/
theorem integral_comp_eq_sum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {F : Finset α} (hF : ∀ᵐ ω ∂μ, X ω ∈ F) (h : α → ℝ) :
    ∫ ω, h (X ω) ∂μ = ∑ x ∈ F, μ.real (X ⁻¹' {x}) * h x := by
  classical
  have h1 : ∀ᵐ ω ∂μ, h (X ω) = ∑ x ∈ F, (X ⁻¹' {x}).indicator (fun _ => h x) ω := by
    filter_upwards [hF] with ω hω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro x _ hx
      rw [Set.indicator_of_notMem]
      simpa using hx.symm
    · exact fun h' => absurd hω h'
  rw [integral_congr_ae h1, integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator (hX (measurableSet_singleton x)), setIntegral_const, smul_eq_mul]
  · intro x _
    exact (integrable_const _).indicator (hX (measurableSet_singleton x))

/-- The conditioning bound with its constant. The variables are shifted by the left ends of their
intervals, and `law_bound` is applied to their laws. -/
theorem conditional_mean_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → ℤ} (hZ : ∀ i, Measurable (Z i))
    (hind : ProbabilityTheory.iIndepFun Z μ) {r : ℕ} (hr : 1 ≤ r)
    (hb : ∀ i, ∃ a : ℤ, ∀ᵐ ω ∂μ, a ≤ Z i ω ∧ Z i ω ≤ a + r) {m : ℤ}
    (hm : 0 < μ {ω | ∑ i, Z i ω = m}) (J : Finset ι) :
    |∫ ω, ((∑ i ∈ J, Z i ω : ℤ) : ℝ) ∂(ProbabilityTheory.cond μ {ω | ∑ i, Z i ω = m}) -
        ∑ i ∈ J, ∫ ω, (Z i ω : ℝ) ∂μ| ≤
      |(m : ℝ) - ∫ ω, ((∑ i, Z i ω : ℤ) : ℝ) ∂μ| + 2 ^ 33 * (r : ℝ) ^ 2 := by
  classical
  choose a ha using hb
  -- the values, counted from the left ends
  let e : (ι → Fin (r + 1)) → ι → ℤ := fun z i => a i + (z i : ℕ)
  have he : Function.Injective e := by
    intro z z' h
    funext i
    have := congrFun h i
    simp only [e] at this
    exact Fin.ext (by omega)
  let X : Ω → ι → ℤ := fun ω i => Z i ω
  have hX : Measurable X := Measurable.of_eval hZ
  have hF : ∀ᵐ ω ∂μ, X ω ∈ Finset.univ.image e := by
    have h2 : ∀ᵐ ω ∂μ, ∀ i, a i ≤ Z i ω ∧ Z i ω ≤ a i + r := ae_all_iff.2 ha
    filter_upwards [h2] with ω hω
    refine Finset.mem_image.2 ⟨fun i => ⟨(Z i ω - a i).toNat, by have := hω i; omega⟩,
      Finset.mem_univ _, ?_⟩
    funext i
    have := hω i
    simp only [e, X]
    omega
  let ν : ι → Fin (r + 1) → ℝ := fun i l => μ.real (Z i ⁻¹' {a i + (l : ℕ)})
  have hν0 : ∀ i l, 0 ≤ ν i l := fun i l => measureReal_nonneg
  have hone : ∀ i (h : ℤ → ℝ), ∫ ω, h (Z i ω) ∂μ = ∑ l : Fin (r + 1), ν i l * h (a i + (l : ℕ)) := by
    intro i h
    have hinj : Function.Injective fun l : Fin (r + 1) => a i + ((l : ℕ) : ℤ) := by
      intro l l' h'
      simp only at h'
      exact Fin.ext (by omega)
    rw [integral_comp_eq_sum (hZ i) (F := Finset.univ.image fun l : Fin (r + 1) => a i + ((l : ℕ) : ℤ)) ?_ h,
      Finset.sum_image fun _ _ _ _ h' => hinj h']
    filter_upwards [ha i] with ω hω
    exact Finset.mem_image.2 ⟨⟨(Z i ω - a i).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  have hν1 : ∀ i, ∑ l, ν i l = 1 := by
    intro i
    have := hone i fun _ => 1
    simpa using this.symm
  have hmean : ∀ i, ∫ ω, (Z i ω : ℝ) ∂μ = a i + lawMean (ν i) := by
    intro i
    rw [hone i fun z => (z : ℝ), lawMean]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν1, one_mul]
  have hjoint : ∀ z, μ.real (X ⁻¹' {e z}) = ∏ i, ν i (z i) := by
    intro z
    have h2 := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ
      (sets := fun i => {e z i}) fun i _ => measurableSet_singleton _
    have h3 : X ⁻¹' {e z} = ⋂ i ∈ Finset.univ, Z i ⁻¹' {e z i} := by
      ext ω
      simp [X, funext_iff]
    rw [h3, measureReal_def, h2, ENNReal.toReal_prod]
    rfl
  have hall : ∀ h : (ι → ℤ) → ℝ, ∫ ω, h (X ω) ∂μ = ∑ z, (∏ i, ν i (z i)) * h (e z) := by
    intro h
    rw [integral_comp_eq_sum hX hF, Finset.sum_image fun _ _ _ _ h' => he h']
    exact Finset.sum_congr rfl fun z _ => by rw [hjoint]
  -- the conditional mean
  set B := {ω | ∑ i, Z i ω = m} with hB
  have hBm : MeasurableSet B := by
    have : Measurable fun ω => ∑ i, Z i ω := Finset.measurable_fun_sum _ fun i _ => hZ i
    exact this (measurableSet_singleton m)
  have hlevel : ∀ h : (ι → ℤ) → ℝ, ∫ ω in B, h (X ω) ∂μ =
      levelSum ν (m - ∑ i, a i) fun z => h (e z) := by
    intro h
    rw [← integral_indicator hBm]
    have h2 : (fun ω => B.indicator (fun ω => h (X ω)) ω) =
        fun ω => (fun x : ι → ℤ => if ∑ i, x i = m then h x else 0) (X ω) := by
      funext ω
      simp only [Set.indicator_apply, hB, Set.mem_ofPred_eq, X]
    change ∫ ω, (fun ω => B.indicator (fun ω => h (X ω)) ω) ω ∂μ = _
    rw [h2, hall fun x : ι → ℤ => if ∑ i, x i = m then h x else 0, levelSum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h3 : ∑ i, e z i = m ↔ ∑ i, ((z i : ℕ) : ℤ) = m - ∑ i, a i := by
      simp only [e, Finset.sum_add_distrib]; omega
    simp only [h3]
  have hP : μ.real B = levelSum ν (m - ∑ i, a i) fun _ => 1 := by
    rw [← hlevel fun _ => 1, setIntegral_const]; simp
  have hP0 : 0 < μ.real B := ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  have hcond : ∀ h : (ι → ℤ) → ℝ, ∫ ω, h (X ω) ∂(ProbabilityTheory.cond μ B) =
      (μ.real B)⁻¹ * ∫ ω in B, h (X ω) ∂μ := by
    intro h
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  have hmain := law_bound hν0 hν1 hr J (m - ∑ i, a i)
  rw [← hP] at hmain
  have e1 : ∫ ω, ((∑ i ∈ J, Z i ω : ℤ) : ℝ) ∂(ProbabilityTheory.cond μ B) -
      ∑ i ∈ J, ∫ ω, (Z i ω : ℝ) ∂μ = (μ.real B)⁻¹ *
        levelSum ν (m - ∑ i, a i) fun z => ∑ i ∈ J, ((z i : ℕ) : ℝ) - ∑ i ∈ J, lawMean (ν i) := by
    have h2 := hcond fun x => ((∑ i ∈ J, x i : ℤ) : ℝ)
    simp only [X] at h2
    rw [h2]
    have h3 := hlevel fun x => ((∑ i ∈ J, x i : ℤ) : ℝ)
    simp only [X] at h3
    rw [h3]
    have h4 : ∑ i ∈ J, ∫ ω, (Z i ω : ℝ) ∂μ = (μ.real B)⁻¹ *
        ((∑ i ∈ J, ((a i : ℝ) + lawMean (ν i))) * levelSum ν (m - ∑ i, a i) fun _ => 1) := by
      rw [Finset.sum_congr rfl fun i _ => hmean i, ← hP]
      field_simp
    rw [h4, ← mul_sub]
    congr 1
    simp only [levelSum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · simp only [e, Finset.sum_add_distrib]
      push_cast
      ring
    · ring
  have e2 : (m : ℝ) - ∫ ω, ((∑ i, Z i ω : ℤ) : ℝ) ∂μ = ((m - ∑ i, a i : ℤ) : ℝ) - ∑ i, lawMean (ν i) := by
    have h2 := hall fun x => ((∑ i, x i : ℤ) : ℝ)
    have h3 : ∫ ω, ((∑ i, Z i ω : ℤ) : ℝ) ∂μ = ∑ i, ∫ ω, (Z i ω : ℝ) ∂μ := by
      push_cast
      refine integral_finsetSum _ fun i _ => ?_
      refine Integrable.of_bound (C := |(a i : ℝ)| + r)
        ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (hZ i)).aestronglyMeasurable ?_
      filter_upwards [ha i] with ω hω
      have h4 : (a i : ℝ) ≤ Z i ω := by exact_mod_cast hω.1
      have h5 : (Z i ω : ℝ) ≤ a i + r := by exact_mod_cast hω.2
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := neg_abs_le (a i : ℝ)
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      · linarith [le_abs_self (a i : ℝ)]
    rw [h3, Finset.sum_congr rfl fun i _ => hmean i, Finset.sum_add_distrib]
    push_cast
    ring
  rw [e1, e2, abs_mul, abs_of_pos (inv_pos.2 hP0), inv_mul_le_iff₀ hP0, mul_comm (μ.real B)]
  exact hmain

end SquareRootThresholdMassActionAccuracyShared

end
