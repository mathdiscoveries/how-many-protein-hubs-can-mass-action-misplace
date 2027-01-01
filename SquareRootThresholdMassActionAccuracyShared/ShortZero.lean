/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.ShortCycle
public import SquareRootThresholdMassActionAccuracyShared.ZeroSum
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.IntervalCases

/-!
# Cheap zero-sum sublists

Let `r ≥ 1`. A list of signed integers from `[-r, r]`, given by weights `d i ≥ 1` and signed multiplicities
`a i`, has a nonempty zero-sum sublist as soon as both signs have total at least `8 r²`. If every weight
stands at no more than two indices, this module finds one whose weighted length is at most `Q ^ m`, where `m`
is a lower bound for the original multiplicities `|a i|` on its support (which may be increased to the
minimum for the length estimate) and `Q = 2 ^ 600`. The weighted length is the number
of indices used plus the sum of the absolute values of the elements divided by `r`. It is compared with the
smallest multiplicity because the cutoff error of a group is exponentially small in its variance.
-/

@[expose] public section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype K] in
/-- The pigeonhole principle for partial sums. It serves for the small moduli `w`, for which the
random choice is not available. -/
theorem exists_subset_dvd_of_card {w : ℕ} (hw : 1 ≤ w) (d : K → ℕ) (A : Finset K) (hA : w ≤ A.card) :
    ∃ I ⊆ A, I.Nonempty ∧ I.card ≤ w ∧ w ∣ ∑ i ∈ I, d i := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨A', hA', hc⟩ := Finset.exists_subset_card_eq hA
  let e : Fin w ≃ A' := (Fin.castOrderIso hc.symm).toEquiv.trans A'.equivFin.symm
  let P : ℕ → Finset K := fun n => A'.filter fun i => ∃ h : i ∈ A', (e.symm ⟨i, h⟩ : ℕ) < n
  have hPmono : ∀ m n, m ≤ n → P m ⊆ P n := by
    intro m n hmn i hi
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h1, h2, h3.trans_le hmn⟩
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin (w + 1), a < b ∧
      ((∑ i ∈ P a, d i : ℕ) : ZMod w) = ((∑ i ∈ P b, d i : ℕ) : ZMod w) := by
    obtain ⟨a, b, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun n : Fin (w + 1) => ((∑ i ∈ P n, d i : ℕ) : ZMod w)) (by simp [ZMod.card])
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.symm⟩
  have hsub := hPmono a b hab.le
  refine ⟨P b \ P a, (Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans hA', ?_, ?_, ?_⟩
  · have ha : (a : ℕ) < w := by have := b.2; omega
    refine ⟨(e ⟨a, ha⟩ : K), ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨(e ⟨a, ha⟩).2, (e ⟨a, ha⟩).2, by simpa using hab⟩, ?_⟩
    rintro ⟨-, h1, h2⟩
    simp at h2
  · exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).trans hc.le
  · rw [← ZMod.natCast_eq_zero_iff]
    have := Finset.sum_sdiff (f := d) hsub
    have h2 : ((∑ i ∈ P b \ P a, d i : ℕ) : ZMod w) + ((∑ i ∈ P a, d i : ℕ) : ZMod w) =
        ((∑ i ∈ P b, d i : ℕ) : ZMod w) := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod w) this
    rw [← heq] at h2
    simpa using h2

omit [DecidableEq K] in
/-- The passage from weights to residues modulo `w`, for the density that the closed walk needs. -/
theorem card_le_residues {d : K → ℕ} {r w : ℕ} (hwr : w ≤ r) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) (A : Finset K) :
    w * A.card ≤ 4 * r * (A.image fun i => (d i : ZMod w)).card := by
  have h1 := Finset.card_le_mul_card_image (f := fun i => (d i : ZMod w)) A (2 * (r / w + 1))
    fun g _ => by
      have h2 := Finset.card_le_mul_card_image (f := d) (A.filter fun i => (d i : ZMod w) = g) 2
        fun v _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (hfib v)
      refine h2.trans (Nat.mul_le_mul_left 2 ?_)
      refine (Finset.card_le_card_of_injOn (fun n => n / w) (t := Finset.range (r / w + 1)) ?_
        ?_).trans (by simp)
      · intro n hn
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
        exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hdr i))))
      · intro n hn n' hn' h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn')
        have h3 : (d i : ZMod w) = d j :=
          (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
        rw [ZMod.natCast_eq_natCast_iff'] at h3
        simp only at h
        rw [← Nat.div_add_mod (d i) w, ← Nat.div_add_mod (d j) w, h, h3]
  have h2 : w * (r / w + 1) ≤ 2 * r := by
    have := Nat.mul_div_le r w
    nlinarith
  calc w * A.card ≤ w * (2 * (r / w + 1) * (A.image fun i => (d i : ZMod w)).card) :=
        Nat.mul_le_mul_left w h1
    _ = 2 * (w * (r / w + 1)) * (A.image fun i => (d i : ZMod w)).card := by ring
    _ ≤ 2 * (2 * r) * (A.image fun i => (d i : ZMod w)).card := by gcongr
    _ = _ := by ring

/-- The bound for the length in terms of the density `1 / k`. -/
def lengthBound (k : ℕ) : ℕ := 8 * (16 * k ^ 2) ^ 4

theorem le_lengthBound {k : ℕ} (hk : 1 ≤ k) : 16 * k ^ 2 ≤ lengthBound k ∧ k ≤ lengthBound k := by
  have h1 : 1 ≤ 16 * k ^ 2 := by nlinarith
  have h2 : 16 * k ^ 2 ≤ (16 * k ^ 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  unfold lengthBound
  constructor
  · omega
  · nlinarith

/-- The closed walk in `ZMod w`, or the pigeonhole principle when `w` is small. -/
theorem exists_subset_dvd {d : K → ℕ} {r w k : ℕ} (hw : 1 ≤ w) (hwr : w ≤ r) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {A : Finset K} (hk : 1 ≤ k)
    (hA : r ≤ k * A.card) (hr : k * lengthBound (4 * k) ≤ r) :
    ∃ I ⊆ A, I.Nonempty ∧ I.card ≤ lengthBound (4 * k) ∧ w ∣ ∑ i ∈ I, d i := by
  have hk4 : 1 ≤ 4 * k := by omega
  have : NeZero w := ⟨by omega⟩
  rcases le_total w (lengthBound (4 * k)) with h | h
  · have h1 : lengthBound (4 * k) ≤ A.card := Nat.le_of_mul_le_mul_left (hr.trans hA) (by omega)
    obtain ⟨I, h2, h3, h4, h5⟩ := exists_subset_dvd_of_card hw d A (h.trans h1)
    exact ⟨I, h2, h3, h4.trans h, h5⟩
  · set D := A.image fun i => (d i : ZMod w) with hD
    have h1 := card_le_residues hwr hdr hfib A
    rw [← hD] at h1
    have h2 : w ≤ 4 * k * D.card := by
      refine Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
      calc r * w ≤ k * A.card * w := Nat.mul_le_mul_right w hA
        _ = k * (w * A.card) := by ring
        _ ≤ k * (4 * r * D.card) := Nat.mul_le_mul_left k h1
        _ = _ := by ring
    obtain ⟨n, x, hn, hnq, hx, hstep, hinj⟩ := exists_short_closed_walk hk4 h (fun _ => D) fun _ => h2
    have hch : ∀ t, ∃ i ∈ A, (d i : ZMod w) = x (t + 1) - x t := fun t => by
      simpa [hD] using hstep t
    choose f hfA hf using hch
    have hfinj : Set.InjOn f (Finset.range n) := by
      intro s hs t ht hst
      refine hinj s (Finset.mem_range.1 hs) t (Finset.mem_range.1 ht) ?_
      rw [← hf s, ← hf t, hst]
    refine ⟨(Finset.range n).image f, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      exact hfA t
    · exact ⟨f 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      exact hnq.trans (le_lengthBound hk4).1
    · rw [← ZMod.natCast_eq_zero_iff, Finset.sum_image hfinj, Nat.cast_sum,
        Finset.sum_congr rfl fun t _ => hf t, Finset.sum_range_sub, hx, sub_self]

/-- What the main lemma of this module finds: a nonempty zero-sum sublist `z` of the list with the
weights `d` and the signed multiplicities `a`. Every index it uses has multiplicity at least `t`, and
its weighted length, the number of indices used plus `(∑ i, d i * |z i|) / r`, is at most `L`, for
`r ≥ 1`. -/
def CheapZeroSum (d : K → ℕ) (r : ℕ) (a : K → ℤ) (L : ℕ) (t : ℕ) : Prop :=
  ∃ z : K → ℤ, Within a z ∧ z ≠ 0 ∧ ∑ i, (d i : ℤ) * z i = 0 ∧ (∀ i, z i ≠ 0 → t ≤ (a i).natAbs) ∧
    r * (Finset.univ.filter fun i => z i ≠ 0).card + ∑ i, d i * (z i).natAbs ≤ r * L

/-- One weight of the other sign has a large multiplicity. Copies of it cancel a set of frequent
weights whose sum it divides. -/
theorem cheap_of_large {d : K → ℕ} {r k t : ℕ} (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {a : K → ℤ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) {A : Finset K} (hAt : ∀ i ∈ A, (t : ℤ) ≤ a i) (hA : r ≤ k * A.card)
    (hr : k * lengthBound (4 * k) ≤ r) {b : K} (hb : a b ≤ -(t : ℤ))
    (hbl : lengthBound (4 * k) * r ≤ d b * (a b).natAbs) :
    CheapZeroSum d r a (4 * lengthBound (4 * k)) t := by
  obtain ⟨I, hIA, hIne, hIc, w, hw⟩ := exists_subset_dvd (hd b) (hdr b) hdr hfib hk hA hr
  have hbI : b ∉ I := fun h => by have := hAt b (hIA h); omega
  have hsumle : ∑ i ∈ I, d i ≤ lengthBound (4 * k) * r :=
    (Finset.sum_le_card_nsmul _ _ r fun i _ => hdr i).trans (Nat.mul_le_mul_right r hIc)
  have hwle : w ≤ (a b).natAbs :=
    Nat.le_of_mul_le_mul_left (hw ▸ hsumle.trans hbl) (hd b)
  let z : K → ℤ := fun i => if i = b then -(w : ℤ) else if i ∈ I then 1 else 0
  have hzb : z b = -w := by simp [z]
  have hzI : ∀ i ∈ I, z i = 1 := fun i hi => by
    have : i ≠ b := fun h => hbI (h ▸ hi)
    simp [z, this, hi]
  have hz0 : ∀ i, i ∉ insert b I → z i = 0 := fun i hi => by
    rw [Finset.mem_insert, not_or] at hi
    simp [z, hi.1, hi.2]
  have hsum : ∀ g : K → ℤ → ℤ, (∀ i, g i 0 = 0) →
      ∑ i, g i (z i) = g b (-w) + ∑ i ∈ I, g i 1 := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ (insert b I))
      (fun i _ hi => by rw [hz0 i hi, hg]), Finset.sum_insert hbI, hzb]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hzI i hi]
  refine ⟨z, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : i ∈ insert b I
    · rcases Finset.mem_insert.1 h with rfl | h
      · rw [hzb]; omega
      · rw [hzI i h]; have := hAt i (hIA h); omega
    · rw [hz0 i h]; omega
  · obtain ⟨i, hi⟩ := hIne
    intro h
    have := congrFun h i
    rw [hzI i hi] at this
    simp at this
  · rw [hsum (fun i x => (d i : ℤ) * x) (by simp)]
    simp only [mul_one, mul_neg]
    rw [← Nat.cast_sum, hw]
    push_cast; ring
  · intro i hi
    by_cases h : i ∈ insert b I
    · rcases Finset.mem_insert.1 h with rfl | h
      · omega
      · have := hAt i (hIA h); omega
    · exact absurd (hz0 i h) hi
  · have h1 : (Finset.univ.filter fun i => z i ≠ 0).card ≤ lengthBound (4 * k) + 1 := by
      refine (Finset.card_le_card (t := insert b I) fun i hi => ?_).trans
        ((Finset.card_insert_le _ _).trans (by omega))
      by_contra h
      exact (Finset.mem_filter.1 hi).2 (hz0 i h)
    have h2 : ∑ i, d i * (z i).natAbs = 2 * ∑ i ∈ I, d i := by
      have := hsum (fun i x => ((d i * x.natAbs : ℕ) : ℤ)) (by simp)
      simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one, mul_one] at this
      rw [← hw, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add] at this
      have := Nat.cast_injective this
      omega
    rw [h2]
    have h3 := (le_lengthBound (by omega : 1 ≤ 4 * k)).2
    calc _ ≤ r * (lengthBound (4 * k) + 1) + 2 * (lengthBound (4 * k) * r) := by gcongr
      _ = r * (3 * lengthBound (4 * k) + 1) := by ring
      _ ≤ _ := by gcongr; omega

/-- Many weights of both signs occur. The closed walk is in `ZMod (2 * r)`. It takes a positive
weight at points below `r` and a negative one elsewhere, so it never wraps around, and its steps
have sum zero as integers. -/
theorem cheap_of_dense {d : K → ℕ} {r k t : ℕ} (hr1 : 1 ≤ r) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {a : K → ℤ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) {A B : Finset K} (hAt : ∀ i ∈ A, (t : ℤ) ≤ a i) (hBt : ∀ i ∈ B, a i ≤ -(t : ℤ))
    (hA : 4 * r ≤ k * A.card) (hB : 4 * r ≤ k * B.card) (hr : lengthBound k ≤ 2 * r) :
    CheapZeroSum d r a (2 * (16 * k ^ 2)) t := by
  have : NeZero (2 * r) := ⟨by omega⟩
  have hcast : ∀ m n : ℕ, m ≤ r → n ≤ r → (m : ZMod (2 * r)) = n → m = n := by
    intro m n hm hn h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hcard : ∀ (A : Finset K) (g : K → ZMod (2 * r)), 4 * r ≤ k * A.card →
      (∀ i j, g i = g j → d i = d j) → 2 * r ≤ k * (A.image g).card := by
    intro A g hA hg
    have h1 := Finset.card_le_mul_card_image (f := g) A 2 fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Finset.card_le_card fun j hj => ?_).trans (hfib (d i))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hg j i (Finset.mem_filter.1 hj).2⟩
    have := Nat.mul_le_mul_left k h1
    have h2 : k * (2 * (A.image g).card) = 2 * (k * (A.image g).card) := by ring
    omega
  let D : ZMod (2 * r) → Finset (ZMod (2 * r)) := fun x =>
    if x.val < r then A.image fun i => (d i : ZMod (2 * r)) else B.image fun i => -(d i : ZMod (2 * r))
  have hD : ∀ x, 2 * r ≤ k * (D x).card := by
    intro x
    simp only [D]
    split_ifs
    · exact hcard A _ hA fun i j h => hcast _ _ (hdr i) (hdr j) h
    · exact hcard B _ hB fun i j h => hcast _ _ (hdr i) (hdr j) (neg_injective h)
  obtain ⟨n, x, hn, hnq, hx, hstep, hinj⟩ := exists_short_closed_walk hk hr D hD
  let sg : K → ℤ := fun i => if 0 < a i then 1 else -1
  have hsgA : ∀ i ∈ A, sg i = 1 := fun i hi => by
    have := hAt i hi
    simp only [sg]; rw [ite_eq_left (by omega)]
  have hsgB : ∀ i ∈ B, sg i = -1 := fun i hi => by
    have := hBt i hi
    simp only [sg]; rw [ite_eq_right (by omega)]
  have hch : ∀ s, ∃ i ∈ A ∪ B, ((sg i * d i : ℤ) : ZMod (2 * r)) = x (s + 1) - x s ∧
      ((x (s + 1)).val : ℤ) - (x s).val = d i * sg i := by
    intro s
    have h1 := hstep s
    have hlt := ZMod.val_lt (x s)
    simp only [D] at h1
    split_ifs at h1 with h
    · obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 h1
      have hdi := hdr i
      refine ⟨i, Finset.mem_union_left _ hi, by rw [hsgA i hi, ← hie]; push_cast; ring, ?_⟩
      have h2 : x (s + 1) = (((x s).val + d i : ℕ) : ZMod (2 * r)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, hie]; ring
      rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hsgA i hi]
      push_cast; ring
    · obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 h1
      have hdi := hdr i
      refine ⟨i, Finset.mem_union_right _ hi, by rw [hsgB i hi, ← hie]; push_cast; ring, ?_⟩
      have h2 : x (s + 1) = (((x s).val - d i : ℕ) : ZMod (2 * r)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, sub_eq_add_neg, hie]; ring
      rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hsgB i hi]
      omega
  choose f hfA hf hfv using hch
  have hfinj : Set.InjOn f (Finset.range n) := by
    intro s hs u hu hsu
    refine hinj s (Finset.mem_range.1 hs) u (Finset.mem_range.1 hu) ?_
    rw [← hf s, ← hf u, hsu]
  set I := (Finset.range n).image f with hI
  have hIc : I.card ≤ 16 * k ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rwa [Finset.card_range]
  have hIs : ∀ i ∈ I, (sg i = 1 ∧ (t : ℤ) ≤ a i) ∨ (sg i = -1 ∧ a i ≤ -(t : ℤ)) := by
    intro i hi
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hi
    rcases Finset.mem_union.1 (hfA s) with h | h
    · exact Or.inl ⟨hsgA _ h, hAt _ h⟩
    · exact Or.inr ⟨hsgB _ h, hBt _ h⟩
  let z : K → ℤ := fun i => if i ∈ I then sg i else 0
  have hz1 : ∀ i ∈ I, z i = sg i := fun i hi => by simp [z, hi]
  have hz0 : ∀ i, i ∉ I → z i = 0 := fun i hi => by simp [z, hi]
  refine ⟨z, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : i ∈ I
    · rw [hz1 i h]; have := hIs i h; omega
    · rw [hz0 i h]; omega
  · intro h
    have h1 : f 0 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)
    have h2 := congrFun h (f 0)
    rw [hz1 _ h1] at h2
    have := hIs _ h1
    simp only [Pi.zero_apply] at h2
    omega
  · rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hz0 i hi, mul_zero],
      Finset.sum_congr rfl fun i hi => by rw [hz1 i hi], hI, Finset.sum_image hfinj,
      Finset.sum_congr rfl fun s _ => (hfv s).symm,
      Finset.sum_range_sub (fun s => ((x s).val : ℤ)), hx, sub_self]
  · intro i hi
    by_cases h : i ∈ I
    · have := hIs i h; omega
    · exact absurd (hz0 i h) hi
  · have h1 : (Finset.univ.filter fun i => z i ≠ 0).card ≤ 16 * k ^ 2 := by
      refine (Finset.card_le_card (t := I) fun i hi => ?_).trans hIc
      by_contra h
      exact (Finset.mem_filter.1 hi).2 (hz0 i h)
    have h2 : ∑ i, d i * (z i).natAbs ≤ 16 * k ^ 2 * r := by
      rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [hz0 i hi]]
      refine (Finset.sum_le_card_nsmul _ _ r fun i hi => ?_).trans (Nat.mul_le_mul_right r hIc)
      have h3 : (z i).natAbs = 1 := by rw [hz1 i hi]; have := hIs i hi; omega
      rw [h3, mul_one]; exact hdr i
    calc _ ≤ r * (16 * k ^ 2) + 16 * k ^ 2 * r := by gcongr
      _ = _ := by ring

/-- The case in which the lowest heavy multiplicity `t` is large in terms of `r`, so that a
weighted length of order `r` is allowed. -/
theorem cheap_of_small {d : K → ℕ} {r t : ℕ} (hr1 : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    {a : K → ℤ}
    (hA : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => (t : ℤ) ≤ a i), d i * (a i).natAbs)
    (hB : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => a i ≤ -(t : ℤ)), d i * (a i).natAbs)
    (ht : 1 ≤ t) : CheapZeroSum d r a (8 * r) t := by
  let a' : K → ℤ := fun i => if t ≤ (a i).natAbs then a i else 0
  have hex : ∃ z, Within a' z ∧ ∑ i, (d i : ℤ) * z i = 0 ∧ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbd : ∀ (F : Finset K) (g : K → ℤ), (∀ i ∈ F, ((a i).natAbs : ℤ) ≤ g i) → (∀ i, 0 ≤ g i) →
        ∑ i, g i ≤ 2 * r → ∑ i ∈ F, d i * (a i).natAbs ≤ 2 * r ^ 2 := by
      intro F g hg hg0 hs
      have h1 : ((∑ i ∈ F, d i * (a i).natAbs : ℕ) : ℤ) ≤ r * ∑ i, g i := by
        push_cast
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ =>
            mul_nonneg (Int.natCast_nonneg r) (hg0 i))
        have h2 : (d i : ℤ) ≤ r := by exact_mod_cast hdr i
        have h3 := hg i hi
        push_cast at h3
        exact mul_le_mul h2 h3 (by positivity) (by positivity)
      have h2 : (r : ℤ) * ∑ i, g i ≤ r * (2 * r) := mul_le_mul_of_nonneg_left hs (by positivity)
      have h3 : ((∑ i ∈ F, d i * (a i).natAbs : ℕ) : ℤ) ≤ ((2 * r ^ 2 : ℕ) : ℤ) := by
        push_cast at h1 ⊢; linarith
      exact_mod_cast h3
    have hr2 : 0 < r ^ 2 := by positivity
    rcases (zero_free_min hd hdr hcon).1 with h | h
    · refine absurd (hA.trans (hbd _ _ (fun i hi => ?_) (fun i => le_max_right _ _) h)) (by omega)
      · have h1 := (Finset.mem_filter.1 hi).2
        have h2 : a' i = a i := by simp only [a']; rw [ite_eq_left (by omega)]
        rw [h2]; omega
    · refine absurd (hB.trans (hbd _ _ (fun i hi => ?_) (fun i => le_max_right _ _) h)) (by omega)
      · have h1 := (Finset.mem_filter.1 hi).2
        have h2 : a' i = a i := by simp only [a']; rw [ite_eq_left (by omega)]
        rw [h2]; omega
  obtain ⟨z, hz, hz0, hne, hs⟩ := exists_short_zero_sum hd hdr hex
  have hza : ∀ i, z i ≠ 0 → t ≤ (a i).natAbs ∧ a' i = a i := by
    intro i hi
    by_cases h : t ≤ (a i).natAbs
    · exact ⟨h, by simp only [a']; rw [ite_eq_left h]⟩
    · have h1 : a' i = 0 := by simp only [a']; rw [ite_eq_right h]
      have := hz i
      omega
  have hs' : ∑ i, (z i).natAbs ≤ 4 * r := by
    have : ((∑ i, (z i).natAbs : ℕ) : ℤ) ≤ ((3 * r + 1 : ℕ) : ℤ) := by push_cast; exact hs
    have : ∑ i, (z i).natAbs ≤ 3 * r + 1 := by exact_mod_cast this
    omega
  refine ⟨z, fun i => ?_, hne, hz0, fun i hi => (hza i hi).1, ?_⟩
  · by_cases h : z i = 0
    · rw [h]; omega
    · have h1 := hz i
      rw [(hza i h).2] at h1
      exact h1
  · have h1 : (Finset.univ.filter fun i => z i ≠ 0).card ≤ ∑ i, (z i).natAbs := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · omega
      · omega
    have h2 : ∑ i, d i * (z i).natAbs ≤ r * ∑ i, (z i).natAbs := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hdr i)
    calc _ ≤ r * (4 * r) + r * (4 * r) :=
          Nat.add_le_add (Nat.mul_le_mul_left r (h1.trans hs')) (h2.trans (Nat.mul_le_mul_left r hs'))
      _ = _ := by ring

omit [DecidableEq K] in
/-- The mass of one sign, split into the levels below `t` and the rest. -/
theorem mass_above {d : K → ℕ} {a : K → ℤ} {M : ℕ} (t : ℕ)
    (hlow : ∀ s, 1 ≤ s → s < t →
      2 ^ s * ∑ i ∈ Finset.univ.filter (fun i => a i = (s : ℤ)), d i * (a i).natAbs < M) :
    ∑ i ∈ Finset.univ.filter (fun i => 0 < a i), d i * (a i).natAbs ≤
      M + ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ (t : ℤ) ≤ a i), d i * (a i).natAbs := by
  suffices h : (2 : ℝ) ^ t * ∑ i ∈ Finset.univ.filter (fun i => 0 < a i), (d i * (a i).natAbs : ℕ) ≤
      (if t = 0 then (0 : ℝ) else (2 ^ t - 2) * (M : ℝ)) + 2 ^ t *
        ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ (t : ℤ) ≤ a i), (d i * (a i).natAbs : ℕ) by
    have h2 : (0 : ℝ) < 2 ^ t := by positivity
    have h3 : (2 : ℝ) ^ t * ∑ i ∈ Finset.univ.filter (fun i => 0 < a i), (d i * (a i).natAbs : ℕ) ≤
        2 ^ t * (M + ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ (t : ℤ) ≤ a i),
          (d i * (a i).natAbs : ℕ)) := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have h5 : (if t = 0 then 0 else (2 ^ t - 2) * M : ℝ) ≤ 2 ^ t * M := by
        split_ifs
        · positivity
        · linarith
      linarith
    have h4 := le_of_mul_le_mul_left h3 h2
    exact_mod_cast h4
  induction t with
  | zero =>
    simp only [ite_true, pow_zero, one_mul, zero_add]
    refine le_of_eq (congrArg Nat.cast (Finset.sum_congr (Finset.filter_congr fun i _ => ?_)
      fun _ _ => rfl))
    simp only [Nat.cast_zero]
    omega
  | succ t ih =>
    have ih := ih fun s h1 h2 => hlow s h1 (by omega)
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ (t : ℤ) ≤ a i), d i * (a i).natAbs =
        ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ ((t + 1 : ℕ) : ℤ) ≤ a i), d i * (a i).natAbs +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ a i = (t : ℤ)), d i * (a i).natAbs := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => 0 < a i ∧ (t : ℤ) ≤ a i)
        (fun i => ((t + 1 : ℕ) : ℤ) ≤ a i), Finset.filter_filter, Finset.filter_filter]
      congr 1 <;>
      · refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
        push_cast
        omega
    have hlev : (2 : ℝ) ^ t * (∑ i ∈ Finset.univ.filter (fun i => 0 < a i ∧ a i = (t : ℤ)),
        d i * (a i).natAbs : ℕ) ≤ if t = 0 then (0 : ℝ) else (M : ℝ) := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [Finset.sum_eq_zero]
        · simp
        · intro i hi
          have := (Finset.mem_filter.1 hi).2
          simp at this
          omega
      · have h1 := (hlow t ht (by omega)).le
        have h2 : Finset.univ.filter (fun i => 0 < a i ∧ a i = (t : ℤ)) =
            Finset.univ.filter (fun i => a i = (t : ℤ)) :=
          Finset.filter_congr fun i _ => by omega
        rw [h2, ite_eq_right (by omega)]
        exact_mod_cast h1
    rw [hsplit, Nat.cast_add] at ih
    rw [pow_succ, ite_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [ite_true, pow_zero] at ih hlev ⊢
      linarith
    · rw [ite_eq_right (by omega)] at ih hlev
      linarith

theorem lengthBound_two_pow (n : ℕ) : lengthBound (2 ^ n) = 2 ^ (19 + 8 * n) := by
  unfold lengthBound
  rw [show 8 = 2 ^ 3 by norm_num, show 16 = 2 ^ 4 by norm_num]
  simp only [← pow_mul, ← pow_add]
  congr 1
  ring

/-- The base of the length bound. -/
def lengthBase : ℕ := 2 ^ 600

/-- The case in which the lowest heavy level is positive. -/
theorem cheap_of_level {d : K → ℕ} {r t : ℕ} (hr1 : 1 ≤ r) (hd : ∀ i, 1 ≤ d i) (hdr : ∀ i, d i ≤ r)
    (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {a : K → ℤ} (ht : 1 ≤ t)
    (hlev : 4 * r ^ 2 ≤
      2 ^ t * ∑ i ∈ Finset.univ.filter (fun i => a i = (t : ℤ)), d i * (a i).natAbs)
    (hA : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => (t : ℤ) ≤ a i), d i * (a i).natAbs)
    (hB : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => a i ≤ -(t : ℤ)), d i * (a i).natAbs) :
    CheapZeroSum d r a (lengthBase ^ t) t := by
  have hmono : ∀ {L L' : ℕ}, L ≤ L' → CheapZeroSum d r a L t → CheapZeroSum d r a L' t := by
    rintro L L' hL ⟨z, h1, h2, h3, h4, h5⟩
    exact ⟨z, h1, h2, h3, h4, h5.trans (Nat.mul_le_mul_left r hL)⟩
  have hpow : ∀ n, n ≤ 600 * t → 2 ^ n ≤ lengthBase ^ t := fun n hn => by
    rw [lengthBase, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hn
  set k := 2 ^ (2 * t) with hk
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hk4 : 4 * k = 2 ^ (2 * t + 2) := by rw [hk, pow_add]; ring
  set q := lengthBound (4 * k) with hq
  have hq2 : q = 2 ^ (35 + 16 * t) := by
    rw [hq, hk4, lengthBound_two_pow]; congr 1; ring
  have hkq : k ≤ q := by rw [hk, hq2]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq1 : 1 ≤ q := hk1.trans hkq
  have hR : lengthBound q = 2 ^ (299 + 128 * t) := by
    rw [hq2, lengthBound_two_pow]; congr 1; ring
  rcases le_total r (lengthBound q) with hrs | hrl
  · refine hmono ?_ (cheap_of_small hr1 hd hdr hA hB ht)
    calc 8 * r ≤ 2 ^ 3 * 2 ^ (299 + 128 * t) := by rw [← hR]; omega
      _ = 2 ^ (302 + 128 * t) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := hpow _ (by omega)
  have hAc : 4 * r ≤ k * (Finset.univ.filter (fun i => a i = (t : ℤ))).card := by
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => a i = (t : ℤ)), d i * (a i).natAbs ≤
        (Finset.univ.filter (fun i => a i = (t : ℤ))).card * (r * t) := by
      refine Finset.sum_le_card_nsmul _ _ (r * t) fun i hi => ?_
      have h2 := (Finset.mem_filter.1 hi).2
      have h3 : (a i).natAbs = t := by omega
      rw [h3]; exact Nat.mul_le_mul_right t (hdr i)
    have h2 := hlev.trans (Nat.mul_le_mul_left _ h1)
    have h3 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
    refine Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
    set N := (Finset.univ.filter (fun i => a i = (t : ℤ))).card
    calc r * (4 * r) = 4 * r ^ 2 := by ring
      _ ≤ 2 ^ t * (N * (r * t)) := h2
      _ ≤ 2 ^ t * (N * (r * 2 ^ t)) := by gcongr
      _ = r * (k * N) := by rw [hk, two_mul, pow_add]; ring
  have hkr : k * q ≤ r := by
    refine le_trans ?_ hrl
    rw [hR, hk, hq2, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hex : ∃ b, a b ≤ -(t : ℤ) ∧ q * r ≤ d b * (a b).natAbs
  · obtain ⟨b, hb, hbl⟩ := hex
    refine hmono ?_ (cheap_of_large hd hdr hfib hk1 ht
      (A := Finset.univ.filter (fun i => a i = (t : ℤ)))
      (fun i hi => (Finset.mem_filter.1 hi).2.ge) (by omega) hkr hb hbl)
    rw [← hq, hq2]
    calc 4 * 2 ^ (35 + 16 * t) = 2 ^ (37 + 16 * t) := by
          rw [show 37 + 16 * t = 2 + (35 + 16 * t) by ring, pow_add]
          ring
      _ ≤ _ := hpow _ (by omega)
  · push Not at hex
    have hBc : 4 * r ≤ q * (Finset.univ.filter (fun i => a i ≤ -(t : ℤ))).card := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => a i ≤ -(t : ℤ)), d i * (a i).natAbs ≤
          (Finset.univ.filter (fun i => a i ≤ -(t : ℤ))).card * (q * r) :=
        Finset.sum_le_card_nsmul _ _ (q * r) fun i hi => (hex i (Finset.mem_filter.1 hi).2).le
      refine Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
      calc r * (4 * r) = 4 * r ^ 2 := by ring
        _ ≤ _ := hB.trans h1
        _ = _ := by ring
    refine hmono ?_ (cheap_of_dense hr1 hdr hfib hq1 ht
      (A := Finset.univ.filter (fun i => a i = (t : ℤ)))
      (B := Finset.univ.filter (fun i => a i ≤ -(t : ℤ)))
      (fun i hi => (Finset.mem_filter.1 hi).2.ge) (fun i hi => (Finset.mem_filter.1 hi).2)
      (hAc.trans (Nat.mul_le_mul_right _ hkq)) hBc (by omega))
    rw [hq2]
    calc 2 * (16 * (2 ^ (35 + 16 * t)) ^ 2) = 2 ^ (75 + 32 * t) := by
          rw [← pow_mul, show 75 + 32 * t = 5 + (35 + 16 * t) * 2 by ring, pow_add]
          ring
      _ ≤ _ := hpow _ (by omega)

/-- The substitute for the Fourier analysis of the written proof. The error at the edge of a group
is exponentially small in its multiplicity, and so it compensates a weighted length that is
exponential in a lower bound for the multiplicities on the support. -/
theorem exists_cheap_zero_sum {d : K → ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hd : ∀ i, 1 ≤ d i)
    (hdr : ∀ i, d i ≤ r) (hfib : ∀ v, (Finset.univ.filter fun i => d i = v).card ≤ 2) {a : K → ℤ}
    (hA : 8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < a i), d i * (a i).natAbs)
    (hB : 8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => a i < 0), d i * (a i).natAbs) :
    ∃ t, CheapZeroSum d r a (lengthBase ^ t) t := by
  have hr2 : 0 < r ^ 2 := by positivity
  let P : ℕ → Prop := fun t => 1 ≤ t ∧
    (4 * r ^ 2 ≤ 2 ^ t * ∑ i ∈ Finset.univ.filter (fun i => a i = (t : ℤ)), d i * (a i).natAbs ∨
     4 * r ^ 2 ≤ 2 ^ t * ∑ i ∈ Finset.univ.filter (fun i => (-a) i = (t : ℤ)), d i * ((-a) i).natAbs)
  have hB' : 8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < (-a) i), d i * ((-a) i).natAbs := by
    refine hB.trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => ?_))
    · simp
    · simp
  have hex : ∃ t, P t := by
    by_contra hcon
    push Not at hcon
    have hlow : ∀ s : ℕ, 1 ≤ s → 2 ^ s *
        ∑ i ∈ Finset.univ.filter (fun i => a i = (s : ℤ)), d i * (a i).natAbs < 4 * r ^ 2 := by
      intro s hs
      have := hcon s
      simp only [P, not_and_or, not_or, not_le] at this
      rcases this with h | h
      · omega
      · exact h.1
    set m := ∑ i, (a i).natAbs + 1 with hm
    have h1 := mass_above (d := d) (a := a) (M := 4 * r ^ 2) m
      fun s h _ => hlow s h
    have h2 : Finset.univ.filter (fun i => 0 < a i ∧ (m : ℤ) ≤ a i) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ h => ?_
      have := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    rw [h2, Finset.sum_empty] at h1
    omega
  classical
  have hspec := Nat.find_spec hex
  set t := Nat.find hex with ht
  have hmin : ∀ s, s < t → ¬ P s := fun s hs => Nat.find_min hex hs
  have hlowA : ∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s *
      ∑ i ∈ Finset.univ.filter (fun i => a i = (s : ℤ)), d i * (a i).natAbs < 4 * r ^ 2 := by
    intro s h1 h2
    by_contra h
    exact hmin s h2 ⟨h1, Or.inl (not_lt.1 h)⟩
  have hlowB : ∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s *
      ∑ i ∈ Finset.univ.filter (fun i => (-a) i = (s : ℤ)), d i * ((-a) i).natAbs < 4 * r ^ 2 := by
    intro s h1 h2
    by_contra h
    exact hmin s h2 ⟨h1, Or.inr (not_lt.1 h)⟩
  have hup : ∀ b : K → ℤ, 8 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < b i), d i * (b i).natAbs →
      (∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s *
        ∑ i ∈ Finset.univ.filter (fun i => b i = (s : ℤ)), d i * (b i).natAbs < 4 * r ^ 2) →
      4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => (t : ℤ) ≤ b i), d i * (b i).natAbs := by
    intro b hb hl
    have h1 := mass_above (d := d) (a := b) (M := 4 * r ^ 2) t hl
    have h2 : Finset.univ.filter (fun i => 0 < b i ∧ (t : ℤ) ≤ b i) =
        Finset.univ.filter (fun i => (t : ℤ) ≤ b i) :=
      Finset.filter_congr fun i _ => by have := hspec.1; omega
    rw [h2] at h1
    omega
  have hAt := hup a hA hlowA
  have hBt := hup (-a) hB' hlowB
  have hBt' : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => a i ≤ -(t : ℤ)), d i * (a i).natAbs := by
    refine hBt.trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => ?_))
    · simp only [Pi.neg_apply]; omega
    · simp
  have hAt' : 4 * r ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => (-a) i ≤ -(t : ℤ)),
      d i * ((-a) i).natAbs := by
    refine hAt.trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => ?_))
    · simp only [Pi.neg_apply]; omega
    · simp
  refine ⟨t, ?_⟩
  rcases hspec.2 with h | h
  · exact cheap_of_level hr1 hd hdr hfib hspec.1 h hAt hBt'
  · obtain ⟨z, h1, h2, h3, h4, h5⟩ := cheap_of_level hr1 hd hdr hfib hspec.1 h hBt hAt'
    refine ⟨-z, by simpa using h1.neg, by simpa using h2, by simpa using h3, fun i hi => ?_, ?_⟩
    · simpa using h4 i (by simpa using hi)
    · simpa using h5

end SquareRootThresholdMassActionAccuracyShared
