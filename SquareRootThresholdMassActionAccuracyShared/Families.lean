/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootThresholdMassActionAccuracyShared.Lower
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The two extremal families

For `r ≥ 2` the family has `n` copies of valency `n`, `n` copies of valency `n + 1` and `N` copies of
valency one. Almost all weight of the event with total `n ^ 2 + N` sits on one outcome, although the
mass-action rule puts almost no hub on the first type. For `r = 1` one copy is half full and all others are
almost full. These are the constructions of Section 7 of the written proof. A small weight `ε` on every
intermediate occupancy keeps all binding coefficients positive.
-/

@[expose] public section

noncomputable section

namespace SquareRootThresholdMassActionAccuracyShared

open scoped BigOperators Topology
open Filter

/-- The law on `{0, …, d}` with weight `p` at `d`, weight `ε` at every value strictly between, and the rest
at zero. -/
def spike (d : ℕ) (p ε : ℝ) (l : ℕ) : ℝ :=
  if l = d then p else if l = 0 then 1 - p - ((d : ℝ) - 1) * ε else ε

theorem sum_spike {d : ℕ} (hd : 1 ≤ d) (p ε : ℝ) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.range (d + 1), spike d p ε l * f l =
      p * f d + (1 - p - ((d : ℝ) - 1) * ε) * f 0 + ε * ∑ l ∈ Finset.Ico 1 d, f l := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h : ∑ l ∈ Finset.Ico (0 + 1) d, spike d p ε l * f l = ε * ∑ l ∈ Finset.Ico 1 d, f l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_Ico.1 hl
    rw [spike, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h, spike, spike, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
  ring

theorem spike_pos {d : ℕ} {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (h : p + ((d : ℝ) - 1) * ε < 1) (l : ℕ) :
    0 < spike d p ε l := by
  unfold spike
  split_ifs
  · exact hp
  · linarith
  · exact hε

/-- The number of types: `m`, and one more when there are `N ≥ 1` copies of the additional type. -/
def padded (N m : ℕ) : ℕ := if N = 0 then m else m + 1

theorem sum_padded {α : Type*} [AddCommMonoid α] (N m : ℕ) (F : ℕ → α) :
    ∑ j : Fin (padded N m), F j = ∑ j ∈ Finset.range m, F j + if N = 0 then 0 else F m := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold padded
  split_ifs
  · rw [add_zero]
  · rw [Finset.sum_range_succ]

theorem prod_padded (N m : ℕ) (F : ℕ → ℝ) :
    ∏ j : Fin (padded N m), F j = (∏ j ∈ Finset.range m, F j) * if N = 0 then 1 else F m := by
  rw [Fin.prod_univ_eq_prod_range]
  unfold padded
  split_ifs
  · rw [mul_one]
  · rw [Finset.prod_range_succ]

/-- The system with `c` copies of each type `j < m`, whose law is `spike (d j) (p j) ε`, and `N` unit
copies that are empty with probability `ε`. -/
def spikes {r : ℕ} (hr : 1 ≤ r) (N m c : ℕ) (d : ℕ → ℕ) (p : ℕ → ℝ) (ε x : ℝ) (hm : 1 ≤ m) (hc : 1 ≤ c)
    (hd : ∀ j, 1 ≤ d j) (hdr : ∀ j < m, d j ≤ r) (hp : ∀ j, 0 < p j) (hε : 0 < ε) (hε1 : ε < 1)
    (hpε : ∀ j < m, p j + ((d j : ℝ) - 1) * ε < 1) (hx : 0 < x) : LawData r where
  types := padded N m
  copies j := if (j : ℕ) < m then c else N
  deg j := if (j : ℕ) < m then d j else 1
  law j := if (j : ℕ) < m then spike (d j) (p j) ε else spike 1 (1 - ε) ε
  free := x
  one_le_types := by unfold padded; split_ifs <;> omega
  one_le_copies j := by
    have := j.2
    unfold padded at this
    split_ifs at this ⊢ <;> omega
  one_le_deg j := by
    split_ifs
    · exact hd _
    · exact le_rfl
  deg_le j := by
    split_ifs with h
    · exact hdr _ h
    · exact hr
  law_pos j l _ := by
    split_ifs with h
    · exact spike_pos (hp _) hε (hpε _ h) l
    · exact spike_pos (by linarith) hε (by push_cast; linarith) l
  law_sum j := by
    split_ifs with h
    · have := sum_spike (hd j) (p j) ε fun _ => 1
      simp only [mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      rw [this, Nat.cast_sub (hd j)]
      push_cast
      ring
    · have := sum_spike le_rfl (1 - ε) ε fun _ => 1
      simp only [mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      rw [this]
      push_cast
      ring
  free_pos := hx

/-- The sum of the numbers strictly between zero and `d`. -/
def between (d : ℕ) : ℝ := ∑ l ∈ Finset.Ico 1 d, (l : ℝ)

/-- The comparison with one outcome, for the family `spikes`. The value of a copy of type `j < m` in the
outcome is `d j` or zero, as `full j` says. -/
theorem spikes_ge {r : ℕ} (hr : 1 ≤ r) (N m c : ℕ) (d : ℕ → ℕ) (p : ℕ → ℝ) (ε x : ℝ) (hm : 1 ≤ m)
    (hc : 1 ≤ c) (hd : ∀ j, 1 ≤ d j) (hdr : ∀ j < m, d j ≤ r) (hp : ∀ j, 0 < p j) (hε : 0 < ε)
    (hε1 : ε < 1) (hpε : ∀ j < m, p j + ((d j : ℝ) - 1) * ε < 1) (hx : 0 < x) (hx1 : x ≤ 1) {M : ℕ}
    (hM : 1 ≤ M) (full : ℕ → Prop) [DecidablePred full] (h0 : full 0)
    (hbal : x + ∑ j ∈ Finset.range m, c * (d j * p j + ε * between (d j)) + N * (1 - ε) = M)
    (hvM : ∑ j ∈ Finset.range m, c * (if full j then d j else 0) + N = M)
    (huniq : ∀ S : ℕ → ℕ, (∀ j < m, d j ∣ S j) → ∑ j ∈ Finset.range m, S j + N = M →
      ∀ j < m, S j = c * if full j then d j else 0)
    {G : ℝ} (hG : G = (∏ j ∈ Finset.range m,
      (if full j then p j else 1 - p j - ((d j : ℝ) - 1) * ε) ^ c) * (1 - ε) ^ N) :
    c * d 0 * (G / (G + x * (1 - G) +
        (∑ j ∈ Finset.range m, c * (((d j : ℝ) - 1) * ε) + N * ε))) -
      c * (d 0 * p 0 + ε * between (d 0)) ≤ worstMisplaced M r := by
  classical
  set D := spikes hr N m c d p ε x hm hc hd hdr hp hε hε1 hpε hx with hD
  have hcop : ∀ j : Fin D.types, D.copies j = if (j : ℕ) < m then c else N := fun _ => rfl
  have hdeg : ∀ j : Fin D.types, D.deg j = if (j : ℕ) < m then d j else 1 := fun _ => rfl
  have hlaw : ∀ j : Fin D.types, D.law j =
      if (j : ℕ) < m then spike (d j) (p j) ε else spike 1 (1 - ε) ε := fun _ => rfl
  have hty : 0 < D.types := D.one_le_types
  -- the sum over all types of a function of the index
  have hsumR : ∀ f : ℕ → ℝ, ∑ j : Fin D.types, (D.copies j : ℝ) * f j =
      ∑ j ∈ Finset.range m, c * f j + N * f m := by
    intro f
    have h1 := sum_padded N m fun j => (((if j < m then c else N : ℕ)) : ℝ) * f j
    refine h1.trans ?_
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    · split_ifs with h h'
      · rw [h, Nat.cast_zero, zero_mul]
      · omega
      · rfl
  have hmean : ∀ j : Fin D.types, D.mean j =
      if (j : ℕ) < m then d j * p j + ε * between (d j) else 1 - ε := by
    intro j
    rw [LawData.mean, hdeg, hlaw]
    split_ifs with h
    · rw [sum_spike (hd j) (p j) ε fun l => (l : ℝ), between, Nat.cast_zero]
      ring
    · rw [sum_spike le_rfl (1 - ε) ε fun l => (l : ℝ)]
      simp
  have hbal' : D.free + ∑ j, D.copies j * D.mean j = M := by
    have e1 : ∑ j, (D.copies j : ℝ) * D.mean j = ∑ j : Fin D.types, (D.copies j : ℝ) *
        (if (j : ℕ) < m then d j * p j + ε * between (d j) else 1 - ε) :=
      Finset.sum_congr rfl fun j _ => by rw [hmean j]
    have e2 : ∑ j ∈ Finset.range m, (c : ℝ) *
        (if j < m then d j * p j + ε * between (d j) else 1 - ε) =
        ∑ j ∈ Finset.range m, c * (d j * p j + ε * between (d j)) :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    rw [e1, hsumR fun j => if j < m then d j * p j + ε * between (d j) else 1 - ε,
      ite_eq_right (lt_irrefl m), e2, ← hbal, add_assoc]
    rfl
  let w : ℕ → ℕ := fun j => if j < m then (if full j then d j else 0) else 1
  have hwm : ∀ j < m, w j = if full j then d j else 0 := fun j hj => ite_eq_left hj
  have hwm' : ∀ j, ¬ j < m → w j = 1 := fun j hj => ite_eq_right hj
  let core : Fin D.types → ℕ → Prop := fun j l => if (j : ℕ) < m then (l = 0 ∨ l = d j) else l = 1
  have key := D.worst_ge hM hbal' hx1 (fun j => w j) (fun j => ?_) ?_ core ?_
    (fun j => if (j : ℕ) < m then ((d j : ℝ) - 1) * ε else ε) (fun j => ?_) ⟨0, hty⟩ (G := G) ?_
  · -- the bound itself
    have e1 : D.copies ⟨0, hty⟩ = c := by rw [hcop]; exact ite_eq_left (show 0 < m by omega)
    have e2 : w 0 = d 0 := by rw [hwm 0 (by omega), ite_eq_left h0]
    have e3 : D.mean ⟨0, hty⟩ = d 0 * p 0 + ε * between (d 0) := by
      rw [hmean]; exact ite_eq_left (show 0 < m by omega)
    have e4 := hsumR fun j => if j < m then ((d j : ℝ) - 1) * ε else ε
    have e5 : ∑ j ∈ Finset.range m, (c : ℝ) * (if j < m then ((d j : ℝ) - 1) * ε else ε) =
        ∑ j ∈ Finset.range m, c * (((d j : ℝ) - 1) * ε) :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    rw [ite_eq_right (lt_irrefl m), e5] at e4
    rw [e1, e3, e4] at key
    simp only [e2] at key
    exact key
  · rw [hdeg]
    dsimp only [w]
    split_ifs <;> omega
  · have h1 := sum_padded N m fun j => (if j < m then c else N) * w j
    refine h1.trans ?_
    rw [← hvM]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.1 hj), hwm j (Finset.mem_range.1 hj)]
    · rw [hwm' m (lt_irrefl m), ite_eq_right (lt_irrefl m), mul_one]
      split_ifs with h <;> omega
  · -- the outcome is the only one without a rare value
    intro y hy hyM
    let F : ℕ → ℕ := fun j => if h : j < D.types then ∑ t : Fin (D.copies ⟨j, h⟩), y ⟨⟨j, h⟩, t⟩ else 0
    have hF : ∀ j : Fin D.types, F j = ∑ t : Fin (D.copies j), y ⟨j, t⟩ := fun j => dite_eq_left j.2
    have hmt : m ≤ D.types := by change m ≤ padded N m; unfold padded; split_ifs <;> omega
    have hsum : ∑ j ∈ Finset.range m, F j + N = M := by
      have h1 := sum_padded N m F
      have h2 : ∑ j : Fin D.types, F j = M := by
        rw [← hyM, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun j _ => hF j
      rw [← h2]
      refine Eq.trans ?_ h1.symm
      congr 1
      split_ifs with h
      · exact h
      · have hlt : m < D.types := by change m < padded N m; unfold padded; rw [ite_eq_right h]; omega
        have h3 : ∀ t : Fin (D.copies ⟨m, hlt⟩), y ⟨⟨m, hlt⟩, t⟩ = 1 := fun t => by
          have := hy ⟨⟨m, hlt⟩, t⟩
          simpa [core] using this
        refine Eq.trans ?_ (hF ⟨m, hlt⟩).symm
        rw [Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          hcop]
        simp
    have hval : ∀ (j : Fin D.types), (j : ℕ) < m → ∀ t, y ⟨j, t⟩ = 0 ∨ y ⟨j, t⟩ = d j := by
      intro j hj t
      have := hy ⟨j, t⟩
      simpa only [core, ite_eq_left hj] using this
    have hS := huniq F (fun j hj => by
      have hlt := hj.trans_le hmt
      rw [show F j = _ from hF ⟨j, hlt⟩]
      refine Finset.dvd_sum fun t _ => ?_
      rcases hval ⟨j, hlt⟩ hj t with h | h <;> rw [h]
      exact dvd_zero _) hsum
    rintro ⟨j, t⟩
    by_cases hj : (j : ℕ) < m
    · have h1 := hS j hj
      rw [hF j] at h1
      change y ⟨j, t⟩ = w j
      rw [hwm j hj]
      have hcj : D.copies j = c := by rw [hcop, ite_eq_left hj]
      have h2 : ∀ t ∈ (Finset.univ : Finset (Fin (D.copies j))), y ⟨j, t⟩ ≤ d j := fun t _ => by
        rcases hval j hj t with h | h <;> omega
      split_ifs at h1 ⊢ with hf
      · refine (Finset.sum_eq_sum_iff_of_le h2).1 ?_ t (Finset.mem_univ t)
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcj, smul_eq_mul]
      · rw [mul_zero] at h1
        exact Finset.sum_eq_zero_iff.1 h1 t (Finset.mem_univ t)
    · change y ⟨j, t⟩ = w j
      rw [hwm' _ hj]
      have := hy ⟨j, t⟩
      simpa only [core, ite_eq_right hj] using this
  · -- rare values
    have hmul : ∀ l, (if core j l then 0 else D.law j l) = D.law j l * if core j l then 0 else 1 := by
      intro l; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l _ => hmul l, hdeg, hlaw]
    dsimp only [core]
    split_ifs with h
    · rw [sum_spike (hd j) (p j) ε fun l => if l = 0 ∨ l = d j then 0 else 1]
      rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)]
      have : ∑ l ∈ Finset.Ico 1 (d j), (if l = 0 ∨ l = d j then (0 : ℝ) else 1) = (d j : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun l hl => ite_eq_right (by have := Finset.mem_Ico.1 hl; omega)]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (hd j), Nat.cast_one]
      rw [this]
      exact le_of_eq (by ring)
    · rw [sum_spike le_rfl (1 - ε) ε fun l => if l = 1 then 0 else 1]
      simp
  · -- the probability of the outcome
    rw [hG]
    have h1 := prod_padded N m fun j =>
      (if j < m then spike (d j) (p j) ε else spike 1 (1 - ε) ε) (w j) ^ (if j < m then c else N)
    refine Eq.trans ?_ h1.symm
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [ite_eq_left hj', ite_eq_left hj', hwm j hj']
      congr 1
      have := hd j
      split_ifs with hf
      · rw [spike, ite_eq_left rfl]
      · rw [spike, ite_eq_right (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (lt_irrefl m), ite_eq_right (lt_irrefl m), hwm' m (lt_irrefl m), spike,
        ite_eq_left rfl]
      split_ifs with h
      · rw [h, pow_zero]
      · rfl

/-! ## Valency one -/

/-- One half-full unit copy among almost full unit copies. -/
theorem worst_ge_sixth {M : ℕ} (hM : 1 ≤ M) {r : ℕ} (hr : 1 ≤ r) : (1 / 6 : ℝ) ≤ worstMisplaced M r := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  let G : ℝ → ℝ := fun ε => 1 / 2 * (1 - ε) ^ N
  let L : ℝ → ℝ := fun ε => G ε / (G ε + (1 / 2 + N * ε) * (1 - G ε) + N * ε) - 1 / 2
  have hG : Continuous G := by fun_prop
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have h : ContinuousAt L 0 := by
      refine ContinuousAt.sub (ContinuousAt.div hG.continuousAt (by fun_prop) ?_) continuousAt_const
      simp only [G]; norm_num
    have h0 : L 0 = 1 / 6 := by simp only [L, G]; norm_num
    rw [← h0]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hL ?_
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, N * ε < 1 / 2 := by
    have h : Tendsto (fun ε : ℝ => N * ε) (𝓝[>] 0) (𝓝 (N * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [hsmall, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with ε h1 h2 h3
  have h2' : 0 < ε := h2
  have hN : (0 : ℝ) ≤ N * ε := by positivity
  have key := spikes_ge hr N 1 1 (fun _ => 1) (fun _ => 1 / 2) ε (1 / 2 + N * ε) le_rfl le_rfl
    (fun _ => le_rfl) (fun _ _ => hr) (fun _ => by norm_num) h2' h3 (fun _ _ => by norm_num)
    (by linarith) (by linarith) (M := N + 1) (by omega) (fun _ => True) trivial
    (by simp [between]; ring) (by simp; ring)
    (fun S _ hS j hj => by
      obtain rfl : j = 0 := by omega
      simp at hS ⊢; omega) (G := G ε) (by simp [G])
  refine le_trans (le_of_eq ?_) key
  simp [L, between]

/-! ## Valency at least two -/

/-- The reduction modulo `n` in Section 7 of the written proof. -/
theorem square_split {n a b : ℕ} (hn : 1 ≤ n) (ha : n ∣ a) (hb : n + 1 ∣ b) (h : a + b = n * n) :
    a = n * n ∧ b = 0 := by
  obtain ⟨u, rfl⟩ := hb
  have h1 : n ∣ (n + 1) * u := (Nat.dvd_add_right ha).1 (h ▸ dvd_mul_right n n)
  have h2 : n ∣ u := by
    have : (n + 1) * u = n * u + u := by ring
    rw [this] at h1
    exact (Nat.dvd_add_right (dvd_mul_right n u)).1 h1
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp at h ⊢; exact h
  · have h3 := Nat.le_of_dvd hu h2
    have h4 : (n + 1) * n ≤ (n + 1) * u := Nat.mul_le_mul_left _ h3
    nlinarith

/-- The family with `n` copies of valency `n`, `n` copies of valency `n + 1` and `N` copies of valency one,
for one value `p` of the probability that a copy of the first type is full at the mass-action free count. -/
theorem worst_ge_of_prob {n N r : ℕ} (hn : 1 ≤ n) (hr : n + 1 ≤ r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (n : ℝ) * n - n * (n * p) ≤ worstMisplaced (n * n + N) r := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let κ : ℝ := 1 + n * between n + n * between (n + 1) - N
  let q : ℝ → ℝ := fun ε => (n * n * (1 - p) - ε * κ) / (n * (n + 1))
  let G : ℝ → ℝ := fun ε => p ^ n * (1 - q ε - n * ε) ^ n * (1 - ε) ^ N
  let L : ℝ → ℝ := fun ε => n * n * (G ε / (G ε + ε * (1 - G ε) +
    (n * (((n : ℝ) - 1) * ε) + n * (n * ε) + N * ε))) - n * (n * p + ε * between n)
  have hq : Continuous q := by fun_prop
  have hG : Continuous G := by fun_prop
  have hq0 : q 0 = n * (1 - p) / (n + 1) := by simp only [q]; field_simp; ring
  have hq0pos : 0 < q 0 := by rw [hq0]; have : 0 < 1 - p := by linarith
                              positivity
  have hq0lt : q 0 < 1 := by
    rw [hq0, div_lt_one (by positivity)]
    nlinarith
  have hG0 : 0 < G 0 := by
    simp only [G, mul_zero, sub_zero, one_pow, mul_one]
    exact mul_pos (pow_pos hp0 n) (pow_pos (by linarith) n)
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (n * n - n * (n * p))) := by
    have h : ContinuousAt L 0 := by
      refine ContinuousAt.sub (continuousAt_const.mul
        (ContinuousAt.div hG.continuousAt (by fun_prop) ?_)) (by fun_prop)
      simpa using hG0.ne'
    have h0 : L 0 = n * n - n * (n * p) := by
      simp only [L, zero_mul, mul_zero, add_zero, div_self hG0.ne', mul_one]
    rw [← h0]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hL ?_
  have lim : ∀ f : ℝ → ℝ, Continuous f → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun f hf =>
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, (lim q hq).eventually_const_lt hq0pos,
    (lim (fun ε => q ε + n * ε) (by fun_prop)).eventually_lt_const (u := 1) (by simpa using hq0lt),
    (lim (fun ε => p + ((n : ℝ) - 1) * ε) (by fun_prop)).eventually_lt_const (u := 1) (by simpa using hp1),
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with ε h1 h2 h3 h4 h5
  have h1' : 0 < ε := h1
  have hbalq : n * ((n + 1) * q ε) = n * n * (1 - p) - ε * κ := by simp only [q]; field_simp
  have key := spikes_ge (by omega : 1 ≤ r) N 2 n (fun j => if j = 0 then n else n + 1)
    (fun j => if j = 0 then p else q ε) ε ε (by omega) hn (fun j => by split_ifs <;> omega)
    (fun j _ => by split_ifs <;> omega) (fun j => by split_ifs <;> assumption) h1' h5
    (fun j _ => by
      split_ifs
      · exact h4
      · push_cast; linarith) h1' h5.le
    (M := n * n + N) (by nlinarith) (fun j => j = 0) rfl
    (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ite_true, one_ne_zero, ite_false]
      push_cast
      simp only [κ] at hbalq
      linarith)
    (by simp)
    (fun S hS hsum j hj => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
      have ha := hS 0 (by omega)
      have hb := hS 1 (by omega)
      simp only [ite_true, one_ne_zero, ite_false] at ha hb
      obtain ⟨e1, e2⟩ := square_split hn ha hb (by omega)
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simpa using e1
      · simpa using e2)
    (G := G ε)
    (by simp [G, Finset.prod_range_succ])
  refine le_trans (le_of_eq ?_) key
  simp [L, Finset.sum_range_succ]

/-- The limit `p → 0` in `worst_ge_of_prob`. -/
theorem worst_ge_square {n M r : ℕ} (hn : 1 ≤ n) (hr : n + 1 ≤ r) (hM : n * n ≤ M) :
    (n : ℝ) ^ 2 ≤ worstMisplaced M r := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hM
  have h : Tendsto (fun p : ℝ => (n : ℝ) * n - n * (n * p)) (𝓝[>] 0) (𝓝 (n * n - n * (n * 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : (n : ℝ) * n - n * (n * 0) ≤ worstMisplaced (n * n + N) r := by
    refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with p h1 h2
    exact worst_ge_of_prob hn hr h1 h2
  calc (n : ℝ) ^ 2 = (n : ℝ) * n - n * (n * 0) := by ring
    _ ≤ _ := h2

end SquareRootThresholdMassActionAccuracyShared

end
