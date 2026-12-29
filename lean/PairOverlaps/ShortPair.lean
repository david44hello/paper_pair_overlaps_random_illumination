-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.Steps
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Finset Filter
open scoped Pointwise ENNReal BigOperators Classical Topology

@[expose] public section

namespace PairOverlaps.ShortPair

open PairOverlaps.Steps

noncomputable section

private def bit (p : Prop) : ℝ := if p then 1 else 0

private lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

private lemma bit_le_one (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> norm_num

private lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simpa [bit, hp] using bit_nonneg q

private lemma sum_bit {α : Type*} (A : Finset α) (p : α → Prop) :
    (∑ x ∈ A, bit (p x)) = ((A.filter p).card : ℝ) := by
  simp [bit, ← Finset.sum_filter]

private lemma sum_bit_unique {α : Type*} (A : Finset α) (p : α → Prop)
    (hu : ∀ x ∈ A, ∀ y ∈ A, p x → p y → x = y) :
    (∑ x ∈ A, bit (p x)) = bit (∃ x ∈ A, p x) := by
  by_cases h : ∃ x ∈ A, p x
  · obtain ⟨x, hx, hpx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [bit, hpx, show ∃ y ∈ A, p y from ⟨x, hx, hpx⟩]
    · intro y hy hyx
      have hn : ¬ p y := fun hpy => hyx (hu y hy x hx hpy hpx)
      simp [bit, hn]
  · have hn : ∀ x ∈ A, ¬ p x := by
      intro x hx hp
      exact h ⟨x, hx, hp⟩
    rw [Finset.sum_eq_zero (fun x hx => by simp [bit, hn x hx])]
    simp [bit, h]

private lemma sum_swap_three {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → β → β → ℝ) :
    (∑ x ∈ A, ∑ i ∈ B, ∑ j ∈ B, f x i j) =
      ∑ i ∈ B, ∑ j ∈ B, ∑ x ∈ A, f x i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma size_cases {n : ℕ} (h : Odd n ∨ 4 ≤ n) :
    n = 1 ∨ 3 ≤ n := by
  rcases h with ⟨k, hk⟩ | h
  · omega
  · omega

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private structure Setup (K W : Set E) (T : Finset E) : Prop where
  body : IsConvexBody K
  boundary : (T : Set E) ⊆ frontier K
  triple : NoLitTriple K (T : Set E)
  short : AtMostOneShortPair K (T : Set E)
  inside : W ⊆ interior K
  size : 3 ≤ T.card

private def active (W : Set E) (T : Finset E) (t i : E) : Prop :=
  ∃ j ∈ T, hasArrow W t i j

private def proper (W : Set E) (t i j : E) : Prop :=
  hasArrow W t i j ∧ ¬ hasArrow W t j i

private def missing (W : Set E) (T : Finset E) (t : E) : Finset E :=
  T.filter fun i => ¬ active W T t i

private lemma missing_card (W : Set E) (T : Finset E) (t : E) :
    ((missing W T t).card : ℝ) = ∑ i ∈ T, bit (¬ active W T t i) := by
  symm
  refine (sum_bit T (fun i => ¬ active W T t i)).trans ?_
  apply congrArg (fun A : Finset E => (A.card : ℝ))
  ext i
  simp only [missing, Finset.mem_filter]

private def degree (W : Set E) (T : Finset E) (t : E) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, bit (hasArrow W t i j)

private def properCount (W : Set E) (T : Finset E) (t : E) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, bit (proper W t j i)

private def flow (K W : Set E) (t i j k : E) : Prop :=
  t ∈ W ∧ hasArrow W t i j ∧ k ≠ j ∧
    (hasArrow W t k i ∨ (hasArrow W t j i ∧ hasLight K t k i))

private def sent (K W : Set E) (T : Finset E) (t i j : E) : ℝ :=
  ∑ k ∈ T, bit (flow K W t i j k)

private def received (K W : Set E) (T : Finset E) (t i j : E) : ℝ :=
  sent K W T (t + i - j) i j

private def net (K W : Set E) (T : Finset E) (t : E) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, (received K W T t i j - sent K W T t i j)

private def charge (K W : Set E) (T : Finset E) (t i j : E) : ℝ :=
  bit (proper W t j i) * (received K W T t i j - bit (active W T t i))

private def surplus (K W : Set E) (T : Finset E) (t : E) : ℝ :=
  ((T.card : ℝ) - 2) * ((T.card : ℝ) - 1 - degree W T t) -
    net K W T t

variable {K W : Set E} {T : Finset E} {t i j k : E}

private lemma Setup.mem_body (h : Setup K W T) (hi : i ∈ T) : i ∈ K :=
  h.body.frontier_subset (h.boundary hi)

private lemma Setup.ne_point (h : Setup K W T) (ht : t ∈ W) (hi : i ∈ T) :
    i ≠ t := by
  intro he
  have hf := h.boundary hi
  rw [h.body.frontier_eq_sdiff] at hf
  exact hf.2 (he.symm ▸ h.inside ht)

private lemma Setup.self_light (h : Setup K W T) (ht : t ∈ W) (hi : i ∈ T) :
    Illuminates K (t - i) i :=
  illuminates_sub_of_mem_interior (h.ne_point ht hi) (h.inside ht)

private lemma Setup.arrow_light (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (ha : hasArrow W t i j) :
    hasLight K t i j := by
  refine ⟨ha.1, sub_ne_zero.mpr (h.ne_point ht hi).symm, 1, one_pos, ?_⟩
  rw [one_smul, show j + (t - i) = t + j - i by abel]
  exact h.inside ha.2

private lemma Setup.light_unique (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (hj' : hasLight K t i j) (hk' : hasLight K t i k) : j = k := by
  rcases h.triple (t - i) i hi j hj k hk (h.self_light ht hi) hj'.2 hk'.2 with
    he | he | he
  · exact False.elim (hj'.1 he)
  · exact False.elim (hk'.1 he)
  · exact he

private lemma Setup.arrow_unique (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (hj' : hasArrow W t i j) (hk' : hasArrow W t i k) : j = k :=
  h.light_unique ht hi hj hk (h.arrow_light ht hi hj') (h.arrow_light ht hi hk')

private lemma Setup.row_sum (h : Setup K W T) (ht : t ∈ W) (hi : i ∈ T) :
    (∑ j ∈ T, bit (hasArrow W t i j)) = bit (active W T t i) := by
  exact sum_bit_unique T (hasArrow W t i)
    (fun _ hj _ hk hj' hk' => h.arrow_unique ht hi hj hk hj' hk')

private lemma Setup.degree_missing (h : Setup K W T) (ht : t ∈ W) :
    degree W T t + ((missing W T t).card : ℝ) = (T.card : ℝ) := by
  unfold degree
  rw [missing_card, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ T, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [h.row_sum ht hi]
      by_cases ha : active W T t i <;> simp [bit, ha]
    _ = _ := by simp

private lemma Setup.recip_short (h : Setup K W T)
    (ha : hasArrow W t i j) (hb : hasArrow W t j i) :
    IsShortPair K i j := by
  refine ⟨ha.1, ?_⟩
  refine ⟨t + i - j, h.inside hb.2, t + j - i, h.inside ha.2, ?_⟩
  rw [two_smul]
  abel

private lemma Setup.recip_bound (h : Setup K W T) (ht : t ∈ W) :
    (∑ i ∈ T, ∑ j ∈ T, bit (hasArrow W t i j ∧ hasArrow W t j i)) ≤ 2 := by
  by_cases hex : ∃ x ∈ T, ∃ y ∈ T, hasArrow W t x y ∧ hasArrow W t y x
  · obtain ⟨x, hx, y, hy, hxy, hyx⟩ := hex
    have hs := h.recip_short hxy hyx
    calc
      _ ≤ ∑ i ∈ T, (bit (i = x) + bit (i = y)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        by_cases he : i = x ∨ i = y
        · have hle :
              (∑ j ∈ T, bit (hasArrow W t i j ∧ hasArrow W t j i)) ≤ 1 := by
            calc
              _ ≤ ∑ j ∈ T, bit (hasArrow W t i j) :=
                Finset.sum_le_sum fun _ _ => bit_mono And.left
              _ = _ := h.row_sum ht hi
              _ ≤ _ := bit_le_one _
          rcases he with he | he
          · rw [show bit (i = x) = 1 by simp [bit, he]]
            linarith [bit_nonneg (i = y)]
          · rw [show bit (i = y) = 1 by simp [bit, he]]
            linarith [bit_nonneg (i = x)]
        · have hz : ∀ j ∈ T, ¬ (hasArrow W t i j ∧ hasArrow W t j i) := by
            intro j hj ha
            have hp := h.short i hi j hj x hx y hy (h.recip_short ha.1 ha.2) hs
            have hm : i ∈ ({x, y} : Set E) := by
              rw [← hp]
              simp
            exact he (by simpa using hm)
          rw [Finset.sum_eq_zero (fun j hj => by simp [bit, hz j hj])]
          exact add_nonneg (bit_nonneg _) (bit_nonneg _)
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp [bit, hx, hy]
        <;> norm_num
  · have hz : ∀ i ∈ T, ∀ j ∈ T, ¬ (hasArrow W t i j ∧ hasArrow W t j i) := by
      intro i hi j hj ha
      exact hex ⟨i, hi, j, hj, ha⟩
    rw [Finset.sum_eq_zero (fun i hi =>
      Finset.sum_eq_zero (fun j hj => by simp [bit, hz i hi j hj]))]
    norm_num

private lemma Setup.proper_bounds (h : Setup K W T) (ht : t ∈ W) :
    degree W T t - 2 ≤ properCount W T t ∧
      properCount W T t ≤ degree W T t := by
  let q := ∑ i ∈ T, ∑ j ∈ T, bit (hasArrow W t i j ∧ hasArrow W t j i)
  have hq : q ≤ 2 := h.recip_bound ht
  have hq0 : 0 ≤ q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => bit_nonneg _
  have he : properCount W T t + q = degree W T t := by
    unfold properCount
    rw [Finset.sum_comm]
    dsimp [q, degree]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    by_cases ha : hasArrow W t i j <;>
      by_cases hb : hasArrow W t j i <;> simp [bit, proper, ha, hb]
  constructor <;> linarith

private lemma Setup.count_bound (h : Setup K W T) (ht : t ∈ W) :
    properCount W T t * (((missing W T t).card : ℝ) - 1) ≤
      ((T.card : ℝ) - 2) * (((missing W T t).card : ℝ) - 1) := by
  obtain ⟨hl, hu⟩ := h.proper_bounds ht
  have hd := h.degree_missing ht
  by_cases h0 : (missing W T t).card = 0
  · rw [h0] at hd ⊢
    push_cast at hd ⊢
    linarith
  by_cases h1 : (missing W T t).card = 1
  · simp [h1]
  have hr : (2 : ℝ) ≤ ((missing W T t).card : ℝ) := by
    exact_mod_cast (show 2 ≤ (missing W T t).card by omega)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

private lemma shifted_light (hK : IsConvexBody K)
    {u i j : E} (hj : j ∈ K) (hu : Illuminates K u i)
    (hne : u + (j - i) ≠ 0) :
    Illuminates K (u + (j - i)) i := by
  obtain ⟨_, a, ha, hai⟩ := hu
  have hp : 0 < a + 1 := by linarith
  have hne' : a + 1 ≠ 0 := ne_of_gt hp
  have hs : j + (1 : ℝ) • ((i + a • u) - j) ∈ interior K := by
    simpa only [one_smul, add_sub_cancel] using hai
  have hb : 0 < 1 / (a + 1) := by positivity
  have hb' : 1 / (a + 1) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hm := Illuminates.mono hK.convex hj one_pos hs hb hb'
  refine ⟨hne, a / (a + 1), by positivity, ?_⟩
  have he :
      i + (a / (a + 1)) • (u + (j - i)) =
      j + (1 / (a + 1)) • ((i + a • u) - j) := by
    apply (smul_right_injective E hne')
    change (a + 1) • (i + (a / (a + 1)) • (u + (j - i))) =
      (a + 1) • (j + (1 / (a + 1)) • ((i + a • u) - j))
    rw [smul_add (a + 1) i, smul_smul, mul_div_cancel₀ _ hne',
      smul_add (a + 1) j, smul_smul, mul_div_cancel₀ _ hne']
    module
  rw [he]
  exact hm

private lemma flow_reverse (hf : flow K W (t + i - j) i j k) :
    hasArrow W t j i := by
  exact ⟨hf.2.1.1.symm, hf.1⟩

private lemma Setup.receipt_light (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (hf : flow K W (t + i - j) i j k) :
    hasLight K t k i ∧ ¬ active W T t k := by
  let s := t + i - j
  have hs : s ∈ W := hf.1
  have hki : hasLight K s k i := by
    rcases hf.2.2.2 with ha | ha
    · exact h.arrow_light hs hk ha
    · exact ha.2
  have he : (s - k) + (j - i) = t - k := by
    dsimp [s]
    abel
  have hn : (s - k) + (j - i) ≠ 0 := by
    rw [he]
    exact sub_ne_zero.mpr (h.ne_point ht hk).symm
  have hl := shifted_light h.body (h.mem_body hj) hki.2 hn
  rw [he] at hl
  have hli : hasLight K t k i := ⟨hki.1, hl⟩
  refine ⟨hli, ?_⟩
  rintro ⟨v, hv, hav⟩
  have hei := h.light_unique ht hk hi hv hli (h.arrow_light ht hk hav)
  subst v
  have hkj : hasArrow W s k j := by
    refine ⟨hf.2.2.1, ?_⟩
    rw [show s + j - k = t + i - k by dsimp [s]; abel]
    exact hav.2
  exact hf.2.1.1 (h.light_unique hs hk hi hj hki (h.arrow_light hs hk hkj))

private lemma sent_nonneg (K W : Set E) (T : Finset E) (t i j : E) :
    0 ≤ sent K W T t i j :=
  Finset.sum_nonneg fun _ _ => bit_nonneg _

private lemma received_eq_zero (h : ¬ hasArrow W t j i) :
    received K W T t i j = 0 := by
  unfold received sent
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hn : ¬ flow K W (t + i - j) i j k := fun hf => h (flow_reverse hf)
  simp [bit, hn]

private lemma Setup.send_estimate (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) :
    received K W T t i j - sent K W T t i j ≤
      bit (proper W t j i) * received K W T t i j -
      bit (hasArrow W t i j) * (∑ k ∈ T, bit (proper W t k i)) := by
  by_cases ha : hasArrow W t i j
  · have hp : ¬ proper W t j i := fun hp => hp.2 ha
    simp only [bit, if_pos ha, if_neg hp, zero_mul, one_mul, zero_sub]
    have hh :
        received K W T t i j + (∑ k ∈ T, bit (proper W t k i)) ≤
          sent K W T t i j := by
      unfold received sent
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro k hk
      by_cases hf : flow K W (t + i - j) i j k
      · obtain ⟨hl, hn⟩ := h.receipt_light ht hi hj hk hf
        have hn' : ¬ proper W t k i := fun hp => hn ⟨i, hi, hp.1⟩
        have hf' : flow K W t i j k :=
          ⟨ht, ha, hf.2.2.1, Or.inr ⟨flow_reverse hf, hl⟩⟩
        simp [bit, hf, hf', hn']
      · have hm : proper W t k i → flow K W t i j k := by
          intro hp
          have hkj : k ≠ j := by
            intro he
            subst k
            exact hp.2 ha
          exact ⟨ht, ha, hkj, Or.inl hp.1⟩
        simp only [bit, if_neg hf, zero_add]
        exact bit_mono hm
    unfold bit at hh
    linarith
  · by_cases hb : hasArrow W t j i
    · have hp : proper W t j i := ⟨hb, ha⟩
      simp only [bit, if_neg ha, if_pos hp, one_mul, zero_mul, sub_zero]
      exact sub_le_self _ (sent_nonneg _ _ _ _ _ _)
    · have hp : ¬ proper W t j i := fun hp => hb hp.1
      rw [received_eq_zero hb]
      simp only [bit, if_neg ha, if_neg hp, zero_mul, sub_zero]
      exact sub_nonpos.mpr (sent_nonneg _ _ _ _ _ _)

private lemma Setup.net_le_charge (h : Setup K W T) (ht : t ∈ W) :
    net K W T t ≤ ∑ i ∈ T, ∑ j ∈ T, charge K W T t i j := by
  unfold net
  refine Finset.sum_le_sum ?_
  intro i hi
  calc
    _ ≤ ∑ j ∈ T, (bit (proper W t j i) * received K W T t i j -
        bit (hasArrow W t i j) * (∑ k ∈ T, bit (proper W t k i))) :=
      Finset.sum_le_sum fun _ hj => h.send_estimate ht hi hj
    _ = _ := by
      unfold charge
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h.row_sum ht hi]
      ring

private lemma Setup.received_bound (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) :
    received K W T t i j - bit (active W T t i) ≤
      ((missing W T t).card : ℝ) - 1 := by
  have hh :
      received K W T t i j + bit (¬ active W T t i) ≤
        ((missing W T t).card : ℝ) := by
    unfold received sent
    rw [missing_card]
    have he : bit (¬ active W T t i) =
        ∑ k ∈ T, if k = i then bit (¬ active W T t i) else 0 := by
      simp [hi]
    rw [he, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro k hk
    by_cases hki : k = i
    · subst k
      have hn : ¬ flow K W (t + i - j) i j i := by
        intro hf
        exact (h.receipt_light ht hi hj hi hf).1.1 rfl
      simp [bit, hn]
    · rw [if_neg hki, add_zero]
      exact bit_mono fun hf => (h.receipt_light ht hi hj hk hf).2
  by_cases ha : active W T t i
  · simp [bit, ha] at hh ⊢
    linarith
  · simp [bit, ha] at hh ⊢
    linarith

private lemma Setup.charge_bound (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) :
    charge K W T t i j ≤
      bit (proper W t j i) * (((missing W T t).card : ℝ) - 1) :=
  mul_le_mul_of_nonneg_left (h.received_bound ht hi hj) (bit_nonneg _)

private lemma Setup.net_bound (h : Setup K W T) (ht : t ∈ W) :
    net K W T t ≤
      ((T.card : ℝ) - 2) * (((missing W T t).card : ℝ) - 1) := by
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, charge K W T t i j := h.net_le_charge ht
    _ ≤ ∑ i ∈ T, ∑ j ∈ T,
        bit (proper W t j i) * (((missing W T t).card : ℝ) - 1) :=
      Finset.sum_le_sum fun _ hi =>
        Finset.sum_le_sum fun _ hj => h.charge_bound ht hi hj
    _ = properCount W T t * (((missing W T t).card : ℝ) - 1) := by
      simp only [properCount, Finset.sum_mul]
    _ ≤ _ := h.count_bound ht

private lemma Setup.surplus_nonneg (h : Setup K W T) (ht : t ∈ W) :
    0 ≤ surplus K W T t := by
  have hd := h.degree_missing ht
  have he : (T.card : ℝ) - 1 - degree W T t =
      ((missing W T t).card : ℝ) - 1 := by linarith
  unfold surplus
  rw [he]
  exact sub_nonneg.mpr (h.net_bound ht)

private lemma Setup.surplus_pos_of_charge (h : Setup K W T) (ht : t ∈ W)
    (hi : i ∈ T) (hj : j ∈ T) (hp : proper W t j i)
    (hs : received K W T t i j - bit (active W T t i) <
      ((missing W T t).card : ℝ) - 1) :
    0 < surplus K W T t := by
  have hlt : charge K W T t i j <
      bit (proper W t j i) * (((missing W T t).card : ℝ) - 1) := by
    unfold charge
    rw [show bit (proper W t j i) = 1 by simp [bit, hp], one_mul, one_mul]
    exact hs
  have hsum :
      (∑ a ∈ T, ∑ b ∈ T, charge K W T t a b) <
        ∑ a ∈ T, ∑ b ∈ T,
          bit (proper W t b a) * (((missing W T t).card : ℝ) - 1) := by
    refine Finset.sum_lt_sum
      (fun _ ha => Finset.sum_le_sum fun _ hb => h.charge_bound ht ha hb) ?_
    exact ⟨i, hi, Finset.sum_lt_sum
      (fun _ hb => h.charge_bound ht hi hb) ⟨j, hj, hlt⟩⟩
  have hn : net K W T t <
      properCount W T t * (((missing W T t).card : ℝ) - 1) := by
    simpa only [properCount, Finset.sum_mul] using
      lt_of_le_of_lt (h.net_le_charge ht) hsum
  have hd := h.degree_missing ht
  have he : (T.card : ℝ) - 1 - degree W T t =
      ((missing W T t).card : ℝ) - 1 := by linarith
  unfold surplus
  rw [he]
  exact sub_pos.mpr (lt_of_lt_of_le hn (h.count_bound ht))

private lemma Setup.surplus_pos_of_gap (h : Setup K W T) (ht : t ∈ W)
    {z x : E} (hz : z ∈ T) (hx : x ∈ T) (hxz : x ≠ z)
    (hgap : ∀ i ∈ T, ¬ hasLight K t z i)
    (hnoin : ∀ j ∈ T, ¬ hasArrow W t j z)
    (hmiss : ¬ active W T t x) :
    0 < surplus K W T t := by
  have hmz : ¬ active W T t z := by
    rintro ⟨v, hv, ha⟩
    exact hgap v hv (h.arrow_light ht hz ha)
  have hcard : 2 ≤ (missing W T t).card := by
    have hsub : ({x, z} : Finset E) ⊆ missing W T t := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hmiss⟩
      · exact Finset.mem_filter.mpr ⟨hz, hmz⟩
    simpa [hxz] using Finset.card_le_card hsub
  by_cases hex : ∃ i ∈ T, ∃ j ∈ T, proper W t j i
  · obtain ⟨i, hi, j, hj, hp⟩ := hex
    have hiz : i ≠ z := by
      intro he
      subst i
      exact hnoin j hj hp.1
    apply h.surplus_pos_of_charge ht hi hj hp
    have hh :
        received K W T t i j + bit (¬ active W T t i) + 1 ≤
          ((missing W T t).card : ℝ) := by
      unfold received sent
      rw [missing_card]
      have he : bit (¬ active W T t i) =
          ∑ k ∈ T, if k = i then bit (¬ active W T t i) else 0 := by
        simp [hi]
      have he' : (1 : ℝ) = ∑ k ∈ T, if k = z then (1 : ℝ) else 0 := by
        simp [hz]
      rw [he, he', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro k hk
      by_cases hki : k = i
      · subst k
        have hn : ¬ flow K W (t + i - j) i j i := by
          intro hf
          exact (h.receipt_light ht hi hj hi hf).1.1 rfl
        simp [bit, hn, hiz]
      by_cases hkz : k = z
      · subst k
        have hn : ¬ flow K W (t + i - j) i j z := by
          intro hf
          exact hgap i hi (h.receipt_light ht hi hj hz hf).1
        simp [bit, hn, hki, hmz]
      · rw [if_neg hki, if_neg hkz, add_zero, add_zero]
        exact bit_mono fun hf => (h.receipt_light ht hi hj hk hf).2
    by_cases ha : active W T t i <;> simp [bit, ha] at hh ⊢ <;> linarith
  · have hz' : ∀ i ∈ T, ∀ j ∈ T, ¬ proper W t j i := by
      intro a ha b hb hp
      exact hex ⟨a, ha, b, hb, hp⟩
    have hn : net K W T t ≤ 0 := by
      apply le_trans (h.net_le_charge ht)
      rw [Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero
        (fun b hb => by simp [charge, bit, hz' a ha b hb]))]
    have hd := h.degree_missing ht
    have hr : (2 : ℝ) ≤ ((missing W T t).card : ℝ) := by exact_mod_cast hcard
    have hsize : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h.size
    unfold surplus
    exact sub_pos.mpr (lt_of_le_of_lt hn (mul_pos (by linarith) (by linarith)))

private lemma Setup.surplus_pos_of_edge (h : Setup K W T) (ht : t ∈ W)
    {z x : E} (hz : z ∈ T) (hi : i ∈ T) (hx : x ∈ T) (hxi : x ≠ i)
    (ha : hasArrow W t z i) (hb : ¬ hasArrow W t i z)
    (hmiss : ¬ active W T t x)
    (hnoin : ∀ k ∈ T, ¬ hasArrow W (t + i - z) k i) :
    0 < surplus K W T t := by
  have hzero : received K W T t i z = 0 := by
    unfold received sent
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hn : ¬ flow K W (t + i - z) i z k := by
      intro hf
      rcases hf.2.2.2 with hki | hki
      · exact hnoin k hk hki
      · exact hnoin z hz hki.1
    simp [bit, hn]
  apply h.surplus_pos_of_charge ht hi hz ⟨ha, hb⟩
  rw [hzero]
  by_cases hac : active W T t i
  · have hc : 1 ≤ (missing W T t).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hmiss⟩⟩
    have hc' : (1 : ℝ) ≤ ((missing W T t).card : ℝ) := by exact_mod_cast hc
    rw [show bit (active W T t i) = 1 by simp [bit, hac]]
    linarith only [hc']
  · have hsub : ({x, i} : Finset E) ⊆ missing W T t := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hmiss⟩
      · exact Finset.mem_filter.mpr ⟨hi, hac⟩
    have hc : 2 ≤ (missing W T t).card := by
      simpa [hxi] using Finset.card_le_card hsub
    have hc' : (2 : ℝ) ≤ ((missing W T t).card : ℝ) := by exact_mod_cast hc
    rw [show bit (active W T t i) = 0 by simp [bit, hac]]
    linarith only [hc']

end Transfer

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finite_flux_balance (K : Set E) (F T : Finset E) (i j : E) :
    (∑ t ∈ F, received K (F : Set E) T t i j) =
      ∑ t ∈ F, sent K (F : Set E) T t i j := by
  let A := F.filter fun t => t + i - j ∈ F
  let B := F.filter fun t => t + j - i ∈ F
  have hleft :
      (∑ t ∈ F, received K (F : Set E) T t i j) =
        ∑ t ∈ A, received K (F : Set E) T t i j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hta
    have hn : t + i - j ∉ F :=
      fun he => hta (Finset.mem_filter.mpr ⟨ht, he⟩)
    exact received_eq_zero (fun ha => hn ha.2)
  have hright :
      (∑ t ∈ F, sent K (F : Set E) T t i j) =
        ∑ t ∈ B, sent K (F : Set E) T t i j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht htb
    have hn : t + j - i ∉ F :=
      fun he => htb (Finset.mem_filter.mpr ⟨ht, he⟩)
    unfold sent
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hf : ¬ flow K (F : Set E) t i j k := fun hf => hn hf.2.1.2
    simp [bit, hf]
  rw [hleft, hright]
  refine Finset.sum_bij' (fun t _ => t + i - j) (fun t _ => t + j - i)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨hs, by rw [show t + i - j + j - i = t by abel]; exact ht⟩
  · intro t ht
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨hs, by rw [show t + j - i + i - j = t by abel]; exact ht⟩
  · intro t ht
    abel
  · intro t ht
    abel
  · intro t ht
    rfl

private lemma finite_net_balance (K : Set E) (F T : Finset E) :
    (∑ t ∈ F, net K (F : Set E) T t) = 0 := by
  unfold net
  rw [sum_swap_three]
  refine Finset.sum_eq_zero ?_
  intro i hi
  refine Finset.sum_eq_zero ?_
  intro j hj
  rw [Finset.sum_sub_distrib, finite_flux_balance, sub_self]

private lemma finite_overlap_eq (F : Finset E) {i j : E} (hne : i ≠ j) :
    (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ) =
      ∑ t ∈ F, bit (hasArrow (F : Set E) t i j) := by
  rw [sum_bit]
  let A := F.filter fun t => hasArrow (F : Set E) t i j
  have he : F.image (· + i) ∩ F.image (· + j) = A.image (· + j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
      obtain ⟨s, hs, hsi⟩ := Finset.mem_image.mp hxi
      obtain ⟨t, ht, htj⟩ := Finset.mem_image.mp hxj
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hne, ?_⟩, htj⟩
      change t + j - i ∈ F
      rw [htj, ← hsi, add_sub_cancel_right]
      exact hs
    · intro hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨t + j - i, ha.2, sub_add_cancel _ _⟩,
          Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)]

private lemma finite_degree_eq (F T : Finset E) :
    (∑ i ∈ T, ∑ j ∈ T.erase i,
        (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ)) =
      ∑ t ∈ F, degree (F : Set E) T t := by
  unfold degree
  rw [sum_swap_three]
  refine Finset.sum_congr rfl ?_
  intro i hi
  calc
    _ = ∑ j ∈ T.erase i, ∑ t ∈ F, bit (hasArrow (F : Set E) t i j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact finite_overlap_eq F (Finset.mem_erase.mp hj).1.symm
    _ = _ := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro j hj hj'
      have he : j = i := by
        by_contra hn
        exact hj' (Finset.mem_erase.mpr ⟨hn, hj⟩)
      subst j
      simp [bit, hasArrow]

private lemma finite_degree_bound {K : Set E} {F T : Finset E}
    (h : Setup K (F : Set E) T) :
    (∑ t ∈ F, degree (F : Set E) T t) ≤
      ((T.card : ℝ) - 1) * (F.card : ℝ) := by
  have hs : 0 ≤ ∑ t ∈ F, surplus K (F : Set E) T t :=
    Finset.sum_nonneg fun _ ht => h.surplus_nonneg ht
  unfold surplus at hs
  rw [Finset.sum_sub_distrib, finite_net_balance, sub_zero,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul] at hs
  have hn : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h.size
  have hp : 0 < (T.card : ℝ) - 2 := by linarith
  have hh := nonneg_of_mul_nonneg_right hs hp
  linarith

end Finite

theorem finite_odd_bound_atMostOneShort {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {S T : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    (hSize : Odd T.card ∨ 4 ≤ T.card)
    (hShort : AtMostOneShortPair K (T : Set E))
    {F : Finset E} (hF : (F : Set E) ⊆ interior K) :
    (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i,
        (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ) ≤
      (((T.card : ℝ) - 1) / 2) * (F.card : ℝ) := by
  rcases size_cases hSize with h1 | hn
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp
  · have h : Setup K (F : Set E) T := {
      body := hK
      boundary := fun _ hx => hS (hTS hx)
      triple := fun u x hx y hy z hz =>
        hNoT u x (hTS hx) y (hTS hy) z (hTS hz)
      short := hShort
      inside := hF
      size := hn
    }
    rw [finite_degree_eq]
    linarith [finite_degree_bound h]

section Extreme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {T : Finset E}

private lemma eventually_finset {α β : Type*} {l : Filter α} (A : Finset β)
    (p : α → β → Prop) (h : ∀ b ∈ A, ∀ᶠ a in l, p a b) :
    ∀ᶠ a in l, ∀ b ∈ A, p a b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert b A hb ih =>
    have h₁ := h b (Finset.mem_insert_self _ _)
    have h₂ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
    filter_upwards [h₁, h₂] with a ha ha'
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ha
    · exact ha' c hc

private lemma extreme_segment_left {z x y : E} (hz : z ∈ K.extremePoints ℝ)
    (hx : x ∈ K) (hy : y ∈ K) (hm : z ∈ openSegment ℝ x y) : x = z := by
  have hl := (mem_extremePoints_iff_left.mp hz).2
  first
  | exact hl hx hy hm
  | exact (hl hx hy hm).symm
  | exact hl x hx y hy hm
  | exact (hl x hx y hy hm).symm
  | grind

private lemma extreme_midpoint {z x y : E} (hz : z ∈ K.extremePoints ℝ)
    (hx : x ∈ K) (hy : y ∈ K) (he : x + y = z + z) : x = z := by
  have hm : z ∈ openSegment ℝ x y := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, he, ← two_smul ℝ z, smul_smul]
    norm_num
  exact extreme_segment_left hz hx hy hm

private lemma extreme_no_incoming {z j : E} (hz : z ∈ K.extremePoints ℝ)
    (hj : j ∈ K) (hne : j ≠ z) : z + z - j ∉ K := by
  intro hm
  exact hne (extreme_midpoint hz hj hm (by abel))

private lemma near_no_incoming (h : Setup K (interior K) T)
    {z : E} (hz : z ∈ K.extremePoints ℝ) :
    ∀ᶠ t in 𝓝 z, ∀ j ∈ T, ¬ hasArrow (interior K) t j z := by
  apply eventually_finset T
  intro j hj
  by_cases hne : j = z
  · subst j
    exact Filter.Eventually.of_forall fun _ ha => ha.1 rfl
  have hn := extreme_no_incoming hz (h.mem_body hj) hne
  have hc : Continuous (fun t : E => t + z - j) := by fun_prop
  have he : ∀ᶠ t in 𝓝 z, t + z - j ∈ Kᶜ :=
    hc.continuousAt.eventually (h.body.isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [he] with t ht
  exact fun ha => ht (interior_subset ha.2)

private lemma near_limit_arrows (h : Setup K (interior K) T) (z : E) :
    ∀ᶠ t in 𝓝 z, ∀ i ∈ T, ∀ j ∈ T,
      hasArrow (interior K) t i j → z + j - i ∈ K := by
  apply eventually_finset T
  intro i hi
  apply eventually_finset T
  intro j hj
  by_cases hm : z + j - i ∈ K
  · exact Filter.Eventually.of_forall fun _ _ => hm
  have hc : Continuous (fun t : E => t + j - i) := by fun_prop
  have he : ∀ᶠ t in 𝓝 z, t + j - i ∈ Kᶜ :=
    hc.continuousAt.eventually (h.body.isClosed.isOpen_compl.mem_nhds hm)
  filter_upwards [he] with t ht
  exact fun ha => False.elim (ht (interior_subset ha.2))

private def forward (K : Set E) (z x y : E) : Prop :=
  x ≠ y ∧ ∃ v ∈ K, ∃ a : ℝ, 0 < a ∧ y - x = a • (v - z)

private lemma forward_of_step {z x y : E} (hne : x ≠ y) (hm : z + y - x ∈ K) :
    forward K z x y := by
  refine ⟨hne, z + y - x, hm, 1, one_pos, ?_⟩
  rw [one_smul]
  abel

private lemma forward_trans (hK : IsConvexBody K) {z x y w : E}
    (hz : z ∈ K.extremePoints ℝ) (hxy : forward K z x y)
    (hyw : forward K z y w) : forward K z x w := by
  obtain ⟨hxy, v, hv, a, ha, hav⟩ := hxy
  obtain ⟨_, u, hu, b, hb, hbu⟩ := hyw
  have hab : 0 < a + b := by positivity
  have hab' : a + b ≠ 0 := ne_of_gt hab
  let c := a / (a + b)
  let d := b / (a + b)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hcd : c + d = 1 := by
    dsimp [c, d]
    rw [← add_div, div_self hab']
  let p := c • v + d • u
  have hp : p ∈ K := hK.convex hv hu hc.le hd.le hcd
  have he : w - x = (a + b) • (p - z) := by
    have he₁ : (a + b) * c = a := mul_div_cancel₀ _ hab'
    have he₂ : (a + b) * d = b := mul_div_cancel₀ _ hab'
    calc
      w - x = (y - x) + (w - y) := by abel
      _ = a • (v - z) + b • (u - z) := by rw [hav, hbu]
      _ = (a + b) • (p - z) := by
        dsimp [p]
        rw [smul_sub (a + b), smul_add (a + b), smul_smul, smul_smul, he₁, he₂]
        module
  refine ⟨?_, p, hp, a + b, hab, he⟩
  intro hxw
  have hpz : p = z := by
    have he' : (a + b) • (p - z) = 0 := by rw [← he, hxw, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_left hab')
  have hm : z ∈ openSegment ℝ v u := ⟨c, d, hc, hd, hcd, hpz⟩
  have hvz := extreme_segment_left hz hv hu hm
  rw [hvz, sub_self, smul_zero] at hav
  exact hxy (sub_eq_zero.mp hav).symm

private lemma exists_sink (hK : IsConvexBody K) {z : E} (hz : z ∈ K.extremePoints ℝ)
    (B : Finset E) (hne : B.Nonempty) :
    ∃ x ∈ B, ∀ y ∈ B, ¬ forward K z x y := by
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert a B ha ih =>
    by_cases hb : B.Nonempty
    · obtain ⟨x, hx, hs⟩ := ih hb
      by_cases hxa : forward K z x a
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro y hy hay
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hay.1 rfl
        · exact hs y hy (forward_trans hK hz hxa hay)
      · refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
        intro y hy hxy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxa hxy
        · exact hs y hy hxy
    · have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
      subst B
      refine ⟨a, by simp, ?_⟩
      intro y hy hay
      have hy' : y = a := by simpa using hy
      exact hay.1 hy'.symm

private lemma near_missing_other (h : Setup K (interior K) T)
    {z : E} (hz : z ∈ T) (hext : z ∈ K.extremePoints ℝ) :
    ∃ x ∈ T, x ≠ z ∧
      ∀ᶠ t in 𝓝 z, ¬ active (interior K) T t x := by
  have hn : (T.erase z).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hz]
    have := h.size
    omega
  obtain ⟨x, hx, hs⟩ := exists_sink h.body hext (T.erase z) hn
  obtain ⟨hxz, hx⟩ := Finset.mem_erase.mp hx
  refine ⟨x, hx, hxz, ?_⟩
  filter_upwards [near_limit_arrows h z, near_no_incoming h hext] with t ht hn'
  rintro ⟨y, hy, ha⟩
  by_cases hyz : y = z
  · subst y
    exact hn' x hx ha
  exact hs y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
    (forward_of_step ha.1 (ht x hx y hy ha))

private lemma antipodal_step {z k j : E} (ha : AreAntipodal K z k)
    (hj : j ∈ K) (hm : z + j - k ∈ K) : AreAntipodal K z j := by
  obtain ⟨hz, hk, f, hlt, hf⟩ := ha
  have h₁ := (hf (z + j - k) hm).1
  rw [map_sub, map_add] at h₁
  have h₂ := (hf j hj).2
  have he : f j = f k := by linarith
  refine ⟨hz, hj, f, by linarith, ?_⟩
  intro x hx
  rw [he]
  exact hf x hx

private lemma near_missing_non_neighbor [FiniteDimensional ℝ E]
    (h : Setup K (interior K) T) {z k : E}
    (hz : z ∈ T) (hk : k ∈ T) (hzk : z ≠ k)
    (hext : z ∈ K.extremePoints ℝ) (hn : ¬ AreCompatible K z k) :
    ∃ x ∈ T, ¬ AreCompatible K z x ∧
      ∀ᶠ t in 𝓝 z, ¬ active (interior K) T t x := by
  let B := T.filter fun y => AreAntipodal K z y
  have ha := (not_areCompatible_iff_areAntipodal h.body
    (h.boundary hz) (h.boundary hk) hzk).mp hn
  have hne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, ha⟩⟩
  obtain ⟨x, hx, hs⟩ := exists_sink h.body hext B hne
  obtain ⟨hx, hax⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hx, not_areCompatible_of_areAntipodal hax, ?_⟩
  filter_upwards [near_limit_arrows h z] with t ht
  rintro ⟨y, hy, hxy⟩
  have hm := ht x hx y hy hxy
  have hay := antipodal_step hax (h.mem_body hy) hm
  exact hs y (Finset.mem_filter.mpr ⟨hy, hay⟩) (forward_of_step hxy.1 hm)

private lemma small_positive {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝 (0 : ℝ), P a) :
    ∃ a : ℝ, 0 < a ∧ P a := by
  have h' : ∀ᶠ a in 𝓝[>] (0 : ℝ), P a := h.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  exact (hp.and h').exists

private lemma common_light_small (hK : IsConvexBody K) {z i u : E}
    (hz : z ∈ K) (hi : i ∈ K) (huz : Illuminates K u z)
    (hui : Illuminates K u i) {P : E → Prop}
    (hp : ∀ᶠ t in 𝓝 z, P t) :
    ∃ t ∈ interior K, t + i - z ∈ interior K ∧ P t := by
  obtain ⟨_, a, ha, hza⟩ := huz
  obtain ⟨_, b, hb, hib⟩ := hui
  have hc : Continuous (fun s : ℝ => z + s • u) := by fun_prop
  have ht : Tendsto (fun s : ℝ => z + s • u) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using hc.continuousAt (x := 0)
  have he : ∀ᶠ s : ℝ in 𝓝 0, s < a ∧ s < b ∧ P (z + s • u) := by
    filter_upwards [gt_mem_nhds ha, gt_mem_nhds hb, ht.eventually hp]
      with s hsa hsb hsp
    exact ⟨hsa, hsb, hsp⟩
  obtain ⟨s, hs, hsa, hsb, hsp⟩ := small_positive he
  refine ⟨z + s • u, Illuminates.mono hK.convex hz ha hza hs hsa.le, ?_, hsp⟩
  rw [show z + s • u + i - z = i + s • u by abel]
  exact Illuminates.mono hK.convex hi hb hib hs hsb.le

private lemma open_patch_of_eventually {z : E} {P : E → Prop}
    (hz : z ∈ interior K) (hp : ∀ᶠ t in 𝓝 z, P t) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ interior K ∧ ∀ t ∈ V, P t := by
  have hh : ∀ᶠ t in 𝓝 z, t ∈ interior K ∧ P t := by
    filter_upwards [isOpen_interior.mem_nhds hz, hp] with t ht hpt
    exact ⟨ht, hpt⟩
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hh
  exact ⟨V, hVo, ⟨z, hzV⟩, fun _ ht => (hV ht).1, fun _ ht => (hV ht).2⟩

private lemma mixed_patch [FiniteDimensional ℝ E]
    (h : Setup K (interior K) T)
    (hext : (T : Set E) ⊆ K.extremePoints ℝ)
    {z i k : E} (hz : z ∈ T) (hi : i ∈ T) (hk : k ∈ T)
    (hzi : AreCompatible K z i) (hzk : z ≠ k) (hn : ¬ AreCompatible K z k) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ interior K ∧
      ∀ t ∈ V, 0 < surplus K (interior K) T t := by
  obtain ⟨x, hx, hnx, hmx⟩ :=
    near_missing_non_neighbor h hz hk hzk (hext hz) hn
  have hxi : x ≠ i := by
    intro he
    subst x
    exact hnx hzi
  have hc : Continuous (fun t : E => t + i - z) := by fun_prop
  have ht : Tendsto (fun t : E => t + i - z) (𝓝 z) (𝓝 i) := by
    simpa only [ContinuousAt, show z + i - z = i by abel] using
      hc.continuousAt (x := z)
  let P := fun t : E =>
    (¬ active (interior K) T t x) ∧
    (∀ j ∈ T, ¬ hasArrow (interior K) t j z) ∧
    (∀ j ∈ T, ¬ hasArrow (interior K) (t + i - z) j i)
  have hp : ∀ᶠ t in 𝓝 z, P t :=
    hmx.and ((near_no_incoming h (hext hz)).and
      (ht.eventually (near_no_incoming h (hext hi))))
  have hp' : ∀ᶠ t in 𝓝 z, ∀ᶠ s in 𝓝 t, P s := eventually_eventually_nhds.mpr hp
  obtain ⟨u, huz, hui⟩ := hzi.2
  obtain ⟨t, htu, hti, hpt⟩ :=
    common_light_small h.body (h.mem_body hz) (h.mem_body hi) huz hui hp'
  apply open_patch_of_eventually htu
  have he : ∀ᶠ s in 𝓝 t, s + i - z ∈ interior K :=
    hc.continuousAt.eventually (isOpen_interior.mem_nhds hti)
  filter_upwards [hpt, he, isOpen_interior.mem_nhds htu] with s hs hsi hsu
  exact h.surplus_pos_of_edge hsu hz hi hx hxi ⟨hzi.1, hsi⟩
    (hs.2.1 i hi) hs.1 hs.2.2

private def cone (K : Set E) (x : E) : Set E :=
  {u | Illuminates K u x}

private lemma incompatible_closures (h : Setup K (interior K) T)
    {z i j u : E} (hz : z ∈ T) (hi : i ∈ T) (hj : j ∈ T)
    (hzi : z ≠ i) (hzj : z ≠ j) (hij : AreCompatible K i j)
    (hu : u ∈ cone K z) (hui : u ∈ closure (cone K i))
    (huj : u ∈ closure (cone K j)) : False := by
  obtain ⟨v, hvi, hvj⟩ := hij.2
  have hc : Continuous (fun a : ℝ => a • v + u) := by fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝 0, a • v + u ∈ cone K z := by
    apply hc.continuousAt.eventually
    apply (isOpen_illuminating_dirs K z).mem_nhds
    simpa [cone] using hu
  obtain ⟨a, ha, haz⟩ := small_positive he
  have hai := illuminates_add_closure h.body.convex (h.boundary hi)
    h.body.isClosed (illuminates_smul_pos ha hvi) hui
  have haj := illuminates_add_closure h.body.convex (h.boundary hj)
    h.body.isClosed (illuminates_smul_pos ha hvj) huj
  rcases h.triple _ z hz i hi j hj haz hai haj with he | he | he
  · exact hzi he
  · exact hzj he
  · exact hij.1 he

private lemma complete_direction_gap (h : Setup K (interior K) T)
    (hall : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → AreCompatible K x y)
    {z : E} (hz : z ∈ T) :
    ∃ u : E, Illuminates K u z ∧
      ∀ᶠ v in 𝓝 u, ∀ i ∈ T, z ≠ i → ¬ Illuminates K v i := by
  have hsz : 2 ≤ (T.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    have := h.size
    omega
  have hne : (T.erase z).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  let R := (T.erase z).erase i
  have hr : R.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [R]
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj⟩ := hr
  obtain ⟨hiz, hiT⟩ := Finset.mem_erase.mp hi
  obtain ⟨_, hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨hjz, hjT⟩ := Finset.mem_erase.mp hj'
  let A := closure (cone K i)
  let B : Set E := {v | ∃ k ∈ R, v ∈ closure (cone K k)}
  have hA : IsOpen Aᶜ := isClosed_closure.isOpen_compl
  have hB : IsOpen Bᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have he : ∀ᶠ w in 𝓝 v, ∀ k ∈ R, w ∉ closure (cone K k) := by
      apply eventually_finset R
      intro k hk
      have hn : v ∈ (closure (cone K k))ᶜ :=
        fun hvk => hv ⟨k, hk, hvk⟩
      exact isClosed_closure.isOpen_compl.mem_nhds hn
    show ∀ᶠ w in 𝓝 v, w ∈ Bᶜ
    filter_upwards [he] with w hw
    rintro ⟨k, hk, hwk⟩
    exact hw k hk hwk
  have hd : ∀ v ∈ cone K z, v ∈ A → v ∈ B → False := by
    rintro v hv hva ⟨k, hk, hvk⟩
    obtain ⟨hki, hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨hkz, hkT⟩ := Finset.mem_erase.mp hk'
    exact incompatible_closures h hz hiT hkT hiz.symm hkz.symm
      (hall i hiT k hkT hki.symm) hv hva hvk
  have hcov : cone K z ⊆ Aᶜ ∪ Bᶜ := by
    intro v hv
    by_cases hva : v ∈ A
    · exact Or.inr (fun hvb => hd v hv hva hvb)
    · exact Or.inl hva
  have hna : (cone K z ∩ Aᶜ).Nonempty := by
    obtain ⟨v, hvz, hvj⟩ := (hall z hz j hjT hjz.symm).2
    have hvb : v ∈ B :=
      ⟨j, hj, subset_closure (show v ∈ cone K j from hvj)⟩
    exact ⟨v, hvz, fun hva => hd v hvz hva hvb⟩
  have hnb : (cone K z ∩ Bᶜ).Nonempty := by
    obtain ⟨v, hvz, hvi⟩ := (hall z hz i hiT hiz.symm).2
    have hva : v ∈ A := subset_closure (show v ∈ cone K i from hvi)
    exact ⟨v, hvz, fun hvb => hd v hvz hva hvb⟩
  have hpc : IsPreconnected (cone K z) :=
    (convex_illuminating_dirs h.body.convex (h.boundary hz)
      h.body.isClosed).isPreconnected
  have hmeet : (cone K z ∩ (Aᶜ ∩ Bᶜ)).Nonempty := by
    simpa only [Set.inter_assoc] using hpc Aᶜ Bᶜ hA hB hcov hna hnb
  obtain ⟨u, hu, hua, hub⟩ := hmeet
  refine ⟨u, hu, ?_⟩
  filter_upwards [hA.mem_nhds hua, hB.mem_nhds hub] with v hva hvb
  intro k hk hzk hvk
  have hc : v ∈ closure (cone K k) :=
    subset_closure (show v ∈ cone K k from hvk)
  by_cases hki : k = i
  · subst k
    exact hva hc
  · have hkr : k ∈ R :=
      Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hzk.symm, hk⟩⟩
    exact hvb ⟨k, hkr, hc⟩

private lemma direction_gap_patch (h : Setup K (interior K) T)
    {z u : E} (hz : z ∈ T) (hext : z ∈ K.extremePoints ℝ)
    (hu : Illuminates K u z)
    (hgap : ∀ᶠ v in 𝓝 u, ∀ i ∈ T, z ≠ i → ¬ Illuminates K v i) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ interior K ∧
      ∀ t ∈ V, 0 < surplus K (interior K) T t := by
  obtain ⟨x, hx, hxz, hmx⟩ := near_missing_other h hz hext
  let P := fun t : E =>
    (¬ active (interior K) T t x) ∧
      ∀ j ∈ T, ¬ hasArrow (interior K) t j z
  have hp : ∀ᶠ t in 𝓝 z, P t := hmx.and (near_no_incoming h hext)
  have hp' : ∀ᶠ t in 𝓝 z, ∀ᶠ s in 𝓝 t, P s := eventually_eventually_nhds.mpr hp
  obtain ⟨_, b, hb, hub⟩ := hu
  have hc : Continuous (fun a : ℝ => z + a • u) := by fun_prop
  have ht : Tendsto (fun a : ℝ => z + a • u) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using hc.continuousAt (x := 0)
  have he : ∀ᶠ a : ℝ in 𝓝 0, a < b ∧ ∀ᶠ s in 𝓝 (z + a • u), P s := by
    filter_upwards [gt_mem_nhds hb, ht.eventually hp'] with a ha hpa
    exact ⟨ha, hpa⟩
  obtain ⟨a, ha, hab, hpa⟩ := small_positive he
  have htu := Illuminates.mono h.body.convex (h.mem_body hz) hb hub ha hab.le
  have hc' : Continuous (fun t : E => a⁻¹ • (t - z)) := by fun_prop
  have ht' : Tendsto (fun t : E => a⁻¹ • (t - z)) (𝓝 (z + a • u)) (𝓝 u) := by
    simpa only [ContinuousAt, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt ha)] using
      hc'.continuousAt (x := z + a • u)
  apply open_patch_of_eventually htu
  filter_upwards [hpa, ht'.eventually hgap, isOpen_interior.mem_nhds htu]
    with t hpt hgt hti
  apply h.surplus_pos_of_gap hti hz hx hxz _ hpt.2 hpt.1
  intro i hi hl
  exact hgt i hi hl.1 (illuminates_smul_pos (inv_pos.mpr ha) hl.2)

private lemma isolated_direction_gap (h : Setup K (interior K) T)
    {z : E} (hz : z ∈ T) (hn : ∀ i ∈ T, ¬ AreCompatible K z i) :
    ∃ u : E, Illuminates K u z ∧
      ∀ᶠ v in 𝓝 u, ∀ i ∈ T, z ≠ i → ¬ Illuminates K v i := by
  obtain ⟨t, ht⟩ := h.body.interior_nonempty
  have hu := h.self_light ht hz
  refine ⟨t - z, hu, ?_⟩
  have he : ∀ᶠ v in 𝓝 (t - z), Illuminates K v z :=
    (isOpen_illuminating_dirs K z).mem_nhds hu
  filter_upwards [he] with v hv
  intro i hi hzi hvi
  exact hn i hi ⟨hzi, v, hv, hvi⟩

private lemma strict_patch [FiniteDimensional ℝ E]
    (h : Setup K (interior K) T) (hext : (T : Set E) ⊆ K.extremePoints ℝ) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ interior K ∧
      ∀ t ∈ V, 0 < surplus K (interior K) T t := by
  by_cases hall : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → AreCompatible K x y
  · have hne : T.Nonempty := Finset.card_pos.mp (by have := h.size; omega)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨u, hu, hg⟩ := complete_direction_gap h hall hz
    exact direction_gap_patch h hz (hext hz) hu hg
  · push Not at hall
    obtain ⟨z, hz, k, hk, hzk, hn⟩ := hall
    by_cases hex : ∃ i ∈ T, AreCompatible K z i
    · obtain ⟨i, hi, hzi⟩ := hex
      exact mixed_patch h hext hz hi hk hzi hzk hn
    · have hnone : ∀ i ∈ T, ¬ AreCompatible K z i :=
        fun i hi hzi => hex ⟨i, hi, hzi⟩
      obtain ⟨u, hu, hg⟩ := isolated_direction_gap h hz hnone
      exact direction_gap_patch h hz (hext hz) hu hg

end Extreme

section Volume

variable {d : ℕ}
local notation "V" => Fin d → ℝ

private def bodyMeasure (K : Set V) : Measure V :=
  volume.restrict (interior K)

private lemma bodyMeasure_finite {K : Set V} (hK : IsConvexBody K) :
    IsFiniteMeasure (bodyMeasure K) := by
  constructor
  simp [bodyMeasure, hK.volume_interior_eq, hK.volume_lt_top]

private lemma measurable_arrow (K : Set V) (i j : V) :
    MeasurableSet {t | hasArrow (interior K) t i j} := by
  by_cases he : i = j
  · simp [hasArrow, he]
  · have hc : Continuous (fun t : V => t + j - i) := by fun_prop
    simp only [hasArrow, ne_eq, he, not_false_eq_true, true_and]
    exact (isOpen_interior (s := K)).measurableSet.preimage hc.measurable

private lemma measurable_light (K : Set V) (i j : V) :
    MeasurableSet {t | hasLight K t i j} := by
  by_cases he : i = j
  · simp [hasLight, he]
  · have hc : Continuous (fun t : V => t - i) := by fun_prop
    simpa [hasLight, he] using
      (isOpen_illuminating_dirs K j).measurableSet.preimage hc.measurable

private lemma measurable_flow (K : Set V) (i j k : V) :
    MeasurableSet {t | flow K (interior K) t i j k} := by
  by_cases he : k = j
  · simp [flow, he]
  · have hm := (isOpen_interior (s := K)).measurableSet.inter
      ((measurable_arrow K i j).inter
        ((measurable_arrow K k i).union
          ((measurable_arrow K j i).inter (measurable_light K k i))))
    simpa only [flow, he, ne_eq, not_false_eq_true, true_and,
      Set.inter_def, Set.union_def, Set.mem_setOf_eq] using hm

private lemma volume_add_preimage (A : Set V) (v : V) :
    volume {t : V | t + v ∈ A} = volume A := by
  change volume ((fun t : V => t + v) ⁻¹' A) = volume A
  rw [measure_preimage_add_right]

private lemma integrable_bit {μ : Measure V} [IsFiniteMeasure μ]
    {p : V → Prop} (hm : MeasurableSet {t | p t}) :
    Integrable (fun t => bit (p t)) μ := by
  have hh := (integrable_const (μ := μ) (1 : ℝ)).indicator hm
  have he : (fun t => bit (p t)) =
      {t | p t}.indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [Set.indicator, bit]
  rw [he]
  exact hh

private lemma integral_bit {μ : Measure V} {p : V → Prop}
    (hm : MeasurableSet {t | p t}) :
    (∫ t, bit (p t) ∂μ) = (μ {t | p t}).toReal := by
  have he : (fun t => bit (p t)) =
      {t | p t}.indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [Set.indicator, bit]
  rw [he, integral_indicator hm, setIntegral_const]
  simp [Measure.real, smul_eq_mul]

private lemma flow_volume_balance (K : Set V) (i j k : V) :
    (∫ t, bit (flow K (interior K) (t + i - j) i j k) ∂bodyMeasure K) =
      ∫ t, bit (flow K (interior K) t i j k) ∂bodyMeasure K := by
  let A := {t | flow K (interior K) t i j k}
  let B := {t | flow K (interior K) (t + i - j) i j k}
  have hA : MeasurableSet A := measurable_flow K i j k
  have hc : Continuous (fun t : V => t + i - j) := by fun_prop
  have hB : MeasurableSet B := hA.preimage hc.measurable
  have hsubA : A ⊆ interior K := fun _ hf => hf.1
  have hsubB : B ⊆ interior K := by
    intro t hf
    have hm := hf.2.1.2
    rwa [show t + i - j + j - i = t by abel] at hm
  rw [integral_bit hB, integral_bit hA]
  change ((volume.restrict (interior K)) B).toReal =
    ((volume.restrict (interior K)) A).toReal
  rw [Measure.restrict_apply hB, Measure.restrict_apply hA,
    Set.inter_eq_self_of_subset_left hsubB, Set.inter_eq_self_of_subset_left hsubA]
  have he : B = {t : V | t + (i - j) ∈ A} := by
    ext t
    simp only [A, B, Set.mem_setOf_eq, ← add_sub_assoc]
  rw [he, volume_add_preimage]

private lemma ae_interior {K : Set V} (hK : IsConvexBody K) (v : V) :
    ∀ᵐ t : V ∂volume, t + v ∈ K ↔ t + v ∈ interior K := by
  have hn : ∀ᵐ t : V ∂volume, t + v ∉ frontier K := by
    rw [ae_iff]
    simpa only [not_not] using
      (volume_add_preimage (frontier K) v).trans hK.volume_frontier_zero
  filter_upwards [hn] with t ht
  rw [hK.frontier_eq_sdiff] at ht
  exact ⟨fun hm => by
    by_contra hi
    exact ht ⟨hm, hi⟩, fun hm => interior_subset hm⟩

private lemma add_singleton_iff {A : Set V} {x i : V} :
    x ∈ A + {i} ↔ x - i ∈ A := by
  constructor
  · rintro ⟨y, hy, z, hz, he⟩
    have hzi : z = i := Set.mem_singleton_iff.mp hz
    subst z
    rw [← he, add_sub_cancel_right]
    exact hy
  · intro hx
    exact ⟨x - i, hx, i, Set.mem_singleton i, sub_add_cancel _ _⟩

private lemma arrow_volume {K : Set V} (hK : IsConvexBody K)
    {i j : V} (hne : i ≠ j) :
    (∫ t, bit (hasArrow (interior K) t i j) ∂bodyMeasure K) =
      (volume ((K + {i}) ∩ (K + {j}))).toReal := by
  rw [integral_bit (measurable_arrow K i j)]
  unfold bodyMeasure
  rw [Measure.restrict_apply (measurable_arrow K i j)]
  have he :
      volume ({t | hasArrow (interior K) t i j} ∩ interior K) =
        volume {t : V | t + j ∈ (K + {i}) ∩ (K + {j})} := by
    apply measure_congr
    filter_upwards [ae_interior hK (j - i), ae_interior hK 0] with t ht ht'
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hasArrow,
      add_singleton_iff, add_sub_cancel_right, add_zero] at ht ht' ⊢
    rw [← add_sub_assoc] at ht
    exact ⟨fun h' => ⟨ht.mpr h'.1.2, ht'.mpr h'.2⟩,
      fun h' => ⟨⟨hne, ht.mp h'.1⟩, ht'.mp h'.2⟩⟩
  rw [he, volume_add_preimage]

private lemma integrable_sum_real {α : Type*} {μ : Measure V} (A : Finset α)
    (f : α → V → ℝ) (hf : ∀ i ∈ A, Integrable (f i) μ) :
    Integrable (fun t => ∑ i ∈ A, f i t) μ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have h₁ := hf x (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert hx]
    exact h₁.add h₂

private lemma integral_sum_real {α : Type*} {μ : Measure V} (A : Finset α)
    (f : α → V → ℝ) (hf : ∀ i ∈ A, Integrable (f i) μ) :
    (∫ t, ∑ i ∈ A, f i t ∂μ) = ∑ i ∈ A, ∫ t, f i t ∂μ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have h₁ := hf x (Finset.mem_insert_self _ _)
    have h₂ : ∀ i ∈ A, Integrable (f i) μ :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx]
    rw [integral_add h₁ (integrable_sum_real A f h₂), ih h₂]

private lemma integrable_matrix {α : Type*} {μ : Measure V} (A : Finset α)
    (f : α → α → V → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun t => ∑ i ∈ A, ∑ j ∈ A, f i j t) μ := by
  exact integrable_sum_real A (fun i t => ∑ j ∈ A, f i j t)
    (fun i _ => integrable_sum_real A (f i) (fun j _ => hf i j))

private lemma integral_matrix {α : Type*} {μ : Measure V} (A : Finset α)
    (f : α → α → V → ℝ) (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ t, ∑ i ∈ A, ∑ j ∈ A, f i j t ∂μ) =
      ∑ i ∈ A, ∑ j ∈ A, ∫ t, f i j t ∂μ := by
  rw [integral_sum_real A (fun i t => ∑ j ∈ A, f i j t)
    (fun i _ => integrable_sum_real A (f i) (fun j _ => hf i j))]
  exact Finset.sum_congr rfl fun i _ =>
    integral_sum_real A (f i) (fun j _ => hf i j)

private lemma integrable_sent_received {K : Set V} (hK : IsConvexBody K)
    (T : Finset V) (i j : V) :
    Integrable (fun t => sent K (interior K) T t i j) (bodyMeasure K) ∧
    Integrable (fun t => received K (interior K) T t i j) (bodyMeasure K) := by
  letI := bodyMeasure_finite hK
  have hc : Continuous (fun t : V => t + i - j) := by fun_prop
  constructor
  · exact integrable_sum_real T (fun k t => bit (flow K (interior K) t i j k))
      (fun k _ => integrable_bit (measurable_flow K i j k))
  · exact integrable_sum_real T
      (fun k t => bit (flow K (interior K) (t + i - j) i j k))
      (fun k _ => integrable_bit ((measurable_flow K i j k).preimage hc.measurable))

private lemma integral_sent_received {K : Set V} (hK : IsConvexBody K)
    (T : Finset V) (i j : V) :
    (∫ t, received K (interior K) T t i j ∂bodyMeasure K) =
      ∫ t, sent K (interior K) T t i j ∂bodyMeasure K := by
  letI := bodyMeasure_finite hK
  have hc : Continuous (fun t : V => t + i - j) := by fun_prop
  unfold received sent
  rw [integral_sum_real T
      (fun k t => bit (flow K (interior K) (t + i - j) i j k))
      (fun k _ => integrable_bit ((measurable_flow K i j k).preimage hc.measurable)),
    integral_sum_real T (fun k t => bit (flow K (interior K) t i j k))
      (fun k _ => integrable_bit (measurable_flow K i j k))]
  exact Finset.sum_congr rfl fun k _ => flow_volume_balance K i j k

private lemma net_integral {K : Set V} (hK : IsConvexBody K) (T : Finset V) :
    Integrable (net K (interior K) T) (bodyMeasure K) ∧
      (∫ t, net K (interior K) T t ∂bodyMeasure K) = 0 := by
  let f := fun i j t : V =>
    received K (interior K) T t i j - sent K (interior K) T t i j
  have hf : ∀ i j, Integrable (f i j) (bodyMeasure K) := by
    intro i j
    obtain ⟨hs, hr⟩ := integrable_sent_received hK T i j
    exact hr.sub hs
  refine ⟨integrable_matrix T f hf, ?_⟩
  unfold net
  rw [integral_matrix T f hf]
  refine Finset.sum_eq_zero ?_
  intro i hi
  refine Finset.sum_eq_zero ?_
  intro j hj
  obtain ⟨hs, hr⟩ := integrable_sent_received hK T i j
  dsimp [f]
  rw [integral_sub hr hs, integral_sent_received hK T i j, sub_self]

private lemma degree_integral {K : Set V} (hK : IsConvexBody K) (T : Finset V) :
    Integrable (degree (interior K) T) (bodyMeasure K) ∧
      (∫ t, degree (interior K) T t ∂bodyMeasure K) =
        2 * pairOverlapSum K T * (volume K).toReal := by
  letI := bodyMeasure_finite hK
  let f := fun i j t : V => bit (hasArrow (interior K) t i j)
  have hf : ∀ i j, Integrable (f i j) (bodyMeasure K) :=
    fun i j => integrable_bit (measurable_arrow K i j)
  refine ⟨integrable_matrix T f hf, ?_⟩
  unfold degree
  rw [integral_matrix T f hf]
  have he :
      (∑ i ∈ T, ∑ j ∈ T, ∫ t, f i j t ∂bodyMeasure K) =
        ∑ i ∈ T, ∑ j ∈ T.erase i, pairOverlap K i j * (volume K).toReal := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    calc
      _ = ∑ j ∈ T.erase i, ∫ t, f i j t ∂bodyMeasure K := by
        symm
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro j hj hj'
        have he : j = i := by
          by_contra hn
          exact hj' (Finset.mem_erase.mpr ⟨hn, hj⟩)
        subst j
        simp [f, bit, hasArrow]
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1.symm
        dsimp [f, pairOverlap]
        rw [arrow_volume hK hne, div_mul_cancel₀ _ (ne_of_gt hK.volume_toReal_pos)]
  rw [he]
  unfold pairOverlapSum
  simp only [← Finset.sum_mul]
  ring

private lemma surplus_integral {K : Set V} (hK : IsConvexBody K) (T : Finset V) :
    Integrable (surplus K (interior K) T) (bodyMeasure K) ∧
      (∫ t, surplus K (interior K) T t ∂bodyMeasure K) =
        ((T.card : ℝ) - 2) *
          (((T.card : ℝ) - 1) - 2 * pairOverlapSum K T) * (volume K).toReal := by
  letI := bodyMeasure_finite hK
  obtain ⟨hd, hde⟩ := degree_integral hK T
  obtain ⟨hn, hne⟩ := net_integral hK T
  have hc : Integrable (fun _ : V => (T.card : ℝ) - 1) (bodyMeasure K) :=
    integrable_const _
  have hh : Integrable
      (fun t => ((T.card : ℝ) - 2) *
        ((T.card : ℝ) - 1 - degree (interior K) T t)) (bodyMeasure K) :=
    (hc.sub hd).const_mul ((T.card : ℝ) - 2)
  refine ⟨hh.sub hn, ?_⟩
  unfold surplus
  rw [integral_sub hh hn, hne, sub_zero, integral_const_mul,
    integral_sub hc hd, hde, integral_const]
  simp only [Measure.real, bodyMeasure, Measure.restrict_apply_univ,
    hK.volume_interior_eq, smul_eq_mul]
  ring

private lemma surplus_integral_nonneg {K : Set V} {T : Finset V}
    (h : Setup K (interior K) T) :
    0 ≤ ∫ t, surplus K (interior K) T t ∂bodyMeasure K := by
  apply integral_nonneg_of_ae
  have he : ∀ᵐ t ∂bodyMeasure K, t ∈ interior K :=
    ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [he] with t ht
  exact h.surplus_nonneg ht

private lemma surplus_integral_pos {K : Set V} {T : Finset V}
    (h : Setup K (interior K) T)
    (hext : (T : Set V) ⊆ K.extremePoints ℝ) :
    0 < ∫ t, surplus K (interior K) T t ∂bodyMeasure K := by
  obtain ⟨U, hUo, hUne, hUs, hUp⟩ := strict_patch h hext
  have hi := (surplus_integral h.body T).1
  have hn : 0 ≤ᵐ[bodyMeasure K] surplus K (interior K) T := by
    have he : ∀ᵐ t ∂bodyMeasure K, t ∈ interior K :=
      ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [he] with t ht
    exact h.surplus_nonneg ht
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hm : 0 < bodyMeasure K U := by
    unfold bodyMeasure
    rw [Measure.restrict_apply hUo.measurableSet, Set.inter_eq_self_of_subset_left hUs]
    exact hUo.measure_pos volume hUne
  apply lt_of_lt_of_le hm
  apply measure_mono
  intro t ht
  exact ne_of_gt (hUp t ht)

private lemma volume_bound {K : Set V} {T : Finset V}
    (h : Setup K (interior K) T) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have hh := surplus_integral_nonneg h
  rw [(surplus_integral h.body T).2] at hh
  have hn : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h.size
  have hp : 0 < (T.card : ℝ) - 2 := by linarith
  have h₁ := nonneg_of_mul_nonneg_left hh h.body.volume_toReal_pos
  have h₂ := nonneg_of_mul_nonneg_right h₁ hp
  linarith

private lemma volume_strict {K : Set V} {T : Finset V}
    (h : Setup K (interior K) T)
    (hext : (T : Set V) ⊆ K.extremePoints ℝ) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  have hh := surplus_integral_pos h hext
  rw [(surplus_integral h.body T).2] at hh
  have hn : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h.size
  have hp : 0 < (T.card : ℝ) - 2 := by linarith
  have h₁ := pos_of_mul_pos_left hh h.body.volume_toReal_pos.le
  have h₂ := pos_of_mul_pos_right h₁ hp.le
  linarith

end Volume

theorem theorem_1_2_part2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hSize : Odd T.card ∨ 4 ≤ T.card)
    (hShort : AtMostOneShortPair K (T : Set (Fin d → ℝ))) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 ∧
    (3 ≤ T.card → (T : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ →
      pairOverlapSum K T < ((T.card : ℝ) - 1) / 2) := by
  rcases size_cases hSize with h1 | hn
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    simp [pairOverlapSum]
  · have h : Setup K (interior K) T := {
      body := hK
      boundary := fun _ hx => hS (hTS hx)
      triple := fun u x hx y hy z hz =>
        hNoT u x (hTS hx) y (hTS hy) z (hTS hz)
      short := hShort
      inside := Set.Subset.rfl
      size := hn
    }
    exact ⟨volume_bound h, fun _ hext => volume_strict h hext⟩

end

end PairOverlaps.ShortPair
