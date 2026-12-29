-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.Steps
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

namespace PairOverlaps.Large

private structure Board (E : Type) where
  D : E → E → Prop
  L : E → E → Prop

private def board {d : ℕ} (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (t : Fin d → ℝ) : Board (Fin d → ℝ) where
  D x y := x ∈ T ∧ y ∈ T ∧ Steps.hasArrow (interior K) t x y
  L x y := x ∈ T ∧ y ∈ T ∧ Steps.hasLight K t x y

section Finite

variable {E : Type}

private noncomputable def preds (T : Finset E) (G : Board E) (x : E) : Finset E :=
  T.filter fun u => G.D u x

private noncomputable def lights (T : Finset E) (G : Board E) (x : E) : Finset E :=
  T.filter fun u => G.L u x

private noncomputable def gaps (T : Finset E) (G : Board E) (x : E) : Finset E :=
  T.filter fun u => G.L u x ∧ ¬ G.D u x

private noncomputable def missing (T : Finset E) (G : Board E) : Finset E :=
  T.filter fun u => ∀ v ∈ T, ¬ G.D u v

private noncomputable def deg (T : Finset E) (G : Board E) (x : E) : ℕ :=
  (preds T G x).card

private def Due (T : Finset E) (G : Board E) (z : E) : Prop :=
  ∃ i ∈ T, G.L z i ∧ 0 < deg T G i ∧ (gaps T G i).card = (missing T G).card

private structure Good (T : Finset E) (G : Board E) (z : E) : Prop where
  edge : ∀ x y, G.D x y → x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ G.L x y
  lit : ∀ x y, G.L x y → x ∈ T ∧ y ∈ T ∧ x ≠ y
  uniq : ∀ x y w, G.L x y → G.L x w → y = w
  noPair : ∀ y, G.D z y → ¬ G.D y z
  small : T.card ≤ 19 ∨ ∀ x ∈ T, deg T G x ≤ 8

private theorem sum_columns (T : Finset E) (R : E → E → Prop)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    (∑ y ∈ T, (T.filter fun x => R x y).card) =
      (T.filter fun x => ∃ y ∈ T, R x y).card := by
  classical
  calc
    _ = ∑ y ∈ T, ∑ x ∈ T, if R x y then (1 : ℕ) else 0 := by
      simp [← Finset.sum_filter]
    _ = ∑ x ∈ T, ∑ y ∈ T, if R x y then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x ∈ T, if ∃ y ∈ T, R x y then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      by_cases h : ∃ y ∈ T, R x y
      · rw [if_pos h]
        obtain ⟨y, hy, hxy⟩ := h
        rw [Finset.sum_eq_single_of_mem y hy]
        · simp [hxy]
        · intro w hw hwy
          exact if_neg (fun hxw => hwy (hu x w y hxw hxy))
      · rw [if_neg h]
        refine Finset.sum_eq_zero ?_
        intro y hy
        exact if_neg (fun hxy => h ⟨y, hy, hxy⟩)
    _ = _ := by simp [← Finset.sum_filter]

variable {T : Finset E} {G : Board E} {z : E}

private theorem edge_unique (g : Good T G z) {x y w : E}
    (h : G.D x y) (h' : G.D x w) : y = w :=
  g.uniq x y w (g.edge x y h).2.2.2 (g.edge x w h').2.2.2

private theorem gap_subset (g : Good T G z) (x : E) :
    gaps T G x ⊆ missing T G := by
  intro u hu
  obtain ⟨huT, hul, hud⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨huT, ?_⟩
  intro v hv huv
  have he := g.uniq u v x (g.edge u v huv).2.2.2 hul
  subst v
  exact hud huv

private theorem gap_sum (g : Good T G z) :
    (∑ x ∈ T, (gaps T G x).card) ≤ (missing T G).card := by
  have he := sum_columns T (fun u x => G.L u x ∧ ¬ G.D u x)
    (fun u x y hx hy => g.uniq u x y hx.1 hy.1)
  refine le_trans ?_ (he.le.trans ?_)
  · apply Finset.sum_le_sum
    intro x hx
    apply Finset.card_le_card
    intro u hu
    simp only [gaps, Finset.mem_filter] at hu ⊢
    exact hu
  · apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter] at hu
    obtain ⟨huT, x, hx, hux⟩ := hu
    exact gap_subset g x (Finset.mem_filter.mpr ⟨huT, hux⟩)

private theorem degree_sum (g : Good T G z) :
    (∑ x ∈ T, deg T G x) + (missing T G).card = T.card := by
  unfold deg preds
  rw [sum_columns T G.D (fun _ _ _ => edge_unique g)]
  have he : missing T G = T.filter fun u => ¬ ∃ v ∈ T, G.D u v := by
    ext u
    simp [missing]
  rw [he]
  exact Finset.card_filter_add_card_filter_not _

private theorem lights_sum (g : Good T G z) :
    (∑ x ∈ T, (lights T G x).card) ≤ T.card := by
  unfold lights
  rw [sum_columns T G.L g.uniq]
  exact Finset.card_filter_le _ _

private theorem lights_card (g : Good T G z) (x : E) :
    (lights T G x).card = deg T G x + (gaps T G x).card := by
  have he : lights T G x = preds T G x ∪ gaps T G x := by
    ext u
    simp only [lights, preds, gaps, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hl⟩
      by_cases hd : G.D u x
      · exact Or.inl ⟨hu, hd⟩
      · exact Or.inr ⟨hu, hl, hd⟩
    · rintro (⟨hu, hd⟩ | ⟨hu, hl, _⟩)
      · exact ⟨hu, (g.edge _ _ hd).2.2.2⟩
      · exact ⟨hu, hl⟩
  have hd : Disjoint (preds T G x) (gaps T G x) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hu).2
  rw [he, Finset.card_union_of_disjoint hd]
  rfl

private theorem full_due (g : Good T G z) (hz : z ∈ T)
    (hr : (missing T G).card = 0) : Due T G z := by
  have hout : ∃ i ∈ T, G.D z i := by
    by_contra h
    have hm : z ∈ missing T G := Finset.mem_filter.mpr
      ⟨hz, fun i hi hd => h ⟨i, hi, hd⟩⟩
    have := Finset.card_pos.mpr ⟨z, hm⟩
    omega
  obtain ⟨i, hi, hzi⟩ := hout
  refine ⟨i, hi, (g.edge _ _ hzi).2.2.2, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzi⟩⟩
  · have := Finset.card_le_card (gap_subset g i)
    omega

private theorem due_missing (g : Good T G z) {i : E}
    (he : (gaps T G i).card = (missing T G).card)
    {u : E} (hu : u ∈ missing T G) : G.L u i := by
  have heq := Finset.eq_of_subset_of_card_le (gap_subset g i) he.ge
  rw [← heq] at hu
  exact (Finset.mem_filter.mp hu).2.1

private theorem due_out (g : Good T G z) {i : E} (hi : i ∈ T)
    (he : (gaps T G i).card = (missing T G).card) :
    ∃ j ∈ T, G.D i j := by
  by_contra h
  have hm : i ∈ missing T G := Finset.mem_filter.mpr
    ⟨hi, fun j hj hd => h ⟨j, hj, hd⟩⟩
  exact (g.lit i i (due_missing g he hm)).2.2 rfl

private theorem receipt_sum (g : Good T G z) (hz : z ∈ T)
    (M : E → ℕ) (P : ℕ)
    (hP : Due T G z → 24 ≤ P)
    (hM : ∀ x ∈ T, M x ≤ 24 * (gaps T G x).card)
    (hstrict : ∀ x ∈ T, 0 < M x → ¬ G.L z x →
      M x + 24 ≤ 24 * (gaps T G x).card)
    (hpos : ∀ x ∈ T, 0 < M x → 0 < deg T G x) :
    (∑ x ∈ T, M x) + 24 ≤ 24 * (missing T G).card + P := by
  have htotal : (∑ x ∈ T, M x) ≤ 24 * (missing T G).card := by
    calc
      _ ≤ ∑ x ∈ T, 24 * (gaps T G x).card := Finset.sum_le_sum hM
      _ = 24 * ∑ x ∈ T, (gaps T G x).card := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (gap_sum g)
  by_cases hd : Due T G z
  · exact Nat.add_le_add htotal (hP hd)
  have hr : 0 < (missing T G).card := by
    by_contra h
    exact hd (full_due g hz (by omega))
  by_cases he : ∃ x ∈ T, 0 < M x ∧ ¬ G.L z x
  · obtain ⟨x, hx, hp, hn⟩ := he
    have hs := Finset.sum_le_sum
      (s := T.erase x) (f := M) (g := fun u => 24 * (gaps T G u).card)
      (fun u hu => hM u (Finset.mem_of_mem_erase hu))
    have hx' := hstrict x hx hp hn
    have ht : (∑ u ∈ T, 24 * (gaps T G u).card) ≤
        24 * (missing T G).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (gap_sum g)
    rw [← Finset.add_sum_erase T M hx]
    rw [← Finset.add_sum_erase T (fun u => 24 * (gaps T G u).card) hx] at ht
    omega
  · by_cases hp : ∃ x ∈ T, 0 < M x
    · obtain ⟨x, hx, hpx⟩ := hp
      have hl : G.L z x := by
        by_contra hn
        exact he ⟨x, hx, hpx, hn⟩
      have hsingle : (∑ u ∈ T, M u) = M x := by
        refine Finset.sum_eq_single_of_mem x hx ?_
        intro u hu hux
        by_contra hne
        have hpu : 0 < M u := Nat.pos_of_ne_zero hne
        have hlu : G.L z u := by
          by_contra hn
          exact he ⟨u, hu, hpu, hn⟩
        exact hux (g.uniq _ _ _ hlu hl)
      have hlt : (gaps T G x).card < (missing T G).card := by
        have hle := Finset.card_le_card (gap_subset g x)
        have hne : (gaps T G x).card ≠ (missing T G).card :=
          fun eq => hd ⟨x, hx, hl, hpos x hx hpx, eq⟩
        omega
      rw [hsingle]
      have := hM x hx
      omega
    · have hzero : (∑ x ∈ T, M x) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        exact Nat.eq_zero_of_not_pos (fun h => hp ⟨x, hx, h⟩)
      rw [hzero]
      omega

private def firstPay (b : ℕ) : ℕ :=
  if b = 3 then 12 else if b = 4 then 6 else 0

private def capacity (b c : ℕ) : ℕ :=
  if 9 < c then 0
  else if b = 3 then
    if c ≤ 4 then 12 else if c = 5 then 6 else 0
  else if b = 4 then
    if c = 4 then 16 else if c = 5 then 12 else if c = 9 then 2 else 3
  else if b = 5 then
    if c = 5 then 18 else if c = 6 then 15 else 6
  else if b = 6 then 15
  else 18

private def specialPay (b : ℕ) : ℕ :=
  if b = 4 then 9 else 12

private theorem specialPay_bounds (b : ℕ) :
    specialPay b ≤ 24 ∧ 24 - specialPay b ≤ 24 ∧
      specialPay b + (24 - specialPay b) = 24 := by
  unfold specialPay
  split <;> omega

private theorem firstPay_le (b : ℕ) : firstPay b ≤ 24 := by
  unfold firstPay
  split_ifs <;> omega

private theorem capacity_le (b c : ℕ) : capacity b c ≤ 24 := by
  unfold capacity
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
private theorem capacity_sum {a b c e : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hbc : b ≤ c) (hce : c ≤ e)
    (hsize : e ≤ 8 ∨ a + b + c + e ≤ 19) :
    24 ≤ firstPay b + capacity b c + capacity c e := by
  by_cases h9 : 9 < e
  · have hb : b = 3 := by omega
    have hc : c ≤ 4 := by omega
    subst b
    have hc9 : ¬ 9 < c := by omega
    simp [firstPay, capacity, hc, hc9, h9]
  have hc9 : ¬ 9 < c := by omega
  have hb3 : 3 ≤ b := by omega
  by_cases hc3 : c = 3
  · have hb : b = 3 := by omega
    subst b
    subst c
    simp [firstPay, capacity, h9]
  by_cases hc4 : c = 4
  · subst c
    have hb : b = 3 ∨ b = 4 := by omega
    rcases hb with rfl | rfl
    · simp [firstPay, capacity, h9]
    · norm_num [firstPay, capacity, h9] <;> split_ifs <;> omega
  by_cases hc5 : c = 5
  · subst c
    have hb : b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hb with rfl | rfl | rfl <;>
      norm_num [firstPay, capacity, h9] <;> split_ifs <;> omega
  by_cases hc6 : c = 6
  · subst c
    have hb : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hb with rfl | rfl | rfl | rfl <;>
      norm_num [firstPay, capacity, h9]
  have hc7 : 7 ≤ c := by omega
  have hc8 : c ≤ 8 := by omega
  have hlast : capacity c e = 18 := by
    unfold capacity
    split_ifs <;> omega
  rw [hlast]
  unfold firstPay capacity
  split_ifs <;> omega

private def Ordinary (T : Finset E) (G : Board E) (z x y : E) : Prop :=
  G.L z x ∧ (G.L y x ∨ deg T G y ≤ (lights T G x).card)

private def HasOrdinary (T : Finset E) (G : Board E) (z : E) : Prop :=
  ∃ x y, G.D x y ∧ Ordinary T G z x y

private def Stop (T : Finset E) (G : Board E) (x y : E) : Prop :=
  deg T G y = 1 ∨
    ∃ p, G.D p y ∧ p ≠ x ∧ (G.D y p ∨ ∃ q, G.D q p ∧ q ≠ y)

private def HighBid (T : Finset E) (G : Board E) (x y : E) (w : ℕ) : Prop :=
  3 ≤ deg T G x ∧
    ((deg T G y < deg T G x ∧ w = 24) ∨
      (deg T G y = deg T G x ∧ w = 12))

private def LowBid (T : Finset E) (G : Board E) (z x y : E) (w : ℕ) : Prop :=
  (missing T G).card = 0 ∧
    (∀ u ∈ T, deg T G u ≤ 2) ∧
    (G.L z x ∨ 2 ≤ deg T G x) ∧
    ¬ G.L y x ∧ Stop T G x y ∧ w = 24

private def PathBid (T : Finset E) (G : Board E) (z x y : E) (w : ℕ) : Prop :=
  0 < (missing T G).card ∧
  ∃ i j k, G.L z i ∧ G.D i j ∧ G.D j k ∧
    2 ≤ (lights T G i).card ∧
    (lights T G i).card < deg T G j ∧
    deg T G j ≤ deg T G k ∧
    ¬ G.L j i ∧ ¬ G.L k j ∧
    ((k ∈ missing T G ∧ G.L k i ∧
      ((x = i ∧ y = j ∧ w = specialPay (deg T G j)) ∨
       (x = j ∧ y = k ∧ w = 24 - specialPay (deg T G j)))) ∨
     (∃ l, G.D k l ∧ deg T G k ≤ deg T G l ∧
       ¬ G.L l k ∧ l ≠ j ∧
       (9 ≤ deg T G l → G.L l i ∧ T.card ≤ 19) ∧
       ((x = i ∧ y = j ∧ w = firstPay (deg T G j)) ∨
        (x = j ∧ y = k ∧ w = capacity (deg T G j) (deg T G k)) ∨
        (x = k ∧ y = l ∧ w = capacity (deg T G k) (deg T G l)))))

private def Bid (T : Finset E) (G : Board E) (z x y : E) (w : ℕ) : Prop :=
  Due T G z ∧ G.D x y ∧
    ((Ordinary T G z x y ∧ w = 24) ∨
      (¬ HasOrdinary T G z ∧
       (HighBid T G x y w ∨ LowBid T G z x y w ∨ PathBid T G z x y w)))

private theorem path_source_ne (g : Good T G z) {x y : E} {w : ℕ}
    (hxy : G.D x y) (hp : PathBid T G z x y w) : x ≠ z := by
  intro hxz
  subst z
  obtain ⟨_, i, j, k, hxi, _, _, _, hab, hbc, _, _, hcases⟩ := hp
  have hyi := g.uniq x y i (g.edge _ _ hxy).2.2.2 hxi
  have hlt : deg T G y < deg T G j := by
    rw [hyi]
    have hc := lights_card g i
    omega
  rcases hcases with ⟨_, _, h | h⟩ | ⟨l, _, hce, _, _, _, h | h | h⟩ <;>
    rw [h.2.1] at hlt <;> omega

private noncomputable def bids (T : Finset E) (G : Board E) (z x y : E) : Finset ℕ :=
  insert 0 ((Finset.range 25).filter (Bid T G z x y))

private theorem bids_nonempty (T : Finset E) (G : Board E) (z x y : E) :
    (bids T G z x y).Nonempty :=
  ⟨0, Finset.mem_insert_self _ _⟩

private noncomputable def price (T : Finset E) (G : Board E) (z x y : E) : ℕ :=
  (bids T G z x y).max' (bids_nonempty T G z x y)

private theorem price_spec (T : Finset E) (G : Board E) (z x y : E) :
    price T G z x y = 0 ∨
      (price T G z x y ≤ 24 ∧ Bid T G z x y (price T G z x y)) := by
  have hm : price T G z x y ∈ bids T G z x y :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with h | h
  · exact Or.inl h
  · obtain ⟨hr, hb⟩ := Finset.mem_filter.mp h
    have := Finset.mem_range.mp hr
    exact Or.inr ⟨by omega, hb⟩

private theorem price_ge {x y : E} {w : ℕ}
    (hw : w ≤ 24) (hb : Bid T G z x y w) :
    w ≤ price T G z x y := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hb⟩)

private noncomputable def row (T : Finset E) (G : Board E) (z x : E) : ℕ :=
  ∑ y ∈ T, price T G z x y

private noncomputable def sent (T : Finset E) (G : Board E) (z : E) : ℕ :=
  ∑ x ∈ T, row T G z x

private theorem row_ge (g : Good T G z) {x y : E} {w : ℕ}
    (hw : w ≤ 24) (hb : Bid T G z x y w) :
    w ≤ row T G z x := by
  exact (price_ge hw hb).trans (Finset.single_le_sum
    (f := price T G z x) (fun _ _ => Nat.zero_le _) (g.edge _ _ hb.2.1).2.1)

private theorem sent_ge {x : E} (hx : x ∈ T) :
    row T G z x ≤ sent T G z :=
  Finset.single_le_sum (f := row T G z) (fun _ _ => Nat.zero_le _) hx

private theorem sent_ge_two {x y : E} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    row T G z x + row T G z y ≤ sent T G z := by
  have hs := Finset.sum_le_sum_of_subset
    (f := row T G z) (show ({x, y} : Finset E) ⊆ T by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
  simpa [sent, hne] using hs

private theorem sent_ge_three {x y w : E} (hx : x ∈ T) (hy : y ∈ T) (hw : w ∈ T)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    row T G z x + row T G z y + row T G z w ≤ sent T G z := by
  have hs := Finset.sum_le_sum_of_subset
    (f := row T G z) (show ({x, y, w} : Finset E) ⊆ T by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption)
  simpa [sent, hxy, hxw, hyw, add_assoc] using hs

private theorem high_nondecreasing (g : Good T G z)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z) (hs : sent T G z < 24)
    {x y : E} (hxy : G.D x y) (hx : 3 ≤ deg T G x) :
    deg T G x ≤ deg T G y := by
  by_contra h
  have hlt : deg T G y < deg T G x := by omega
  have hr := row_ge g (x := x) (y := y) (w := 24) le_rfl
    ⟨hd, hxy, Or.inr ⟨ho, Or.inl ⟨hx, Or.inl ⟨hlt, rfl⟩⟩⟩⟩
  have ht := sent_ge (G := G) (z := z) (g.edge _ _ hxy).1
  omega

private theorem high_half (g : Good T G z)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z)
    {x y : E} (hxy : G.D x y) (hx : 3 ≤ deg T G x)
    (he : deg T G x = deg T G y) :
    12 ≤ row T G z x :=
  row_ge g (x := x) (y := y) (w := 12) (by decide)
    ⟨hd, hxy, Or.inr ⟨ho, Or.inl ⟨hx, Or.inr ⟨he.symm, rfl⟩⟩⟩⟩

private theorem no_two_equal (g : Good T G z)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z) (hs : sent T G z < 24)
    {x y w : E} (hxy : G.D x y) (hyw : G.D y w) (hx : 3 ≤ deg T G x)
    (he : deg T G x = deg T G y) (he' : deg T G y = deg T G w) : False := by
  have h1 := high_half g hd ho hxy hx he
  have h2 := high_half g hd ho hyw (by omega) he'
  have h3 := sent_ge_two (G := G) (z := z) (g.edge _ _ hxy).1
    (g.edge _ _ hxy).2.1 (g.edge _ _ hxy).2.2.1
  omega

private theorem full_out (hr : (missing T G).card = 0) {x : E} (hx : x ∈ T) :
    ∃ y ∈ T, G.D x y := by
  by_contra h
  have hm : x ∈ missing T G := Finset.mem_filter.mpr
    ⟨hx, fun y hy hxy => h ⟨y, hy, hxy⟩⟩
  have := Finset.card_pos.mpr ⟨x, hm⟩
  omega

private theorem full_low (g : Good T G z)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z) (hs : sent T G z < 24)
    (hr : (missing T G).card = 0) :
    ∀ x ∈ T, deg T G x ≤ 2 := by
  intro x hx
  by_contra h
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T (deg T G) ⟨x, hx⟩
  have hxu := hmax x hx
  obtain ⟨v, hv, huv⟩ := full_out hr hu
  obtain ⟨w, hw, hvw⟩ := full_out hr hv
  have huv' := high_nondecreasing g hd ho hs huv (by omega)
  have hvw' := high_nondecreasing g hd ho hs hvw (by omega)
  have hwu := hmax w hw
  exact no_two_equal g hd ho hs huv hvw (by omega) (by omega) (by omega)

private theorem exists_stop [Nonempty E] (g : Good T G z)
    (hr : (missing T G).card = 0)
    (hlow : ∀ x ∈ T, deg T G x ≤ 2)
    {i : E} (hi : i ∈ T) (hzi : G.D z i) (hi1 : deg T G i = 1) :
    ∃ x y, G.D x y ∧ (G.L z x ∨ 2 ≤ deg T G x) ∧
      ¬ G.L y x ∧ Stop T G x y := by
  classical
  let X := T.filter fun x =>
    x = i ∨ (deg T G x = 2 ∧ ¬ ∃ p, G.D x p ∧ G.D p x)
  have hiX : i ∈ X := Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩
  have hXT : X ⊆ T := Finset.filter_subset _ _
  have hpositive : ∀ x ∈ X, 0 < deg T G x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h | h
    · subst x
      omega
    · omega
  have hnrec : ∀ x ∈ X, ∀ y, G.D x y → ¬ G.D y x := by
    intro x hx y hxy hyx
    rcases (Finset.mem_filter.mp hx).2 with h | h
    · subst x
      have hzmem : z ∈ preds T G i :=
        Finset.mem_filter.mpr ⟨(g.edge _ _ hzi).1, hzi⟩
      have hymem : y ∈ preds T G i :=
        Finset.mem_filter.mpr ⟨(g.edge _ _ hyx).1, hyx⟩
      have he : preds T G i = {z} := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          have hsub : ({z, u} : Finset E) ⊆ preds T G i := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          change (preds T G i).card = 1 at hi1
          by_cases huz : z = u
          · simp [huz]
          · simp [huz, hi1] at hc
        · simpa [deg] using hi1.ge
      rw [he, Finset.mem_singleton] at hymem
      subst y
      exact g.noPair i hzi hxy
    · exact h.2 ⟨y, hxy, hyx⟩
  have hnl : ∀ x ∈ X, ∀ y, G.D x y → ¬ G.L y x := by
    intro x hx y hxy hly
    obtain ⟨w, hw, hyw⟩ := full_out hr (g.edge _ _ hxy).2.1
    have he := g.uniq y w x (g.edge _ _ hyw).2.2.2 hly
    subst w
    exact hnrec x hx y hxy hyw
  have hqual : ∀ x ∈ X, G.L z x ∨ 2 ≤ deg T G x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h | h
    · subst x
      exact Or.inl (g.edge _ _ hzi).2.2.2
    · exact Or.inr h.1.ge
  by_contra hnone
  have hnostop : ∀ x ∈ X, ∀ y, G.D x y → ¬ Stop T G x y := by
    intro x hx y hxy hstop
    exact hnone ⟨x, y, hxy, hqual x hx, hnl x hx y hxy, hstop⟩
  have hout : ∀ x ∈ X, ∃ y, G.D x y := by
    intro x hx
    obtain ⟨y, _, hy⟩ := full_out hr (hXT hx)
    exact ⟨y, hy⟩
  choose! f hf using hout
  have hmap : ∀ x ∈ X, f x ∈ X.erase i := by
    intro x hx
    have hxy := hf x hx
    have hy := (g.edge _ _ hxy).2.1
    have hp : 0 < deg T G (f x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hXT hx, hxy⟩⟩
    have hne : deg T G (f x) ≠ 1 :=
      fun he => hnostop x hx _ hxy (Or.inl he)
    have hle := hlow _ hy
    have htwo : deg T G (f x) = 2 := by omega
    have hni : f x ≠ i := by
      intro he
      rw [he] at htwo
      omega
    refine Finset.mem_erase.mpr ⟨hni, Finset.mem_filter.mpr
      ⟨hy, Or.inr ⟨htwo, ?_⟩⟩⟩
    rintro ⟨p, hyp, hpy⟩
    have hpx : p ≠ x := by
      intro he
      subst p
      exact hnrec x hx _ hxy hyp
    exact hnostop x hx _ hxy (Or.inr ⟨p, hpy, hpx, Or.inl hyp⟩)
  have hinj : Set.InjOn f (X : Set E) := by
    intro x hx p hp he
    by_contra hxp
    have hpy : G.D p (f x) := by rw [he]; exact hf p hp
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (hpositive p hp)
    have hqp := (Finset.mem_filter.mp hq).2
    have hstop : Stop T G x (f x) := by
      refine Or.inr ⟨p, hpy, Ne.symm hxp, ?_⟩
      by_cases hqf : q = f x
      · subst q
        exact Or.inl hqp
      · exact Or.inr ⟨q, hqp, hqf⟩
    exact hnostop x hx _ (hf x hx) hstop
  have hsub : X.image f ⊆ X.erase i := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hmap x hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  exact (Finset.card_erase_lt_of_mem hiX).not_ge hc

private theorem full_payment [Nonempty E] (g : Good T G z) (hz : z ∈ T)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z)
    (hr : (missing T G).card = 0) : 24 ≤ sent T G z := by
  by_contra h
  have hs : sent T G z < 24 := by omega
  have hlow := full_low g hd ho hs hr
  obtain ⟨i, hi, hzi⟩ := full_out hr hz
  obtain ⟨j, hj, hij⟩ := full_out hr hi
  have hli := (g.edge _ _ hzi).2.2.2
  have hlt : (lights T G i).card < deg T G j := by
    by_contra hle
    exact ho ⟨i, j, hij, hli, Or.inr (by omega)⟩
  have hpi : 0 < deg T G i :=
    Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzi⟩⟩
  have hci := lights_card g i
  have hlj := hlow j hj
  have hi1 : deg T G i = 1 := by omega
  obtain ⟨x, y, hxy, hqual, hnl, hstop⟩ := exists_stop g hr hlow hi hzi hi1
  have hb : Bid T G z x y 24 :=
    ⟨hd, hxy, Or.inr ⟨ho, Or.inr (Or.inl ⟨hr, hlow, hqual, hnl, hstop, rfl⟩)⟩⟩
  have hrow := row_ge g le_rfl hb
  have ht := sent_ge (G := G) (z := z) (g.edge _ _ hxy).1
  omega

private theorem four_bound (g : Good T G z) {i j k l : E}
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (lights T G i).card + deg T G j + deg T G k + deg T G l ≤ T.card := by
  have hsub : ({i, j, k, l} : Finset E) ⊆ T := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hs := (Finset.sum_le_sum_of_subset
    (f := fun u => (lights T G u).card) hsub).trans (lights_sum g)
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, hij, hik, hil, hjk, hjl, hkl, or_self,
    not_false_eq_true] at hs
  have hj' := lights_card g j
  have hk' := lights_card g k
  have hl' := lights_card g l
  omega

private theorem partial_payment (g : Good T G z)
    (hd : Due T G z) (ho : ¬ HasOrdinary T G z)
    (hr : 0 < (missing T G).card) : 24 ≤ sent T G z := by
  by_contra h
  have hs : sent T G z < 24 := by omega
  obtain ⟨i, hi, hzi, hpi, he⟩ := hd
  have hd : Due T G z := ⟨i, hi, hzi, hpi, he⟩
  obtain ⟨j, hj, dij⟩ := due_out g hi he
  have hij := (g.edge _ _ dij).2.2.1
  have hci := lights_card g i
  have ha : 2 ≤ (lights T G i).card := by omega
  have hab : (lights T G i).card < deg T G j := by
    by_contra hle
    exact ho ⟨i, j, dij, hzi, Or.inr (by omega)⟩
  have hji : ¬ G.L j i :=
    fun hli => ho ⟨i, j, dij, hzi, Or.inl hli⟩
  have hj3 : 3 ≤ deg T G j := by omega
  have hjout : ∃ k ∈ T, G.D j k := by
    by_contra hn
    have hm : j ∈ missing T G :=
      Finset.mem_filter.mpr ⟨hj, fun k hk hdk => hn ⟨k, hk, hdk⟩⟩
    exact hji (due_missing g he hm)
  obtain ⟨k, hk, djk⟩ := hjout
  have hjk := (g.edge _ _ djk).2.2.1
  have hbc := high_nondecreasing g hd ho hs djk hj3
  have hk3 : 3 ≤ deg T G k := by omega
  have hik : i ≠ k := by
    intro h
    subst k
    omega
  have hkj : ¬ G.L k j := by
    intro hl
    by_cases hm : k ∈ missing T G
    · exact hij (g.uniq k i j (due_missing g he hm) hl)
    · have hout : ∃ u ∈ T, G.D k u := by
        by_contra hn
        exact hm (Finset.mem_filter.mpr ⟨hk, fun u hu hdu => hn ⟨u, hu, hdu⟩⟩)
      obtain ⟨u, hu, dku⟩ := hout
      have heq := g.uniq k u j (g.edge _ _ dku).2.2.2 hl
      subst u
      have hcb := high_nondecreasing g hd ho hs dku hk3
      exact no_two_equal g hd ho hs djk dku hj3 (by omega) (by omega)
  by_cases hm : k ∈ missing T G
  · have hki := due_missing g he hm
    have hb := specialPay_bounds (deg T G j)
    have bid1 : Bid T G z i j (specialPay (deg T G j)) :=
      ⟨hd, dij, Or.inr ⟨ho, Or.inr (Or.inr
        ⟨hr, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj,
          Or.inl ⟨hm, hki, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩)⟩⟩
    have bid2 : Bid T G z j k (24 - specialPay (deg T G j)) :=
      ⟨hd, djk, Or.inr ⟨ho, Or.inr (Or.inr
        ⟨hr, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj,
          Or.inl ⟨hm, hki, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩)⟩⟩
    have h1 := row_ge g hb.1 bid1
    have h2 := row_ge g hb.2.1 bid2
    have h3 := sent_ge_two (G := G) (z := z) hi hj hij
    omega
  have hkout : ∃ l ∈ T, G.D k l := by
    by_contra hn
    exact hm (Finset.mem_filter.mpr ⟨hk, fun l hl hdl => hn ⟨l, hl, hdl⟩⟩)
  obtain ⟨l, hl, dkl⟩ := hkout
  have hkl := (g.edge _ _ dkl).2.2.1
  have hce := high_nondecreasing g hd ho hs dkl hk3
  have hl3 : 3 ≤ deg T G l := by omega
  have hil : i ≠ l := by
    intro h
    subst l
    omega
  have hjl : j ≠ l := by
    intro h
    subst l
    exact hkj (g.edge _ _ dkl).2.2.2
  have hlk : ¬ G.L l k := by
    intro hll
    by_cases hm' : l ∈ missing T G
    · exact hik (g.uniq _ _ _ (due_missing g he hm') hll)
    · have hout : ∃ u ∈ T, G.D l u := by
        by_contra hn
        exact hm' (Finset.mem_filter.mpr ⟨hl, fun u hu hdu => hn ⟨u, hu, hdu⟩⟩)
      obtain ⟨u, hu, dlu⟩ := hout
      have heq := g.uniq l u k (g.edge _ _ dlu).2.2.2 hll
      subst u
      have hec := high_nondecreasing g hd ho hs dlu hl3
      exact no_two_equal g hd ho hs dkl dlu hk3 (by omega) (by omega)
  have hfour := four_bound g hi hj hk hl hij hik hil hjk hjl hkl
  have hlarge : 9 ≤ deg T G l → G.L l i ∧ T.card ≤ 19 := by
    intro h9
    have hn : T.card ≤ 19 := by
      rcases g.small with hn | hn
      · exact hn
      · have := hn l hl
        omega
    refine ⟨due_missing g he ?_, hn⟩
    refine Finset.mem_filter.mpr ⟨hl, ?_⟩
    intro u hu dlu
    have heu := high_nondecreasing g hd ho hs dlu hl3
    have hlu := (g.edge _ _ dlu).2.2.1
    have hiu : i ≠ u := by
      intro e
      subst u
      omega
    have hju : j ≠ u := by
      intro e
      subst u
      omega
    have hku : k ≠ u := by
      intro e
      subst u
      exact hlk (g.edge _ _ dlu).2.2.2
    have hfour' := four_bound g hi hj hl hu hij hil hiu hjl hju hlu
    omega
  have hsize : deg T G l ≤ 8 ∨
      (lights T G i).card + deg T G j + deg T G k + deg T G l ≤ 19 := by
    rcases g.small with hn | hn
    · exact Or.inr (hfour.trans hn)
    · exact Or.inl (hn l hl)
  have hcap := capacity_sum ha hab hbc hce hsize
  have bid1 : Bid T G z i j (firstPay (deg T G j)) :=
    ⟨hd, dij, Or.inr ⟨ho, Or.inr (Or.inr
      ⟨hr, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj,
        Or.inr ⟨l, dkl, hce, hlk, Ne.symm hjl, hlarge,
          Or.inl ⟨rfl, rfl, rfl⟩⟩⟩)⟩⟩
  have bid2 : Bid T G z j k (capacity (deg T G j) (deg T G k)) :=
    ⟨hd, djk, Or.inr ⟨ho, Or.inr (Or.inr
      ⟨hr, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj,
        Or.inr ⟨l, dkl, hce, hlk, Ne.symm hjl, hlarge,
          Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩)⟩⟩
  have bid3 : Bid T G z k l (capacity (deg T G k) (deg T G l)) :=
    ⟨hd, dkl, Or.inr ⟨ho, Or.inr (Or.inr
      ⟨hr, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj,
        Or.inr ⟨l, dkl, hce, hlk, Ne.symm hjl, hlarge,
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩)⟩⟩
  have h1 := row_ge g (firstPay_le _) bid1
  have h2 := row_ge g (capacity_le _ _) bid2
  have h3 := row_ge g (capacity_le _ _) bid3
  have h4 := sent_ge_three (G := G) (z := z) hi hj hk hij hik hjk
  omega

private theorem payment_bound [Nonempty E] (g : Good T G z) (hz : z ∈ T)
    (hd : Due T G z) : 24 ≤ sent T G z := by
  by_cases ho : HasOrdinary T G z
  · obtain ⟨x, y, hxy, hord⟩ := ho
    have hb : Bid T G z x y 24 := ⟨hd, hxy, Or.inl ⟨hord, rfl⟩⟩
    exact (row_ge g le_rfl hb).trans (sent_ge (g.edge _ _ hxy).1)
  by_cases hr : (missing T G).card = 0
  · exact full_payment g hz hd ho hr
  · exact partial_payment g hd ho (Nat.pos_of_ne_zero hr)

end Finite

section Geometry

variable {d : ℕ} {K : Set (Fin d → ℝ)} {T : Finset (Fin d → ℝ)}
  {t s x y z : Fin d → ℝ}

private theorem mem_translate_iff {U : Set (Fin d → ℝ)} {u a : Fin d → ℝ} :
    u ∈ U + {a} ↔ u - a ∈ U := by
  constructor
  · rintro ⟨v, hv, b, hb, rfl⟩
    have : b = a := Set.mem_singleton_iff.mp hb
    subst b
    simpa using hv
  · intro h
    exact ⟨u - a, h, a, rfl, sub_add_cancel _ _⟩

private theorem boundary_ne (hK : IsConvexBody K)
    (hx : x ∈ frontier K) (ht : t ∈ interior K) : x ≠ t := by
  rw [hK.frontier_eq_sdiff] at hx
  exact fun he => hx.2 (he.symm ▸ ht)

private theorem arrow_light (hK : IsConvexBody K)
    (hx : x ∈ frontier K) (ht : t ∈ interior K)
    (ha : Steps.hasArrow (interior K) t x y) : Steps.hasLight K t x y := by
  refine ⟨ha.1, sub_ne_zero.mpr (Ne.symm (boundary_ne hK hx ht)), 1, by norm_num, ?_⟩
  rw [one_smul, show y + (t - x) = t + y - x by abel]
  exact ha.2

private theorem light_unique (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (ht : t ∈ interior K) {u v w : Fin d → ℝ}
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (hl : Steps.hasLight K t u v) (hl' : Steps.hasLight K t u w) : v = w := by
  have hself := illuminates_sub_of_mem_interior (boundary_ne hK (hT hu) ht) ht
  rcases hn (t - u) u hu v hv w hw hself hl.2 hl'.2 with h | h | h
  · exact (hl.1 h).elim
  · exact (hl'.1 h).elim
  · exact h

private theorem reciprocal_short
    (hxy : Steps.hasArrow (interior K) t x y)
    (hyx : Steps.hasArrow (interior K) t y x) :
    IsShortPair K x y := by
  refine ⟨hxy.1, t + x - y, hyx.2, t + y - x, hxy.2, ?_⟩
  rw [two_smul]
  abel

private theorem degree_multiplicity (ht : t ∈ interior K)
    (hm : ∀ u : Fin d → ℝ, (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hx : x ∈ T) : deg T (board K T t) x ≤ 8 := by
  let H := preds T (board K T t) x
  have hnot : x ∉ H := by
    intro h
    have hd := (Finset.mem_filter.mp h).2
    exact hd.2.2.1 rfl
  have hsub : insert x H ⊆ T.filter (fun i => t + x ∈ interior K + {i}) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact Finset.mem_filter.mpr ⟨hx, mem_translate_iff.mpr (by simpa)⟩
    · obtain ⟨huT, hd⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huT, mem_translate_iff.mpr hd.2.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  have hlt := hm (t + x)
  change H.card ≤ 8
  omega

private theorem good_board (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : ∀ y ∈ T, ¬ IsShortPair K z y) (ht : t ∈ interior K) :
    Good T (board K T t) z := by
  constructor
  · intro u v h
    obtain ⟨hu, hv, ha⟩ := h
    exact ⟨hu, hv, ha.1, hu, hv, arrow_light hK (hT hu) ht ha⟩
  · intro u v h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro u v w h h'
    exact light_unique hK hT hn ht h.1 h.2.1 h'.2.1 h.2.2 h'.2.2
  · intro v h h'
    exact hz v h.2.1 (reciprocal_short h.2.2 h'.2.2)
  · rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (fun u hu => degree_multiplicity ht hm hu)

private theorem reverse_arrow (ht : t ∈ interior K)
    (ha : Steps.hasArrow (interior K) t x y) :
    Steps.hasArrow (interior K) (t + y - x) y x := by
  refine ⟨Ne.symm ha.1, ?_⟩
  rwa [show t + y - x + x - y = t by abel]

private theorem common_translate {p : Fin d → ℝ}
    (hs : s ∈ interior K) (hxy : Steps.hasArrow (interior K) s y x)
    (hxp : Steps.hasArrow (interior K) s p x) (hyp : y ≠ p) :
    IsMarkedTriple K y p x := by
  refine ⟨hyp, hxy.1, hxp.1, s + x, ⟨?_, ?_⟩, ?_⟩
  · exact mem_translate_iff.mpr hxy.2
  · exact mem_translate_iff.mpr hxp.2
  · exact mem_translate_iff.mpr (by simpa using hs)

private theorem displacement_conflict {p : Fin d → ℝ}
    (hdisp : (3 : ℝ) • (y - p) ∉ interior K - interior K)
    (h1 : Steps.hasArrow (interior K) t y p)
    (h2 : Steps.hasArrow (interior K) (t + y - p) p y) : False := by
  apply hdisp
  refine ⟨t + y - p + y - p, h2.2, t + p - y, h1.2, ?_⟩
  rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
  abel

private theorem average_tag_unique (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    {p u : Fin d → ℝ} (hy : y ∈ T) (hp : p ∈ T) (hu : u ∈ T)
    (huy : u ≠ y) (hup : u ≠ p)
    (hsy : s + x - y ∈ interior K) (hsp : s + x - p ∈ interior K)
    (hly : Illuminates K (s + x - y - y) u)
    (hlp : Illuminates K (s + x - p - p) u) : y = p := by
  have hc := convex_illuminating_dirs hK.convex (hT hu) hK.isClosed
  have hav : Illuminates K (s + x - y - p) u := by
    have hav' := hc hly hlp (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    change Illuminates K
      ((1 / 2 : ℝ) • (s + x - y - y) + (1 / 2 : ℝ) • (s + x - p - p)) u at hav'
    rw [show (1 / 2 : ℝ) • (s + x - y - y) + (1 / 2 : ℝ) • (s + x - p - p) =
      s + x - y - p by module] at hav'
    exact hav'
  have hyy : Illuminates K (s + x - y - p) y := by
    rw [show s + x - y - p = s + x - p - y by abel]
    exact illuminates_sub_of_mem_interior (boundary_ne hK (hT hy) hsp) hsp
  have hpp : Illuminates K (s + x - y - p) p :=
    illuminates_sub_of_mem_interior (boundary_ne hK (hT hp) hsy) hsy
  rcases hn _ u hu y hy p hp hav hyy hpp with h | h | h
  · exact (huy h).elim
  · exact (hup h).elim
  · exact h

private noncomputable def payment (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z t x y : Fin d → ℝ) : ℕ :=
  if t ∈ interior K then price T (board K T t) z x y else 0

private noncomputable def received (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z s x : Fin d → ℝ) : ℕ :=
  ∑ y ∈ T, payment K T z (s + (x - y)) x y

private theorem payment_arrow (hp : 0 < payment K T z t x y) :
    t ∈ interior K ∧ (board K T t).D x y := by
  unfold payment at hp
  split at hp
  next ht =>
    rcases price_spec T (board K T t) z x y with h | h
    · omega
    · exact ⟨ht, h.2.2.1⟩
  next => omega

private theorem arrived_arrow (hp : 0 < payment K T z (s + (x - y)) x y) :
    s ∈ interior K ∧ (board K T s).D y x := by
  obtain ⟨ht, hx, hy, hne, hs⟩ := payment_arrow hp
  rw [show s + (x - y) + y - x = s by abel] at hs
  refine ⟨hs, hy, hx, Ne.symm hne, ?_⟩
  rwa [show s + x - y = s + (x - y) by abel]

private theorem received_pos (hp : 0 < received K T z s x) :
    s ∈ interior K ∧ 0 < deg T (board K T s) x := by
  have hex : ∃ y ∈ T, 0 < payment K T z (s + (x - y)) x y := by
    by_contra hn
    have he : received K T z s x = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      exact Nat.eq_zero_of_not_pos (fun h => hn ⟨y, hy, h⟩)
    omega
  obtain ⟨y, hy, hpy⟩ := hex
  obtain ⟨hs, hd⟩ := arrived_arrow hpy
  exact ⟨hs, Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hd⟩⟩⟩

private theorem light_persistence (hK : IsConvexBody K)
    (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    {u : Fin d → ℝ} (hu : Illuminates K (t - u) x) :
    Illuminates K (t + y - x - u) x := by
  have hcl : y ∈ closure (interior K) := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.interior_nonempty]
    exact subset_closure (hK.frontier_subset hy)
  have hc : IsClosed ((fun v : Fin d → ℝ => v - x) ⁻¹'
      closure {w : Fin d → ℝ | Illuminates K w x}) :=
    isClosed_closure.preimage (continuous_id.sub continuous_const)
  have hsub : interior K ⊆ (fun v : Fin d → ℝ => v - x) ⁻¹'
      closure {w : Fin d → ℝ | Illuminates K w x} := by
    intro v hv
    exact subset_closure
      (show Illuminates K (v - x) x from
        illuminates_sub_of_mem_interior (boundary_ne hK hx hv) hv)
  have hv : y - x ∈ closure {w : Fin d → ℝ | Illuminates K w x} :=
    closure_minimal hsub hc hcl
  rw [show t + y - x - u = (t - u) + (y - x) by abel]
  exact illuminates_add_closure hK.convex hx hK.isClosed hu hv

private theorem flag_eligible (hK : IsConvexBody K)
    (ha : Steps.hasArrow (interior K) t x y)
    (hl : Steps.hasLight K t y x) : Steps.IsEligible K x y := by
  refine ⟨ha.1, ?_⟩
  intro f hf _ hfx
  have hadd (a b : Fin d → ℝ) : f (a + b) = f.linear a + f b := by
    exact f.map_vadd b a
  have hsub (a b : Fin d → ℝ) : f.linear (a - b) = f a - f b := by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  obtain ⟨_, r, hr, hmem⟩ := hl.2
  have hnonneg := (hf _ (interior_subset hmem)).1
  rw [add_comm x, hadd, map_smul, hsub, smul_eq_mul, hfx, add_zero] at hnonneg
  have hle : f y ≤ f t := by
    by_contra h
    have hneg : r * (f t - f y) < 0 :=
      mul_neg_of_pos_of_neg hr (sub_neg.mpr (lt_of_not_ge h))
    linarith
  have hupper := (hf _ (interior_subset ha.2)).2
  rw [show t + y - x = (t - x) + y by abel, hadd, hsub, hfx] at hupper
  have hstrict : f (t + y - x) < 1 ∨ f y < f t := by
    by_cases hlt : f (t + y - x) < 1
    · exact Or.inl hlt
    right
    by_contra h
    have he : f y = f t := le_antisymm hle (le_of_not_gt h)
    have htop : f (t + y - x) = 1 := by
      rw [show t + y - x = (t - x) + y by abel, hadd, hsub, hfx] at hlt ⊢
      linarith
    let v := t + y - x
    have hv : v ∈ interior K := ha.2
    have hopen : IsOpen {a : ℝ | v + a • (v - x) ∈ interior K} :=
      isOpen_interior.preimage (continuous_const.add
        (continuous_id.smul continuous_const))
    have hzero : (0 : ℝ) ∈ {a : ℝ | v + a • (v - x) ∈ interior K} := by
      simpa using hv
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    have hb : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hm : v + (ε / 2) • (v - x) ∈ interior K := hball hb
    have hu := (hf _ (interior_subset hm)).2
    have hv1 : f v = 1 := htop
    rw [add_comm v, hadd, map_smul, hsub, smul_eq_mul, hv1, hfx] at hu
    linarith
  rcases hstrict with h | h
  · rw [show t + y - x = (t - x) + y by abel, hadd, hsub, hfx] at h
    linarith
  · linarith

private def source (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (s x y : Fin d → ℝ) : Board (Fin d → ℝ) :=
  board K T (s + (x - y))

private def Flag (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (s x y : Fin d → ℝ) : Prop :=
  (source K T s x y).L y x

private def Tagged (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (s x : Fin d → ℝ) (B : Finset (Fin d → ℝ)) (y : Fin d → ℝ) : Prop :=
  ∃ u ∈ B, (source K T s x y).L y u

private theorem tag_count (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (s x : Fin d → ℝ) (B : Finset (Fin d → ℝ)) :
    ((preds T (board K T s) x).filter (Tagged K T s x B)).card ≤ B.card := by
  classical
  let A := (preds T (board K T s) x).filter (Tagged K T s x B)
  have hex : ∀ y ∈ A, ∃ u ∈ B, (source K T s x y).L y u := by
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  choose! f hf using hex
  have hsub : A.image f ⊆ B := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact (hf y hy).1
  have hinj : Set.InjOn f (A : Set (Fin d → ℝ)) := by
    intro y hy p hp he
    have hy' := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hly := (hf y hy).2
    have hlp := (hf p hp).2
    rw [← he] at hlp
    have h1 : Illuminates K (s + x - y - y) (f y) := by
      rw [show s + x - y - y = s + (x - y) - y by abel]
      exact hly.2.2.2
    have h2 : Illuminates K (s + x - p - p) (f y) := by
      rw [show s + x - p - p = s + (x - p) - p by abel]
      exact hlp.2.2.2
    exact average_tag_unique hK hT hn hy'.1 hp'.1 hly.2.1
      (Ne.symm hly.2.2.1) (Ne.symm hlp.2.2.1)
      hy'.2.2.2 hp'.2.2.2 h1 h2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc

private theorem flag_count (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (s x : Fin d → ℝ) :
    ((preds T (board K T s) x).filter (Flag K T s x)).card ≤ 1 := by
  have h := tag_count hK hT hn s x {x}
  have he : Tagged K T s x {x} = Flag K T s x := by
    funext y
    apply propext
    simp [Tagged, Flag]
  rw [he, Finset.card_singleton] at h
  exact h

private theorem source_degree (hs : s ∈ interior K)
    (hy : (board K T s).D y x) :
    deg T (source K T s x y) y = deg T (board K T s) x := by
  have hx0 : x ∉ preds T (board K T s) x := by
    intro h
    exact (Finset.mem_filter.mp h).2.2.2.1 rfl
  have hy0 : y ∉ preds T (source K T s x y) y := by
    intro h
    exact (Finset.mem_filter.mp h).2.2.2.1 rfl
  have he : insert y (preds T (source K T s x y) y) =
      insert x (preds T (board K T s) x) := by
    ext u
    by_cases huy : u = y
    · subst u
      exact iff_of_true (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy.1, hy⟩))
    by_cases hux : u = x
    · subst u
      have hd : (source K T s x y).D x y := by
        refine ⟨hy.2.1, hy.1, Ne.symm hy.2.2.1, ?_⟩
        rwa [show s + (x - y) + y - x = s by abel]
      exact iff_of_true
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy.2.1, hd⟩))
        (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, preds, Finset.mem_filter, source, board,
      Steps.hasArrow, ne_eq, huy, hux, hy.1, hy.2.1,
      show s + (x - y) + y - u = s + x - u by abel]
  have hc := congrArg Finset.card he
  rw [Finset.card_insert_of_notMem hy0, Finset.card_insert_of_notMem hx0] at hc
  unfold deg
  omega

private theorem source_other {p : Fin d → ℝ}
    (hy : (board K T s).D y x) (hp : (board K T s).D p x)
    (hne : p ≠ y) : (source K T s x y).D p y := by
  refine ⟨hp.1, hy.1, hne, ?_⟩
  rw [show s + (x - y) + y - p = s + x - p by abel]
  exact hp.2.2.2

private theorem transfer_light (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hy : (board K T s).D y x)
    {u : Fin d → ℝ} (hu : (source K T s x y).L u x) :
    (board K T s).L u x := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
  have h := light_persistence hK (hT hu.2.1) (hT hy.1) hu.2.2.2
  rw [show s + (x - y) + y - x - u = s - u by abel] at h
  exact h

private theorem transfer_gap (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (g : Good T (source K T s x y) z)
    (hy : (board K T s).D y x)
    {u : Fin d → ℝ} (hu : (source K T s x y).L u x)
    (hne : u ≠ y) : u ∈ gaps T (board K T s) x := by
  refine Finset.mem_filter.mpr ⟨hu.1, transfer_light hK hT hy hu, ?_⟩
  intro hd
  have hd' := source_other hy hd hne
  exact hy.2.2.1 (g.uniq _ _ _ (g.edge _ _ hd').2.2.2 hu)

private theorem transfer_card (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (g : Good T (source K T s x y) z)
    (hy : (board K T s).D y x) :
    (lights T (source K T s x y) x).card ≤
      (gaps T (board K T s) x).card + (if Flag K T s x y then 1 else 0) := by
  let A := lights T (source K T s x y) x
  let B := gaps T (board K T s) x
  have hsub : A.erase y ⊆ B := by
    intro u hu
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
    exact transfer_gap hK hT g hy (Finset.mem_filter.mp hu).2 hne
  have hc := Finset.card_le_card hsub
  by_cases hf : Flag K T s x y
  · have hym : y ∈ A := Finset.mem_filter.mpr ⟨hy.1, hf⟩
    rw [Finset.card_erase_of_mem hym] at hc
    rw [if_pos hf]
    change A.card ≤ B.card + 1
    omega
  · have hym : y ∉ A := fun h => hf (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hym] at hc
    rw [if_neg hf, add_zero]
    exact hc

private theorem receipt_le_degree (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z s x : Fin d → ℝ) :
    received K T z s x ≤ 24 * deg T (board K T s) x := by
  let W := fun y => payment K T z (s + (x - y)) x y
  have hb : ∀ y, W y ≤ 24 := by
    intro y
    unfold W payment
    split
    · rcases price_spec T (board K T (s + (x - y))) z x y with h | h
      · omega
      · exact h.1
    · omega
  have he : received K T z s x = ∑ y ∈ preds T (board K T s) x, W y := by
    unfold received preds
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases hd : (board K T s).D y x
    · rw [if_pos hd]
    · rw [if_neg hd]
      exact Nat.eq_zero_of_not_pos (fun h => hd (arrived_arrow h).2)
  rw [he]
  calc
    _ ≤ ∑ _y ∈ preds T (board K T s) x, 24 :=
      Finset.sum_le_sum (fun y _ => hb y)
    _ = _ := by simp [deg, Nat.mul_comm]

private theorem receipt_positive_gap (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hp : 0 < payment K T z (s + (x - y)) x y) :
    0 < (gaps T (board K T s) x).card ∧
      (¬ (board K T s).L z x → 2 ≤ (gaps T (board K T s) x).card) := by
  obtain ⟨ht, hd⟩ := payment_arrow hp
  obtain ⟨hs, hy⟩ := arrived_arrow hp
  let A := source K T s x y
  have g : Good T A z := good_board hK hT hn hm hshort ht
  have hc := transfer_card hK hT g hy
  have hl := lights_card g x
  have hb : Bid T A z x y (price T A z x y) := by
    unfold payment at hp
    rw [if_pos ht] at hp
    rcases price_spec T A z x y with h | h
    · change 0 < price T A z x y at hp
      omega
    · exact h.2
  change (lights T A x).card ≤
    (gaps T (board K T s) x).card + (if Flag K T s x y then 1 else 0) at hc
  have hdist : A.L z x →
      0 < (gaps T (board K T s) x).card ∧
        (¬ (board K T s).L z x → 2 ≤ (gaps T (board K T s) x).card) := by
    intro hzx
    refine ⟨?_, fun hn' => (hn' (transfer_light hK hT hy hzx)).elim⟩
    by_cases hzy : z = y
    · subst y
      obtain ⟨i, hi, hzi, hpi, he⟩ := hb.1
      have hei := g.uniq _ _ _ hzi hzx
      subst i
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpi
      have hud := (Finset.mem_filter.mp hu).2
      have huz : u ≠ z := by
        intro he'
        subst u
        exact g.noPair x hud hd
      exact Finset.card_pos.mpr
        ⟨u, transfer_gap hK hT g hy (g.edge _ _ hud).2.2.2 huz⟩
    · exact Finset.card_pos.mpr ⟨z, transfer_gap hK hT g hy hzx hzy⟩
  have hhigh : 3 ≤ deg T A x →
      0 < (gaps T (board K T s) x).card ∧
        (¬ (board K T s).L z x → 2 ≤ (gaps T (board K T s) x).card) := by
    intro hx3
    split at hc <;> constructor <;> intros <;> omega
  rcases hb.2.2 with hord | ⟨ho, hh | hlow | hpath⟩
  · exact hdist hord.1.1
  · exact hhigh hh.1
  · rcases hlow with ⟨_, _, hqual, hnf, _⟩
    rcases hqual with hzx | hx2
    · exact hdist hzx
    · have hf : ¬ Flag K T s x y := hnf
      rw [if_neg hf] at hc
      constructor <;> intros <;> omega
  · obtain ⟨_, i, j, k, hzi, dij, djk, ha, hab, hbc, _, _, hcases⟩ := hpath
    rcases hcases with ⟨_, _, h | h⟩ | ⟨l, _, _, _, _, _, h | h | h⟩
    · apply hdist
      rw [h.1]
      exact hzi
    · apply hhigh
      rw [h.1]
      omega
    · apply hdist
      rw [h.1]
      exact hzi
    · apply hhigh
      rw [h.1]
      omega
    · apply hhigh
      rw [h.1]
      omega

private theorem receipt_gap_summary (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hp : 0 < received K T z s x) :
    0 < (gaps T (board K T s) x).card ∧
      (¬ (board K T s).L z x → 2 ≤ (gaps T (board K T s) x).card) := by
  have hex : ∃ y ∈ T, 0 < payment K T z (s + (x - y)) x y := by
    by_contra hn'
    have he : received K T z s x = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      exact Nat.eq_zero_of_not_pos (fun h => hn' ⟨y, hy, h⟩)
    omega
  obtain ⟨y, hy, hpy⟩ := hex
  exact receipt_positive_gap hK hT hn hm hshort hpy

private structure Site (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z s x : Fin d → ℝ) : Prop where
  body : IsConvexBody K
  boundary : (T : Set (Fin d → ℝ)) ⊆ frontier K
  noTriple : NoLitTriple K (T : Set (Fin d → ℝ))
  mult : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
    (T.filter (fun i => u ∈ interior K + {i})).card < 10
  distinguished : z ∈ T
  short : ∀ y ∈ T, ¬ IsShortPair K z y
  disp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
    IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K
  inside : s ∈ interior K
  middle : x ∈ T

private theorem source_good (C : Site K T z s x)
    (hy : (board K T s).D y x) :
    Good T (source K T s x y) z := by
  have ht : s + (x - y) ∈ interior K := by
    rw [show s + (x - y) = s + x - y by abel]
    exact hy.2.2.2
  exact good_board C.body C.boundary C.noTriple C.mult C.short ht

private theorem arrival_bid
    (hw : 0 < payment K T z (s + (x - y)) x y) :
    Bid T (source K T s x y) z x y (payment K T z (s + (x - y)) x y) ∧
      payment K T z (s + (x - y)) x y ≤ 24 := by
  have ht := (payment_arrow hw).1
  unfold payment at hw ⊢
  rw [if_pos ht] at hw ⊢
  rcases price_spec T (board K T (s + (x - y))) z x y with h | h
  · omega
  · exact ⟨h.2, h.1⟩

private theorem received_eq_preds (K : Set (Fin d → ℝ))
    (T : Finset (Fin d → ℝ)) (z s x : Fin d → ℝ) :
    received K T z s x =
      ∑ y ∈ preds T (board K T s) x, payment K T z (s + (x - y)) x y := by
  unfold received preds
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro y hy
  by_cases hd : (board K T s).D y x
  · rw [if_pos hd]
  · rw [if_neg hd]
    exact Nat.eq_zero_of_not_pos (fun h => hd (arrived_arrow h).2)

private theorem degree_two_options (C : Site K T z s x)
    {p : Fin d → ℝ} (hy : (board K T s).D y x)
    (hp : (board K T s).D p x) (hpy : p ≠ y)
    (h2 : deg T (board K T s) x = 2)
    (hm : (gaps T (board K T s) x).card ≤ 2)
    (he : (gaps T (board K T s) x).card = 2 → ¬ (board K T s).L z x)
    {w : ℕ} (hb : Bid T (source K T s x y) z x y w) :
    Flag K T s x y ∨
      ((missing T (source K T s x y)).card = 0 ∧ x ≠ z ∧
        ((source K T s x y).D y p ∨
          ∃ q, (source K T s x y).D q p ∧ q ≠ y)) := by
  by_cases hf : Flag K T s x y
  · exact Or.inl hf
  right
  let A := source K T s x y
  have g : Good T A z := source_good C hy
  have hdeg : deg T A y = 2 := (source_degree C.inside hy).trans h2
  have hc := transfer_card C.body C.boundary g hy
  rw [if_neg hf, add_zero] at hc
  change (lights T A x).card ≤ (gaps T (board K T s) x).card at hc
  have hl := lights_card g x
  change Bid T A z x y w at hb
  have dxy := hb.2.1
  have dpy : A.D p y := source_other hy hp hpy
  rcases hb.2.2 with hord | ⟨ho, hh | hlow | hpath⟩
  · have hzx := transfer_light C.body C.boundary hy hord.1.1
    rcases hord.1.2 with hflag | hle
    · exact (hf hflag).elim
    · exact (he (by omega) hzx).elim
  · have := hh.1
    omega
  · obtain ⟨hr, hlow, _, _, hstop, _⟩ := hlow
    have hxz : x ≠ z := by
      intro heq
      have hzy := (g.edge _ _ dxy).2.2.2
      rw [heq] at hzy
      obtain ⟨u, hu, dyu⟩ := full_out hr hy.1
      have hu2 := hlow u hu
      have hcy := lights_card g y
      exact ho ⟨y, u, dyu, hzy, Or.inr (by omega)⟩
    refine ⟨hr, hxz, ?_⟩
    rcases hstop with h1 | ⟨u, duy, hux, hu⟩
    · omega
    · have hxp := Ne.symm hp.2.2.1
      have hsub : ({x, p} : Finset (Fin d → ℝ)) ⊆ preds T A y := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨C.middle, dxy⟩
        · exact Finset.mem_filter.mpr ⟨hp.1, dpy⟩
      have hset : ({x, p} : Finset (Fin d → ℝ)) = preds T A y := by
        apply Finset.eq_of_subset_of_card_le hsub
        change (preds T A y).card = 2 at hdeg
        simp [hxp, hdeg]
      have hum : u ∈ preds T A y :=
        Finset.mem_filter.mpr ⟨(g.edge _ _ duy).1, duy⟩
      rw [← hset] at hum
      have hup : u = p := by simpa [hux] using hum
      subst u
      exact hu
  · obtain ⟨_, i, j, k, _, _, _, ha, hab, hbc, _, _, hcases⟩ := hpath
    rcases hcases with ⟨_, _, h | h⟩ | ⟨l, _, hce, _, _, _, h | h | h⟩
    · rw [h.2.1] at hdeg
      omega
    · rw [h.2.1] at hdeg
      omega
    · rw [h.2.1] at hdeg
      omega
    · rw [h.2.1] at hdeg
      omega
    · rw [h.2.1] at hdeg
      omega

private theorem competitor_gap (C : Site K T z s x)
    {p q : Fin d → ℝ} (hy : (board K T s).D y x)
    (hp : (board K T s).D p x) (hpy : p ≠ y)
    (dqp : (source K T s x y).D q p) (hqy : q ≠ y) :
    q ∈ gaps T (source K T s x p) p := by
  have g := source_good C hy
  have dyp := source_other hp hy (Ne.symm hpy)
  have he : source K T (s + (x - p)) p y = source K T s x y := by
    unfold source
    rw [show s + (x - p) + (p - y) = s + (x - y) by abel]
  have g' : Good T (source K T (s + (x - p)) p y) z := by
    rw [he]
    exact g
  have hl : (source K T (s + (x - p)) p y).L q p := by
    rw [he]
    exact (g.edge _ _ dqp).2.2.2
  exact transfer_gap C.body C.boundary g'
    (show (board K T (s + (x - p))).D y p from dyp) hl hqy

private theorem competitor_not_flag (C : Site K T z s x)
    {p q : Fin d → ℝ} (hp : (board K T s).D p x)
    (hq : q ∈ gaps T (source K T s x p) p)
    {w : ℕ} (hb : Bid T (source K T s x p) z x p w) :
    ¬ Flag K T s x p := by
  let B := source K T s x p
  have g : Good T B z := source_good C hp
  change q ∈ gaps T B p at hq
  change Bid T B z x p w at hb
  obtain ⟨i, hi, hzi, _, he⟩ := hb.1
  have hqi := due_missing g he (gap_subset g p hq)
  have hqp := (Finset.mem_filter.mp hq).2.1
  have hip := g.uniq _ _ _ hqi hqp
  subst i
  intro hf
  change B.L p x at hf
  obtain ⟨u, hu, dpu⟩ := due_out g hp.1 he
  have hux := g.uniq _ _ _ (g.edge _ _ dpu).2.2.2 hf
  subst u
  have hord : HasOrdinary T B z :=
    ⟨p, x, dpu, hzi, Or.inl (g.edge _ _ hb.2.1).2.2.2⟩
  rcases hb.2.2 with h | h
  · exact hp.2.2.1 (g.uniq _ _ _ hzi h.1.1)
  · exact h.1 hord

private theorem degree_two_mate (C : Site K T z s x)
    {p : Fin d → ℝ} (hy : (board K T s).D y x)
    (hp : (board K T s).D p x) (hpy : p ≠ y)
    (h2 : deg T (board K T s) x = 2)
    (hm : (gaps T (board K T s) x).card ≤ 2)
    (he : (gaps T (board K T s) x).card = 2 → ¬ (board K T s).L z x)
    {w v : ℕ} (hb : Bid T (source K T s x y) z x y w)
    (hb' : Bid T (source K T s x p) z x p v)
    (hf : ¬ Flag K T s x y) :
    x ≠ z ∧ (source K T s x y).D y p ∧ ¬ Flag K T s x p := by
  obtain ⟨_, hxz, hstop⟩ :=
    (degree_two_options C hy hp hpy h2 hm he hb).resolve_left hf
  have g := source_good C hy
  have g' := source_good C hp
  have dpy := source_other hy hp hpy
  rcases hstop with dyp | ⟨q, dqp, hqy⟩
  · refine ⟨hxz, dyp, ?_⟩
    intro hfp
    have h1 := flag_eligible C.body dyp.2.2 (g.edge _ _ dpy).2.2.2.2.2
    have h2' := flag_eligible C.body hb'.2.1.2.2 hfp.2.2
    have hyx := Steps.eligible_unique C.body C.boundary C.noTriple
      hy.1 C.middle hp.1 h1 h2'
    exact hy.2.2.1 hyx
  · have hgap := competitor_gap C hy hp hpy dqp hqy
    have hnflag := competitor_not_flag C hp hgap hb'
    have hr := ((degree_two_options C hp hy (Ne.symm hpy) h2 hm he hb').resolve_left
      hnflag).1
    have hpos := Finset.card_pos.mpr ⟨q, gap_subset g' p hgap⟩
    omega

private theorem degree_two_conflict (C : Site K T z s x)
    {p : Fin d → ℝ} (hpy : p ≠ y)
    (h2 : deg T (board K T s) x = 2)
    (hm : (gaps T (board K T s) x).card ≤ 2)
    (he : (gaps T (board K T s) x).card = 2 → ¬ (board K T s).L z x)
    (hw : 0 < payment K T z (s + (x - y)) x y)
    (hv : 0 < payment K T z (s + (x - p)) x p) : False := by
  have hy := (arrived_arrow hw).2
  have hp := (arrived_arrow hv).2
  have hb := (arrival_bid hw).1
  have hb' := (arrival_bid hv).1
  have hnf : ¬ Flag K T s x y := by
    intro hf
    by_cases hf' : Flag K T s x p
    · have hly : Illuminates K (s + x - y - y) x := by
        rw [show s + x - y - y = s + (x - y) - y by abel]
        exact hf.2.2.2
      have hlp : Illuminates K (s + x - p - p) x := by
        rw [show s + x - p - p = s + (x - p) - p by abel]
        exact hf'.2.2.2
      exact hpy (average_tag_unique C.body C.boundary C.noTriple
        hp.1 hy.1 C.middle (Ne.symm hp.2.2.1) (Ne.symm hy.2.2.1)
        hp.2.2.2 hy.2.2.2 hlp hly)
    · exact (degree_two_mate C hp hy (Ne.symm hpy) h2 hm he hb' hb hf').2.2 hf
  obtain ⟨hxz, dyp, hnf'⟩ := degree_two_mate C hy hp hpy h2 hm he hb hb' hnf
  have dpy' := (degree_two_mate C hp hy (Ne.symm hpy) h2 hm he hb' hb hnf').2.1
  have dpy := source_other hy hp hpy
  have hyz : y ≠ z := by
    intro e
    have h := C.short p hp.1
    rw [← e] at h
    exact h (reciprocal_short dyp.2.2 dpy.2.2)
  have hpz : p ≠ z := by
    intro e
    have h := C.short y hy.1
    rw [← e] at h
    exact h (reciprocal_short dpy.2.2 dyp.2.2)
  have hmark := common_translate C.inside hy.2.2 hp.2.2 (Ne.symm hpy)
  have hdisp := C.disp y hy.1 p hp.1 x C.middle hyz hpz hxz hmark
  have hstep : Steps.hasArrow (interior K) (s + (x - y) + y - p) p y := by
    rw [show s + (x - y) + y - p = s + (x - p) by abel]
    exact dpy'.2.2
  exact displacement_conflict hdisp dyp.2.2 hstep

private theorem degree_two_bound (C : Site K T z s x)
    (h2 : deg T (board K T s) x = 2)
    (hm : (gaps T (board K T s) x).card ≤ 2)
    (he : (gaps T (board K T s) x).card = 2 → ¬ (board K T s).L z x) :
    received K T z s x ≤ 24 := by
  by_cases hex : ∃ y ∈ T, 0 < payment K T z (s + (x - y)) x y
  · obtain ⟨y, hy, hw⟩ := hex
    unfold received
    rw [Finset.sum_eq_single_of_mem y hy]
    · exact (arrival_bid hw).2
    · intro p hp hpy
      exact Nat.eq_zero_of_not_pos (degree_two_conflict C hpy h2 hm he hw)
  · have hzero : received K T z s x = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      exact Nat.eq_zero_of_not_pos (fun hw => hex ⟨y, hy, hw⟩)
    omega

private def column (h m : ℕ) : ℕ :=
  if 9 < h then 0
  else if h = 9 then
    if 5 ≤ m then 6 else if m = 4 then 2 else 0
  else if 7 ≤ m then 18
  else if m = 6 then 15
  else if m = 5 then
    if h = 5 then 18 else if h = 6 then 15 else 6
  else if m = 4 then
    if h = 4 then 16 else if h = 5 then 12 else 3
  else if m = 3 then
    if h ≤ 4 then 12 else if h = 5 then 6 else 0
  else 0

set_option maxHeartbeats 4000000 in
private theorem capacity_column {r h m : ℕ}
    (hr : 3 ≤ r) (hrm : r ≤ m) (hmh : m ≤ h)
    (h9 : h = 9 → r ≤ 5) :
    capacity r h ≤ column h m := by
  by_cases hbig : 9 < h
  · simp [capacity, column, hbig]
  by_cases he : h = 9
  · subst h
    have hr5 := h9 rfl
    norm_num [capacity, column]
    split_ifs <;> omega
  have h8 : h ≤ 8 := by omega
  unfold column
  split_ifs <;> try omega
  all_goals
    unfold capacity
    split_ifs <;> omega

private structure Rates (h m : ℕ) (D : Prop) (a b c e : ℕ) : Prop where
  flag : D ∨ h = m → 24 ≤ a + b
  half : h ≤ m + 1 → 12 ≤ a + b
  tie : h = m → 12 ≤ a
  first : D → 2 ≤ m → firstPay h ≤ a
  special : D → 2 ≤ m → specialPay h ≤ a + c
  second : 3 ≤ m → (if m = 3 then 12 else 15) ≤ a + c + e
  later : column h m ≤ a + e
  extra : e ≠ 0 → h = 9 ∧ ¬ D
  total : a * h + b + c * m + e * 8 + (if D then 0 else 24) ≤ 24 * m

private theorem offer {h m : ℕ} {D : Prop} (a c e : ℕ)
    (H : (h = m → 12 ≤ a) ∧
      (D → 2 ≤ m → firstPay h ≤ a) ∧
      (D → 2 ≤ m → specialPay h ≤ a + c) ∧
      (3 ≤ m → (if m = 3 then 12 else 15) ≤ a + c + e) ∧
      column h m ≤ a + e ∧
      (e ≠ 0 → h = 9 ∧ ¬ D) ∧
      a * h + (if D ∨ h = m then 24 - a else if h = m + 1 then 12 - a else 0) +
        c * m + e * 8 + (if D then 0 else 24) ≤ 24 * m)
    (hmh : m ≤ h) :
    ∃ a b c e, Rates h m D a b c e := by
  obtain ⟨ht, hf, hs, h2, hl, he, hp⟩ := H
  let b := if D ∨ h = m then 24 - a else if h = m + 1 then 12 - a else 0
  refine ⟨a, b, c, e, ?_, ?_, ht, hf, hs, h2, hl, he, hp⟩
  · intro hflag
    unfold b
    rw [if_pos hflag]
    omega
  · intro hhalf
    unfold b
    split
    · omega
    · next hn =>
        have hne : h ≠ m := fun h => hn (Or.inr h)
        rw [if_pos (show h = m + 1 by omega)]
        omega

set_option maxHeartbeats 8000000 in
private theorem rates_exist {h m : ℕ} {D : Prop}
    (hh : 3 ≤ h) (hm : 0 < m) (hmh : m ≤ h)
    (hout : ¬ D → 2 ≤ m) (heq : m = h → ¬ D) :
    ∃ a b c e, Rates h m D a b c e := by
  refine if h1 : m = 1 then offer 0 0 0 ?_ hmh
    else if h2 : m = 2 then
      if hd : D then
        if h3 : h = 3 then offer 12 0 0 ?_ hmh
        else if h4 : h = 4 then offer 6 3 0 ?_ hmh
        else offer 0 12 0 ?_ hmh
      else offer 0 0 0 ?_ hmh
    else if ht : h = m then
      if h3 : h = 3 then offer 12 0 0 ?_ hmh
      else if h4 : h = 4 then offer 16 0 0 ?_ hmh
      else offer 18 0 0 ?_ hmh
    else if hbig : 9 < h then offer 0 15 0 ?_ hmh
    else if h3 : m = 3 then
      if h4 : h = 4 then offer 12 0 0 ?_ hmh
      else if h5 : h = 5 then offer 6 6 0 ?_ hmh
      else offer 0 12 0 ?_ hmh
    else if h4 : m = 4 then
      if h5 : h = 5 then offer 12 3 0 ?_ hmh
      else if h9 : h = 9 then offer 2 13 0 ?_ hmh
      else offer 3 12 0 ?_ hmh
    else if h5 : m = 5 then
      if h6 : h = 6 then offer 15 0 0 ?_ hmh
      else if h9 : h = 9 then
        if hd : D then offer 6 9 0 ?_ hmh
        else offer 0 9 6 ?_ hmh
      else offer 6 9 0 ?_ hmh
    else if h9 : h = 9 then offer 6 9 0 ?_ hmh
    else if h6 : m = 6 then offer 15 0 0 ?_ hmh
    else offer 18 0 0 ?_ hmh
  all_goals by_cases hd' : D
  all_goals try contradiction
  all_goals simp [hd'] at hout heq ⊢
  all_goals try omega
  all_goals
    simp only [column, firstPay, specialPay] <;> split_ifs <;> omega

private noncomputable def spare (T : Finset (Fin d → ℝ))
    (G : Board (Fin d → ℝ)) (z x : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  T \ insert z (insert x (preds T G x))

private theorem spare_card (C : Site K T z s x)
    (h9 : deg T (board K T s) x = 9)
    (hd : ¬ (board K T s).L z x) (hxz : x ≠ z) :
    (spare T (board K T s) z x).card ≤ 8 := by
  let G := board K T s
  have g : Good T G z := good_board C.body C.boundary C.noTriple C.mult C.short C.inside
  have hn : T.card ≤ 19 := by
    rcases g.small with h | h
    · exact h
    · have h8 := h x C.middle
      change deg T G x = 9 at h9
      omega
  have hx0 : x ∉ preds T G x := by
    intro h
    exact (g.edge _ _ (Finset.mem_filter.mp h).2).2.2.1 rfl
  have hz0 : z ∉ preds T G x := by
    intro h
    exact hd (g.edge _ _ (Finset.mem_filter.mp h).2).2.2.2
  have hsub : insert z (insert x (preds T G x)) ⊆ T := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact C.distinguished
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact C.middle
    · exact (Finset.mem_filter.mp hu).1
  have hz' : z ∉ insert x (preds T G x) := by
    simp [Ne.symm hxz, hz0]
  change (spare T G z x).card ≤ 8
  unfold spare
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hz',
    Finset.card_insert_of_notMem hx0]
  change (preds T G x).card = 9 at h9
  omega

private theorem spare_tag (C : Site K T z s x)
    (hy : (board K T s).D y x)
    {i : Fin d → ℝ}
    (hzi : (source K T s x y).L z i)
    (hyi : (source K T s x y).L y i)
    (hix : i ≠ x) (hnot : ¬ (source K T s x y).D i y) :
    Tagged K T s x (spare T (board K T s) z x) y := by
  have hiH : i ∉ preds T (board K T s) x := by
    intro h
    have hiy := Ne.symm hyi.2.2.1
    exact hnot (source_other hy (Finset.mem_filter.mp h).2 hiy)
  refine ⟨i, Finset.mem_sdiff.mpr ⟨hzi.2.1, ?_⟩, hyi⟩
  simp [Ne.symm hzi.2.2.1, hix, hiH]

private theorem regular_size (g : Good T (source K T s x y) z)
    {i j k l : Fin d → ℝ}
    (dij : (source K T s x y).D i j)
    (djk : (source K T s x y).D j k)
    (dkl : (source K T s x y).D k l)
    (ha : 2 ≤ (lights T (source K T s x y) i).card)
    (hab : (lights T (source K T s x y) i).card < deg T (source K T s x y) j)
    (hbc : deg T (source K T s x y) j ≤ deg T (source K T s x y) k)
    (hce : deg T (source K T s x y) k ≤ deg T (source K T s x y) l)
    (hlj : l ≠ j)
    (hlarge : 9 ≤ deg T (source K T s x y) l →
      (source K T s x y).L l i ∧ T.card ≤ 19) :
    deg T (source K T s x y) k ≤ 8 ∧
      (9 ≤ deg T (source K T s x y) l → deg T (source K T s x y) k ≤ 5) := by
  let A := source K T s x y
  have hci := lights_card g i
  have hik : i ≠ k := by
    intro e
    subst k
    omega
  have hil : i ≠ l := by
    intro e
    subst l
    omega
  have hfour := four_bound g dij.1 dij.2.1 djk.2.1 dkl.2.1
    dij.2.2.1 hik hil djk.2.2.1 (Ne.symm hlj) dkl.2.2.1
  by_cases hl9 : 9 ≤ deg T (source K T s x y) l
  · have hn := (hlarge hl9).2
    constructor <;> intros <;> omega
  · constructor <;> intros <;> omega

private theorem weighted_sum_bound {E : Type} (H : Finset E) (W : E → ℕ)
    (F S U : E → Prop) (a b c e m : ℕ)
    (hf : (H.filter F).card ≤ 1)
    (hs : (H.filter S).card ≤ m)
    (hu : e ≠ 0 → (H.filter U).card ≤ 8)
    (hw : ∀ y ∈ H, W y ≤ a + (if F y then b else 0) +
      (if S y then c else 0) + (if U y then e else 0)) :
    (∑ y ∈ H, W y) ≤ a * H.card + b + c * m + e * 8 := by
  have he : e * (H.filter U).card ≤ e * 8 := by
    by_cases hz : e = 0
    · simp [hz]
    · exact Nat.mul_le_mul_left _ (hu hz)
  have hb : b * (H.filter F).card ≤ b := by
    simpa using Nat.mul_le_mul_left b hf
  have hc := Nat.mul_le_mul_left c hs
  calc
    _ ≤ ∑ y ∈ H, (a + (if F y then b else 0) +
        (if S y then c else 0) + (if U y then e else 0)) :=
      Finset.sum_le_sum hw
    _ = a * H.card + b * (H.filter F).card +
        c * (H.filter S).card + e * (H.filter U).card := by
      simp [Finset.sum_add_distrib, ← Finset.sum_filter, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add le_rfl hb) hc) he

private theorem path_weight_bound (C : Site K T z s x)
    (hy : (board K T s).D y x)
    {a b c e w : ℕ}
    (R : Rates (deg T (board K T s) x) (gaps T (board K T s) x).card
      ((board K T s).L z x) a b c e)
    (hmh : (gaps T (board K T s) x).card ≤ deg T (board K T s) x)
    (hpath : PathBid T (source K T s x y) z x y w) :
    w ≤ a + (if Flag K T s x y then b else 0) +
      (if Tagged K T s x (gaps T (board K T s) x) y then c else 0) +
      (if Tagged K T s x (spare T (board K T s) z x) y then e else 0) := by
  let A := source K T s x y
  let G := board K T s
  have g : Good T A z := source_good C hy
  have hdeg : deg T A y = deg T G x := source_degree C.inside hy
  have hc := transfer_card C.body C.boundary g hy
  change (lights T A x).card ≤
    (gaps T G x).card + (if Flag K T s x y then 1 else 0) at hc
  have hcx := lights_card g x
  change PathBid T A z x y w at hpath
  obtain ⟨_, i, j, k, hzi, dij, djk, ha, hab, hbc, hji, hkj, hcases⟩ := hpath
  have hci := lights_card g i
  have hik : i ≠ k := by
    intro he
    subst k
    omega
  have hfirst : x = i → y = j →
      G.L z x ∧ 2 ≤ (gaps T G x).card ∧ deg T A j = deg T G x := by
    intro hxi hyj
    have hzx : A.L z x := hxi.symm ▸ hzi
    have hnf : ¬ Flag K T s x y := by
      change ¬ A.L y x
      rw [hxi, hyj]
      exact hji
    rw [if_neg hnf, add_zero] at hc
    rw [← hxi] at ha
    rw [hyj] at hdeg
    exact ⟨transfer_light C.body C.boundary hy hzx, ha.trans hc, hdeg⟩
  have hlater : ∀ u v, x = u → y = v → ¬ A.L v u →
      deg T A u ≤ (gaps T G x).card ∧ deg T A v = deg T G x := by
    intro u v hxu hyv hnf
    have hf : ¬ Flag K T s x y := by
      change ¬ A.L y x
      rw [hxu, hyv]
      exact hnf
    rw [if_neg hf, add_zero] at hc
    rw [← hxu, ← hyv]
    exact ⟨by omega, hdeg⟩
  rcases hcases with ⟨hm, hki, h | h⟩ | ⟨l, dkl, hce, hlk, hlj, hlarge, hcases⟩
  · obtain ⟨hxi, hyj, hw⟩ := h
    obtain ⟨hd, hm2, hj⟩ := hfirst hxi hyj
    have htag : Tagged K T s x (gaps T G x) y := by
      have hkx : A.L k x := hxi.symm ▸ hki
      have hky : k ≠ y := by
        rw [hyj]
        exact Ne.symm (g.edge _ _ djk).2.2.1
      have hyk : A.L y k := by
        rw [hyj]
        exact (g.edge _ _ djk).2.2.2
      exact ⟨k, transfer_gap C.body C.boundary g hy hkx hky, hyk⟩
    have hb := R.special hd hm2
    change specialPay (deg T G x) ≤ a + c at hb
    rw [hw, hj]
    change specialPay (deg T G x) ≤ a + (if Flag K T s x y then b else 0) +
      (if Tagged K T s x (gaps T G x) y then c else 0) +
      (if Tagged K T s x (spare T G z x) y then e else 0)
    rw [if_pos htag]
    omega
  · obtain ⟨hxj, hyk, hw⟩ := h
    obtain ⟨hjm, hk⟩ := hlater j k hxj hyk hkj
    have hm3 : 3 ≤ (gaps T G x).card := by omega
    have hix : i ≠ x := by
      rw [hxj]
      exact (g.edge _ _ dij).2.2.1
    have hiy : i ≠ y := by rwa [hyk]
    have hyi : A.L y i := by rwa [hyk]
    have hixL : A.L i x := by
      rw [hxj]
      exact (g.edge _ _ dij).2.2.2
    have htag : Tagged K T s x (gaps T G x) y :=
      ⟨i, transfer_gap C.body C.boundary g hy hixL hiy, hyi⟩
    have hn : ¬ A.D i y := by
      intro hd
      have he := edge_unique g dij hd
      rw [hyk] at he
      exact (g.edge _ _ djk).2.2.1 he
    have hu := spare_tag C hy hzi hyi hix hn
    have hb := R.second hm3
    change (if (gaps T G x).card = 3 then 12 else 15) ≤ a + c + e at hb
    rw [hw]
    change 24 - specialPay (deg T A j) ≤ a + (if Flag K T s x y then b else 0) +
      (if Tagged K T s x (gaps T G x) y then c else 0) +
      (if Tagged K T s x (spare T G z x) y then e else 0)
    rw [if_pos htag, if_pos hu]
    unfold specialPay
    split_ifs at hb ⊢ <;> omega
  · have hsize : deg T A k ≤ 8 ∧ (9 ≤ deg T A l → deg T A k ≤ 5) :=
      regular_size g dij djk dkl ha hab hbc hce hlj hlarge
    rcases hcases with ⟨hxi, hyj, hw⟩ | ⟨hxj, hyk, hw⟩ | ⟨hxk, hyl, hw⟩
    · obtain ⟨hd, hm2, hj⟩ := hfirst hxi hyj
      have hb := R.first hd hm2
      rw [hw, hj]
      exact hb.trans (by omega)
    · obtain ⟨hjm, hk⟩ := hlater j k hxj hyk hkj
      have h8 : deg T G x ≤ 8 := by
        rw [← hk]
        exact hsize.1
      have hcap := capacity_column (r := deg T A j) (h := deg T G x)
        (m := (gaps T G x).card) (by omega) hjm hmh (by omega)
      have he0 : e = 0 := by
        by_contra hn
        have he9 := (R.extra hn).1
        change deg T G x = 9 at he9
        omega
      have hl := R.later
      change column (deg T G x) (gaps T G x).card ≤ a + e at hl
      rw [hw, hk]
      omega
    · obtain ⟨hkm, hl⟩ := hlater k l hxk hyl hlk
      have hcap := capacity_column (r := deg T A k) (h := deg T G x)
        (m := (gaps T G x).card) (by omega) hkm hmh (by
          intro he9
          exact hsize.2 (by omega))
      have hb := R.later
      change column (deg T G x) (gaps T G x).card ≤ a + e at hb
      rw [hw, hl]
      by_cases he0 : e = 0
      · omega
      have he9 := (R.extra he0).1
      change deg T G x = 9 at he9
      have hli := (hlarge (by omega)).1
      have hyi : A.L y i := by rwa [hyl]
      have hix : i ≠ x := by rwa [hxk]
      have hn : ¬ A.D i y := by
        intro hd
        have he := edge_unique g hd dij
        rw [hyl] at he
        exact hlj he
      have hu := spare_tag C hy hzi hyi hix hn
      change capacity (deg T A k) (deg T G x) ≤
        a + (if Flag K T s x y then b else 0) +
        (if Tagged K T s x (gaps T G x) y then c else 0) +
        (if Tagged K T s x (spare T G z x) y then e else 0)
      rw [if_pos hu]
      omega

private theorem high_arrival_bound (C : Site K T z s x)
    (hy : (board K T s).D y x)
    {a b c e w : ℕ}
    (R : Rates (deg T (board K T s) x) (gaps T (board K T s) x).card
      ((board K T s).L z x) a b c e)
    (hmh : (gaps T (board K T s) x).card ≤ deg T (board K T s) x)
    (hh : HighBid T (source K T s x y) x y w) :
    w ≤ a + (if Flag K T s x y then b else 0) := by
  have g := source_good C hy
  have hdeg := source_degree C.inside hy
  have hc := transfer_card C.body C.boundary g hy
  have hcx := lights_card g x
  obtain ⟨hx3, hcases⟩ := hh
  by_cases hf : Flag K T s x y
  · rw [if_pos hf] at hc ⊢
    rcases hcases with ⟨hlt, hw⟩ | ⟨het, hw⟩
    · rw [hw]
      exact R.flag (Or.inr (by omega))
    · rw [hw]
      exact R.half (by omega)
  · rw [if_neg hf, add_zero] at hc ⊢
    rcases hcases with ⟨hlt, hw⟩ | ⟨het, hw⟩
    · omega
    · rw [hw]
      exact R.tie (by omega)

private theorem arrival_weight_bound (C : Site K T z s x)
    (hy : (board K T s).D y x)
    {a b c e : ℕ}
    (R : Rates (deg T (board K T s) x) (gaps T (board K T s) x).card
      ((board K T s).L z x) a b c e)
    (h3 : 3 ≤ deg T (board K T s) x)
    (hmh : (gaps T (board K T s) x).card ≤ deg T (board K T s) x)
    (heq : (gaps T (board K T s) x).card = deg T (board K T s) x →
      ¬ (board K T s).L z x) :
    payment K T z (s + (x - y)) x y ≤
      a + (if Flag K T s x y then b else 0) +
      (if Tagged K T s x (gaps T (board K T s) x) y then c else 0) +
      (if Tagged K T s x (spare T (board K T s) z x) y then e else 0) := by
  by_cases hw : 0 < payment K T z (s + (x - y)) x y
  · obtain ⟨hb, hw24⟩ := arrival_bid hw
    have g := source_good C hy
    have hdeg := source_degree C.inside hy
    have hc := transfer_card C.body C.boundary g hy
    have hcx := lights_card g x
    rcases hb.2.2 with hord | ⟨ho, hh | hlow | hpath⟩
    · have hd := transfer_light C.body C.boundary hy hord.1.1
      have hflag : Flag K T s x y := by
        by_contra hf
        rw [if_neg hf, add_zero] at hc
        rcases hord.1.2 with h | h
        · exact hf h
        · exact heq (by omega) hd
      have h := R.flag (Or.inl hd)
      rw [if_pos hflag]
      omega
    · exact (high_arrival_bound C hy R hmh hh).trans (by omega)
    · have h := hlow.2.1 y hy.1
      omega
    · exact path_weight_bound C hy R hmh hpath
  · omega

private theorem large_receipt_bound (C : Site K T z s x)
    (h3 : 3 ≤ deg T (board K T s) x)
    (hmpos : 0 < (gaps T (board K T s) x).card)
    (hout : ¬ (board K T s).L z x →
      2 ≤ (gaps T (board K T s) x).card)
    (hle : (gaps T (board K T s) x).card ≤ deg T (board K T s) x)
    (heq : (gaps T (board K T s) x).card = deg T (board K T s) x →
      ¬ (board K T s).L z x) :
    received K T z s x + (if (board K T s).L z x then 0 else 24) ≤
      24 * (gaps T (board K T s) x).card := by
  obtain ⟨a, b, c, e, R⟩ := rates_exist h3 hmpos hle hout heq
  let G := board K T s
  let H := preds T G x
  let B := gaps T G x
  let U := if x = z then (∅ : Finset (Fin d → ℝ)) else spare T G z x
  let W := fun y => payment K T z (s + (x - y)) x y
  have hf := flag_count C.body C.boundary C.noTriple s x
  have hs := tag_count C.body C.boundary C.noTriple s x B
  have hu : e ≠ 0 → (H.filter (Tagged K T s x U)).card ≤ 8 := by
    intro he
    obtain ⟨h9, hd⟩ := R.extra he
    have hu' : U.card ≤ 8 := by
      unfold U
      split
      · simp
      · next hxz => exact spare_card C h9 hd hxz
    exact (tag_count C.body C.boundary C.noTriple s x U).trans hu'
  have hw : ∀ y ∈ H, W y ≤
      a + (if Flag K T s x y then b else 0) +
      (if Tagged K T s x B y then c else 0) +
      (if Tagged K T s x U y then e else 0) := by
    intro y hy
    have hy' : (board K T s).D y x := (Finset.mem_filter.mp hy).2
    by_cases hxz : x = z
    · unfold W
      by_cases hp : 0 < payment K T z (s + (x - y)) x y
      · have hb := (arrival_bid hp).1
        have g := source_good C hy'
        rcases hb.2.2 with hord | ⟨ho, hh | hlow | hpath⟩
        · exact ((g.lit _ _ hord.1.1).2.2 hxz.symm).elim
        · exact (high_arrival_bound C hy' R hle hh).trans (by omega)
        · have hdeg := source_degree C.inside hy'
          have hlow' := hlow.2.1 y hy'.1
          omega
        · exact (path_source_ne g hb.2.1 hpath hxz).elim
      · omega
    · unfold U
      rw [if_neg hxz]
      exact arrival_weight_bound C hy' R h3 hle heq
  have hsum := weighted_sum_bound H W (Flag K T s x) (Tagged K T s x B)
    (Tagged K T s x U) a b c e B.card hf hs hu hw
  rw [received_eq_preds]
  exact (Nat.add_le_add_right hsum _).trans R.total

private theorem nontrivial_receipt (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : z ∈ T) (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hdisp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
      IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K)
    (hs : s ∈ interior K) (hx : x ∈ T)
    (hp : 0 < received K T z s x)
    (hmpos : 0 < (gaps T (board K T s) x).card)
    (hout : ¬ (board K T s).L z x →
      2 ≤ (gaps T (board K T s) x).card)
    (hle : (gaps T (board K T s) x).card ≤ deg T (board K T s) x)
    (heq : (gaps T (board K T s) x).card = deg T (board K T s) x →
      ¬ (board K T s).L z x) :
    received K T z s x + (if (board K T s).L z x then 0 else 24) ≤
      24 * (gaps T (board K T s) x).card := by
  have C : Site K T z s x :=
    ⟨hK, hT, hn, hm, hz, hshort, hdisp, hs, hx⟩
  by_cases h3 : 3 ≤ deg T (board K T s) x
  · exact large_receipt_bound C h3 hmpos hout hle heq
  have h2 : deg T (board K T s) x = 2 := by
    by_contra h
    have he := heq (by omega)
    have := hout he
    omega
  have hb := degree_two_bound C h2 (by omega) (fun h => heq (by omega))
  split
  · omega
  · next hd =>
      have := hout hd
      omega

private theorem middle_receipt_bound (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : z ∈ T) (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hdisp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
      IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K)
    (hs : s ∈ interior K) (hx : x ∈ T) :
    received K T z s x ≤ 24 * (gaps T (board K T s) x).card ∧
    (0 < received K T z s x → ¬ (board K T s).L z x →
      received K T z s x + 24 ≤ 24 * (gaps T (board K T s) x).card) := by
  by_cases hp : 0 < received K T z s x
  · obtain ⟨hmpos, hout⟩ := receipt_gap_summary hK hT hn hm hshort hp
    have hc := receipt_le_degree K T z s x
    by_cases hlt : deg T (board K T s) x < (gaps T (board K T s) x).card
    · constructor <;> intros <;> omega
    by_cases he : (gaps T (board K T s) x).card = deg T (board K T s) x ∧
        (board K T s).L z x
    · refine ⟨by omega, fun _ h => (h he.2).elim⟩
    have heq : (gaps T (board K T s) x).card = deg T (board K T s) x →
        ¬ (board K T s).L z x := fun eq hd => he ⟨eq, hd⟩
    have hb := nontrivial_receipt hK hT hn hm hz hshort hdisp hs hx hp
      hmpos hout (by omega) heq
    constructor
    · split at hb <;> omega
    · intro _ hd
      rw [if_neg hd] at hb
      exact hb
  · constructor <;> intros <;> omega

private theorem local_balance (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : z ∈ T) (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hdisp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
      IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K)
    (hs : s ∈ interior K) :
    24 * ((∑ x ∈ T, deg T (board K T s) x) + 1) +
      (∑ x ∈ T, received K T z s x) ≤
      24 * T.card + sent T (board K T s) z := by
  have g := good_board hK hT hn hm hshort hs
  have hmid := fun (x : Fin d → ℝ) (hx : x ∈ T) =>
    middle_receipt_bound (x := x) hK hT hn hm hz hshort hdisp hs hx
  have hrec := receipt_sum g hz (received K T z s) (sent T (board K T s) z)
    (payment_bound g hz)
    (fun x hx => (hmid x hx).1)
    (fun x hx => (hmid x hx).2)
    (fun _ _ hp => (received_pos hp).2)
  have hdeg := degree_sum g
  omega

end Geometry

section Integration

variable {d : ℕ} {K : Set (Fin d → ℝ)} {T : Finset (Fin d → ℝ)}
  {z : Fin d → ℝ}

private theorem integrable_by_tests {E : Type} [MeasurableSpace E] {μ : Measure E}
    (C : Finset (Set E)) (hC : ∀ A ∈ C, MeasurableSet A)
    (V : Set E) (hV : MeasurableSet V) (hfin : μ V ≠ ⊤)
    (f : E → ℝ)
    (hc : ∀ t ∈ V, ∀ s ∈ V, (∀ A ∈ C, t ∈ A ↔ s ∈ A) → f t = f s) :
    Integrable (V.indicator f) μ := by
  classical
  induction C using Finset.induction_on generalizing V with
  | empty =>
    by_cases hn : V.Nonempty
    · obtain ⟨t, ht⟩ := hn
      have he : V.indicator f = V.indicator (fun _ => f t) := by
        funext s
        by_cases hs : s ∈ V
        · simp [hs, hc s hs t ht (by simp)]
        · simp [hs]
      rw [he]
      exact (integrable_indicator_iff hV).mpr (integrableOn_const hfin)
    · have he : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      simp [he]
  | @insert A C ha ih =>
    have hA := hC A (Finset.mem_insert_self _ _)
    have hC' : ∀ B ∈ C, MeasurableSet B :=
      fun B hB => hC B (Finset.mem_insert_of_mem hB)
    have h₁ : Integrable ((V ∩ A).indicator f) μ := by
      apply ih hC' _ (hV.inter hA)
        (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left))
      intro t ht s hs htest
      apply hc t ht.1 s hs.1
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact iff_of_true ht.2 hs.2
      · exact htest B hB
    have h₂ : Integrable ((V \ A).indicator f) μ := by
      apply ih hC' _ (hV.diff hA)
        (ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset))
      intro t ht s hs htest
      apply hc t ht.1 s hs.1
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact iff_of_false ht.2 hs.2
      · exact htest B hB
    have he : V.indicator f = (V ∩ A).indicator f + (V \ A).indicator f := by
      funext t
      by_cases hv : t ∈ V <;> by_cases ha' : t ∈ A <;> simp [hv, ha']
    rw [he]
    exact h₁.add h₂

private theorem interior_finite (hK : IsConvexBody K) :
    volume (interior K) ≠ ⊤ := by
  rw [hK.volume_interior_eq]
  exact hK.volume_lt_top.ne

private theorem board_integrable (hK : IsConvexBody K) (T : Finset (Fin d → ℝ))
    (F : Board (Fin d → ℝ) → ℝ) :
    Integrable ((interior K).indicator (fun t => F (board K T t))) volume := by
  classical
  let A : (Fin d → ℝ) × (Fin d → ℝ) → Set (Fin d → ℝ) :=
    fun p => {t | t + p.2 - p.1 ∈ interior K}
  let B : (Fin d → ℝ) × (Fin d → ℝ) → Set (Fin d → ℝ) :=
    fun p => {t | Illuminates K (t - p.1) p.2}
  let C := ((T ×ˢ T).image A) ∪ ((T ×ˢ T).image B)
  have hC : ∀ V ∈ C, MeasurableSet V := by
    intro V hV
    rcases Finset.mem_union.mp hV with hV | hV
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hV
      exact isOpen_interior.measurableSet.preimage
        (measurable_id.add_const p.2 |>.sub_const p.1)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hV
      exact (isOpen_illuminating_dirs K p.2).measurableSet.preimage
        (measurable_id.sub_const p.1)
  apply integrable_by_tests C hC _ isOpen_interior.measurableSet (interior_finite hK)
  intro t ht s hs htest
  have heD : (board K T t).D = (board K T s).D := by
    funext i j
    apply propext
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · have hh := htest (A (i, j)) (Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr
            ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)))
        change t + j - i ∈ interior K ↔ s + j - i ∈ interior K at hh
        simp only [board, Steps.hasArrow, hh]
      · simp [board, hj]
    · simp [board, hi]
  have heL : (board K T t).L = (board K T s).L := by
    funext i j
    apply propext
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · have hh := htest (B (i, j)) (Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr
            ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)))
        change Illuminates K (t - i) j ↔ Illuminates K (s - i) j at hh
        simp only [board, Steps.hasLight, hh]
      · simp [board, hj]
    · simp [board, hi]
  have he : board K T t = board K T s := by
    exact congrArg₂ Board.mk heD heL
  rw [he]

private noncomputable def cost (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z x y t : Fin d → ℝ) : ℝ :=
  (payment K T z t x y : ℝ)

private theorem cost_integrable (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) (z x y : Fin d → ℝ) :
    Integrable (cost K T z x y) volume := by
  have he : cost K T z x y =
      (interior K).indicator (fun t => (price T (board K T t) z x y : ℝ)) := by
    funext t
    by_cases ht : t ∈ interior K <;> simp [cost, payment, ht]
  rw [he]
  exact board_integrable hK T (fun G => (price T G z x y : ℝ))

private theorem shift_integrable {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f volume) (a : Fin d → ℝ) :
    Integrable (fun t => f (t + a)) volume := by
  exact ((measurePreserving_add_right volume a).integrable_comp
    hf.aestronglyMeasurable).mpr hf

private theorem translated_ae (hK : IsConvexBody K) (a : Fin d → ℝ) :
    (interior K + {a}) =ᵐ[volume] (K + {a}) := by
  have hnull : volume ((fun t => t + (-a)) ⁻¹' frontier K) = 0 := by
    rw [(measurePreserving_add_right volume (-a)).measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet]
    exact hK.volume_frontier_zero
  have hae : ∀ᵐ t ∂volume, t ∉ (fun t => t + (-a)) ⁻¹' frontier K := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hae] with t ht
  rw [mem_translate_iff, mem_translate_iff]
  change t + -a ∉ frontier K at ht
  rw [← sub_eq_add_neg, hK.frontier_eq_sdiff] at ht
  exact ⟨fun h => interior_subset h, fun h => by
    by_contra hn
    exact ht ⟨h, hn⟩⟩

private theorem overlap_volume (hK : IsConvexBody K) (x y : Fin d → ℝ) :
    volume ((interior K + {x}) ∩ (interior K + {y})) =
      volume ((K + {x}) ∩ (K + {y})) := by
  apply measure_congr
  filter_upwards [translated_ae hK x, translated_ae hK y] with t hx hy
  exact and_congr hx hy

private theorem translated_open (x : Fin d → ℝ) :
    IsOpen (interior K + {x}) := by
  have he : interior K + {x} = (fun t => t - x) ⁻¹' interior K := by
    ext t
    exact mem_translate_iff
  rw [he]
  exact isOpen_interior.preimage (continuous_id.sub continuous_const)

private noncomputable def arrowCost (K : Set (Fin d → ℝ))
    (T : Finset (Fin d → ℝ)) (x y : Fin d → ℝ) :
    (Fin d → ℝ) → ℝ :=
  (interior K).indicator (fun t => if (board K T t).D x y then 1 else 0)

private theorem arrowCost_integrable (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) (x y : Fin d → ℝ) :
    Integrable (arrowCost K T x y) volume :=
  board_integrable hK T (fun G => if G.D x y then 1 else 0)

private theorem arrowCost_self (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (x : Fin d → ℝ) : arrowCost K T x x = 0 := by
  funext t
  by_cases ht : t ∈ interior K <;> simp [arrowCost, board, Steps.hasArrow, ht]

private theorem arrowCost_integral (hK : IsConvexBody K)
    {x y : Fin d → ℝ} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    (∫ t, arrowCost K T x y t ∂volume) =
      pairOverlap K x y * (volume K).toReal := by
  let V := (interior K + {x}) ∩ (interior K + {y})
  have hV : MeasurableSet V :=
    ((translated_open x).inter (translated_open y)).measurableSet
  have he : arrowCost K T x y =
      fun t => V.indicator (fun _ => (1 : ℝ)) (t + y) := by
    funext t
    have hm : t + y ∈ V ↔ t + y - x ∈ interior K ∧ t ∈ interior K := by
      simp only [V, Set.mem_inter_iff, mem_translate_iff, add_sub_cancel_right]
    by_cases ht : t ∈ interior K <;> by_cases ha : t + y - x ∈ interior K <;>
      simp [arrowCost, Set.indicator, board, Steps.hasArrow, hx, hy, hne, hm, ht, ha]
  rw [he, integral_add_right_eq_self, integral_indicator hV, setIntegral_const]
  simp only [Measure.real, smul_eq_mul, mul_one]
  unfold V pairOverlap
  rw [overlap_volume hK, div_mul_cancel₀ _ hK.volume_toReal_pos.ne']

private noncomputable def arrowsTotal (K : Set (Fin d → ℝ))
    (T : Finset (Fin d → ℝ)) (t : Fin d → ℝ) : ℝ :=
  ∑ x ∈ T, ∑ y ∈ T, arrowCost K T x y t

private noncomputable def outgoing (K : Set (Fin d → ℝ))
    (T : Finset (Fin d → ℝ)) (z t : Fin d → ℝ) : ℝ :=
  ∑ x ∈ T, ∑ y ∈ T, cost K T z x y t

private noncomputable def incoming (K : Set (Fin d → ℝ))
    (T : Finset (Fin d → ℝ)) (z t : Fin d → ℝ) : ℝ :=
  ∑ x ∈ T, ∑ y ∈ T, cost K T z x y (t + (x - y))

private noncomputable def inside (K : Set (Fin d → ℝ)) :
    (Fin d → ℝ) → ℝ :=
  (interior K).indicator (fun _ => 1)

private theorem inside_integrable (hK : IsConvexBody K) :
    Integrable (inside K) volume :=
  (integrable_indicator_iff isOpen_interior.measurableSet).mpr
    (integrableOn_const (interior_finite hK))

private theorem inside_integral (hK : IsConvexBody K) :
    (∫ t, inside K t ∂volume) = (volume K).toReal := by
  unfold inside
  rw [integral_indicator isOpen_interior.measurableSet, setIntegral_const]
  simp [Measure.real, hK.volume_interior_eq]

private theorem arrowsTotal_integrable (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) : Integrable (arrowsTotal K T) volume := by
  unfold arrowsTotal
  exact integrable_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ => arrowCost_integrable hK T x y))

private theorem outgoing_integrable (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) (z : Fin d → ℝ) :
    Integrable (outgoing K T z) volume := by
  unfold outgoing
  exact integrable_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ => cost_integrable hK T z x y))

private theorem incoming_integrable (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) (z : Fin d → ℝ) :
    Integrable (incoming K T z) volume := by
  unfold incoming
  exact integrable_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ =>
      shift_integrable (cost_integrable hK T z x y) (x - y)))

private theorem conservation (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) (z : Fin d → ℝ) :
    (∫ t, incoming K T z t ∂volume) = ∫ t, outgoing K T z t ∂volume := by
  unfold incoming outgoing
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _
      (fun y _ => shift_integrable (cost_integrable hK T z x y) (x - y))),
    integral_finsetSum _ (fun x _ => integrable_finsetSum _
      (fun y _ => cost_integrable hK T z x y))]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [integral_finsetSum _ (fun y _ =>
      shift_integrable (cost_integrable hK T z x y) (x - y)),
    integral_finsetSum _ (fun y _ => cost_integrable hK T z x y)]
  refine Finset.sum_congr rfl ?_
  intro y hy
  exact integral_add_right_eq_self (cost K T z x y) (x - y)

private theorem arrowsTotal_integral (hK : IsConvexBody K)
    (T : Finset (Fin d → ℝ)) :
    (∫ t, arrowsTotal K T t ∂volume) =
      2 * pairOverlapSum K T * (volume K).toReal := by
  unfold arrowsTotal
  rw [integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ => arrowCost_integrable hK T x y))]
  have he : (∑ x ∈ T, ∫ t, ∑ y ∈ T, arrowCost K T x y t ∂volume) =
      ∑ x ∈ T, ∑ y ∈ T.erase x, pairOverlap K x y * (volume K).toReal := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [integral_finsetSum _ (fun y _ => arrowCost_integrable hK T x y)]
    rw [← Finset.add_sum_erase T
      (fun y => ∫ t, arrowCost K T x y t ∂volume) hx]
    simp only [arrowCost_self, Pi.zero_apply, integral_zero, zero_add]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact arrowCost_integral hK hx (Finset.mem_of_mem_erase hy)
      (Ne.symm (Finset.mem_erase.mp hy).1)
  rw [he]
  unfold pairOverlapSum
  simp_rw [← Finset.sum_mul]
  ring

private theorem arrowsTotal_inside {t : Fin d → ℝ} (ht : t ∈ interior K) :
    arrowsTotal K T t = ((∑ x ∈ T, deg T (board K T t) x : ℕ) : ℝ) := by
  unfold arrowsTotal
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro x hx
  simp [arrowCost, ht, deg, preds, ← Finset.sum_filter]

private theorem outgoing_inside {t : Fin d → ℝ} (ht : t ∈ interior K) :
    outgoing K T z t = (sent T (board K T t) z : ℝ) := by
  simp [outgoing, cost, payment, ht, sent, row]

private theorem incoming_eq (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ))
    (z t : Fin d → ℝ) :
    incoming K T z t = ((∑ x ∈ T, received K T z t x : ℕ) : ℝ) := by
  simp [incoming, received, cost]

private theorem balance_real (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : z ∈ T) (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hdisp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
      IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K)
    (t : Fin d → ℝ) :
    24 * (arrowsTotal K T t + inside K t) + incoming K T z t ≤
      (24 * (T.card : ℝ)) * inside K t + outgoing K T z t := by
  by_cases ht : t ∈ interior K
  · rw [arrowsTotal_inside ht, outgoing_inside ht, incoming_eq]
    have hi : inside K t = 1 := by simp [inside, ht]
    rw [hi, mul_one]
    exact_mod_cast local_balance hK hT hn hm hz hshort hdisp ht
  · have hm0 : ∀ x, received K T z t x = 0 := by
      intro x
      exact Nat.eq_zero_of_not_pos (fun hp => ht (received_pos hp).1)
    rw [incoming_eq]
    simp [arrowsTotal, arrowCost, inside, outgoing, cost, payment, ht, hm0]

private theorem integrate_balance (hK : IsConvexBody K)
    (hT : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hm : T.card ≤ 19 ∨ ∀ u : Fin d → ℝ,
      (T.filter (fun i => u ∈ interior K + {i})).card < 10)
    (hz : z ∈ T) (hshort : ∀ y ∈ T, ¬ IsShortPair K z y)
    (hdisp : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
      IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have ha := arrowsTotal_integrable hK T
  have hi := inside_integrable hK
  have hin := incoming_integrable hK T z
  have hout := outgoing_integrable hK T z
  have hl : Integrable
      (fun t => 24 * (arrowsTotal K T t + inside K t) + incoming K T z t) volume :=
    ((ha.add hi).const_mul 24).add hin
  have hr : Integrable
      (fun t => (24 * (T.card : ℝ)) * inside K t + outgoing K T z t) volume :=
    (hi.const_mul _).add hout
  have h := integral_mono hl hr (balance_real hK hT hn hm hz hshort hdisp)
  have hleft : Integrable
      (fun t => 24 * (arrowsTotal K T t + inside K t)) volume :=
    (ha.add hi).const_mul 24
  rw [integral_add hleft hin,
    integral_add (hi.const_mul (24 * (T.card : ℝ))) hout,
    integral_const_mul, integral_const_mul,
    integral_add ha hi, conservation hK T z, arrowsTotal_integral hK T,
    inside_integral hK] at h
  apply (mul_le_mul_iff_left₀ hK.volume_toReal_pos).mp
  linarith

end Integration

end PairOverlaps.Large

@[expose] public section

namespace PairOverlaps.Large

theorem theorem_1_2_part3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hOdd : Odd T.card)
    (hMult : T.card ≤ 19 ∨ ∀ x : Fin d → ℝ, (T.filter (fun i => x ∈ interior K + {i})).card < 10)
    (hDisp : ∃ z ∈ T, (∀ y ∈ T, ¬ IsShortPair K z y) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
        IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  by_cases hOne : T.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hOne
    simp [pairOverlapSum]
  obtain ⟨z, hz, hshort, hdisp⟩ := hDisp
  have hT : (T : Set (Fin d → ℝ)) ⊆ frontier K :=
    fun _ hx => hS (hTS hx)
  have hn : NoLitTriple K (T : Set (Fin d → ℝ)) := by
    intro u x hx y hy w hw
    exact hNoT u x (hTS hx) y (hTS hy) w (hTS hw)
  exact integrate_balance hK hT hn hMult hz hshort hdisp

end PairOverlaps.Large
