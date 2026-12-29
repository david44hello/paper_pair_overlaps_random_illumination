-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.Steps
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Seven

open Steps

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Board (E : Type*) where
  K : Set E
  W : Set E
  T : Finset E
  z : E

namespace Board

variable (G : Board E)

structure Good : Prop where
  body : IsConvexBody G.K
  inside : G.W ⊆ interior G.K
  boundary : (G.T : Set E) ⊆ frontier G.K
  noTriple : NoLitTriple G.K (G.T : Set E)
  small : G.T.card ≤ 7
  mem_z : G.z ∈ G.T
  unpaired : ∀ a ∈ G.T, ¬ IsShortPair G.K G.z a

def edge (t a b : E) : Prop :=
  a ∈ G.T ∧ b ∈ G.T ∧ hasArrow G.W t a b

def light (t a b : E) : Prop :=
  a ∈ G.T ∧ b ∈ G.T ∧ hasLight G.K t a b

def H (t a : E) : Finset E :=
  G.T.filter fun b => hasArrow G.W t b a

def A (t a : E) : Finset E :=
  G.T.filter fun b => hasLight G.K t b a

def B (t a : E) : Finset E :=
  G.A t a \ G.H t a

def h (t a : E) : ℕ := (G.H t a).card

def m (t a : E) : ℕ := (G.B t a).card

def missing (t : E) : Finset E :=
  G.T.filter fun a => ¬ ∃ b, G.edge t a b

def r (t : E) : ℕ := (G.missing t).card

def distinguished (t a : E) : Prop :=
  a ∈ G.T ∧ G.z ∈ G.A t a

def required (t : E) : Prop :=
  G.r t = 0 ∨
    ∃ i, G.distinguished t i ∧ G.m t i = G.r t ∧ 1 ≤ G.h t i

variable {G : Board E} {t a b c x y z : E}

theorem mem_H : b ∈ G.H t a ↔ b ∈ G.T ∧ hasArrow G.W t b a :=
  Finset.mem_filter

theorem mem_A : b ∈ G.A t a ↔ b ∈ G.T ∧ hasLight G.K t b a :=
  Finset.mem_filter

theorem mem_B : b ∈ G.B t a ↔ b ∈ G.A t a ∧ b ∉ G.H t a :=
  Finset.mem_sdiff

theorem mem_missing :
    a ∈ G.missing t ↔ a ∈ G.T ∧ ¬ ∃ b, G.edge t a b :=
  Finset.mem_filter

theorem edge_ne (e : G.edge t a b) : a ≠ b := e.2.2.1

theorem edge_target (e : G.edge t a b) : t + b - a ∈ G.W := e.2.2.2

theorem edge_reverse (ht : t ∈ G.W) (e : G.edge t a b) :
    G.edge (t + b - a) b a := by
  refine ⟨e.2.1, e.1, e.2.2.1.symm, ?_⟩
  convert ht using 1
  abel

theorem edge_mem_H (e : G.edge t a b) : a ∈ G.H t b :=
  mem_H.mpr ⟨e.1, e.2.2⟩

theorem edge_pos (e : G.edge t a b) : 1 ≤ G.h t b :=
  Finset.card_pos.mpr ⟨a, edge_mem_H e⟩

theorem Good.not_interior (g : G.Good) (ha : a ∈ G.T) :
    a ∉ interior G.K := by
  have h := g.boundary ha
  rw [g.body.frontier_eq_sdiff] at h
  exact h.2

theorem Good.ne_input (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    a ≠ t := by
  rintro rfl
  exact g.not_interior ha (g.inside ht)

theorem Good.arrow_light (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) (e : hasArrow G.W t a b) :
    hasLight G.K t a b := by
  refine ⟨e.1, sub_ne_zero.mpr (g.ne_input ht ha).symm, 1, one_pos, ?_⟩
  rw [one_smul]
  convert g.inside e.2 using 1
  abel

theorem Good.edge_light (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) : G.light t a b :=
  ⟨e.1, e.2.1, g.arrow_light ht e.1 e.2.2⟩

theorem Good.light_unique (g : G.Good) (ht : t ∈ G.W)
    (e : G.light t a b) (f : G.light t a c) : b = c := by
  have ha := illuminates_sub_of_mem_interior (g.ne_input ht e.1) (g.inside ht)
  rcases g.noTriple (t - a) a e.1 b e.2.1 c f.2.1 ha e.2.2.2 f.2.2.2 with
    h | h | h
  · exact (e.2.2.1 h).elim
  · exact (f.2.2.1 h).elim
  · exact h

theorem Good.edge_unique (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) (f : G.edge t a c) : b = c :=
  g.light_unique ht (g.edge_light ht e) (g.edge_light ht f)

theorem Good.distinguished_unique (g : G.Good) (ht : t ∈ G.W)
    (hb : G.distinguished t b) (hc : G.distinguished t c) : b = c :=
  g.light_unique ht
    ⟨g.mem_z, hb.1, (mem_A.mp hb.2).2⟩
    ⟨g.mem_z, hc.1, (mem_A.mp hc.2).2⟩

theorem Good.H_subset_A (g : G.Good) (ht : t ∈ G.W) (a : E) :
    G.H t a ⊆ G.A t a := by
  intro k hk
  obtain ⟨hk, he⟩ := mem_H.mp hk
  exact mem_A.mpr ⟨hk, g.arrow_light ht hk he⟩

theorem Good.card_A (g : G.Good) (ht : t ∈ G.W) (a : E) :
    (G.A t a).card = G.h t a + G.m t a := by
  unfold h m B
  have h := Finset.card_sdiff_add_card_eq_card (g.H_subset_A ht a)
  omega

theorem Good.six (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    G.h t a + G.m t a ≤ 6 := by
  have hs : G.A t a ⊆ G.T.erase a := by
    intro k hk
    obtain ⟨hk, he⟩ := mem_A.mp hk
    exact Finset.mem_erase.mpr ⟨he.1, hk⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem ha, g.card_A ht] at h
  have := g.small
  omega

theorem self_notMem_A (G : Board E) (t a : E) : a ∉ G.A t a :=
  fun h => (mem_A.mp h).2.1 rfl

theorem self_notMem_B (G : Board E) (t a : E) : a ∉ G.B t a :=
  fun h => G.self_notMem_A t a (mem_B.mp h).1

theorem Good.B_subset_missing (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) : G.B t a ⊆ G.missing t := by
  intro k hk
  obtain ⟨hA, hH⟩ := mem_B.mp hk
  obtain ⟨hkT, hl⟩ := mem_A.mp hA
  refine mem_missing.mpr ⟨hkT, ?_⟩
  rintro ⟨j, hj⟩
  have hej := g.light_unique ht
    (show G.light t k a from ⟨hkT, ha, hl⟩) (g.edge_light ht hj)
  subst j
  exact hH (edge_mem_H hj)

theorem Good.m_le_r (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    G.m t a ≤ G.r t :=
  Finset.card_le_card (g.B_subset_missing ht ha)

theorem Good.B_disjoint (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) (hb : b ∈ G.T) (hne : a ≠ b) :
    Disjoint (G.B t a) (G.B t b) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hka hkb
  obtain ⟨hk, hla⟩ := mem_A.mp (mem_B.mp hka).1
  obtain ⟨_, hlb⟩ := mem_A.mp (mem_B.mp hkb).1
  exact hne (g.light_unique ht ⟨hk, ha, hla⟩ ⟨hk, hb, hlb⟩)

theorem Good.sum_m_eq (g : G.Good) (ht : t ∈ G.W) :
    ∑ a ∈ G.T, G.m t a = (G.T.biUnion (G.B t)).card := by
  symm
  apply Finset.card_biUnion
  intro a ha b hb hab
  exact g.B_disjoint ht ha hb hab

theorem Good.union_B_subset (g : G.Good) (ht : t ∈ G.W) :
    G.T.biUnion (G.B t) ⊆ G.missing t := by
  intro k hk
  obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk
  exact g.B_subset_missing ht ha hka

theorem Good.sum_m_le (g : G.Good) (ht : t ∈ G.W) :
    ∑ a ∈ G.T, G.m t a ≤ G.r t := by
  rw [g.sum_m_eq ht]
  exact Finset.card_le_card (g.union_B_subset ht)

theorem Good.cover_missing (g : G.Good) (ht : t ∈ G.W)
    (heq : ∑ a ∈ G.T, G.m t a = G.r t) :
    G.T.biUnion (G.B t) = G.missing t := by
  apply Finset.eq_of_subset_of_card_le (g.union_B_subset ht)
  rw [← g.sum_m_eq ht, heq]
  exact le_rfl

theorem Good.B_eq_missing (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) (heq : G.m t a = G.r t) :
    G.B t a = G.missing t :=
  Finset.eq_of_subset_of_card_le (g.B_subset_missing ht ha) heq.ge

theorem outgoing_of_not_missing (ha : a ∈ G.T) (hm : a ∉ G.missing t) :
    ∃ b, G.edge t a b := by
  by_contra hn
  exact hm (mem_missing.mpr ⟨ha, hn⟩)

theorem full_outgoing (h : G.r t = 0) (ha : a ∈ G.T) :
    ∃ b, G.edge t a b := by
  apply outgoing_of_not_missing ha
  have he : G.missing t = ∅ := Finset.card_eq_zero.mp h
  simp [he]

theorem Good.required_outgoing (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) :
    ∃ i j, G.distinguished t i ∧ G.edge t i j ∧
      1 ≤ G.h t i ∧ G.m t i = G.r t := by
  rcases hr with hf | ⟨i, hi, hm, hh⟩
  · obtain ⟨i, hzi⟩ := full_outgoing hf g.mem_z
    obtain ⟨j, hij⟩ := full_outgoing hf hzi.2.1
    have hl := g.edge_light ht hzi
    have hm := g.m_le_r ht hzi.2.1
    exact ⟨i, j, ⟨hzi.2.1, mem_A.mpr ⟨g.mem_z, hl.2.2⟩⟩,
      hij, edge_pos hzi, by omega⟩
  · have hmi : i ∉ G.missing t := by
      rw [← g.B_eq_missing ht hi.1 hm]
      exact G.self_notMem_B t i
    obtain ⟨j, hij⟩ := outgoing_of_not_missing hi.1 hmi
    exact ⟨i, j, hi, hij, hh, hm⟩

theorem Good.row_count (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    (∑ b ∈ G.T, if hasArrow G.W t a b then 1 else 0 : ℕ) +
      (if a ∈ G.missing t then 1 else 0) = 1 := by
  by_cases he : ∃ b, G.edge t a b
  · obtain ⟨b, hb⟩ := he
    have hm : a ∉ G.missing t :=
      fun h => (mem_missing.mp h).2 ⟨b, hb⟩
    rw [if_neg hm, Nat.add_zero, Finset.sum_eq_single_of_mem b hb.2.1]
    · simp [hb.2.2]
    · intro c hc hcb
      exact if_neg (fun h => hcb (g.edge_unique ht ⟨ha, hc, h⟩ hb))
  · have hm : a ∈ G.missing t := mem_missing.mpr ⟨ha, he⟩
    rw [if_pos hm]
    have hz : (∑ b ∈ G.T, if hasArrow G.W t a b then 1 else 0 : ℕ) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact if_neg (fun h => he ⟨b, ha, hb, h⟩)
    rw [hz]

theorem Good.sum_h_add_r (g : G.Good) (ht : t ∈ G.W) :
    (∑ a ∈ G.T, G.h t a) + G.r t = G.T.card := by
  have hh (a : E) :
      G.h t a = ∑ b ∈ G.T, if hasArrow G.W t b a then 1 else 0 := by
    simp [h, H, ← Finset.sum_filter]
  have hr : G.r t = ∑ a ∈ G.T, if a ∈ G.missing t then 1 else 0 := by
    have hs : G.T.filter (fun a => a ∈ G.missing t) = G.missing t := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_missing.mp h).1, h⟩⟩
    rw [← Finset.sum_filter, hs]
    simp [r]
  simp_rw [hh]
  rw [Finset.sum_comm, hr, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _a ∈ G.T, (1 : ℕ) :=
      Finset.sum_congr rfl fun _ ha => g.row_count ht ha
    _ = G.T.card := by simp

theorem Good.sum_h_le (g : G.Good) (ht : t ∈ G.W) :
    ∑ a ∈ G.T, G.h t a ≤ 7 := by
  have := g.sum_h_add_r ht
  have := g.small
  omega

theorem Good.no_triangle (g : G.Good)
    (hxy : G.edge t x y) (hyz : G.edge t y z) (hzx : G.edge t z x) :
    False := by
  let u := (1 / 3 : ℝ) • ((t - x) + (t - y) + (t - z))
  have hx : x + u ∈ interior G.K := by
    have h := g.body.convex.interior (g.inside (edge_target hzx))
      (g.inside (edge_target hyz))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    convert h using 1
    dsimp [u]
    module
  have hy : y + u ∈ interior G.K := by
    have h := g.body.convex.interior (g.inside (edge_target hxy))
      (g.inside (edge_target hzx))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    convert h using 1
    dsimp [u]
    module
  have hz : z + u ∈ interior G.K := by
    have h := g.body.convex.interior (g.inside (edge_target hyz))
      (g.inside (edge_target hxy))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    convert h using 1
    dsimp [u]
    module
  have hu : u ≠ 0 := by
    intro he
    rw [he, add_zero] at hx
    exact g.not_interior hxy.1 hx
  rcases g.noTriple u x hxy.1 y hyz.1 z hzx.1
      ⟨hu, 1, one_pos, by simpa using hx⟩
      ⟨hu, 1, one_pos, by simpa using hy⟩
      ⟨hu, 1, one_pos, by simpa using hz⟩ with he | he | he
  · exact edge_ne hxy he
  · exact edge_ne hzx he.symm
  · exact edge_ne hyz he

theorem Good.reciprocal_short (g : G.Good)
    (hab : G.edge t a b) (hba : G.edge t b a) :
    IsShortPair G.K a b := by
  refine ⟨edge_ne hab, ?_⟩
  exact Set.mem_sub.mpr ⟨t + a - b, g.inside (edge_target hba),
    t + b - a, g.inside (edge_target hab), by module⟩

theorem Good.z_not_reciprocal (g : G.Good)
    (hza : G.edge t G.z a) (haz : G.edge t a G.z) : False :=
  g.unpaired a hza.2.1 (g.reciprocal_short hza haz)

theorem Good.H_exchange (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) :
    G.H (t + b - a) a = insert b ((G.H t b).erase a) := by
  ext k
  by_cases hkb : k = b
  · subst k
    exact iff_of_true (edge_mem_H (edge_reverse ht e)) (Finset.mem_insert_self _ _)
  by_cases hka : k = a
  · subst k
    simp [mem_H, hasArrow, hkb]
  simp only [mem_H, Finset.mem_insert, Finset.mem_erase, hkb, hka,
    hasArrow, false_or, ne_eq, not_false_eq_true, true_and]
  have he : t + b - a + a - k = t + b - k := by abel
  rw [he]

theorem Good.h_exchange (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) :
    G.h (t + b - a) a = G.h t b := by
  have hn : b ∉ (G.H t b).erase a := by
    intro hb
    exact (mem_H.mp (Finset.mem_of_mem_erase hb)).2.1 rfl
  unfold h
  rw [g.H_exchange ht e, Finset.card_insert_of_notMem hn,
    Finset.card_erase_of_mem (edge_mem_H e)]
  have hp := edge_pos e
  unfold h at hp
  omega

theorem Good.persist (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) (hk : x ∈ G.A t a) :
    x ∈ G.A (t + b - a) a := by
  obtain ⟨hx, hxa, hl⟩ := mem_A.mp hk
  have hbK := g.body.frontier_subset (g.boundary e.2.1)
  have hcl : b ∈ closure (interior G.K) := by
    rw [g.body.convex.closure_interior_eq_closure_of_nonempty_interior
      g.body.interior_nonempty, g.body.isClosed.closure_eq]
    exact hbK
  have hv : b - a ∈ closure {w : E | Illuminates G.K w a} := by
    have hc : Continuous (fun v : E => v - a) := continuous_id.sub continuous_const
    have hi : (fun v : E => v - a) '' interior G.K ⊆
        {w : E | Illuminates G.K w a} := by
      rintro _ ⟨v, hv, rfl⟩
      exact illuminates_sub_of_mem_interior
        (fun h => g.not_interior e.1 (h.symm ▸ hv)) hv
    exact closure_mono hi (image_closure_subset_closure_image hc ⟨b, hcl, rfl⟩)
  have hp := illuminates_add_closure g.body.convex (g.boundary e.1)
    g.body.isClosed hl hv
  refine mem_A.mpr ⟨hx, hxa, ?_⟩
  convert hp using 1
  abel

theorem Good.persist_B (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) (hk : x ∈ G.A t a) (hne : x ≠ b) :
    x ∈ G.B (t + b - a) a := by
  refine mem_B.mpr ⟨g.persist ht e hk, ?_⟩
  intro hh
  rw [g.H_exchange ht e] at hh
  rcases Finset.mem_insert.mp hh with h | h
  · exact hne h
  · have hx := Finset.mem_of_mem_erase h
    have hl := g.H_subset_A ht b hx
    have he := g.light_unique ht
      (show G.light t x a from
        ⟨(mem_A.mp hk).1, e.1, (mem_A.mp hk).2⟩)
      (show G.light t x b from
        ⟨(mem_A.mp hl).1, e.2.1, (mem_A.mp hl).2⟩)
    exact edge_ne e he

theorem Good.m_image_lower (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) :
    G.h t a + G.m t a ≤ G.m (t + b - a) a + 1 := by
  have hs : (G.A t a).erase b ⊆ G.B (t + b - a) a := by
    intro k hk
    obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
    exact g.persist_B ht e hk hne
  have hc := Finset.card_le_card hs
  have hd := Finset.card_le_card
    (show G.A t a ⊆ insert b ((G.A t a).erase b) by
      intro k hk
      by_cases he : k = b
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he, hk⟩)))
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
    g.card_A ht] at hd
  unfold m at *
  omega

theorem Good.m_image_lower_unflagged (g : G.Good) (ht : t ∈ G.W)
    (e : G.edge t a b) (hf : b ∉ G.A t a) :
    G.h t a + G.m t a ≤ G.m (t + b - a) a := by
  rw [← g.card_A ht]
  apply Finset.card_le_card
  intro k hk
  exact g.persist_B ht e hk (by
    intro h
    subst k
    exact hf hk)

variable (G : Board E)

def flagged (s a b : E) : Prop :=
  b ∈ G.H s a ∧ b ∈ G.A (s + a - b) a

variable {G : Board E}

theorem Good.flag_unique (g : G.Good) (ha : a ∈ G.T)
    (hb : G.flagged t a b) (hc : G.flagged t a c) : b = c := by
  by_contra hbc
  obtain ⟨hbT, hba, htb⟩ := mem_H.mp hb.1
  obtain ⟨hcT, hca, htc⟩ := mem_H.mp hc.1
  have hlb := (mem_A.mp hb.2).2.2
  have hlc := (mem_A.mp hc.2).2.2
  let u := t + a - b - c
  have hua : Illuminates G.K u a := by
    have hh := convex_illuminating_dirs g.body.convex (g.boundary ha)
      g.body.isClosed hlb hlc
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    change Illuminates G.K _ a at hh
    convert hh using 1
    dsimp [u]
    module
  have hub : Illuminates G.K u b := by
    refine ⟨hua.1, 1, one_pos, ?_⟩
    rw [one_smul]
    convert g.inside htc using 1
    dsimp [u]
    abel
  have huc : Illuminates G.K u c := by
    refine ⟨hua.1, 1, one_pos, ?_⟩
    rw [one_smul]
    convert g.inside htb using 1
    dsimp [u]
    abel
  rcases g.noTriple u a ha b hbT c hcT hua hub huc with h | h | h
  · exact hba h.symm
  · exact hca h.symm
  · exact hbc h

theorem two_terms_le {α : Type*} (S : Finset α) (f : α → ℕ)
    {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    f i + f j ≤ ∑ a ∈ S, f a := by
  classical
  have hs : ({i, j} : Finset α) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := f) (fun _ _ _ => Nat.zero_le _)
  simpa [hne] using h

theorem three_terms_le {α : Type*} (S : Finset α) (f : α → ℕ)
    {i j k : α} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f i + f j + f k ≤ ∑ a ∈ S, f a := by
  classical
  have hs : ({i, j, k} : Finset α) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := f) (fun _ _ _ => Nat.zero_le _)
  simpa [hij, hik, hjk, Nat.add_assoc] using h

theorem four_terms_le {α : Type*} (S : Finset α) (f : α → ℕ)
    {i j k l : α} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f i + f j + f k + f l ≤ ∑ a ∈ S, f a := by
  classical
  have hs : ({i, j, k, l} : Finset α) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := f) (fun _ _ _ => Nat.zero_le _)
  simpa [hij, hik, hil, hjk, hjl, hkl, Nat.add_assoc] using h

variable (G : Board E)

def ordinary (t i j : E) : Prop :=
  G.distinguished t i ∧ G.edge t i j ∧
    (j ∈ G.A t i ∨ G.h t j ≤ G.h t i + G.m t i)

def high (t : E) : Prop :=
  ∃ x ∈ G.T, 3 ≤ G.h t x

def descending (t x y : E) : Prop :=
  G.edge t x y ∧ 3 ≤ G.h t x ∧ G.h t y < G.h t x

def reciprocal (t y p : E) : Prop :=
  G.edge t y p ∧ G.edge t p y

def stop (t y : E) : Prop :=
  G.h t y = 1 ∨ ∃ p, G.reciprocal t y p

def advance (t x y : E) : Prop :=
  G.edge t x y ∧ ¬ G.stop t y

def lastStep (t x y : E) : Prop :=
  G.edge t x y ∧ G.stop t y ∧
    ∃ i, G.distinguished t i ∧ Relation.ReflTransGen (G.advance t) i x

def splitTest (t x y p : E) : Prop :=
  p ≠ x ∧ G.reciprocal t y p ∧ t + (2 : ℝ) • (y - p) ∈ G.W

def lowPlan (t x y c d : E) : Prop :=
  G.lastStep t x y ∧
    ((c = x ∧ d = y ∧ ¬ ∃ p, G.splitTest t x y p) ∨
      (c = y ∧ G.splitTest t x y d))

def mainPlan (t a b c d : E) : Prop :=
  G.edge t a b ∧ G.edge t c d ∧
    ((G.ordinary t a b ∧ c = a ∧ d = b) ∨
      ((¬ ∃ i j, G.ordinary t i j) ∧
        ((G.high t ∧
          ((G.descending t a b ∧ c = a ∧ d = b) ∨
            ((¬ ∃ x y, G.descending t x y) ∧
              G.reciprocal t a b ∧ G.h t a = 3 ∧ G.h t b = 3 ∧ c = b ∧ d = a))) ∨
          (¬ G.high t ∧ G.r t = 0 ∧ G.lowPlan t a b c d))))

def splitStart (t x y p : E) : Prop :=
  t ∈ G.W ∧ G.r t = 0 ∧
    (¬ ∃ i j, G.ordinary t i j) ∧ ¬ G.high t ∧
    G.lastStep t x y ∧ G.splitTest t x y p

def chain (u y x p : E) : Prop :=
  ∃ t₀ : E, ∃ l : ℕ, 1 ≤ l ∧ G.splitStart t₀ x y p ∧
    u = t₀ - (l : ℝ) • (y - p) ∧ G.edge u p y ∧ G.B u y = {x}

def mixed (u y : E) : Prop :=
  G.h u y = 2 ∧ G.m u y = 2

def common (u y : E) : Prop :=
  y ∈ G.T ∧ ¬ G.distinguished u y ∧
    (∀ k ∈ G.missing u, k ∉ G.B u y →
      ∃ d, G.distinguished u d ∧ k ∈ G.B u d) ∧
    (∀ d, G.distinguished u d → G.m u d ≤ G.h u d) ∧
    (∀ d, G.distinguished u d → G.edge u G.z d →
      G.m u d = 1 → IsEligible G.K d G.z)

def firstHalf (u y a b : E) : Prop :=
  2 ≤ G.h u y ∧ a = y ∧ G.edge u a b

def distinguishedHalf (u a b : E) : Prop :=
  G.distinguished u a ∧ 0 < G.m u a ∧ G.edge u a b

def nonreciprocalHalf (u a b : E) : Prop :=
  G.edge u a b ∧ ¬ G.edge u b a ∧ 2 ≤ G.h u a ∧ G.h u b = 1

def highHalf (u q a b : E) : Prop :=
  3 ≤ G.h u q ∧ a = q ∧ G.edge u a b

def diversion (u y x p q a b : E) : Prop :=
  a = q ∧ b = x ∧ G.edge u q x ∧ G.h u q = 2 ∧
    (∃ w ∈ G.T, G.H u q = {y, w} ∧ IsShortPair G.K q w) ∧
    IsEligible G.K p G.z

def prefer (P Q : E → E → Prop) (a b : E) : Prop :=
  P a b ∨ ((¬ ∃ x y, P x y) ∧ Q a b)

def lastHalf (u y x p q a b : E) : Prop :=
  prefer (G.nonreciprocalHalf u)
    (prefer (G.highHalf u q)
      (prefer (G.diversion u y x p q)
        (fun a b => a = y ∧ b = q ∧ G.edge u a b))) a b

def chainHalf (u y a b : E) : Prop :=
  ∃ x p q, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p) ∧
    G.h u y = 1 ∧ G.edge u y q ∧ G.lastHalf u y x p q a b

def halfPlan (u a b : E) : Prop :=
  G.edge u a b ∧
    ∃ y, G.common u y ∧
      (G.mixed u y ∨ ∃ x p, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p)) ∧
      prefer (G.firstHalf u y)
        (prefer (G.distinguishedHalf u) (G.chainHalf u y)) a b

variable {G : Board E}

private theorem prefer_exists_left {P Q : E → E → Prop}
    (h : ∃ a b, P a b) : ∃ a b, prefer P Q a b := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, Or.inl h⟩

private theorem prefer_exists_right {P Q : E → E → Prop}
    (h : ∃ a b, Q a b) : ∃ a b, prefer P Q a b := by
  by_cases hp : ∃ a b, P a b
  · exact prefer_exists_left hp
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, Or.inr ⟨hp, h⟩⟩

private theorem prefer_imp {P Q R : E → E → Prop}
    (hp : ∀ a b, P a b → R a b) (hq : ∀ a b, Q a b → R a b)
    {a b : E} (h : prefer P Q a b) : R a b := by
  rcases h with h | ⟨_, h⟩
  · exact hp a b h
  · exact hq a b h

theorem lastHalf_edge {u y x p q a b : E} (h : G.lastHalf u y x p q a b) :
    G.edge u a b := by
  unfold lastHalf at h
  refine prefer_imp (R := G.edge u) (fun _ _ h => h.1) ?_ h
  intro i j hij
  refine prefer_imp (R := G.edge u) (fun _ _ h => h.2.2) ?_ hij
  intro k l hkl
  refine prefer_imp (R := G.edge u) ?_ (fun _ _ h => h.2.2) hkl
  intro v w hvw
  obtain ⟨rfl, rfl, he, _⟩ := hvw
  exact he

theorem chainHalf_edge {u y a b : E} (h : G.chainHalf u y a b) :
    G.edge u a b := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := h
  exact lastHalf_edge h

theorem halfPlan_of_choice {u y a b : E}
    (hc : G.common u y)
    (hconf : G.mixed u y ∨ ∃ x p, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p))
    (h : prefer (G.firstHalf u y)
      (prefer (G.distinguishedHalf u) (G.chainHalf u y)) a b) :
    G.halfPlan u a b := by
  refine ⟨?_, y, hc, hconf, h⟩
  refine prefer_imp (R := G.edge u) (fun _ _ h => h.2.2) ?_ h
  intro i j hij
  exact prefer_imp (R := G.edge u) (fun _ _ h => h.2.2)
    (fun _ _ h => chainHalf_edge h) hij

theorem Good.high_plan (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) (ho : ¬ ∃ i j, G.ordinary t i j)
    (hh : G.high t) : ∃ a b c d, G.mainPlan t a b c d := by
  by_cases hd : ∃ x y, G.descending t x y
  · obtain ⟨x, y, hxy⟩ := hd
    exact ⟨x, y, x, y, hxy.1, hxy.1,
      Or.inr ⟨ho, Or.inl ⟨hh, Or.inl ⟨hxy, rfl, rfl⟩⟩⟩⟩
  have hmono (x y : E) (he : G.edge t x y) (hx : 3 ≤ G.h t x) :
      G.h t x ≤ G.h t y := by
    by_contra! h
    exact hd ⟨x, y, he, hx, h⟩
  have hf : G.r t = 0 := by
    by_contra hne
    obtain ⟨i, j, hi, hij, hhi, hmi⟩ := g.required_outgoing ht hr
    have hjA : j ∉ G.A t i := fun h =>
      ho ⟨i, j, hi, hij, Or.inl h⟩
    have hjh : G.h t i + G.m t i < G.h t j := by
      by_contra! h
      exact ho ⟨i, j, hi, hij, Or.inr h⟩
    have hj3 : 3 ≤ G.h t j := by omega
    have hjm : j ∉ G.missing t := by
      rw [← g.B_eq_missing ht hi.1 hmi]
      exact fun h => hjA (mem_B.mp h).1
    obtain ⟨k, hjk⟩ := outgoing_of_not_missing hij.2.1 hjm
    have hkh := hmono j k hjk hj3
    have hik : i ≠ k := by
      intro he
      subst k
      omega
    have hsum := three_terms_le G.T (G.h t) hi.1 hij.2.1 hjk.2.1
      (edge_ne hij) hik (edge_ne hjk)
    have hcount := g.sum_h_add_r ht
    have hsmall := g.small
    omega
  obtain ⟨x, hx, hx3⟩ := hh
  obtain ⟨y, hxy⟩ := full_outgoing hf hx
  have hy3 := hmono x y hxy hx3
  obtain ⟨w, hyw⟩ := full_outgoing hf hxy.2.1
  have hw3 := hmono y w hyw (by omega)
  have hwx : w = x := by
    by_contra hne
    have hsum := three_terms_le G.T (G.h t) hx hxy.2.1 hyw.2.1
      (edge_ne hxy) (Ne.symm hne) (edge_ne hyw)
    have hle := g.sum_h_le ht
    omega
  subst w
  have hpair := two_terms_le G.T (G.h t) hx hxy.2.1 (edge_ne hxy)
  have hle := g.sum_h_le ht
  have hx3' : G.h t x = 3 := by omega
  have hy3' : G.h t y = 3 := by omega
  exact ⟨x, y, y, x, hxy, hyw,
    Or.inr ⟨ho, Or.inl ⟨⟨x, hx, hx3⟩,
      Or.inr ⟨hd, ⟨hxy, hyw⟩, hx3', hy3', rfl, rfl⟩⟩⟩⟩

theorem Good.low_full (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) (ho : ¬ ∃ i j, G.ordinary t i j)
    (hh : ¬ G.high t) : G.r t = 0 := by
  obtain ⟨i, j, hi, hij, hhi, hmi⟩ := g.required_outgoing ht hr
  have hj : G.h t j ≤ 2 := by
    by_contra! h
    exact hh ⟨j, hij.2.1, h⟩
  have hlt : G.h t i + G.m t i < G.h t j := by
    by_contra! h
    exact ho ⟨i, j, hi, hij, Or.inr h⟩
  omega

theorem Good.lastStep_exists (g : G.Good) (ht : t ∈ G.W)
    (hf : G.r t = 0) : ∃ x y, G.lastStep t x y := by
  obtain ⟨i, hzi⟩ := full_outgoing hf g.mem_z
  have hd : G.distinguished t i :=
    ⟨hzi.2.1, mem_A.mpr ⟨g.mem_z, (g.edge_light ht hzi).2.2⟩⟩
  by_contra hn
  have next (x : E) (hx : x ∈ G.T)
      (hr : Relation.ReflTransGen (G.advance t) i x) :
      ∃ y, G.edge t x y ∧ ¬ G.stop t y ∧
        Relation.ReflTransGen (G.advance t) i y ∧ 2 ≤ G.h t y := by
    obtain ⟨y, he⟩ := full_outgoing hf hx
    have hs : ¬ G.stop t y :=
      fun h => hn ⟨x, y, he, h, i, hd, hr⟩
    have hp := edge_pos he
    have hne : G.h t y ≠ 1 := fun h => hs (Or.inl h)
    exact ⟨y, he, hs, hr.tail ⟨he, hs⟩, by omega⟩
  obtain ⟨a, hia, hsa, hra, ha⟩ :=
    next i hd.1 Relation.ReflTransGen.refl
  obtain ⟨b, hab, hsb, hrb, hb⟩ := next a hia.2.1 hra
  obtain ⟨c, hbc, hsc, hrc, hc⟩ := next b hab.2.1 hrb
  obtain ⟨d, hcd, _, _, hd'⟩ := next c hbc.2.1 hrc
  have hac : a ≠ c := by
    intro h
    subst c
    exact hsa (Or.inr ⟨b, hab, hbc⟩)
  have hbd : b ≠ d := by
    intro h
    subst d
    exact hsb (Or.inr ⟨c, hbc, hcd⟩)
  have had : a ≠ d := by
    intro h
    subst d
    exact g.no_triangle hab hbc hcd
  have hsum := four_terms_le G.T (G.h t) hia.2.1 hab.2.1 hbc.2.1 hcd.2.1
    (edge_ne hab) hac had (edge_ne hbc) hbd (edge_ne hcd)
  have hle := g.sum_h_le ht
  omega

theorem Good.mainPlan_exists (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) : ∃ a b c d, G.mainPlan t a b c d := by
  by_cases ho : ∃ i j, G.ordinary t i j
  · obtain ⟨i, j, hij⟩ := ho
    exact ⟨i, j, i, j, hij.2.1, hij.2.1, Or.inl ⟨hij, rfl, rfl⟩⟩
  by_cases hh : G.high t
  · exact g.high_plan ht hr ho hh
  have hf := g.low_full ht hr ho hh
  obtain ⟨x, y, hxy⟩ := g.lastStep_exists ht hf
  by_cases hs : ∃ p, G.splitTest t x y p
  · obtain ⟨p, hp⟩ := hs
    exact ⟨x, y, y, p, hxy.1, hp.2.1.1,
      Or.inr ⟨ho, Or.inr ⟨hh, hf, hxy, Or.inr ⟨rfl, hp⟩⟩⟩⟩
  · exact ⟨x, y, x, y, hxy.1, hxy.1,
      Or.inr ⟨ho, Or.inr ⟨hh, hf, hxy, Or.inl ⟨rfl, rfl, hs⟩⟩⟩⟩

theorem Good.chain_exclusion (g : G.Good) {u y x p : E}
    (hu : u ∈ G.W) (hc : G.chain u y x p) :
    ¬ G.light u y x := by
  obtain ⟨t₀, l, hl, hs, heq, hpy, hB⟩ := hc
  obtain ⟨ht₀, _, _, _, hlast, hsplit⟩ := hs
  obtain ⟨hpx, hrec, hv⟩ := hsplit
  have hxy := hlast.1
  have hw := g.inside (edge_target hxy)
  have hv' := g.inside hv
  have hu' := g.inside hu
  have hxT := hxy.1
  have hyT := hxy.2.1
  have hpT := hpy.1
  intro hlight
  let L : ℝ := l
  let α : ℝ := L / (L + 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hden : 0 < L + 2 := by linarith
  have hα0 : 0 ≤ α := div_nonneg hL hden.le
  have hαle : α ≤ 1 := by
    dsimp [α]; rw [div_le_iff₀ hden]; linarith
  let v := t₀ + (2 : ℝ) • (y - p)
  let w := t₀ + y - x
  let d := (1 / 2 : ℝ) • (u - y) + (1 / 2 : ℝ) • (v - x)
  have hq_mem : α • u + (1 - α) • v ∈ interior G.K :=
    g.body.convex.interior hu' hv' hα0 (sub_nonneg.mpr hαle) (by ring)
  have hq_eq : α • u + (1 - α) • v = t₀ + (2 - L) • (y - p) := by
    rw [heq]
    dsimp [v]
    have h1 : -α * L + (1 - α) * 2 = 2 - L := by
      dsimp [α]; field_simp [hden.ne']; ring
    have h2 : α • (t₀ - (l : ℝ) • (y - p)) + (1 - α) • (t₀ + (2 : ℝ) • (y - p)) =
        t₀ + (-α * (l : ℝ) + (1 - α) * 2) • (y - p) := by module
    rw [h2]
    change t₀ + (-α * L + (1 - α) * 2) • (y - p) = _
    rw [h1]
  have hq_mem' : t₀ + (2 - L) • (y - p) ∈ interior G.K := hq_eq ▸ hq_mem
  have hdY : y + d ∈ interior G.K := by
    have h := g.body.convex.interior hw hq_mem'
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert h using 1
    dsimp [d, v, w, L]
    rw [heq]
    module
  have hdne : d ≠ 0 := by
    intro he
    rw [he, add_zero] at hdY
    exact g.not_interior hyT hdY
  have hdP : p + d ∈ interior G.K := by
    have h := g.body.convex.interior hw hu'
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert h using 1
    dsimp [d, v, w]
    module
  have hdX : Illuminates G.K d x := by
    have hxv : Illuminates G.K (v - x) x :=
      illuminates_sub_of_mem_interior
        (fun h => g.not_interior hxT (h.symm ▸ hv')) hv'
    exact convex_illuminating_dirs g.body.convex (g.boundary hxT)
      g.body.isClosed hlight.2.2.2 hxv
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hdY' : Illuminates G.K d y :=
    ⟨hdne, 1, one_pos, by simpa using hdY⟩
  have hdP' : Illuminates G.K d p :=
    ⟨hdne, 1, one_pos, by simpa using hdP⟩
  rcases g.noTriple d x hxT y hyT p hpT hdX hdY' hdP' with h | h | h
  · exact edge_ne hxy h
  · exact hpx h.symm
  · exact edge_ne hpy h.symm

theorem halfPlan_of_first {u y : E} (hc : G.common u y)
    (hconf : G.mixed u y ∨ ∃ x p, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p))
    (hh : 2 ≤ G.h u y) (he : ∃ q, G.edge u y q) :
    ∃ a b, G.halfPlan u a b := by
  obtain ⟨q, hq⟩ := he
  exact ⟨y, q, halfPlan_of_choice hc hconf (Or.inl ⟨hh, rfl, hq⟩)⟩

theorem halfPlan_of_distinguished {u y d : E} (hc : G.common u y)
    (hconf : G.mixed u y ∨ ∃ x p, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p))
    (hd : G.distinguished u d) (hm : 0 < G.m u d)
    (he : ∃ q, G.edge u d q) :
    ∃ a b, G.halfPlan u a b := by
  obtain ⟨q, hq⟩ := he
  have h : ∃ a b, G.distinguishedHalf u a b :=
    ⟨d, q, hd, hm, hq⟩
  obtain ⟨a, b, hab⟩ := prefer_exists_right
    (P := G.firstHalf u y)
    (prefer_exists_left (Q := G.chainHalf u y) h)
  exact ⟨a, b, halfPlan_of_choice hc hconf hab⟩

theorem Good.chain_halfPlan (g : G.Good) {u y x p : E}
    (hu : u ∈ G.W) (hc : G.common u y) (hchain : G.chain u y x p)
    (hno_zp : ¬ (G.h u y = 1 ∧ G.edge u G.z p)) :
    ∃ a b, G.halfPlan u a b := by
  have hconf : G.mixed u y ∨ ∃ x p, G.chain u y x p ∧ ¬ (G.h u y = 1 ∧ G.edge u G.z p) :=
    Or.inr ⟨x, p, hchain, hno_zp⟩
  have hnot := g.chain_exclusion hu hchain
  obtain ⟨t₀, l, hl, hs, heq, hpy, hB⟩ := hchain
  by_cases hy : ∃ q, G.edge u y q
  · by_cases hh : 2 ≤ G.h u y
    · exact halfPlan_of_first hc hconf hh hy
    obtain ⟨q, hq⟩ := hy
    have hp := edge_pos hpy
    have hy1 : G.h u y = 1 := by omega
    have hlast : ∃ a b, G.lastHalf u y x p q a b := by
      unfold lastHalf
      apply prefer_exists_right
      apply prefer_exists_right
      apply prefer_exists_right
      exact ⟨y, q, rfl, rfl, hq⟩
    obtain ⟨a, b, hab⟩ := hlast
    have hch : ∃ a b, G.chainHalf u y a b :=
      ⟨a, b, x, p, q, ⟨t₀, l, hl, hs, heq, hpy, hB⟩, hno_zp, hy1, hq, hab⟩
    obtain ⟨a, b, hab⟩ := prefer_exists_right (P := G.firstHalf u y)
      (prefer_exists_right (P := G.distinguishedHalf u) hch)
    exact ⟨a, b, halfPlan_of_choice hc hconf hab⟩
  · have hym : y ∈ G.missing u := mem_missing.mpr ⟨hc.1, hy⟩
    obtain ⟨d, hd, hyd⟩ :=
      hc.2.2.1 y hym (G.self_notMem_B u y)
    have hmd : 0 < G.m u d := Finset.card_pos.mpr ⟨y, hyd⟩
    have hde : ∃ q, G.edge u d q := by
      by_contra hdn
      have hdm : d ∈ G.missing u := mem_missing.mpr ⟨hd.1, hdn⟩
      have hdy : d ∈ G.B u y := by
        by_contra hdny
        obtain ⟨d', hd', hdd'⟩ := hc.2.2.1 d hdm hdny
        have he := g.distinguished_unique hu hd hd'
        subst d'
        exact G.self_notMem_B u d hdd'
      rw [hB, Finset.mem_singleton] at hdy
      subst d
      have hl := (mem_A.mp (mem_B.mp hyd).1).2
      exact hnot ⟨hc.1, hd.1, hl⟩
    exact halfPlan_of_distinguished hc hconf hd hmd hde

variable (G : Board E)

def ticket (x y a b : E) : ℕ :=
  if a = x then if b = y then 1 else 0 else 0

def paymentSpec (t : E) (f : E → E → ℕ) : Prop :=
  if G.required t then
    ∃ a b c d, G.mainPlan t a b c d ∧
      f = fun i j => ticket a b i j + ticket c d i j
  else if ∃ a b, G.halfPlan t a b then
    ∃ a b, G.halfPlan t a b ∧ f = ticket a b
  else f = fun _ _ => 0

def weight₂ (t : E) : E → E → ℕ :=
  if h : ∃ f, G.paymentSpec t f then h.choose else fun _ _ => 0

def weight (t a b : E) : ℝ :=
  (G.weight₂ t a b : ℝ) / 2

def P₂ (t : E) : ℕ :=
  ∑ a ∈ G.T, ∑ b ∈ G.T, G.weight₂ t a b

def M₂a (s a : E) : ℕ :=
  ∑ b ∈ G.T, if G.edge s b a then G.weight₂ (s + a - b) a b else 0

def M₂ (s : E) : ℕ :=
  ∑ a ∈ G.T, G.M₂a s a

def P (t : E) : ℝ := (G.P₂ t : ℝ) / 2

def M_a (s a : E) : ℝ := (G.M₂a s a : ℝ) / 2

def M (s : E) : ℝ := (G.M₂ s : ℝ) / 2

variable {G : Board E}

theorem Good.paymentSpec_exists (g : G.Good) (ht : t ∈ G.W) :
    ∃ f, G.paymentSpec t f := by
  unfold paymentSpec
  by_cases hr : G.required t
  · simp only [if_pos hr]
    obtain ⟨a, b, c, d, h⟩ := g.mainPlan_exists ht hr
    exact ⟨_, a, b, c, d, h, rfl⟩
  simp only [if_neg hr]
  by_cases hh : ∃ a b, G.halfPlan t a b
  · simp only [if_pos hh]
    obtain ⟨a, b, h⟩ := hh
    exact ⟨_, a, b, h, rfl⟩
  · simp only [if_neg hh]
    exact ⟨_, rfl⟩

theorem Good.weight₂_spec (g : G.Good) (ht : t ∈ G.W) :
    G.paymentSpec t (G.weight₂ t) := by
  unfold weight₂
  rw [dif_pos (g.paymentSpec_exists ht)]
  exact Classical.choose_spec (g.paymentSpec_exists ht)

private theorem ticket_sum (T : Finset E) {x y : E}
    (hx : x ∈ T) (hy : y ∈ T) :
    ∑ a ∈ T, ∑ b ∈ T, ticket x y a b = 1 := by
  simp [ticket, hx, hy]

private theorem ticket_zero {x y a b : E} (he : G.edge t x y)
    (hn : ¬ G.edge t a b) : ticket x y a b = 0 := by
  by_cases ha : a = x
  · subst a
    by_cases hb : b = y
    · subst b
      exact (hn he).elim
    simp [ticket, hb]
  simp [ticket, ha]

theorem Good.weight₂_zero (g : G.Good) (ht : t ∈ G.W)
    (hn : ¬ G.edge t a b) : G.weight₂ t a b = 0 := by
  have hs := g.weight₂_spec ht
  unfold paymentSpec at hs
  split at hs
  · obtain ⟨i, j, k, l, h, he⟩ := hs
    rw [he]
    exact Nat.add_eq_zero.mpr
      ⟨ticket_zero h.1 hn, ticket_zero h.2.1 hn⟩
  · split at hs
    · obtain ⟨i, j, h, he⟩ := hs
      rw [he]
      exact ticket_zero h.1 hn
    · rw [hs]

theorem Good.P₂_required (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) : G.P₂ t = 2 := by
  have hs := g.weight₂_spec ht
  rw [paymentSpec, if_pos hr] at hs
  obtain ⟨i, j, k, l, h, he⟩ := hs
  unfold P₂
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [ticket_sum G.T h.1.1 h.1.2.1, ticket_sum G.T h.2.1.1 h.2.1.2.1]

theorem Good.P₂_half (g : G.Good) (ht : t ∈ G.W)
    (hr : ¬ G.required t) (hh : ∃ a b, G.halfPlan t a b) :
    G.P₂ t = 1 := by
  have hs := g.weight₂_spec ht
  rw [paymentSpec, if_neg hr, if_pos hh] at hs
  obtain ⟨i, j, h, he⟩ := hs
  unfold P₂
  rw [he]
  exact ticket_sum G.T h.1.1 h.1.2.1

theorem Good.P₂_pos (g : G.Good) (ht : t ∈ G.W)
    (hh : ∃ a b, G.halfPlan t a b) : 1 ≤ G.P₂ t := by
  by_cases hr : G.required t
  · rw [g.P₂_required ht hr]
    norm_num
  · rw [g.P₂_half ht hr hh]

theorem Good.P₂_le (g : G.Good) (ht : t ∈ G.W) : G.P₂ t ≤ 2 := by
  by_cases hr : G.required t
  · rw [g.P₂_required ht hr]
  by_cases hh : ∃ a b, G.halfPlan t a b
  · rw [g.P₂_half ht hr hh]
    norm_num
  have hs := g.weight₂_spec ht
  rw [paymentSpec, if_neg hr, if_neg hh] at hs
  simp [P₂, hs]

theorem Good.weight₂_le (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) (hb : b ∈ G.T) : G.weight₂ t a b ≤ 2 := by
  have h₁ : G.weight₂ t a b ≤ ∑ j ∈ G.T, G.weight₂ t a j :=
    Finset.single_le_sum (f := G.weight₂ t a) (fun _ _ => Nat.zero_le _) hb
  have h₂ : (∑ j ∈ G.T, G.weight₂ t a j) ≤ G.P₂ t :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ G.T, G.weight₂ t i j)
      (fun _ _ => Nat.zero_le _) ha
  exact h₁.trans (h₂.trans (g.P₂_le ht))

theorem Good.M₂a_le_h (g : G.Good) (ha : a ∈ G.T) :
    G.M₂a t a ≤ 2 * G.h t a := by
  have he :
      G.M₂a t a =
        ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b := by
    unfold M₂a H
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    simp [edge, hb, ha]
  rw [he]
  calc
    _ ≤ ∑ _b ∈ G.H t a, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hb, he⟩ := mem_H.mp hb
      exact g.weight₂_le he.2 ha hb
    _ = 2 * G.h t a := by simp [h, Nat.mul_comm]

theorem P_eq_sum (G : Board E) (t : E) :
    G.P t = ∑ a ∈ G.T, ∑ b ∈ G.T, G.weight t a b := by
  simp [P, P₂, weight, Finset.sum_div]

theorem M_eq_sum (G : Board E) (t : E) :
    G.M t = ∑ a ∈ G.T, G.M_a t a := by
  simp [M, M₂, M_a, Finset.sum_div]

theorem M_a_eq_sum (G : Board E) (s a : E) (ha : a ∈ G.T) :
    G.M_a s a = ∑ b ∈ G.H s a, G.weight (s + a - b) a b := by
  unfold M_a M₂a H weight
  rw [Finset.sum_filter]
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases he : hasArrow G.W s b a
  · simp [edge, hb, ha, he]
  · simp [edge, hb, ha, he]

theorem Good.weight_nonneg (g : G.Good) (t a b : E) :
    0 ≤ G.weight t a b := by
  unfold weight
  positivity

theorem Good.weight_le_one (g : G.Good) (ht : t ∈ G.W)
    (ha : a ∈ G.T) (hb : b ∈ G.T) :
    G.weight t a b ≤ 1 := by
  unfold weight
  have h : (G.weight₂ t a b : ℝ) ≤ 2 := by
    exact_mod_cast g.weight₂_le ht ha hb
  linarith

theorem Good.P_required (g : G.Good) (ht : t ∈ G.W)
    (hr : G.required t) : G.P t = 1 := by
  simp [P, g.P₂_required ht hr]

theorem Good.P_le_one (g : G.Good) (ht : t ∈ G.W) :
    G.P t ≤ 1 := by
  unfold P
  have h : (G.P₂ t : ℝ) ≤ 2 := by exact_mod_cast g.P₂_le ht
  linarith

structure Receipt (G : Board E) (t a : E) : Prop where
  le_m : G.M₂a t a ≤ 2 * G.m t a
  le_h : G.M₂a t a ≤ 2 * G.h t a
  eligible : G.distinguished t a → G.edge t G.z a →
    G.m t a = 1 → G.M₂a t a = 2 → IsEligible G.K a G.z
  outside : ¬ G.distinguished t a → 0 < G.m t a →
    G.M₂a t a + 1 ≤ 2 * G.m t a
  exception : ¬ G.distinguished t a → 0 < G.m t a →
    G.M₂a t a + 1 = 2 * G.m t a →
      ((G.m t a = 1 ∧ ∃ x p, G.chain t a x p ∧ ¬ G.edge t G.z p ∧ ¬ G.edge t G.z a) ∨
        (G.mixed t a ∧ G.M₂a t a = 3))

variable {G : Board E} {s t a b c x y z : E}

theorem M₂a_eq_sum_H (ha : a ∈ G.T) :
    G.M₂a t a = ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b := by
  unfold M₂a H
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  simp [edge, hb, ha]

theorem sum_le_of_atMostOne_pos {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (hle : ∀ x ∈ S, f x ≤ k)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, 0 < f x → 0 < f y → x = y) :
    ∑ x ∈ S, f x ≤ k := by
  by_cases h : ∃ x ∈ S, 0 < f x
  · obtain ⟨x, hx, hfx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact hle x hx
    · intro y hy hyx
      by_contra hne
      exact hyx (huniq y hy x hx (Nat.pos_of_ne_zero hne) hfx)
  · have hz : ∑ x ∈ S, f x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      by_contra hne
      exact h ⟨x, hx, Nat.pos_of_ne_zero hne⟩
    omega

theorem sum_le_card_add_one {α : Type*} (S : Finset α) (f : α → ℕ)
    (hle : ∀ x ∈ S, f x ≤ 2)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, 1 < f x → 1 < f y → x = y) :
    ∑ x ∈ S, f x ≤ S.card + 1 := by
  by_cases h : ∃ x ∈ S, 1 < f x
  · obtain ⟨x, hx, hfx⟩ := h
    rw [← Finset.add_sum_erase S f hx]
    have hrest : ∑ y ∈ S.erase x, f y ≤ (S.erase x).card := by
      calc
        _ ≤ ∑ _y ∈ S.erase x, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro y hy
          have hyS := Finset.mem_of_mem_erase hy
          have hyx := (Finset.mem_erase.mp hy).1
          by_contra hgt
          exact hyx (huniq y hyS x hx (by omega) hfx)
        _ = (S.erase x).card := by simp
    have hcard := Finset.card_erase_add_one hx
    have hfx2 := hle x hx
    omega
  · calc
      _ ≤ ∑ _x ∈ S, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro x hx
        by_contra hgt
        exact h ⟨x, hx, by omega⟩
      _ = S.card := by simp
      _ ≤ S.card + 1 := Nat.le_succ _

theorem flagged_eligible (g : G.Good) (hs : s ∈ G.W)
    (hf : G.flagged s a b) : IsEligible G.K a b :=
  Steps.flagged_implies_eligible (g.inside hs) (mem_A.mp hf.2).2

theorem mate_not_flagged [FiniteDimensional ℝ E] (g : G.Good) (hs : s ∈ G.W)
    (ha : a ∈ G.T) (hb : b ∈ G.T) (hc : c ∈ G.T)
    (hbc : IsShortPair G.K b c) (hca : c ≠ a) : ¬ G.flagged s a b := by
  intro hf
  have h1 := flagged_eligible g hs hf
  have h2 := Steps.isShortPair_implies_eligible (Steps.isShortPair_symm hbc)
  have heq := Steps.eligible_unique g.body g.boundary g.noTriple ha hc hb h1 h2
  exact hca heq.symm

theorem edge_of_mem_H (hs : s ∈ G.W) (ha : a ∈ G.T) (hb : b ∈ G.H s a) :
    G.edge (s + a - b) a b := by
  obtain ⟨hbT, hba⟩ := mem_H.mp hb
  exact edge_reverse hs ⟨hbT, ha, hba⟩

theorem src_mem_W (hb : b ∈ G.H s a) : s + a - b ∈ G.W :=
  (mem_H.mp hb).2.2

theorem src_add_eq (s a b : E) : (s + a - b) + b - a = s := by abel

theorem distinguished_persist (g : G.Good) (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hb : b ∈ G.H s a) (hd : G.distinguished (s + a - b) a) :
    G.distinguished s a := by
  have he := edge_of_mem_H hs ha hb
  have hp := g.persist (src_mem_W hb) he hd.2
  rw [src_add_eq] at hp
  exact ⟨ha, hp⟩

theorem distinguished_edge_z_flag (g : G.Good) (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hb : b ∈ G.H s a) (hd : G.distinguished (s + a - b) a)
    (hz : G.edge s G.z a) : b = G.z ∧ G.flagged s a b := by
  have he := edge_of_mem_H hs ha hb
  by_cases hbz : b = G.z
  · subst b
    exact ⟨rfl, hb, hd.2⟩
  · have hB := g.persist_B (src_mem_W hb) he hd.2 (Ne.symm hbz)
    rw [src_add_eq] at hB
    exact ((mem_B.mp hB).2 (edge_mem_H hz)).elim

theorem turn_diversion_unique (g : G.Good) (ha : a ∈ G.T)
    {c b₁ b₂ : E} (hc : c ∈ G.B s a)
    (hb₁ : b₁ ∈ G.H s a) (hb₂ : b₂ ∈ G.H s a)
    (hl₁ : hasLight G.K (s + a - b₁) b₁ c)
    (hl₂ : hasLight G.K (s + a - b₂) b₂ c) : b₁ = b₂ := by
  by_contra hne
  obtain ⟨hcT, _⟩ := mem_A.mp (mem_B.mp hc).1
  have hcH : c ∉ G.H s a := (mem_B.mp hc).2
  have hcb₁ : c ≠ b₁ := fun h => hcH (h ▸ hb₁)
  have hcb₂ : c ≠ b₂ := fun h => hcH (h ▸ hb₂)
  obtain ⟨hb₁T, _, htb₁⟩ := mem_H.mp hb₁
  obtain ⟨hb₂T, _, htb₂⟩ := mem_H.mp hb₂
  let u := s + a - b₁ - b₂
  have huc : Illuminates G.K u c := by
    have hh := convex_illuminating_dirs g.body.convex (g.boundary hcT)
      g.body.isClosed hl₁.2 hl₂.2
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    change Illuminates G.K _ c at hh
    convert hh using 1
    dsimp [u]
    module
  have hub₁ : Illuminates G.K u b₁ := by
    refine ⟨huc.1, 1, one_pos, ?_⟩
    rw [one_smul]
    convert g.inside htb₂ using 1
    dsimp [u]
    abel
  have hub₂ : Illuminates G.K u b₂ := by
    refine ⟨huc.1, 1, one_pos, ?_⟩
    rw [one_smul]
    convert g.inside htb₁ using 1
    dsimp [u]
    abel
  rcases g.noTriple u c hcT b₁ hb₁T b₂ hb₂T huc hub₁ hub₂ with h | h | h
  · exact hcb₁ h
  · exact hcb₂ h
  · exact hne h

private theorem affine_pos_on_interior (g : G.Good) (f : E →ᵃ[ℝ] ℝ)
    (h0 : ∀ q ∈ G.K, 0 ≤ f q) (hnc : ∃ a b, f a ≠ f b)
    {q : E} (hq : q ∈ interior G.K) : 0 < f q := by
  obtain ⟨a, b, hab⟩ := hnc
  have hlin_ne : f.linear (b - a) ≠ 0 := by
    intro hzero
    have := f.map_vadd a (b - a)
    simp only [vadd_eq_add, sub_add_cancel, hzero, zero_add] at this
    exact hab this.symm
  let v : E := if 0 < f.linear (b - a) then b - a else a - b
  have hv_pos : 0 < f.linear v := by
    dsimp [v]
    split_ifs with h
    · exact h
    · rw [show a - b = -(b - a) by abel, map_neg]
      have hlt : f.linear (b - a) < 0 := lt_of_le_of_ne (not_lt.mp h) hlin_ne
      linarith
  have hv_ne : v ≠ 0 := fun hzero => hv_pos.ne' (by rw [hzero, map_zero])
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let ε : ℝ := ρ / (2 * ‖v‖)
  have hε : 0 < ε := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hv_ne))
  have hε_norm : ε * ‖v‖ = ρ / 2 := by
    dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hv_ne]
  have hminus : q - ε • v ∈ G.K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le, hε_norm]
    exact half_lt_self hρ
  have h2 := h0 _ hminus
  have hfminus : f (q - ε • v) = f q - ε * f.linear v := by
    have : q - ε • v = ((-ε) • v) +ᵥ q := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [this, f.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]
    ring
  rw [hfminus] at h2
  have hstep : 0 < ε * f.linear v := mul_pos hε hv_pos
  linarith

theorem triple_affine [FiniteDimensional ℝ E] (g : G.Good)
    {x p y : E} (hx : x ∈ G.T) (hp : p ∈ G.T) (hy : y ∈ G.T)
    (hxp : x ≠ p) (hxy : x ≠ y) (hpy : p ≠ y) :
    ∃ fx fp fy : E →ᵃ[ℝ] ℝ,
      (∀ q, fx q + fp q + fy q = 1) ∧
      (∀ q ∈ G.K, 0 ≤ fx q ∧ 0 ≤ fp q ∧ 0 ≤ fy q) ∧
      fx x = 0 ∧ fp p = 0 ∧ fy y = 0 := by
  let D : Set (E × E × E) := {q | q.1 = q.2.1 ∧ q.1 = q.2.2}
  let Ux : Set E := (fun t => t - x) '' interior G.K
  let Up : Set E := (fun t => t - p) '' interior G.K
  let Uy : Set E := (fun t => t - y) '' interior G.K
  let U : Set (E × E × E) := Ux ×ˢ (Up ×ˢ Uy)
  have hD_conv : Convex ℝ D := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨ha1, ha2⟩ ⟨b₁, b₂, b₃⟩ ⟨hb1, hb2⟩ c d _ _ _
    dsimp [D] at ha1 ha2 hb1 hb2 ⊢
    exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
  have hU_conv : Convex ℝ U := by
    have h1 : Convex ℝ Ux := g.body.1.interior.affine_image
      (AffineMap.id ℝ E - AffineMap.const ℝ E x)
    have h2 : Convex ℝ Up := g.body.1.interior.affine_image
      (AffineMap.id ℝ E - AffineMap.const ℝ E p)
    have h3 : Convex ℝ Uy := g.body.1.interior.affine_image
      (AffineMap.id ℝ E - AffineMap.const ℝ E y)
    exact h1.prod (h2.prod h3)
  have hU_open : IsOpen U := by
    have h1 : IsOpen Ux := (Homeomorph.subRight x).isOpenMap _ isOpen_interior
    have h2 : IsOpen Up := (Homeomorph.subRight p).isOpenMap _ isOpen_interior
    have h3 : IsOpen Uy := (Homeomorph.subRight y).isOpenMap _ isOpen_interior
    exact h1.prod (h2.prod h3)
  have hdisj : Disjoint D U := by
    rw [Set.disjoint_left]
    rintro ⟨u₁, u₂, u₃⟩ ⟨h12, h13⟩ ⟨⟨t₁, ht₁, htu₁⟩, ⟨t₂, ht₂, htu₂⟩, ⟨t₃, ht₃, htu₃⟩⟩
    dsimp at h12 h13 htu₁ htu₂ htu₃
    subst h12; subst h13
    have hx' : x + u₁ ∈ interior G.K := by
      have : x + u₁ = t₁ := by rw [← htu₁]; abel
      rwa [this]
    have hp' : p + u₁ ∈ interior G.K := by
      have : p + u₁ = t₂ := by rw [← htu₂]; abel
      rwa [this]
    have hy' : y + u₁ ∈ interior G.K := by
      have : y + u₁ = t₃ := by rw [← htu₃]; abel
      rwa [this]
    have hu_ne : u₁ ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hx'
      exact g.not_interior hx hx'
    rcases g.noTriple u₁ x hx p hp y hy ⟨hu_ne, 1, one_pos, by simpa using hx'⟩
        ⟨hu_ne, 1, one_pos, by simpa using hp'⟩
        ⟨hu_ne, 1, one_pos, by simpa using hy'⟩ with h | h | h
    · exact hxp h
    · exact hxy h
    · exact hpy h
  obtain ⟨L₀, r₀, hUr₀, hDr₀⟩ := geometric_hahn_banach_open hU_conv hU_open hD_conv hdisj.symm
  let L : E × E × E →L[ℝ] ℝ := -L₀
  let r : ℝ := -r₀
  have hUr : ∀ b ∈ U, r < L b := fun b hb => by
    change -r₀ < -L₀ b; linarith [hUr₀ b hb]
  have hDr : ∀ a ∈ D, L a ≤ r := fun a ha => by
    change -L₀ a ≤ -r₀; linarith [hDr₀ a ha]
  have hLD : ∀ u : E, L (u, u, u) = 0 := by
    intro u
    by_contra hne
    let c : ℝ := (|r| + 1) / L (u, u, u)
    have hle := hDr _ (show (c • u, c • u, c • u) ∈ D from ⟨rfl, rfl⟩)
    have hval : L (c • u, c • u, c • u) = |r| + 1 := by
      have : (c • u, c • u, c • u) = c • (u, u, u) := rfl
      rw [this, map_smul, smul_eq_mul]
      dsimp [c]; field_simp [hne]
    rw [hval] at hle
    have : r ≤ |r| := le_abs_self r
    linarith
  have hr0 : 0 ≤ r := by
    have := hDr (0, 0, 0) ⟨rfl, rfl⟩
    have h0 : L (0, 0, 0) = 0 := map_zero L
    linarith
  let L₁ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E (E × E))
  let L₂ : E →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
    (ContinuousLinearMap.inl ℝ E E))
  let L₃ : E →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
    (ContinuousLinearMap.inr ℝ E E))
  have hL_split : ∀ u₁ u₂ u₃ : E, L (u₁, u₂, u₃) = L₁ u₁ + L₂ u₂ + L₃ u₃ := by
    intro u₁ u₂ u₃
    have : (u₁, u₂, u₃) = (u₁, 0, 0) + (0, u₂, 0) + (0, 0, u₃) := by ext <;> simp
    rw [this, map_add, map_add]
    rfl
  have hsumL : ∀ u : E, L₁ u + L₂ u + L₃ u = 0 := fun u => by
    rw [← hL_split, hLD]
  have hpos_int : ∀ t₁ ∈ interior G.K, ∀ t₂ ∈ interior G.K, ∀ t₃ ∈ interior G.K,
      0 < L₁ (t₁ - x) + L₂ (t₂ - p) + L₃ (t₃ - y) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have hgt := hUr (t₁ - x, t₂ - p, t₃ - y) ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩, ⟨t₃, ht₃, rfl⟩⟩
    rw [hL_split] at hgt
    linarith
  have hcl : closure (interior G.K) = G.K := by
    rw [g.body.convex.closure_interior_eq_closure_of_nonempty_interior g.body.interior_nonempty,
      g.body.isClosed.closure_eq]
  have hnonneg_K : ∀ t₁ ∈ G.K, ∀ t₂ ∈ G.K, ∀ t₃ ∈ G.K,
      0 ≤ L₁ (t₁ - x) + L₂ (t₂ - p) + L₃ (t₃ - y) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have hcont : Continuous fun q : E × E × E => L₁ (q.1 - x) + L₂ (q.2.1 - p) + L₃ (q.2.2 - y) :=
      ((L₁.continuous.comp (continuous_fst.sub continuous_const)).add
        (L₂.continuous.comp ((continuous_fst.comp continuous_snd).sub continuous_const))).add
        (L₃.continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
    have hmem : (t₁, t₂, t₃) ∈ closure (interior G.K ×ˢ (interior G.K ×ˢ interior G.K)) := by
      rw [closure_prod_eq, closure_prod_eq, hcl]
      exact ⟨ht₁, ht₂, ht₃⟩
    have hsub : interior G.K ×ˢ (interior G.K ×ˢ interior G.K) ⊆
        {q : E × E × E | 0 ≤ L₁ (q.1 - x) + L₂ (q.2.1 - p) + L₃ (q.2.2 - y)} := by
      rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
      exact (hpos_int a ha b hb c hc).le
    exact (isClosed_le continuous_const hcont).closure_subset_iff.mpr hsub hmem
  let C : ℝ := -(L₁ x + L₂ p + L₃ y)
  have hC_pos : 0 < C := by
    obtain ⟨q₀, hq₀⟩ := g.body.interior_nonempty
    have h1 := hpos_int q₀ hq₀ q₀ hq₀ q₀ hq₀
    have h2 : L₁ (q₀ - x) + L₂ (q₀ - p) + L₃ (q₀ - y) = C := by
      simp only [map_sub, C]
      have := hsumL q₀
      linarith
    linarith
  have hxK : x ∈ G.K := g.body.frontier_subset (g.boundary hx)
  have hpK : p ∈ G.K := g.body.frontier_subset (g.boundary hp)
  have hyK : y ∈ G.K := g.body.frontier_subset (g.boundary hy)
  let g₁ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₁.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₁ x)
  let g₂ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₂.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₂ p)
  let g₃ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₃.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₃ y)
  have hg₁_eq : ∀ q, g₁ q = L₁ (q - x) / C := fun q => by
    simp [g₁, map_sub, div_eq_inv_mul, mul_sub]
  have hg₂_eq : ∀ q, g₂ q = L₂ (q - p) / C := fun q => by
    simp [g₂, map_sub, div_eq_inv_mul, mul_sub]
  have hg₃_eq : ∀ q, g₃ q = L₃ (q - y) / C := fun q => by
    simp [g₃, map_sub, div_eq_inv_mul, mul_sub]
  have hnn : ∀ q ∈ G.K, 0 ≤ g₁ q ∧ 0 ≤ g₂ q ∧ 0 ≤ g₃ q := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · rw [hg₁_eq]
      have := hnonneg_K q hq p hpK y hyK
      simp only [sub_self, map_zero, add_zero] at this
      exact div_nonneg this hC_pos.le
    · rw [hg₂_eq]
      have := hnonneg_K x hxK q hq y hyK
      simp only [sub_self, map_zero, zero_add, add_zero] at this
      exact div_nonneg this hC_pos.le
    · rw [hg₃_eq]
      have := hnonneg_K x hxK p hpK q hq
      simp only [sub_self, map_zero, zero_add] at this
      exact div_nonneg this hC_pos.le
  have hsum : ∀ q, g₁ q + g₂ q + g₃ q = 1 := fun q => by
    rw [hg₁_eq, hg₂_eq, hg₃_eq]
    have hnum : L₁ (q - x) + L₂ (q - p) + L₃ (q - y) = C := by
      simp only [map_sub, C]
      have := hsumL q
      linarith
    calc L₁ (q - x) / C + L₂ (q - p) / C + L₃ (q - y) / C
        = (L₁ (q - x) + L₂ (q - p) + L₃ (q - y)) / C := by ring
      _ = C / C := by rw [hnum]
      _ = 1 := div_self hC_pos.ne'
  exact ⟨g₁, g₂, g₃, hsum, hnn,
    by rw [hg₁_eq, sub_self, map_zero, zero_div],
    by rw [hg₂_eq, sub_self, map_zero, zero_div],
    by rw [hg₃_eq, sub_self, map_zero, zero_div]⟩

private theorem pair_eq_of_subset_card_two {α : Type*} {S : Finset α} {u v : α}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hc : S.card = 2) :
    S = {u, v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair huv, hc]

inductive ArrivalInfo (G : Board E) (s a b : E) : Prop where
  | ord (hd : G.distinguished s a) (hw : G.weight₂ (s + a - b) a b = 2)
      (hm : 1 ≤ G.m s a) (hfl : G.m s a < G.h s a → G.flagged s a b)
      (hz : G.edge s G.z a → b = G.z ∧ G.flagged s a b)
      (hreq_src : G.required (s + a - b)) (hd_src : G.distinguished (s + a - b) a)
  | addit (hd : G.distinguished s a) (hh : G.h s a = 2) (hm : 1 ≤ G.m s a)
      (hzB : G.z ∈ G.B s a) (p : E) (hpT : p ∈ G.T)
      (hH : G.H s a = {b, p}) (hpb : p ≠ b) (hpa : p ≠ a)
      (hsp : IsShortPair G.K b p) (hrec : G.reciprocal (s + a - b) b p)
      (hns : G.weight₂ (s + a - b) a b = 2 → (s + a - b) + (2 : ℝ) • (b - p) ∉ G.W)
      (hr0 : G.r (s + a - b) = 0)
  | distHalf (hd : G.distinguished s a) (hw : G.weight₂ (s + a - b) a b = 1)
      (hm : 1 ≤ G.m s a) (hunfl : ¬ G.flagged s a b → 2 ≤ G.m s a ∧ G.h s a ≤ 3)
      (hz : G.edge s G.z a → b = G.z ∧ G.flagged s a b)
  | descHigh (hw : G.weight₂ (s + a - b) a b = 2) (hm : 2 ≤ G.m s a)
      (hfl : G.m s a ≤ G.h s a → G.flagged s a b)
      (hm2 : G.m s a = 2 → G.flagged s a b ∧ IsShortPair G.K a b)
      (hm2_h : G.m s a = 2 → G.h s a ≤ 2)
      (hreq_src : G.required (s + a - b))
      (hnoOrd_src : ¬ ∃ i j, G.ordinary (s + a - b) i j)
      (hha_src : 3 ≤ G.h (s + a - b) a)
  | recHigh (hw : G.weight₂ (s + a - b) a b = 1) (hh : G.h s a = 3) (hm : 2 ≤ G.m s a)
      (hfl : G.flagged s a b) (hsp : IsShortPair G.K a b)
  | sep (hh : G.h s a ≤ 2) (hm : 2 ≤ G.m s a) (hfl : ¬ G.flagged s a b)
      (h2 : G.h s a = 2 → ∃ p ∈ G.T, G.H s a = {b, p} ∧ p ≠ b ∧ p ≠ a ∧
        IsShortPair G.K b p ∧ G.reciprocal (s + a - b) b p ∧
        G.r (s + a - b) = 0 ∧ G.h (s + a - b) a = 2 ∧
        (G.weight₂ (s + a - b) a b = 2 → (s + a - b) + (2 : ℝ) • (b - p) ∉ G.W))
  | chainArr (hw : G.weight₂ (s + a - b) a b = 1) (hm : 1 ≤ G.m s a)
      (hfl : G.flagged s a b) (hsp : IsShortPair G.K a b)
      (hno_zb : ¬ G.edge s G.z b) (hno_za : ¬ G.edge s G.z a)
      (hm1 : G.m s a = 1 → ∃ x, G.chain s a x b)
  | firstH (hw : G.weight₂ (s + a - b) a b = 1)
      (hcase : 3 ≤ G.m s a ∨ (2 ≤ G.m s a ∧ G.flagged s a b ∧ IsShortPair G.K a b))
  | nonrecH (hw : G.weight₂ (s + a - b) a b = 1) (hh : G.h s a = 1) (hm : 2 ≤ G.m s a)
  | highH (hw : G.weight₂ (s + a - b) a b = 1) (hh : G.h s a ≤ 2) (hm : 2 ≤ G.m s a)
      (hm2 : G.m s a = 2 → G.flagged s a b ∧ IsShortPair G.K a b)
  | turnDiv (hw : G.weight₂ (s + a - b) a b = 1) (hh : G.h s a ≤ 3) (hm : 2 ≤ G.m s a)
      (hfl : ¬ G.flagged s a b) (p_mate : E) (hpB : p_mate ∈ G.B s a)
      (hsp : IsShortPair G.K a p_mate)
      (h3 : G.h s a = 3 → G.m s a = 2 →
        ∃ c ∈ G.B s a, p_mate ≠ c ∧ hasLight G.K (s + a - b) b c)
      (hdet : ∃ y x p q,
        (G.diversion (s + a - b) y x p q a b ∧ G.chain (s + a - b) y x p ∧
          G.common (s + a - b) y ∧ G.h (s + a - b) y = 1 ∧ G.edge (s + a - b) y q ∧
          ¬ G.required (s + a - b)) ∨
        (a = y ∧ b = q ∧ b ≠ p ∧ G.chain (s + a - b) y x p ∧ G.common (s + a - b) y ∧
          G.h (s + a - b) y = 1 ∧ G.edge (s + a - b) y q ∧ ¬ G.required (s + a - b) ∧
          (¬ ∃ i j, G.firstHalf (s + a - b) y i j) ∧
          (¬ ∃ i j, G.distinguishedHalf (s + a - b) i j) ∧
          (¬ ∃ i j, G.nonreciprocalHalf (s + a - b) i j) ∧
          (¬ ∃ i j, G.highHalf (s + a - b) q i j) ∧
          (¬ ∃ i j, G.diversion (s + a - b) y x p q i j)))

theorem ticket_eq_one_of_pos {x y a b : E} (h : 0 < ticket x y a b) :
    x = a ∧ y = b ∧ ticket x y a b = 1 := by
  unfold ticket at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1.symm, h2.symm, rfl⟩
  · omega
  · omega

theorem ticket_add_le_one_of_ne {x y c d a b : E} (hne : x ≠ c) :
    ticket x y a b + ticket c d a b ≤ 1 := by
  unfold ticket
  split_ifs with h1 h2 h3 h4 <;> subst_vars <;> try contradiction
  all_goals omega

theorem arrival_classify (g : G.Good) (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hb : b ∈ G.H s a) (hpos : 0 < G.weight₂ (s + a - b) a b) :
    G.ArrivalInfo s a b := by
  set t := s + a - b
  have ht : t ∈ G.W := src_mem_W hb
  have e_ab : G.edge t a b := edge_of_mem_H hs ha hb
  have hba_ne : a ≠ b := edge_ne e_ab
  have hbT : b ∈ G.T := e_ab.2.1
  have h_ex : G.h s a = G.h t b := by
    have := g.h_exchange ht e_ab
    rwa [src_add_eq] at this
  have hH_ex : G.H s a = insert b ((G.H t b).erase a) := by
    have := g.H_exchange ht e_ab
    rwa [src_add_eq] at this
  have hm_low : G.h t a + G.m t a ≤ G.m s a + 1 := by
    have := g.m_image_lower ht e_ab
    rwa [src_add_eq] at this
  have hm_unfl : ¬ G.flagged s a b → G.h t a + G.m t a ≤ G.m s a := by
    intro hnf
    have hna : b ∉ G.A t a := fun h => hnf ⟨hb, h⟩
    have := g.m_image_lower_unflagged ht e_ab hna
    rwa [src_add_eq] at this
  have hspec := g.weight₂_spec ht
  unfold paymentSpec at hspec
  by_cases hreq : G.required t
  · rw [if_pos hreq] at hspec
    obtain ⟨i, j, k, l, hmp, hw_eq⟩ := hspec
    have hpos' : 0 < ticket i j a b + ticket k l a b := by rwa [hw_eq] at hpos
    rcases hmp.2.2 with ⟨hord, hki, hlj⟩ | ⟨hnoOrd, hcase⟩
    · -- Ordinary step
      subst k; subst l
      have hpos1 : 0 < ticket i j a b := by omega
      obtain ⟨hi, hj, ht1⟩ := ticket_eq_one_of_pos hpos1
      subst i; subst j
      have hw2 : G.weight₂ t a b = 2 := by simp [hw_eq, ht1]
      have hd_s : G.distinguished s a := distinguished_persist g hs ha hb hord.1
      have hm1 : 1 ≤ G.m s a := by
        obtain ⟨i', _, hi', _, hhi', hmi'⟩ := g.required_outgoing ht hreq
        have heq := g.distinguished_unique ht hord.1 hi'
        subst i'
        by_cases hfl : G.flagged s a b
        · have hzA : G.z ∈ G.A t a := hord.1.2
          by_cases hbz : b = G.z
          · subst b
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hhi'
            have hwz : w ≠ G.z := by
              intro h; subst w
              exact g.z_not_reciprocal (⟨g.mem_z, ha, (mem_H.mp hw).2⟩) e_ab
            have hwB := g.persist_B ht e_ab (g.H_subset_A ht a hw) hwz
            rw [src_add_eq] at hwB
            exact Finset.card_pos.mpr ⟨w, hwB⟩
          · have hzB := g.persist_B ht e_ab hzA (Ne.symm hbz)
            rw [src_add_eq] at hzB
            exact Finset.card_pos.mpr ⟨G.z, hzB⟩
        · have := hm_unfl hfl
          omega
      refine ArrivalInfo.ord hd_s hw2 hm1 ?_ (fun hz => distinguished_edge_z_flag g hs ha hb hord.1 hz) hreq hord.1
      intro hlt
      by_contra hnf
      have hu := hm_unfl hnf
      rcases hord.2.2 with hA | hle
      · exact hnf ⟨hb, hA⟩
      · omega
    · rcases hcase with ⟨hhigh, hhighCase⟩ | ⟨hnoHigh, hfull, hlow⟩
      · rcases hhighCase with ⟨hdesc, hki, hlj⟩ | ⟨_, hrec, hha3, hhb3, hkj, hli⟩
        · -- Descending high step
          subst k; subst l
          have hpos1 : 0 < ticket i j a b := by omega
          obtain ⟨hi, hj, ht1⟩ := ticket_eq_one_of_pos hpos1
          subst i; subst j
          have hw2 : G.weight₂ t a b = 2 := by simp [hw_eq, ht1]
          have hha : 3 ≤ G.h t a := hdesc.2.1
          have hlt : G.h t b < G.h t a := hdesc.2.2
          refine ArrivalInfo.descHigh hw2 (by omega) ?_ ?_ (by intro hm2; omega) hreq hnoOrd hha
          · intro hle
            by_contra hnf
            have hu := hm_unfl hnf
            omega
          · intro hm2
            have hfl : G.flagged s a b := by
              by_contra hnf
              have hu := hm_unfl hnf
              omega
            have hmt0 : G.m t a = 0 := by omega
            have hbm : b ∉ G.B t a := by
              have hBe : G.B t a = ∅ := Finset.card_eq_zero.mp hmt0
              simp [hBe]
            have hbH : b ∈ G.H t a := by
              by_contra hnh
              exact hbm (mem_B.mpr ⟨hfl.2, hnh⟩)
            have e_ba : G.edge t b a := ⟨hbT, ha, (mem_H.mp hbH).2⟩
            exact ⟨hfl, g.reciprocal_short e_ab e_ba⟩
        · -- Reciprocal 3-cycle high step
          subst k; subst l
          have hne_ij : i ≠ j := edge_ne hrec.1
          have hw1 : G.weight₂ t a b = 1 := by
            have hle := ticket_add_le_one_of_ne (x := i) (y := j) (c := j) (d := i) (a := a) (b := b) hne_ij
            rw [hw_eq] at hpos ⊢
            dsimp only at hpos ⊢
            omega
          have hrec_ab : G.reciprocal t a b ∧ G.h t a = 3 ∧ G.h t b = 3 := by
            by_cases h1 : 0 < ticket i j a b
            · obtain ⟨hi, hj, _⟩ := ticket_eq_one_of_pos h1
              subst i; subst j
              exact ⟨hrec, hha3, hhb3⟩
            · have h2 : 0 < ticket j i a b := by omega
              obtain ⟨hj, hi, _⟩ := ticket_eq_one_of_pos h2
              subst i; subst j
              exact ⟨⟨hrec.2, hrec.1⟩, hhb3, hha3⟩
          have hbH : b ∈ G.H t a := edge_mem_H hrec_ab.1.2
          have hfl : G.flagged s a b := ⟨hb, g.H_subset_A ht a hbH⟩
          have hsp : IsShortPair G.K a b := g.reciprocal_short hrec_ab.1.1 hrec_ab.1.2
          exact ArrivalInfo.recHigh hw1 (by omega) (by omega) hfl hsp
      · -- Low plan (`¬ high t ∧ r t = 0 ∧ lowPlan t i j k l`)
        obtain ⟨hlast, hlowChoice⟩ := hlow
        obtain ⟨h_ij, hstop_j, idist, hidist, hpath⟩ := hlast
        have h_z_idist : G.edge t G.z idist := by
          have hzA := hidist.2
          have hBe : G.B t idist = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hfull ▸ g.m_le_r ht hidist.1))
          have hzH : G.z ∈ G.H t idist := by
            by_contra hnh
            have : G.z ∈ G.B t idist := mem_B.mpr ⟨hzA, hnh⟩
            simp [hBe] at this
          exact ⟨g.mem_z, hidist.1, (mem_H.mp hzH).2⟩
        have h_hi1 : G.h t idist = 1 := by
          obtain ⟨j0, hj0⟩ := full_outgoing hfull hidist.1
          have hj0_le : G.h t j0 ≤ 2 := by
            by_contra! h3
            exact hnoHigh ⟨j0, hj0.2.1, h3⟩
          have hlt : G.h t idist + G.m t idist < G.h t j0 := by
            by_contra! hle
            exact hnoOrd ⟨idist, j0, hidist, hj0, Or.inr hle⟩
          have hpos_i := edge_pos h_z_idist
          omega
        -- Helper: whether `(a, b) = (i, j)` (stopping step) or `(a, b) = (j, l)` (chain start)
        have hstop_case : a = i → b = j →
            (G.weight₂ t a b = 2 → ¬ ∃ p, G.splitTest t a b p) → G.ArrivalInfo s a b := by
          rintro rfl rfl hns_all
          by_cases h_eq_d : a = idist
          · -- Additional step
            subst a
            have hd_s : G.distinguished s idist := distinguished_persist g hs ha hb hidist
            have hb_not_A : b ∉ G.A t idist := fun hA => hnoOrd ⟨idist, b, hidist, e_ab, Or.inl hA⟩
            have hhb_le : G.h t b ≤ 2 := by
              by_contra! h3
              exact hnoHigh ⟨b, hbT, h3⟩
            have hhb_gt : G.h t idist + G.m t idist < G.h t b := by
              by_contra! hle
              exact hnoOrd ⟨idist, b, hidist, e_ab, Or.inr hle⟩
            have hhb2 : G.h t b = 2 := by omega
            have hz_ne_b : G.z ≠ b := fun h => hb_not_A (h ▸ hidist.2)
            have hzB : G.z ∈ G.B s idist := by
              have := g.persist_B ht e_ab hidist.2 hz_ne_b
              rwa [src_add_eq] at this
            have hm1 : 1 ≤ G.m s idist := Finset.card_pos.mpr ⟨G.z, hzB⟩
            rcases hstop_j with h1 | ⟨p, hrec_bp⟩
            · omega
            have hpT : p ∈ G.T := hrec_bp.2.1
            have hpb : p ≠ b := (edge_ne hrec_bp.1).symm
            have hpa : p ≠ idist := by
              intro h; subst p
              exact hb_not_A (g.H_subset_A ht idist (edge_mem_H hrec_bp.1))
            have hHtb : G.H t b = {idist, p} :=
              pair_eq_of_subset_card_two (edge_mem_H e_ab) (edge_mem_H hrec_bp.2) hpa.symm hhb2
            have hHs : G.H s idist = {b, p} := by
              rw [hH_ex, hHtb]
              ext w
              simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨_, rfl | rfl⟩)
                · exact Or.inl rfl
                · exact absurd rfl (by assumption)
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact Or.inl rfl
                · exact Or.inr ⟨hpa, Or.inr rfl⟩
            have hsp : IsShortPair G.K b p := g.reciprocal_short hrec_bp.1 hrec_bp.2
            refine ArrivalInfo.addit hd_s (by omega) hm1 hzB p hpT hHs hpb hpa hsp hrec_bp ?_ hfull
            intro hw2 h2w
            exact hns_all hw2 ⟨p, hpa, hrec_bp, h2w⟩
          · -- Separate step
            rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨u, _, hadv⟩
            · exact (h_eq_d rfl).elim
            have hns_a : ¬ G.stop t a := hadv.2
            have hha_le : G.h t a ≤ 2 := by
              by_contra! h3
              exact hnoHigh ⟨a, ha, h3⟩
            have hha_pos := edge_pos hadv.1
            have hha_ne1 : G.h t a ≠ 1 := fun h1 => hns_a (Or.inl h1)
            have hha2 : G.h t a = 2 := by omega
            have hno_rec_a : ¬ G.edge t b a := fun hba => hns_a (Or.inr ⟨b, e_ab, hba⟩)
            have hfl : ¬ G.flagged s a b := by
              intro hf
              have hBe : G.B t a = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hfull ▸ g.m_le_r ht ha))
              have hbH : b ∈ G.H t a := by
                by_contra hnh
                have : b ∈ G.B t a := mem_B.mpr ⟨hf.2, hnh⟩
                simp [hBe] at this
              exact hno_rec_a ⟨hbT, ha, (mem_H.mp hbH).2⟩
            have hhb_le : G.h t b ≤ 2 := by
              by_contra! h3
              exact hnoHigh ⟨b, hbT, h3⟩
            have hm2 : 2 ≤ G.m s a := by
              have := hm_unfl hfl
              omega
            refine ArrivalInfo.sep (by omega) hm2 hfl ?_
            intro hhs2
            have hhb2 : G.h t b = 2 := by omega
            rcases hstop_j with h1 | ⟨p, hrec_bp⟩
            · omega
            have hpT : p ∈ G.T := hrec_bp.2.1
            have hpb : p ≠ b := (edge_ne hrec_bp.1).symm
            have hpa : p ≠ a := by
              intro h; subst p
              exact hno_rec_a hrec_bp.1
            have hHtb : G.H t b = {a, p} :=
              pair_eq_of_subset_card_two (edge_mem_H e_ab) (edge_mem_H hrec_bp.2) hpa.symm hhb2
            have hHs : G.H s a = {b, p} := by
              rw [hH_ex, hHtb]
              ext w
              simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨_, rfl | rfl⟩)
                · exact Or.inl rfl
                · exact absurd rfl (by assumption)
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact Or.inl rfl
                · exact Or.inr ⟨hpa, Or.inr rfl⟩
            have hsp : IsShortPair G.K b p := g.reciprocal_short hrec_bp.1 hrec_bp.2
            refine ⟨p, hpT, hHs, hpb, hpa, hsp, hrec_bp, hfull, hha2, ?_⟩
            intro hw2 h2w
            exact hns_all hw2 ⟨p, hpa, hrec_bp, h2w⟩
        rcases hlowChoice with ⟨hki, hlj, hnsplit⟩ | ⟨hkj, hsplit⟩
        · subst k; subst l
          have hpos1 : 0 < ticket i j a b := by omega
          obtain ⟨hi, hj, _⟩ := ticket_eq_one_of_pos hpos1
          subst i; subst j
          exact hstop_case rfl rfl (fun _ => hnsplit)
        · subst k
          have hne_ij : i ≠ j := edge_ne h_ij
          by_cases h1 : 0 < ticket i j a b
          · obtain ⟨hi, hj, ht1⟩ := ticket_eq_one_of_pos h1
            subst i; subst j
            have hw1 : G.weight₂ t a b = 1 := by
              have hle := ticket_add_le_one_of_ne (x := a) (y := b) (c := b) (d := l) (a := a) (b := b) hba_ne
              rw [hw_eq] at hpos ⊢; dsimp only at hpos ⊢; omega
            exact hstop_case rfl rfl (fun hw2 => by omega)
          · -- Chain start (`a = j, b = l`)
            have h2 : 0 < ticket j l a b := by omega
            obtain ⟨hj, hl, ht2⟩ := ticket_eq_one_of_pos h2
            subst j; subst l
            have hw1 : G.weight₂ t a b = 1 := by
              have hle := ticket_add_le_one_of_ne (x := i) (y := a) (c := a) (d := b) (a := a) (b := b) (edge_ne h_ij)
              rw [hw_eq] at hpos ⊢; dsimp only at hpos ⊢; omega
            have hfl : G.flagged s a b := ⟨hb, g.H_subset_A ht a (edge_mem_H hsplit.2.1.2)⟩
            have hsp : IsShortPair G.K a b := g.reciprocal_short hsplit.2.1.1 hsplit.2.1.2
            have hiB : i ∈ G.B s a := by
              have := g.persist_B ht e_ab (g.H_subset_A ht a (edge_mem_H h_ij)) hsplit.1.symm
              rwa [src_add_eq] at this
            have hm1 : 1 ≤ G.m s a := Finset.card_pos.mpr ⟨i, hiB⟩
            have e_ba_s : G.edge s b a := ⟨hbT, ha, (mem_H.mp hb).2⟩
            have hza_ne : G.z ≠ a := fun h => g.unpaired b hbT (h ▸ hsp)
            have hzb_ne : G.z ≠ b := fun h => g.unpaired a ha (h ▸ Steps.isShortPair_symm hsp)
            have hno_zb : ¬ G.edge s G.z b := by
              intro hzb
              have hzB : G.z ∈ G.B t b := g.persist_B hs e_ba_s (g.H_subset_A hs b (edge_mem_H hzb)) hza_ne
              have hzm := g.B_subset_missing ht hbT hzB
              have hr1 : 1 ≤ G.r t := Finset.card_pos.mpr ⟨G.z, hzm⟩
              omega
            have hno_za : ¬ G.edge s G.z a := by
              intro hza
              have hzHs : G.z ∈ G.H s a := edge_mem_H hza
              rw [hH_ex, Finset.mem_insert] at hzHs
              have hzHt : G.z ∈ G.H t b := Finset.mem_of_mem_erase (hzHs.resolve_left hzb_ne)
              have hd_t : G.distinguished t b := ⟨hbT, g.H_subset_A ht b hzHt⟩
              exact hnoOrd ⟨b, a, hd_t, hsplit.2.1.2, Or.inl (g.H_subset_A ht b (edge_mem_H hsplit.2.1.1))⟩
            refine ArrivalInfo.chainArr hw1 hm1 hfl hsp hno_zb hno_za ?_
            intro hms1
            have hBs : G.B s a = {i} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro w hw; simp only [Finset.mem_singleton] at hw; subst w; exact hiB
              · simp [m] at hms1 ⊢; omega
            have hss : G.splitStart t i a b := ⟨ht, hfull, hnoOrd, hnoHigh, ⟨h_ij, hstop_j, idist, hidist, hpath⟩, hsplit⟩
            have hs_eq' : s = t - ((1 : ℕ) : ℝ) • (a - b) := by
              dsimp [t]; simp
            exact ⟨i, t, 1, le_rfl, hss, hs_eq', e_ba_s, hBs⟩
  · -- Half plan (`¬ required t`)
    rw [if_neg hreq] at hspec
    split at hspec
    · rename_i hhp_ex
      obtain ⟨i, j, hhp, hw_eq⟩ := hspec
      rw [hw_eq] at hpos
      obtain ⟨hi, hj, ht1⟩ := ticket_eq_one_of_pos hpos
      subst i; subst j
      have hw1 : G.weight₂ t a b = 1 := by rw [hw_eq, ht1]
      obtain ⟨_, y, hcom, hconf, hpref⟩ := hhp
      rcases hpref with hfirst | ⟨hnoFirst, hpref2⟩
      · -- firstHalf
        obtain ⟨hhy2, hay, _⟩ := hfirst
        subst y
        refine ArrivalInfo.firstH hw1 ?_
        rcases hconf with hmix | ⟨x, p, hch, _⟩
        · left
          have := hmix.1; have := hmix.2
          omega
        · have hmty : G.m t a = 1 := by
            obtain ⟨_, _, _, _, _, _, hBy⟩ := hch
            simp [m, hBy]
          by_cases hbp : b = p
          · subst b
            right
            obtain ⟨_, _, _, hs0, _, hpa, hBy⟩ := hch
            have hfl : G.flagged s a p := ⟨hb, g.H_subset_A ht a (edge_mem_H hpa)⟩
            have hsp : IsShortPair G.K a p := g.reciprocal_short e_ab hpa
            exact ⟨by omega, hfl, hsp⟩
          · left
            have hno_light := g.chain_exclusion ht hch
            obtain ⟨_, _, _, hs0, _, hpa, hBy⟩ := hch
            have hbx : b ≠ x := fun h => by
              subst b
              exact hno_light (g.edge_light ht e_ab)
            have hnf : ¬ G.flagged s a b := by
              intro hf
              by_cases hbH : b ∈ G.H t a
              · have hsp1 : IsShortPair G.K a b := g.reciprocal_short e_ab ⟨hbT, ha, (mem_H.mp hbH).2⟩
                have hsp2 : IsShortPair G.K a p := g.reciprocal_short hs0.2.2.2.2.2.2.1.1 hs0.2.2.2.2.2.2.1.2
                exact hbp (Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hbT hpa.1 hsp1 hsp2)
              · have hbB : b ∈ G.B t a := mem_B.mpr ⟨hf.2, hbH⟩
                rw [hBy, Finset.mem_singleton] at hbB
                exact hbx hbB
            have := hm_unfl hnf
            omega
      · rcases hpref2 with hdh | ⟨hnoDH, hchHalf⟩
        · -- distinguishedHalf
          obtain ⟨hd_t, hmd_pos, _⟩ := hdh
          have hd_s : G.distinguished s a := distinguished_persist g hs ha hb hd_t
          have hha_ge : G.m t a ≤ G.h t a := hcom.2.2.2.1 a hd_t
          refine ArrivalInfo.distHalf hd_s hw1 (by omega) ?_
            (fun hz => distinguished_edge_z_flag g hs ha hb hd_t hz)
          intro hnf
          have hu := hm_unfl hnf
          refine ⟨by omega, ?_⟩
          have hmy_pos : 1 ≤ G.m t y ∧ 1 ≤ G.h t y := by
            rcases hconf with hmix | ⟨x, p, hch, _⟩
            · exact ⟨by have := hmix.2; omega, by have := hmix.1; omega⟩
            · obtain ⟨_, _, _, _, _, hpy, hBy⟩ := hch
              exact ⟨by simp [m, hBy], edge_pos hpy⟩
          by_cases hby : b = y
          · subst b
            by_contra! hgt
            have hhy2 : 2 ≤ G.h t y := by omega
            have hym : y ∈ G.missing t := by
              refine mem_missing.mpr ⟨hcom.1, ?_⟩
              rintro ⟨q, hq⟩
              exact hnoFirst ⟨y, q, hhy2, rfl, hq⟩
            obtain ⟨d', hd', hyd'⟩ := hcom.2.2.1 y hym (G.self_notMem_B t y)
            have heq := g.distinguished_unique ht hd_t hd'
            subst d'
            exact hnf ⟨hb, (mem_B.mp hyd').1⟩
          · have hay : a ≠ y := fun h => hcom.2.1 (h ▸ hd_t)
            have hsum3 := three_terms_le G.T (G.h t) ha hcom.1 hbT hay hba_ne (Ne.symm hby)
            have hsumr := g.sum_h_add_r ht
            have hsmall := g.small
            have hrm : G.m t a + G.m t y ≤ G.r t := by
              have hdisj := g.B_disjoint ht ha hcom.1 hay
              have hsub : G.B t a ∪ G.B t y ⊆ G.missing t :=
                Finset.union_subset (g.B_subset_missing ht ha) (g.B_subset_missing ht hcom.1)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj] at hc
              exact hc
            omega
        · -- chainHalf
          obtain ⟨x, p, q, hch, hno_zp, hhy1, hyq, hlast⟩ := hchHalf
          unfold lastHalf at hlast
          rcases hlast with hnr | ⟨hnoNR, hlast2⟩
          · -- nonreciprocalHalf
            have hhs1 : G.h s a = 1 := by rw [h_ex, hnr.2.2.2]
            have hm2 : 2 ≤ G.m s a := by
              by_cases hfl : G.flagged s a b
              · have hbH : b ∉ G.H t a := fun h => hnr.2.1 ⟨hbT, ha, (mem_H.mp h).2⟩
                have hbB : b ∈ G.B t a := mem_B.mpr ⟨hfl.2, hbH⟩
                have hm1 : 1 ≤ G.m t a := Finset.card_pos.mpr ⟨b, hbB⟩
                have := hnr.2.2.1
                omega
              · have := hm_unfl hfl
                have := hnr.2.2.1
                omega
            exact ArrivalInfo.nonrecH hw1 hhs1 hm2
          · rcases hlast2 with hhh | ⟨hnoHH, hlast3⟩
            · -- highHalf
              obtain ⟨hha3, rfl, _⟩ := hhh
              have hhs_le2 : G.h s a ≤ 2 := by
                by_cases hby : b = y
                · subst b; omega
                · have hay : a ≠ y := (edge_ne hyq).symm
                  have hsum3 := three_terms_le G.T (G.h t) ha hcom.1 hbT hay hba_ne (Ne.symm hby)
                  have hsumr := g.sum_h_add_r ht
                  have hsmall := g.small
                  have hr1 : 1 ≤ G.r t := by
                    obtain ⟨_, _, _, _, _, _, hBy⟩ := hch
                    have hm1 : G.m t y = 1 := by simp [m, hBy]
                    have := g.m_le_r ht hcom.1
                    omega
                  omega
              refine ArrivalInfo.highH hw1 hhs_le2 (by omega) ?_
              intro hm2
              have hfl : G.flagged s a b := by
                by_contra hnf
                have := hm_unfl hnf
                omega
              have hmt0 : G.m t a = 0 := by omega
              have hbm : b ∉ G.B t a := by
                have hBe : G.B t a = ∅ := Finset.card_eq_zero.mp hmt0
                simp [hBe]
              have hbH : b ∈ G.H t a := by
                by_contra hnh
                exact hbm (mem_B.mpr ⟨hfl.2, hnh⟩)
              exact ⟨hfl, g.reciprocal_short e_ab ⟨hbT, ha, (mem_H.mp hbH).2⟩⟩
            · rcases hlast3 with hdiv | ⟨hnoDiv, hay, hbq, _⟩
              · -- diversion
                obtain ⟨haq, hbx, hqx, hhq2, ⟨w, hwT, hHq, hsp_qw⟩, hel_p⟩ := hdiv
                subst haq; subst hbx
                have hch' := hch
                obtain ⟨_, _, _, _, _, hpy, hBy⟩ := hch'
                have hxB : b ∈ G.B t y := by rw [hBy]; exact Finset.mem_singleton_self b
                have hxy_ne : y ≠ b := (G.self_notMem_B t y <| · ▸ hxB)
                have hnf : ¬ G.flagged s a b := by
                  intro hf
                  by_cases hxH : b ∈ G.H t a
                  · have hxM := g.B_subset_missing ht hcom.1 hxB
                    exact (mem_missing.mp hxM).2 ⟨a, hbT, ha, (mem_H.mp hxH).2⟩
                  · have hxBq : b ∈ G.B t a := mem_B.mpr ⟨hf.2, hxH⟩
                    exact Finset.disjoint_left.mp (g.B_disjoint ht hcom.1 ha (edge_ne hyq)) hxB hxBq
                have hyB : y ∈ G.B s a := by
                  have hyH : y ∈ G.H t a := by rw [hHq]; simp
                  have := g.persist_B ht e_ab (g.H_subset_A ht a hyH) hxy_ne
                  rwa [src_add_eq] at this
                have hwx_ne : w ≠ b := by
                  intro h; subst w
                  have hxH : b ∈ G.H t a := by rw [hHq]; simp
                  have hxM := g.B_subset_missing ht hcom.1 hxB
                  exact (mem_missing.mp hxM).2 ⟨a, hbT, ha, (mem_H.mp hxH).2⟩
                have hwB : w ∈ G.B s a := by
                  have hwH : w ∈ G.H t a := by rw [hHq]; simp
                  have := g.persist_B ht e_ab (g.H_subset_A ht a hwH) hwx_ne
                  rwa [src_add_eq] at this
                have hyw_ne : y ≠ w := by
                  intro h; subst w
                  have : (G.H t a).card = 1 := by rw [hHq]; simp
                  unfold Board.h at hhq2; omega
                have hms_ge2 : 2 ≤ G.m s a := by
                  have := hm_unfl hnf
                  omega
                have hhs_le3 : G.h s a ≤ 3 := by
                  have hsum3 := three_terms_le G.T (G.h t) hcom.1 ha hbT (edge_ne hyq) hxy_ne hba_ne
                  have hsumr := g.sum_h_add_r ht
                  have hsmall := g.small
                  have hr1 : 1 ≤ G.r t := Finset.card_pos.mpr ⟨b, g.B_subset_missing ht hcom.1 hxB⟩
                  omega
                refine ArrivalInfo.turnDiv hw1 hhs_le3 hms_ge2 hnf w hwB hsp_qw ?_ ?_
                · intro _ _
                  exact ⟨y, hyB, hyw_ne.symm, (mem_A.mp (mem_B.mp hxB).1).2⟩
                · exact ⟨y, b, p, a, Or.inl ⟨⟨rfl, rfl, hqx, hhq2, ⟨w, hwT, hHq, hsp_qw⟩, hel_p⟩,
                    hch, hcom, hhy1, hyq, hreq⟩⟩
              · -- fallback: chain continuation (`b = p`) or turn (`b ≠ p`)
                subst y; subst q
                obtain ⟨t₀, l, hl, hs0, ht_eq, hpy, hBy⟩ := hch
                have hxB : x ∈ G.B t a := by rw [hBy]; exact Finset.mem_singleton_self x
                have hpx : p ≠ x := hs0.2.2.2.2.2.1
                by_cases hqp : b = p
                · -- Chain continuation
                  subst b
                  have hfl : G.flagged s a p := ⟨hb, g.H_subset_A ht a (edge_mem_H hpy)⟩
                  have hsp : IsShortPair G.K a p := g.reciprocal_short e_ab hpy
                  have hxBs : x ∈ G.B s a := by
                    have := g.persist_B ht e_ab (mem_B.mp hxB).1 hpx.symm
                    rwa [src_add_eq] at this
                  have hm1 : 1 ≤ G.m s a := Finset.card_pos.mpr ⟨x, hxBs⟩
                  have e_pa_s : G.edge s p a := ⟨hbT, ha, (mem_H.mp hb).2⟩
                  have hza_ne : G.z ≠ a := fun h => g.unpaired p hbT (h ▸ hsp)
                  have hzp_ne : G.z ≠ p := fun h => g.unpaired a ha (h ▸ Steps.isShortPair_symm hsp)
                  have hno_zp_s : ¬ G.edge s G.z p := by
                    intro hzp
                    have hzB : G.z ∈ G.B t p := g.persist_B hs e_pa_s (g.H_subset_A hs p (edge_mem_H hzp)) hza_ne
                    have hd_t : G.distinguished t p := ⟨hbT, (mem_B.mp hzB).1⟩
                    have hm_t : 0 < G.m t p := Finset.card_pos.mpr ⟨G.z, hzB⟩
                    exact hnoDH ⟨p, a, hd_t, hm_t, hpy⟩
                  have hno_za_s : ¬ G.edge s G.z a := by
                    intro hza
                    have hzHs : G.z ∈ G.H s a := edge_mem_H hza
                    rw [hH_ex, Finset.mem_insert] at hzHs
                    have hzHt : G.z ∈ G.H t p := Finset.mem_of_mem_erase (hzHs.resolve_left hzp_ne)
                    exact hno_zp ⟨hhy1, ⟨g.mem_z, hbT, (mem_H.mp hzHt).2⟩⟩
                  refine ArrivalInfo.chainArr hw1 hm1 hfl hsp hno_zp_s hno_za_s ?_
                  intro hms1
                  have hBs : G.B s a = {x} := by
                    symm
                    apply Finset.eq_of_subset_of_card_le
                    · intro w hw; simp only [Finset.mem_singleton] at hw; subst w; exact hxBs
                    · simp [m] at hms1 ⊢; omega
                  have hs_eq : s = t₀ - ((l + 1 : ℕ) : ℝ) • (a - p) := by
                    have h1 : s = t + p - a := by dsimp [t]; abel
                    rw [h1, ht_eq]
                    push_cast
                    module
                  exact ⟨x, t₀, l + 1, by omega, hs0, hs_eq, ⟨hbT, ha, (mem_H.mp hb).2⟩, hBs⟩
                · -- Turn (`b ≠ p`)
                  have hno_light := g.chain_exclusion ht ⟨t₀, l, hl, hs0, ht_eq, hpy, hBy⟩
                  have hqx : b ≠ x := fun h => hno_light (h ▸ g.edge_light ht e_ab)
                  have hHty : G.H t a = {p} := by
                    symm
                    apply Finset.eq_of_subset_of_card_le
                    · intro w hw; simp only [Finset.mem_singleton] at hw; subst w; exact edge_mem_H hpy
                    · simp [Board.h] at hhy1 ⊢; omega
                  have hnf : ¬ G.flagged s a b := by
                    intro hf
                    by_cases hqH : b ∈ G.H t a
                    · rw [hHty, Finset.mem_singleton] at hqH; exact hqp hqH
                    · have hqB : b ∈ G.B t a := mem_B.mpr ⟨hf.2, hqH⟩
                      rw [hBy, Finset.mem_singleton] at hqB; exact hqx hqB
                  have hpBs : p ∈ G.B s a := by
                    have := g.persist_B ht e_ab (g.H_subset_A ht a (edge_mem_H hpy)) (Ne.symm hqp)
                    rwa [src_add_eq] at this
                  have hxBs : x ∈ G.B s a := by
                    have := g.persist_B ht e_ab (mem_B.mp hxB).1 (Ne.symm hqx)
                    rwa [src_add_eq] at this
                  have hsp : IsShortPair G.K a p :=
                    g.reciprocal_short hs0.2.2.2.2.2.2.1.1 hs0.2.2.2.2.2.2.1.2
                  have hms2 : 2 ≤ G.m s a := by
                    have := hm_unfl hnf
                    have hmty : G.m t a = 1 := by simp [m, hBy]
                    omega
                  have hgt2_info : 3 ≤ G.h s a → G.h s a ≤ 3 ∧ hasLight G.K t b x := by
                    intro h3
                    have hhq3 : 3 ≤ G.h t b := by omega
                    have hqm : b ∈ G.missing t := by
                      refine mem_missing.mpr ⟨hbT, ?_⟩
                      rintro ⟨v, hv⟩
                      exact hnoHH ⟨b, v, hhq3, rfl, hv⟩
                    have hq_not_By : b ∉ G.B t a := by rw [hBy]; simp [hqx]
                    obtain ⟨d_t, hd_t, hqBd⟩ := hcom.2.2.1 b hqm hq_not_By
                    have hmd_pos : 0 < G.m t d_t := Finset.card_pos.mpr ⟨b, hqBd⟩
                    have hdm : d_t ∈ G.missing t := by
                      refine mem_missing.mpr ⟨hd_t.1, ?_⟩
                      rintro ⟨v, hv⟩
                      exact hnoDH ⟨d_t, v, hd_t, hmd_pos, hv⟩
                    have hd_in_By : d_t ∈ G.B t a := by
                      by_contra hdn
                      obtain ⟨d', hd', hdd'⟩ := hcom.2.2.1 d_t hdm hdn
                      have heq := g.distinguished_unique ht hd_t hd'
                      subst d'
                      exact G.self_notMem_B t d_t hdd'
                    rw [hBy, Finset.mem_singleton] at hd_in_By
                    subst d_t
                    have hxT : x ∈ G.T := hd_t.1
                    have hxy_ne : a ≠ x := fun h => hcom.2.1 (h ▸ hd_t)
                    have hhx1 : 1 ≤ G.h t x := by
                      have := hcom.2.2.2.1 x hd_t
                      omega
                    have hr2 : 2 ≤ G.r t := by
                      have hxM := g.B_subset_missing ht hcom.1 hxB
                      have hsub : ({x, b} : Finset E) ⊆ G.missing t := by
                        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
                      have hc := Finset.card_le_card hsub
                      rw [Finset.card_pair hqx.symm] at hc
                      exact hc
                    have hsum3 := three_terms_le G.T (G.h t) ha hxT hbT hxy_ne hba_ne hqx.symm
                    have hsumr := g.sum_h_add_r ht
                    have hsmall := g.small
                    exact ⟨by omega, (mem_A.mp (mem_B.mp hqBd).1).2⟩
                  have hhs_le3 : G.h s a ≤ 3 := by
                    by_cases h3 : 3 ≤ G.h s a
                    · exact (hgt2_info h3).1
                    · omega
                  refine ArrivalInfo.turnDiv hw1 hhs_le3 hms2 hnf p hpBs hsp ?_ ?_
                  · intro h3 _
                    exact ⟨x, hxBs, hpx, (hgt2_info (by omega)).2⟩
                  · exact ⟨a, x, p, b, Or.inr ⟨rfl, rfl, hqp, ⟨t₀, l, hl, hs0, ht_eq, hpy, hBy⟩,
                      hcom, hhy1, hyq, hreq, hnoFirst, hnoDH, hnoNR, hnoHH, hnoDiv⟩⟩
    · simp [hspec] at hpos

theorem arrival_m_pos (g : G.Good) (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hb : b ∈ G.H s a) (hpos : 0 < G.weight₂ (s + a - b) a b) : 1 ≤ G.m s a := by
  cases arrival_classify g hs ha hb hpos with
  | ord _ _ hm => exact hm
  | addit _ _ hm => exact hm
  | distHalf _ _ hm => exact hm
  | descHigh _ hm => omega
  | recHigh _ _ hm => omega
  | sep _ hm => omega
  | chainArr _ hm => exact hm
  | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
  | nonrecH _ _ hm => omega
  | highH _ _ hm => omega
  | turnDiv _ _ hm => omega

theorem distinguished_receipt [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : G.distinguished t a) :
    G.M₂a t a ≤ 2 * G.m t a ∧
      (G.edge t G.z a → G.m t a = 1 → G.M₂a t a = 2 →
        IsEligible G.K a G.z) := by
  have hsum_eq := M₂a_eq_sum_H (G := G) (t := t) ha
  have hsix := g.six ht ha
  have hw_le : ∀ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ 2 := fun b hb =>
    g.weight₂_le (src_mem_W hb) ha (mem_H.mp hb).1
  have hM_le : G.M₂a t a ≤ 2 * G.m t a := by
    by_cases hm0 : G.m t a = 0
    · rw [hsum_eq, hm0, Nat.mul_zero]
      have hz : ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        by_contra hne
        have := arrival_m_pos g ht ha hb (Nat.pos_of_ne_zero hne)
        omega
      omega
    by_cases hle : G.h t a ≤ G.m t a
    · have := g.M₂a_le_h (t := t) ha
      omega
    -- Now `1 ≤ m < h` and `h + m ≤ 6`, so `m = 1` or `m = 2`.
    by_cases hm1 : G.m t a = 1
    · rw [hsum_eq, hm1]
      -- Check if any arrival is `addit`.
      by_cases hadd : ∃ b ∈ G.H t a, ∃ p ∈ G.T, G.H t a = {b, p} ∧ p ≠ b ∧ p ≠ a ∧
          IsShortPair G.K b p ∧ G.reciprocal (t + a - b) b p ∧
          (G.weight₂ (t + a - b) a b = 2 → (t + a - b) + (2 : ℝ) • (b - p) ∉ G.W)
      · obtain ⟨b, hb, p, hpT, hH, hpb, hpa, hsp, hrec, hns⟩ := hadd
        have hpH : p ∈ G.H t a := by rw [hH]; simp
        have hbT : b ∈ G.T := (mem_H.mp hb).1
        have hnf_b : ¬ G.flagged t a b := mate_not_flagged g ht ha hbT hpT hsp hpa
        have hnf_p : ¬ G.flagged t a p :=
          mate_not_flagged g ht ha hpT hbT (Steps.isShortPair_symm hsp) (edge_ne (edge_of_mem_H ht ha hb)).symm
        rw [hH, Finset.sum_pair hpb.symm]
        by_cases hwp : G.weight₂ (t + a - p) a p = 0
        · have := hw_le b hb; omega
        · -- Both `p` has positive weight and is unflagged at `m = 1`, so `p` must be `addit` too!
          cases arrival_classify g ht ha hpH (Nat.pos_of_ne_zero hwp) with
          | ord _ _ _ hfl => exact (hnf_p (hfl (by omega))).elim
          | distHalf _ _ _ hunfl => have := (hunfl hnf_p).1; omega
          | descHigh _ hm2 => omega
          | recHigh _ _ hm2 => omega
          | sep _ hm2 => omega
          | chainArr _ _ hfl => exact (hnf_p hfl).elim
          | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
          | nonrecH _ _ hm2 => omega
          | highH _ _ hm2 => omega
          | turnDiv _ _ hm2 => omega
          | addit _ _ _ _ q _ hHq hqp _ _ hrec_p hns_p =>
            have hqb : q = b := by
              have hb' : b ∈ ({p, q} : Finset E) := by rw [← hHq]; exact hb
              simp [hpb.symm] at hb'; exact hb'.symm
            subst q
            have h2bp : (t + a - b) + (2 : ℝ) • (b - p) ∈ G.W := by
              convert edge_target hrec_p.1 using 1
              module
            have h2pb : (t + a - p) + (2 : ℝ) • (p - b) ∈ G.W := by
              convert edge_target hrec.1 using 1
              module
            have hwb1 : G.weight₂ (t + a - b) a b ≤ 1 := by
              have := hw_le b hb
              by_contra hgt
              exact hns (by omega) h2bp
            have hwp1 : G.weight₂ (t + a - p) a p ≤ 1 := by
              have := hw_le p hpH
              by_contra hgt
              exact hns_p (by omega) h2pb
            omega
      · -- No `addit` arrival; every positive arrival at `m = 1 < h` must be flagged!
        apply sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 2 hw_le
        intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
        have hfl_of : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
          intro b hb hp
          cases arrival_classify g ht ha hb hp with
          | ord _ _ _ hfl => exact hfl (by omega)
          | addit _ _ _ _ p hpT hH hpb hpa hsp hrec hns =>
            exact (hadd ⟨b, hb, p, hpT, hH, hpb, hpa, hsp, hrec, hns⟩).elim
          | distHalf _ _ _ hunfl =>
            by_contra hnf; have := (hunfl hnf).1; omega
          | descHigh _ hm2 => omega
          | recHigh _ _ hm2 => omega
          | sep _ hm2 => omega
          | chainArr _ _ hfl => exact hfl
          | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
          | nonrecH _ _ hm2 => omega
          | highH _ _ hm2 => omega
          | turnDiv _ _ hm2 => omega
        exact g.flag_unique ha (hfl_of b₁ hb₁ hp₁) (hfl_of b₂ hb₂ hp₂)
    · -- `m = 2`, so `h ∈ {3, 4}`.
      have hm2 : G.m t a = 2 := by omega
      rw [hsum_eq, hm2]
      by_cases hh4 : G.h t a = 4
      · -- At `h = 4, m = 2`, every positive arrival must be flagged!
        have hle2 := sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 2 hw_le (by
          intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
          have hfl_of : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
            intro b hb hp
            cases arrival_classify g ht ha hb hp with
            | ord _ _ _ hfl => exact hfl (by omega)
            | addit _ hh => omega
            | distHalf _ _ _ hunfl =>
              by_contra hnf; have := (hunfl hnf).2; omega
            | descHigh _ _ hfl => exact hfl (by omega)
            | recHigh _ hh => omega
            | sep hh => omega
            | chainArr _ _ hfl => exact hfl
            | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
            | nonrecH _ hh => omega
            | highH _ hh => omega
            | turnDiv _ hh => omega
          exact g.flag_unique ha (hfl_of b₁ hb₁ hp₁) (hfl_of b₂ hb₂ hp₂))
        omega
      · -- `h = 3, m = 2`: every arrival with weight > 1 must be flagged!
        have hh3 : G.h t a = 3 := by omega
        have hle4 := sum_le_card_add_one (G.H t a) (fun b => G.weight₂ (t + a - b) a b) hw_le (by
          intro b₁ hb₁ b₂ hb₂ h1 h2
          have hfl_of : ∀ b ∈ G.H t a, 1 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
            intro b hb hgt
            cases arrival_classify g ht ha hb (by omega) with
            | ord _ _ _ hfl => exact hfl (by omega)
            | addit _ hh => omega
            | distHalf _ hw => omega
            | descHigh _ _ hfl => exact hfl (by omega)
            | recHigh hw => omega
            | sep hh => omega
            | chainArr hw => omega
            | firstH hw => omega
            | nonrecH hw => omega
            | highH hw => omega
            | turnDiv hw => omega
          exact g.flag_unique ha (hfl_of b₁ hb₁ h1) (hfl_of b₂ hb₂ h2))
        change ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ G.h t a + 1 at hle4
        omega
  refine ⟨hM_le, ?_⟩
  intro hz_edge hm1 hM2
  -- `z → a` at `t`, `m t a = 1`, `M₂a t a = 2`: show `IsEligible G.K a G.z`.
  -- Every positive arrival at `m = 1` with `z → a` cannot be `addit` (since `z ∉ B t a`),
  -- so must be `ord`, `distHalf`, or `chainArr`.
  have hz_not_B : G.z ∉ G.B t a := fun h => (mem_B.mp h).2 (edge_mem_H hz_edge)
  have hfl_all : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b →
      G.flagged t a b ∧ (G.weight₂ (t + a - b) a b = 2 → b = G.z) := by
    intro b hb hp
    cases arrival_classify g ht ha hb hp with
    | ord _ _ _ _ hz => exact ⟨(hz hz_edge).2, fun _ => (hz hz_edge).1⟩
    | addit _ _ _ hzB => exact (hz_not_B hzB).elim
    | distHalf _ hw _ _ hz => exact ⟨(hz hz_edge).2, fun h => by omega⟩
    | descHigh _ hm2 => omega
    | recHigh _ _ hm2 => omega
    | sep _ hm2 => omega
    | chainArr hw _ hfl => exact ⟨hfl, fun h => by omega⟩
    | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
    | nonrecH _ _ hm2 => omega
    | highH _ _ hm2 => omega
    | turnDiv _ _ hm2 => omega
  -- Since all positive arrivals are flagged, at most one `b ∈ H t a` has positive weight.
  rw [hsum_eq] at hM2
  have hex : ∃ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b := by
    by_contra hn
    have hz0 : ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_contra hne
      exact hn ⟨b, hb, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨b, hb, hbp⟩ := hex
  have hsum_single : ∑ c ∈ G.H t a, G.weight₂ (t + a - c) a c = G.weight₂ (t + a - b) a b := by
    apply Finset.sum_eq_single_of_mem b hb
    intro c hc hcb
    by_contra hne
    exact hcb (g.flag_unique ha (hfl_all c hc (Nat.pos_of_ne_zero hne)).1 (hfl_all b hb hbp).1)
  rw [hsum_single] at hM2
  have hbz := (hfl_all b hb hbp).2 hM2
  subst b
  exact flagged_eligible g ht (hfl_all G.z hb hbp).1

theorem outside_receipt [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : ¬ G.distinguished t a) :
    G.M₂a t a ≤ 2 * G.m t a ∧
    (0 < G.m t a → G.M₂a t a + 1 ≤ 2 * G.m t a) ∧
    (0 < G.m t a → G.M₂a t a + 1 = 2 * G.m t a →
      ((G.m t a = 1 ∧ ∃ x p, G.chain t a x p ∧ ¬ G.edge t G.z p ∧ ¬ G.edge t G.z a) ∨
        (G.mixed t a ∧ G.M₂a t a = 3))) := by
  have hsum_eq := M₂a_eq_sum_H (G := G) (t := t) ha
  have hsix := g.six ht ha
  have hw_le : ∀ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ 2 := fun b hb =>
    g.weight₂_le (src_mem_W hb) ha (mem_H.mp hb).1
  by_cases hm0 : G.m t a = 0
  · have hM0 : G.M₂a t a = 0 := by
      rw [hsum_eq]
      apply Finset.sum_eq_zero
      intro b hb
      by_contra hne
      have := arrival_m_pos g ht ha hb (Nat.pos_of_ne_zero hne)
      omega
    exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  have hm_pos : 0 < G.m t a := Nat.pos_of_ne_zero hm0
  by_cases hlt : G.h t a < G.m t a
  · have := g.M₂a_le_h (t := t) ha
    exact ⟨by omega, fun _ => by omega, fun _ heq => by omega⟩
  -- Now `1 ≤ m ≤ h` and `h + m ≤ 6`, so `m ∈ {1, 2, 3}`.
  by_cases hm1 : G.m t a = 1
  · -- `m = 1`: only `chainArr` can arrive!
    have hch_all : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b →
        G.weight₂ (t + a - b) a b = 1 ∧ G.flagged t a b ∧
        ¬ G.edge t G.z b ∧ ¬ G.edge t G.z a ∧ ∃ x, G.chain t a x b := by
      intro b hb hp
      cases arrival_classify g ht ha hb hp with
      | ord hd' => exact (hd hd').elim
      | addit hd' => exact (hd hd').elim
      | distHalf hd' => exact (hd hd').elim
      | descHigh _ hm2 => omega
      | recHigh _ _ hm2 => omega
      | sep _ hm2 => omega
      | chainArr hw _ hfl _ hnzb hnza h1 => exact ⟨hw, hfl, hnzb, hnza, h1 hm1⟩
      | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
      | nonrecH _ _ hm2 => omega
      | highH _ _ hm2 => omega
      | turnDiv _ _ hm2 => omega
    have hM1 : G.M₂a t a ≤ 1 := by
      rw [hsum_eq]
      apply sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 1
      · intro b hb
        by_cases hp : 0 < G.weight₂ (t + a - b) a b
        · exact (hch_all b hb hp).1.le
        · omega
      · intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
        exact g.flag_unique ha (hch_all b₁ hb₁ hp₁).2.1 (hch_all b₂ hb₂ hp₂).2.1
    refine ⟨by omega, fun _ => by omega, fun _ heq => ?_⟩
    left
    refine ⟨hm1, ?_⟩
    rw [hsum_eq] at heq
    have hex : ∃ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b := by
      by_contra hn
      have hz0 : ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b = 0 := by
        apply Finset.sum_eq_zero
        intro b hb; by_contra hne; exact hn ⟨b, hb, Nat.pos_of_ne_zero hne⟩
      omega
    obtain ⟨b, hb, hp⟩ := hex
    obtain ⟨_, _, hnzb, hnza, x, hx⟩ := hch_all b hb hp
    exact ⟨x, b, hx, hnzb, hnza⟩
  by_cases hm2 : G.m t a = 2
  · -- `m = 2`, `h ∈ {2, 3, 4}`.
    by_cases hmate : ∃ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b ∧
        G.flagged t a b ∧ IsShortPair G.K a b
    · -- A mate-flagged arrival exists: excludes `sep` and `turnDiv`, so ALL positive arrivals are flagged!
      obtain ⟨b₀, hb₀, _, _, hsp₀⟩ := hmate
      have hb₀T : b₀ ∈ G.T := (mem_H.mp hb₀).1
      have hfl_all : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
        intro b hb hp
        cases arrival_classify g ht ha hb hp with
        | ord hd' => exact (hd hd').elim
        | addit hd' => exact (hd hd').elim
        | distHalf hd' => exact (hd hd').elim
        | descHigh _ _ _ h2 => exact (h2 hm2).1
        | recHigh _ _ _ hfl => exact hfl
        | sep _ _ _ h2 =>
          obtain ⟨p, hpT, hH, hpb, hpa, hsp_bp, _⟩ := h2 (by omega)
          have hb₀_in : b₀ ∈ ({b, p} : Finset E) := by rw [← hH]; exact hb₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb₀_in
          rcases hb₀_in with rfl | rfl
          · have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hb₀T ha hpT
              (Steps.isShortPair_symm hsp₀) hsp_bp
            exact (hpa heq.symm).elim
          · have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hb₀T ha (mem_H.mp hb).1
              (Steps.isShortPair_symm hsp₀) (Steps.isShortPair_symm hsp_bp)
            exact (edge_ne (edge_of_mem_H ht ha hb) heq).elim
        | chainArr _ _ hfl => exact hfl
        | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
        | nonrecH _ hh => omega
        | highH _ _ _ h2 => exact (h2 hm2).1
        | turnDiv _ _ _ _ pm hpmB hsp_m =>
          have hpmT : pm ∈ G.T := (mem_A.mp (mem_B.mp hpmB).1).1
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hb₀T hpmT hsp₀ hsp_m
          subst pm
          exact ((mem_B.mp hpmB).2 hb₀).elim
      have hM2 : G.M₂a t a ≤ 2 := by
        rw [hsum_eq]
        exact sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 2 hw_le
          (fun b₁ hb₁ b₂ hb₂ hp₁ hp₂ => g.flag_unique ha (hfl_all b₁ hb₁ hp₁) (hfl_all b₂ hb₂ hp₂))
      exact ⟨by omega, fun _ => by omega, fun _ heq => by omega⟩
    · -- No mate-flagged arrival: only `sep` (at `h = 2`) and `turnDiv` (at `h ≤ 3`).
      by_cases hh4 : G.h t a = 4
      · have hM0 : G.M₂a t a = 0 := by
          rw [hsum_eq]
          apply Finset.sum_eq_zero
          intro b hb
          by_contra hne
          cases arrival_classify g ht ha hb (Nat.pos_of_ne_zero hne) with
          | ord hd' => exact hd hd'
          | addit hd' => exact hd hd'
          | distHalf hd' => exact hd hd'
          | descHigh _ _ _ h2 => exact hmate ⟨b, hb, Nat.pos_of_ne_zero hne, h2 hm2⟩
          | recHigh _ hh => omega
          | sep hh => omega
          | chainArr _ _ hfl hsp => exact hmate ⟨b, hb, Nat.pos_of_ne_zero hne, hfl, hsp⟩
          | firstH _ hc =>
            rcases hc with h | ⟨_, hfl, hsp⟩
            · omega
            · exact hmate ⟨b, hb, Nat.pos_of_ne_zero hne, hfl, hsp⟩
          | nonrecH _ hh => omega
          | highH _ hh => omega
          | turnDiv _ hh => omega
        exact ⟨by omega, fun _ => by omega, fun _ heq => by omega⟩
      by_cases hh3 : G.h t a = 3
      · -- At `h = 3, m = 2`, only `turnDiv` can arrive, and at most ONE by `turn_diversion_unique`!
        have htd : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b →
            G.weight₂ (t + a - b) a b = 1 ∧
            ∃ pm c, pm ∈ G.B t a ∧ c ∈ G.B t a ∧ pm ≠ c ∧
              IsShortPair G.K a pm ∧ hasLight G.K (t + a - b) b c := by
          intro b hb hp
          cases arrival_classify g ht ha hb hp with
          | ord hd' => exact (hd hd').elim
          | addit hd' => exact (hd hd').elim
          | distHalf hd' => exact (hd hd').elim
          | descHigh _ _ _ h2 => exact (hmate ⟨b, hb, hp, h2 hm2⟩).elim
          | recHigh _ _ _ hfl hsp => exact (hmate ⟨b, hb, hp, hfl, hsp⟩).elim
          | sep hh => omega
          | chainArr _ _ hfl hsp => exact (hmate ⟨b, hb, hp, hfl, hsp⟩).elim
          | firstH _ hc =>
            rcases hc with h | ⟨_, hfl, hsp⟩
            · omega
            · exact (hmate ⟨b, hb, hp, hfl, hsp⟩).elim
          | nonrecH _ hh => omega
          | highH _ hh => omega
          | turnDiv hw _ _ _ pm hpmB hsp h3 _ =>
            obtain ⟨c, hcB, hne, hl⟩ := h3 hh3 hm2
            exact ⟨hw, pm, c, hpmB, hcB, hne, hsp, hl⟩
        have hM1 : G.M₂a t a ≤ 1 := by
          rw [hsum_eq]
          apply sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 1
          · intro b hb
            by_cases hp : 0 < G.weight₂ (t + a - b) a b
            · exact (htd b hb hp).1.le
            · omega
          · intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
            obtain ⟨_, p₁, c₁, hp₁B, hc₁B, hpc₁, hsp₁, hl₁⟩ := htd b₁ hb₁ hp₁
            obtain ⟨_, p₂, c₂, hp₂B, hc₂B, hpc₂, hsp₂, hl₂⟩ := htd b₂ hb₂ hp₂
            have hp₁T : p₁ ∈ G.T := (mem_A.mp (mem_B.mp hp₁B).1).1
            have hp₂T : p₂ ∈ G.T := (mem_A.mp (mem_B.mp hp₂B).1).1
            have hp_eq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hp₁T hp₂T hsp₁ hsp₂
            subst p₂
            have hB_eq : G.B t a = {p₁, c₁} := pair_eq_of_subset_card_two hp₁B hc₁B hpc₁ hm2
            have hc₂_in : c₂ ∈ ({p₁, c₁} : Finset E) := by rw [← hB_eq]; exact hc₂B
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc₂_in
            have hc_eq : c₂ = c₁ := hc₂_in.resolve_left hpc₂.symm
            subst c₂
            exact turn_diversion_unique g ha hc₁B hb₁ hb₂ hl₁ hl₂
        exact ⟨by omega, fun _ => by omega, fun _ heq => by omega⟩
      · -- `h = 2, m = 2`: `M₂a ≤ 3`, and if two `sep` arrive both are split so `M₂a ≤ 2`!
        have hh2 : G.h t a = 2 := by omega
        have hM3 : G.M₂a t a ≤ 3 := by
          rw [hsum_eq]
          by_cases hsep2 : ∃ b ∈ G.H t a, G.weight₂ (t + a - b) a b = 2
          · obtain ⟨b, hb, hwb2⟩ := hsep2
            cases arrival_classify g ht ha hb (by omega) with
            | ord hd' => exact (hd hd').elim
            | addit hd' => exact (hd hd').elim
            | distHalf hd' => exact (hd hd').elim
            | descHigh _ _ _ h2 => exact (hmate ⟨b, hb, by omega, h2 hm2⟩).elim
            | recHigh hw => omega
            | chainArr hw => omega
            | firstH hw => omega
            | nonrecH hw => omega
            | highH hw => omega
            | turnDiv hw => omega
            | sep _ _ _ h2 =>
              obtain ⟨p, hpT, hH, hpb, hpa, hsp, hrec, _, _, hns⟩ := h2 hh2
              have hpH : p ∈ G.H t a := by rw [hH]; simp
              rw [hH, Finset.sum_pair hpb.symm]
              have hwp1 : G.weight₂ (t + a - p) a p ≤ 1 := by
                by_contra hgt
                have hwp2 : G.weight₂ (t + a - p) a p = 2 := by have := hw_le p hpH; omega
                cases arrival_classify g ht ha hpH (by omega) with
                | ord hd' => exact hd hd'
                | addit hd' => exact hd hd'
                | distHalf hd' => exact hd hd'
                | descHigh _ _ _ h2' => exact hmate ⟨p, hpH, by omega, h2' hm2⟩
                | recHigh hw => omega
                | chainArr hw => omega
                | firstH hw => omega
                | nonrecH hw => omega
                | highH hw => omega
                | turnDiv hw => omega
                | sep _ _ _ h2p =>
                  obtain ⟨q, _, hHq, hqp, _, _, hrec_p, _⟩ := h2p hh2
                  have hqb : q = b := by
                    have hb' : b ∈ ({p, q} : Finset E) := by rw [← hHq]; exact hb
                    simp [hpb.symm] at hb'; exact hb'.symm
                  subst q
                  have h2bp : (t + a - b) + (2 : ℝ) • (b - p) ∈ G.W := by
                    convert edge_target hrec_p.1 using 1
                    module
                  exact hns hwb2 h2bp
              omega
          · calc
              _ ≤ ∑ _b ∈ G.H t a, (1 : ℕ) := by
                apply Finset.sum_le_sum
                intro b hb
                have := hw_le b hb
                by_contra hgt
                exact hsep2 ⟨b, hb, by omega⟩
              _ = G.h t a := by simp [Board.h]
              _ ≤ 3 := by omega
        refine ⟨by omega, fun _ => by omega, fun _ heq => ?_⟩
        exact Or.inr ⟨⟨hh2, hm2⟩, by omega⟩
  · -- `m = 3`, so `h = 3`: every arrival of weight 2 outside `d` must be `descHigh` and flagged!
    have hm3 : G.m t a = 3 := by omega
    have hh3 : G.h t a = 3 := by omega
    have hM4 : G.M₂a t a ≤ 4 := by
      rw [hsum_eq]
      have h := sum_le_card_add_one (G.H t a) (fun b => G.weight₂ (t + a - b) a b) hw_le (by
        intro b₁ hb₁ b₂ hb₂ h1 h2
        have hfl_of : ∀ b ∈ G.H t a, 1 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
          intro b hb hgt
          cases arrival_classify g ht ha hb (by omega) with
          | ord hd' => exact (hd hd').elim
          | addit hd' => exact (hd hd').elim
          | distHalf hd' => exact (hd hd').elim
          | descHigh _ _ hfl => exact hfl (by omega)
          | recHigh hw => omega
          | sep hh => omega
          | chainArr hw => omega
          | firstH hw => omega
          | nonrecH hw => omega
          | highH hw => omega
          | turnDiv hw => omega
        exact g.flag_unique ha (hfl_of b₁ hb₁ h1) (hfl_of b₂ hb₂ h2))
      change ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ G.h t a + 1 at h
      omega
    exact ⟨by omega, fun _ => by omega, fun _ heq => by omega⟩

theorem Good.receipt [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    G.Receipt t a := by
  by_cases hd : G.distinguished t a
  · obtain ⟨hm, he⟩ := distinguished_receipt g ht ha hd
    exact ⟨hm, g.M₂a_le_h ha, fun _ => he,
      fun hn => (hn hd).elim, fun hn => (hn hd).elim⟩
  · obtain ⟨hm, ho, he⟩ := outside_receipt g ht ha hd
    exact ⟨hm, g.M₂a_le_h ha, fun h => (hd h).elim,
      fun _ => ho, fun _ => he⟩

theorem Good.M_a_le_m [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    G.M_a t a ≤ (G.m t a : ℝ) := by
  have h : (G.M₂a t a : ℝ) ≤ 2 * (G.m t a : ℝ) := by
    exact_mod_cast (g.receipt ht ha).le_m
  unfold M_a
  linarith

theorem Good.M_a_le_h (g : G.Good) (ha : a ∈ G.T) :
    G.M_a t a ≤ (G.h t a : ℝ) := by
  have h : (G.M₂a t a : ℝ) ≤ 2 * (G.h t a : ℝ) := by
    exact_mod_cast g.M₂a_le_h (t := t) ha
  unfold M_a
  linarith

theorem Good.M_a_outside [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : ¬ G.distinguished t a) (hm : 0 < G.m t a) :
    G.M_a t a ≤ (G.m t a : ℝ) - 1 / 2 := by
  have h : (G.M₂a t a : ℝ) + 1 ≤ 2 * (G.m t a : ℝ) := by
    exact_mod_cast (g.receipt ht ha).outside hd hm
  unfold M_a
  linarith

theorem Good.receipt_eligible [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (hd : G.distinguished t a)
    (he : G.edge t G.z a) (hm : G.m t a = 1)
    (hr : G.M_a t a = 1) : IsEligible G.K a G.z := by
  apply (g.receipt ht hd.1).eligible hd he hm
  have h : (G.M₂a t a : ℝ) = 2 := by
    unfold M_a at hr
    linarith
  exact_mod_cast h

theorem mixed_outgoing [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (hc : G.common t a)
    (hm : G.mixed t a) (hr : G.M₂a t a = 3) :
    (∃ q, G.edge t a q) ∨
      ∃ d, G.distinguished t d ∧ 0 < G.m t d ∧ ∃ q, G.edge t d q := by
  by_contra hno
  push Not at hno
  obtain ⟨hno_a, hno_d⟩ := hno
  have ha : a ∈ G.T := hc.1
  have hnd : ¬ G.distinguished t a := hc.2.1
  have ha_miss : a ∈ G.missing t := mem_missing.mpr ⟨ha, fun ⟨q, hq⟩ => hno_a q hq⟩
  obtain ⟨d, hd, haBd⟩ := hc.2.2.1 a ha_miss (G.self_notMem_B t a)
  have hmd_pos : 0 < G.m t d := Finset.card_pos.mpr ⟨a, haBd⟩
  have hd_miss : d ∈ G.missing t :=
    mem_missing.mpr ⟨hd.1, fun ⟨q, hq⟩ => hno_d d hd hmd_pos q hq⟩
  have hd_ne_a : d ≠ a := fun h => hnd (h ▸ hd)
  have hdBa : d ∈ G.B t a := by
    by_contra hdn
    obtain ⟨d', hd', hdd'⟩ := hc.2.2.1 d hd_miss hdn
    have heq := g.distinguished_unique ht hd hd'
    subst d'
    exact G.self_notMem_B t d hdd'
  have hmd1 : G.m t d = 1 := by
    have hsum2 := two_terms_le G.T (G.h t) ha hd.1 hd_ne_a.symm
    have hsumr := g.sum_h_add_r ht
    have hsmall := g.small
    have hhd_ge := hc.2.2.2.1 d hd
    have hrm : G.m t a + G.m t d ≤ G.r t := by
      have hdisj := g.B_disjoint ht ha hd.1 hd_ne_a.symm
      have hsub := Finset.union_subset (g.B_subset_missing ht ha) (g.B_subset_missing ht hd.1)
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc'
      exact hc'
    have := hm.1; have := hm.2
    omega
  have hBd_eq : G.B t d = {a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_singleton] at hw; subst w; exact haBd
    · simp [Board.m] at hmd1 ⊢; omega
  -- Extract the unit `sep` arrival `w` and the half `turnDiv` arrival `q` from `M₂a t a = 3`.
  have hsum_eq := M₂a_eq_sum_H (G := G) (t := t) ha
  rw [hsum_eq] at hr
  have hw_le : ∀ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ 2 := fun b hb =>
    g.weight₂_le (src_mem_W hb) ha (mem_H.mp hb).1
  have hex_w : ∃ w ∈ G.H t a, G.weight₂ (t + a - w) a w = 2 := by
    by_contra hn
    have hle : ∑ b ∈ G.H t a, G.weight₂ (t + a - b) a b ≤ G.h t a := by
      calc
        _ ≤ ∑ _b ∈ G.H t a, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro b hb
          have := hw_le b hb
          by_contra hgt
          exact hn ⟨b, hb, by omega⟩
        _ = G.h t a := by simp [Board.h]
    have := hm.1
    omega
  obtain ⟨w, hwH, hww2⟩ := hex_w
  -- `w` cannot be mate-flagged (would give `M₂a ≤ 2`), so must be `sep`!
  have hsep_w : ∃ q ∈ G.T, G.H t a = {w, q} ∧ q ≠ w ∧ q ≠ a ∧
      IsShortPair G.K w q ∧ G.reciprocal (t + a - w) w q ∧
      G.r (t + a - w) = 0 ∧ G.h (t + a - w) a = 2 ∧
      ((t + a - w) + (2 : ℝ) • (w - q) ∉ G.W) := by
    cases arrival_classify g ht ha hwH (by omega) with
    | ord hd' => exact (hnd hd').elim
    | addit hd' => exact (hnd hd').elim
    | distHalf hd' => exact (hnd hd').elim
    | recHigh hw => omega
    | chainArr hw => omega
    | firstH hw => omega
    | nonrecH hw => omega
    | highH hw => omega
    | turnDiv hw => omega
    | sep _ _ _ h2 =>
      obtain ⟨q, hqT, hH, hqw, hqa, hsp, hrec, hr0, hha2, hns⟩ := h2 hm.1
      exact ⟨q, hqT, hH, hqw, hqa, hsp, hrec, hr0, hha2, hns hww2⟩
    | descHigh _ _ _ h2 =>
      -- Mate-flagged at `m = 2`: no other `q ∈ H t a` can have positive weight!
      obtain ⟨hfl_w, hsp_w⟩ := h2 hm.2
      have hM2 := sum_le_of_atMostOne_pos (G.H t a) (fun b => G.weight₂ (t + a - b) a b) 2 hw_le (by
        intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
        have hfl_of : ∀ b ∈ G.H t a, 0 < G.weight₂ (t + a - b) a b → G.flagged t a b := by
          intro b hb hp
          cases arrival_classify g ht ha hb hp with
          | ord hd' => exact (hnd hd').elim
          | addit hd' => exact (hnd hd').elim
          | distHalf hd' => exact (hnd hd').elim
          | descHigh _ _ _ h2' => exact (h2' hm.2).1
          | recHigh _ _ _ hfl => exact hfl
          | sep _ _ _ h2' =>
            obtain ⟨q, hqT, hH, _, hqa, hsp_bq, _⟩ := h2' hm.1
            have hw_in : w ∈ ({b, q} : Finset E) := by rw [← hH]; exact hwH
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with rfl | rfl
            · exact (hqa (Steps.short_pairs_disjoint g.body g.boundary g.noTriple (mem_H.mp hwH).1 ha hqT
                (Steps.isShortPair_symm hsp_w) hsp_bq).symm).elim
            · exact (edge_ne (edge_of_mem_H ht ha hb) (Steps.short_pairs_disjoint g.body g.boundary g.noTriple
                (mem_H.mp hwH).1 ha (mem_H.mp hb).1 (Steps.isShortPair_symm hsp_w)
                (Steps.isShortPair_symm hsp_bq))).elim
          | chainArr _ _ hfl => exact hfl
          | firstH _ hca => exact hca.elim (fun h => by have := hm.2; omega) (fun ⟨_, hfl, _⟩ => hfl)
          | nonrecH _ hh => have := hm.1; omega
          | highH _ _ _ h2' => exact (h2' hm.2).1
          | turnDiv _ _ _ _ pm hpmB hsp_m =>
            have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha (mem_H.mp hwH).1
              (mem_A.mp (mem_B.mp hpmB).1).1 hsp_w hsp_m
            subst pm; exact ((mem_B.mp hpmB).2 hwH).elim
        exact g.flag_unique ha (hfl_of b₁ hb₁ hp₁) (hfl_of b₂ hb₂ hp₂))
      omega
  obtain ⟨q, hqT, hHta, hqw, hqa, hsp_wq, hrec_u', hr_u', hha_u', hns_u'⟩ := hsep_w
  have hqH : q ∈ G.H t a := by rw [hHta]; simp
  have hwT : w ∈ G.T := (mem_H.mp hwH).1
  rw [hHta, Finset.sum_pair hqw.symm, hww2] at hr
  have hwq1 : G.weight₂ (t + a - q) a q = 1 := by omega
  -- `q` cannot be mate-flagged (since `w, q` are mates of each other) and cannot be `sep` (would split `w`).
  have hnf_q : ¬ G.flagged t a q :=
    mate_not_flagged g ht ha hqT hwT (Steps.isShortPair_symm hsp_wq) (edge_ne (edge_of_mem_H ht ha hwH)).symm
  have htd_q : ∃ y x p q₀,
      (G.diversion (t + a - q) y x p q₀ a q ∧ G.chain (t + a - q) y x p ∧
        G.common (t + a - q) y ∧ G.h (t + a - q) y = 1 ∧ G.edge (t + a - q) y q₀ ∧
        ¬ G.required (t + a - q)) ∨
      (a = y ∧ q = q₀ ∧ q ≠ p ∧ G.chain (t + a - q) y x p ∧ G.common (t + a - q) y ∧
        G.h (t + a - q) y = 1 ∧ G.edge (t + a - q) y q₀ ∧ ¬ G.required (t + a - q) ∧
        (¬ ∃ i j, G.firstHalf (t + a - q) y i j) ∧
        (¬ ∃ i j, G.distinguishedHalf (t + a - q) i j) ∧
        (¬ ∃ i j, G.nonreciprocalHalf (t + a - q) i j) ∧
        (¬ ∃ i j, G.highHalf (t + a - q) q₀ i j) ∧
        (¬ ∃ i j, G.diversion (t + a - q) y x p q₀ i j)) := by
    cases arrival_classify g ht ha hqH (by omega) with
    | ord hd' => exact (hnd hd').elim
    | addit hd' => exact (hnd hd').elim
    | distHalf hd' => exact (hnd hd').elim
    | descHigh hw => omega
    | recHigh _ _ _ hfl => exact (hnf_q hfl).elim
    | chainArr _ _ hfl => exact (hnf_q hfl).elim
    | firstH _ hca => exact hca.elim (fun h => by have := hm.2; omega) (fun ⟨_, hfl, _⟩ => (hnf_q hfl).elim)
    | nonrecH _ hh => have := hm.1; omega
    | highH _ _ _ h2 => exact (hnf_q (h2 hm.2).1).elim
    | sep _ _ _ h2q =>
      obtain ⟨r₀, _, hHr, _, _, _, hrec_r, _⟩ := h2q hm.1
      have hrw : r₀ = w := by
        have hw' : w ∈ ({q, r₀} : Finset E) := by rw [← hHr]; exact hwH
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        exact (hw'.resolve_left hqw.symm).symm
      subst r₀
      have h2wq : (t + a - w) + (2 : ℝ) • (w - q) ∈ G.W := by
        convert edge_target hrec_r.1 using 1
        module
      exact (hns_u' h2wq).elim
    | turnDiv _ _ _ _ _ _ _ _ hdet => exact hdet
  set u := t + a - q
  set u' := t + a - w
  have hu : u ∈ G.W := src_mem_W hqH
  have hu' : u' ∈ G.W := src_mem_W hwH
  have e_aq : G.edge u a q := edge_of_mem_H ht ha hqH
  have e_aw : G.edge u' a w := edge_of_mem_H ht ha hwH
  -- Check `z` is eligible at `d` once we know `a` has a mate (so `a ≠ z`) and `z ∉ B t a`?
  -- Actually `z ∈ A t d` and `B t d = {a}`, so as soon as `z ≠ a`, `z ∈ H t d`, hence `z → d`,
  -- hence `IsEligible G.K d G.z`!
  have hel_of_ne : G.z ≠ a → IsEligible G.K d G.z := by
    intro hza
    have hzH : G.z ∈ G.H t d := by
      by_contra hnh
      have hzB : G.z ∈ G.B t d := mem_B.mpr ⟨hd.2, hnh⟩
      rw [hBd_eq, Finset.mem_singleton] at hzB
      exact hza hzB
    exact hc.2.2.2.2 d hd ⟨g.mem_z, hd.1, (mem_H.mp hzH).2⟩ hmd1
  obtain ⟨y, x, p, q₀, hdiv_or_turn⟩ := htd_q
  rcases hdiv_or_turn with ⟨hdiv, hch, _, _, hyq₀, _⟩ |
    ⟨rfl, rfl, hqp, hch, hcom_u, hhy1, hyq_u, hnoReq_u, hnoFirst_u, hnoDH_u, hnoNR_u, hnoHH_u, hnoDiv_u⟩
  · -- Subcase A: `q` is a diversion!
    obtain ⟨haq₀, hqx_eq, hqx, hhq2, ⟨wd, hwdT, hHq, hsp_awd⟩, hel_p⟩ := hdiv
    subst q₀; subst x
    obtain ⟨_, _, _, hs0, _, hpy, hBy⟩ := hch
    have hza : G.z ≠ a := fun h => g.unpaired wd hwdT (h ▸ hsp_awd)
    have hel_d : IsEligible G.K d G.z := hel_of_ne hza
    have hpT : p ∈ G.T := hpy.1
    have hdp := Steps.eligible_unique g.body g.boundary g.noTriple hd.1 hpT g.mem_z hel_d hel_p
    subst d
    -- `B t a = {y, wd}` (both persist from `H u a = {y, wd}` since `q ∉ A u a`).
    have hxB : q ∈ G.B u y := by rw [hBy]; exact Finset.mem_singleton_self q
    have hxy_ne : y ≠ q := fun h => G.self_notMem_B u y (h ▸ hxB)
    have hwdx : wd ≠ q := by
      intro h; subst wd
      have hxH : q ∈ G.H u a := by rw [hHq]; simp
      exact (mem_missing.mp (g.B_subset_missing hu hpy.2.1 hxB)).2 ⟨a, hqT, ha, (mem_H.mp hxH).2⟩
    have hyBt : y ∈ G.B t a := by
      have hyH : y ∈ G.H u a := by rw [hHq]; simp
      have := g.persist_B hu e_aq (g.H_subset_A hu a hyH) hxy_ne
      rwa [src_add_eq] at this
    have hwdBt : wd ∈ G.B t a := by
      have hwdH : wd ∈ G.H u a := by rw [hHq]; simp
      have := g.persist_B hu e_aq (g.H_subset_A hu a hwdH) hwdx
      rwa [src_add_eq] at this
    have hywd : y ≠ wd := by
      intro h; subst wd
      have : (G.H u a).card = 1 := by rw [hHq]; simp
      unfold Board.h at hhq2; omega
    have hBta : G.B t a = {y, wd} := pair_eq_of_subset_card_two hyBt hwdBt hywd hm.2
    rw [hBta, Finset.mem_insert, Finset.mem_singleton] at hdBa
    rcases hdBa with hpy_eq | hpwd
    · exact edge_ne hpy hpy_eq
    · subst wd
      have hsp_yp : IsShortPair G.K y p :=
        g.reciprocal_short hs0.2.2.2.2.2.2.1.1 hs0.2.2.2.2.2.2.1.2
      have hya := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hpT ha hpy.2.1
        (Steps.isShortPair_symm hsp_awd) (Steps.isShortPair_symm hsp_yp)
      exact edge_ne hyq₀ hya.symm
  · -- Subcase B: `q` is a turn!
    obtain ⟨t₀, l, hl, hs0, hu_eq, hpa_u, hBa_u⟩ := hch
    have hpT : p ∈ G.T := hpa_u.1
    have hsp_ap : IsShortPair G.K a p :=
      g.reciprocal_short hs0.2.2.2.2.2.2.1.1 hs0.2.2.2.2.2.2.1.2
    have hza : G.z ≠ a := fun h => g.unpaired p hpT (h ▸ hsp_ap)
    have hel_d : IsEligible G.K d G.z := hel_of_ne hza
    have hxB_u : x ∈ G.B u a := by rw [hBa_u]; exact Finset.mem_singleton_self x
    have hxT : x ∈ G.T := (mem_A.mp (mem_B.mp hxB_u).1).1
    have hpx : p ≠ x := hs0.2.2.2.2.2.1
    have hno_light := g.chain_exclusion hu ⟨t₀, l, hl, hs0, hu_eq, hpa_u, hBa_u⟩
    have hqx : q ≠ x := fun h => hno_light (h ▸ g.edge_light hu e_aq)
    have hxa : x ≠ a := fun h => G.self_notMem_B u a (h ▸ hxB_u)
    have hpa : p ≠ a := edge_ne hpa_u
    have hwa : w ≠ a := (edge_ne e_aw).symm
    -- `B t a = {x, p}`
    have hxBt : x ∈ G.B t a := by
      have := g.persist_B hu e_aq (mem_B.mp hxB_u).1 hqx.symm
      rwa [src_add_eq] at this
    have hpBt : p ∈ G.B t a := by
      have := g.persist_B hu e_aq (g.H_subset_A hu a (edge_mem_H hpa_u)) hqp.symm
      rwa [src_add_eq] at this
    have hBta : G.B t a = {x, p} := pair_eq_of_subset_card_two hxBt hpBt hpx.symm hm.2
    -- `H u' a = {x, p}` (since `u'` is full, `h u' a = 2`, `w ∉ H u' a`, and all of `H u' a` persists to `B t a`).
    have hHu'_sub : G.H u' a ⊆ G.B t a := by
      intro k hk
      have hkw : k ≠ w := by
        intro h; subst k
        have hw_sp : IsShortPair G.K a w := g.reciprocal_short e_aw ⟨hwT, ha, (mem_H.mp hk).2⟩
        have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hwT ha hqT
          (Steps.isShortPair_symm hw_sp) hsp_wq
        exact hqa heq.symm
      have := g.persist_B hu' e_aw (g.H_subset_A hu' a hk) hkw
      rwa [src_add_eq] at this
    have hHu'_eq : G.H u' a = {x, p} := by
      rw [← hBta]
      apply Finset.eq_of_subset_of_card_le hHu'_sub
      change G.m t a ≤ G.h u' a
      have := hm.2; omega
    have e_xa_u' : G.edge u' x a := by
      have hxH : x ∈ G.H u' a := by rw [hHu'_eq]; simp
      exact ⟨hxT, ha, (mem_H.mp hxH).2⟩
    -- Prove `d ≠ x` using `triple_affine` on `(x, p, a)`!
    have hdx : d ≠ x := by
      intro hdx_eq
      subst d
      obtain ⟨fx, fp, fa, hsum_f, hnn_f, hfx0, hfp0, hfa0⟩ :=
        triple_affine g hxT hpT ha hpx.symm hxa hpa
      have ht₀ : t₀ ∈ G.W := hs0.1
      have hv₀ : t₀ + (2 : ℝ) • (a - p) ∈ G.W := hs0.2.2.2.2.2.2.2
      have hfp_a_lt : fp a < 1 / ((l : ℝ) + 2) := by
        have hden : (0 : ℝ) < (l : ℝ) + 2 := by positivity
        by_cases hfp_const : ∀ r₁ r₂, fp r₁ = fp r₂
        · have h0 : fp a = 0 := (hfp_const a p).trans hfp0
          rw [h0]
          exact one_div_pos.mpr hden
        · push Not at hfp_const
          have hfp_u_pos : 0 < fp u :=
            affine_pos_on_interior g fp (fun q hq => (hnn_f q hq).2.1) hfp_const (g.inside hu)
          have hsub_aff : ∀ (f : E →ᵃ[ℝ] ℝ) (q₁ q₂ : E), f q₁ - f q₂ = f.linear (q₁ - q₂) := by
            intro f q₁ q₂
            have h := f.map_vadd q₂ (q₁ - q₂)
            rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at h
            linarith
          have hfp_v_lt : fp (t₀ + (2 : ℝ) • (a - p)) < 1 := by
            let g1 : E →ᵃ[ℝ] ℝ :=
              ⟨fun q => 1 - fp q, -fp.linear, fun q v => by
                rw [fp.map_vadd]
                simp only [LinearMap.neg_apply, vadd_eq_add]
                ring⟩
            have h1_sub : ∀ q ∈ G.K, 0 ≤ g1 q := by
              intro q hq
              have := hsum_f q; have := hnn_f q hq
              change 0 ≤ 1 - fp q; linarith
            have hnc' : ∃ r₁ r₂, g1 r₁ ≠ g1 r₂ := by
              obtain ⟨r₁, r₂, hr12⟩ := hfp_const
              exact ⟨r₁, r₂, by change 1 - fp r₁ ≠ 1 - fp r₂; intro h; apply hr12; linarith⟩
            have hpos' := affine_pos_on_interior g g1 h1_sub hnc' (g.inside hv₀)
            change 0 < 1 - fp (t₀ + (2 : ℝ) • (a - p)) at hpos'
            linarith
          have hlin_u : fp u = fp t₀ - (l : ℝ) * (fp a - fp p) := by
            rw [hu_eq]
            have h1 : t₀ - (l : ℝ) • (a - p) = ((-(l : ℝ)) • (a - p)) +ᵥ t₀ := by
              simp [vadd_eq_add, sub_eq_add_neg, add_comm]
            have h2 := hsub_aff fp a p
            rw [h1, fp.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, ← h2]
            ring
          have hlin_v : fp (t₀ + (2 : ℝ) • (a - p)) = fp t₀ + 2 * (fp a - fp p) := by
            have h1 : t₀ + (2 : ℝ) • (a - p) = ((2 : ℝ) • (a - p)) +ᵥ t₀ := by
              simp [vadd_eq_add, add_comm]
            have h2 := hsub_aff fp a p
            rw [h1, fp.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, ← h2]
            ring
          rw [hfp0, sub_zero] at hlin_u hlin_v
          rw [lt_div_iff₀ hden]
          nlinarith
      have hfx_a_gt : (2 : ℝ) / 3 < fx a := by
        have h1 := hsum_f a
        rw [hfa0] at h1
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have h3 : 1 / ((l : ℝ) + 2) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      -- `a ∈ B t x` gives `Illuminates G.K (t - a) x`, so `fx.linear (t - a) > 0`!
      have hsub_aff : ∀ (f : E →ᵃ[ℝ] ℝ) (q₁ q₂ : E), f q₁ - f q₂ = f.linear (q₁ - q₂) := by
        intro f q₁ q₂
        have h := f.map_vadd q₂ (q₁ - q₂)
        rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at h
        linarith
      have hfx_nc : ∃ r₁ r₂, fx r₁ ≠ fx r₂ := ⟨a, x, by linarith⟩
      obtain ⟨_, _, c_l, hc_l, hmem_l⟩ := (mem_A.mp (mem_B.mp haBd).1).2
      have hfx_l_pos : 0 < fx (x + c_l • (t - a)) :=
        affine_pos_on_interior g fx (fun q hq => (hnn_f q hq).1) hfx_nc hmem_l
      have hfx_lin_pos : 0 < fx.linear (t - a) := by
        have h1 : fx (x + c_l • (t - a)) = fx x + c_l * fx.linear (t - a) := by
          have : x + c_l • (t - a) = (c_l • (t - a)) +ᵥ x := by simp [vadd_eq_add, add_comm]
          rw [this, fx.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]; ring
        rw [h1, hfx0, zero_add] at hfx_l_pos
        exact pos_of_mul_pos_right hfx_l_pos hc_l.le
      have hfx_uq : 2 * fx a < fx u + fx q := by
        have ht_eq : t - a = (u - a) + (q - a) := by dsimp [u]; abel
        have h1 := hsub_aff fx u a
        have h2 := hsub_aff fx q a
        rw [ht_eq, map_add] at hfx_lin_pos
        linarith
      -- `u' + a - x ∈ interior G.K`, so `fx (u' + a - x) ≤ 1`!
      have hfx_u' : fx (u' + a - x) ≤ 1 := by
        have hmem := interior_subset (g.inside (edge_target e_xa_u'))
        have h1 := hsum_f (u' + a - x)
        have hnn' := hnn_f _ hmem
        linarith
      have hfx_u'_eq : fx (u' + a - x) = fx u + fx q - fx w + fx a := by
        have he1 : u' + a - x = ((u - x) + (q - w)) +ᵥ a := by
          dsimp [u, u', vadd_eq_add]; abel
        have h1 := hsub_aff fx u x
        have h2 := hsub_aff fx q w
        rw [he1, fx.map_vadd, map_add, ← h1, ← h2, hfx0, vadd_eq_add]
        ring
      have hfx_w_le : fx w ≤ 1 := by
        have hmem := g.body.frontier_subset (g.boundary hwT)
        have h1 := hsum_f w; have hnn' := hnn_f w hmem; linarith
      linarith
    -- Therefore `d = p`, so `IsEligible G.K p G.z`!
    rw [hBta, Finset.mem_insert, Finset.mem_singleton] at hdBa
    have hdp : d = p := hdBa.resolve_left hdx
    subst d
    -- Now analyze `u`: `H u q = {a, w}`, `H u w ⊆ {q}`, `H u a = {p}`.
    have h_wq_u : G.edge u w q := by
      refine ⟨hwT, hqT, hqw.symm, ?_⟩
      convert hu' using 1
      dsimp [u, u']; abel
    have hhq_u : G.h u q = 2 := by
      have := g.h_exchange hu e_aq
      rw [src_add_eq] at this
      have := hm.1; omega
    have hHu_q : G.H u q = {a, w} :=
      pair_eq_of_subset_card_two (edge_mem_H e_aq) (edge_mem_H h_wq_u) hwa.symm hhq_u
    have hHu_a : G.H u a = {p} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro k hk; simp only [Finset.mem_singleton] at hk; subst k; exact edge_mem_H hpa_u
      · simp [Board.h] at hhy1 ⊢; omega
    have hHu_w_sub : ∀ k ∈ G.H u w, k = q := by
      intro k hk
      by_contra hkq
      have hkB := g.persist_B hu h_wq_u (g.H_subset_A hu w hk) hkq
      have hTarget : u + q - w = u' := by dsimp [u, u']; abel
      rw [hTarget] at hkB
      have hm0 : G.m u' w = 0 := Nat.eq_zero_of_le_zero (hr_u' ▸ g.m_le_r hu' hwT)
      have hBe : G.B u' w = ∅ := Finset.card_eq_zero.mp hm0
      simp [hBe] at hkB
    -- Check if `q` is missing at `u`:
    by_cases hq_out : ∃ b, G.edge u q b
    · obtain ⟨b, hqb⟩ := hq_out
      have hbT : b ∈ G.T := hqb.2.1
      -- `b ≠ x` (else diversion!)
      by_cases hbx : b = x
      · subst b
        exact hnoDiv_u ⟨q, x, rfl, rfl, hqb, hhq_u, ⟨w, hwT, hHu_q, Steps.isShortPair_symm hsp_wq⟩, hel_d⟩
      -- `b ≠ w` (else `u'` was split!)
      by_cases hbw : b = w
      · subst b
        have h2wq : u' + (2 : ℝ) • (w - q) ∈ G.W := by
          convert edge_target hqb using 1
          dsimp [u, u']; module
        exact hns_u' h2wq
      -- `b ≠ a` (since `H u a = {p}` and `q ≠ p`)
      by_cases hba : b = a
      · subst b
        have hqHa : q ∈ G.H u a := edge_mem_H hqb
        rw [hHu_a, Finset.mem_singleton] at hqHa
        exact hqp hqHa
      -- `b ≠ p` (by `not_short_of_two_step` on `a → q → p`)
      by_cases hbp : b = p
      · subst b
        exact Steps.not_short_of_two_step g.body g.inside g.boundary g.noTriple
          ha hqT hpT e_aq.2.2 hqb.2.2 hpa.symm hsp_ap
      -- Now `b ∉ {x, a, p, q, w}`!
      have hbq : b ≠ q := (edge_ne hqb).symm
      -- If `h u b = 1`, then `q → b` is a `nonreciprocalHalf`!
      by_cases hhb1 : G.h u b = 1
      · have hno_bq : ¬ G.edge u b q := by
          intro hbq_e
          have hbHq : b ∈ G.H u q := edge_mem_H hbq_e
          rw [hHu_q, Finset.mem_insert, Finset.mem_singleton] at hbHq
          rcases hbHq with rfl | rfl <;> contradiction
        exact hnoNR_u ⟨q, b, hqb, hno_bq, by omega, hhb1⟩
      -- So `2 ≤ h u b`, hence there is `c ∈ H u b` with `c ≠ q`!
      have hhb_ge2 : 2 ≤ G.h u b := by have := edge_pos hqb; omega
      have hHb_erase : (G.H u b).erase q |>.Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (edge_mem_H hqb)]
        change 0 < G.h u b - 1; omega
      obtain ⟨c, hc_er⟩ := hHb_erase
      obtain ⟨hcq, hcH⟩ := Finset.mem_erase.mp hc_er
      have e_cb : G.edge u c b := ⟨(mem_H.mp hcH).1, hbT, (mem_H.mp hcH).2⟩
      have hcT : c ∈ G.T := e_cb.1
      have hcb : c ≠ b := edge_ne e_cb
      have hcx : c ≠ x := by
        intro h; subst c
        exact (mem_missing.mp (g.B_subset_missing hu ha hxB_u)).2 ⟨b, e_cb⟩
      have hca : c ≠ a := fun h => hbq (g.edge_unique hu e_cb (h ▸ e_aq))
      have hcp : c ≠ p := fun h => hba (g.edge_unique hu e_cb (h ▸ hpa_u))
      have hcw : c ≠ w := fun h => hbq (g.edge_unique hu e_cb (h ▸ h_wq_u))
      -- Also `x, a, p, q, w` are pairwise distinct: check `x ≠ w`, `p ≠ w`, `a ≠ q`, `x ≠ p`, `p ≠ q`.
      have hxw : x ≠ w := by
        intro h; subst w
        exact (mem_missing.mp (g.B_subset_missing hu ha hxB_u)).2 ⟨q, h_wq_u⟩
      have hpw : p ≠ w := fun h => hqa (g.edge_unique hu (h ▸ hpa_u) h_wq_u).symm
      -- So `{x, a, p, q, w, b, c}` has size 7, hence equals `G.T`!
      let S7 : Finset E := {x, a, p, q, w, b, c}
      have hS7_sub : S7 ⊆ G.T := by
        intro v hv
        simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hS7_card : S7.card = 7 := by
        dsimp [S7]
        rw [Finset.card_insert_of_notMem (by simp [hxa, hpx.symm, hqx.symm, hxw, Ne.symm hbx, hcx.symm])]
        rw [Finset.card_insert_of_notMem (by simp [hpa.symm, hqa.symm, hwa.symm, Ne.symm hba, hca.symm])]
        rw [Finset.card_insert_of_notMem (by simp [hqp.symm, hpw, Ne.symm hbp, hcp.symm])]
        rw [Finset.card_insert_of_notMem (by simp [hqw, hbq.symm, hcq.symm])]
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hbw, hcw.symm])]
        rw [Finset.card_pair hcb.symm]
      have hT_eq : G.T = S7 := by
        symm
        apply Finset.eq_of_subset_of_card_le hS7_sub
        have := g.small; omega
      -- Show `G.z ∈ {b, c}` (first `G.z ≠ x` since at `t₀` `x ≠ G.z`!)
      have hzx : G.z ≠ x := by
        intro hzx_eq
        -- At `t₀`, `splitStart t₀ x a p`, so `x → a` (`hs0.2.2.2.2.1.1`) and `a ↔ p` with `p ≠ x`,
        -- hence `h t₀ a ≥ 2`. If `x = G.z`, `a` is distinguished at `t₀`, contradicting `h t₀ i = 1`!
        have ht₀ : t₀ ∈ G.W := hs0.1
        have hfull₀ : G.r t₀ = 0 := hs0.2.1
        have hnoOrd₀ := hs0.2.2.1
        have hnoHigh₀ := hs0.2.2.2.1
        have e_xa₀ : G.edge t₀ x a := hs0.2.2.2.2.1.1
        have hrec₀ := hs0.2.2.2.2.2.2.1
        have ha_dist₀ : G.distinguished t₀ a :=
          ⟨ha, g.H_subset_A ht₀ a (hzx_eq ▸ edge_mem_H e_xa₀)⟩
        obtain ⟨j0, hj0⟩ := full_outgoing hfull₀ ha
        have hj0_le : G.h t₀ j0 ≤ 2 := by
          by_contra! h3; exact hnoHigh₀ ⟨j0, hj0.2.1, h3⟩
        have hha₀_ge2 : 2 ≤ G.h t₀ a := by
          have hsub : ({x, p} : Finset E) ⊆ G.H t₀ a := by
            intro v hv; simp at hv
            rcases hv with rfl | rfl
            · exact edge_mem_H e_xa₀
            · exact edge_mem_H hrec₀.2
          have hc' := Finset.card_le_card hsub
          rw [Finset.card_pair hpx.symm] at hc'
          exact hc'
        exact hnoOrd₀ ⟨a, j0, ha_dist₀, hj0, Or.inr (by omega)⟩
      have hz_bc : G.z = b ∨ G.z = c := by
        have hz_in : G.z ∈ S7 := hT_eq ▸ g.mem_z
        simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hz_in
        rcases hz_in with h | h | h | h | h | h | h
        · exact (hzx h).elim
        · exact (hza h).elim
        · exact (g.unpaired a ha (h ▸ Steps.isShortPair_symm hsp_ap)).elim
        · exact (g.unpaired w hwT (h ▸ Steps.isShortPair_symm hsp_wq)).elim
        · exact (g.unpaired q hqT (h ▸ hsp_wq)).elim
        · exact Or.inl h
        · exact Or.inr h
      -- Show `b` has an outgoing edge at `u`!
      have hb_out : ∃ v, G.edge u b v := by
        by_contra hbm_no
        have hbm : b ∈ G.missing u := mem_missing.mpr ⟨hbT, hbm_no⟩
        have hb_not_Ba : b ∉ G.B u a := by rw [hBa_u]; simp [hbx]
        obtain ⟨du, hdu, hbBdu⟩ := hcom_u.2.2.1 b hbm hb_not_Ba
        have hmdu : 0 < G.m u du := Finset.card_pos.mpr ⟨b, hbBdu⟩
        have hdum : du ∈ G.missing u :=
          mem_missing.mpr ⟨hdu.1, fun ⟨v, hv⟩ => hnoDH_u ⟨du, v, hdu, hmdu, hv⟩⟩
        have hdu_in : du ∈ G.B u a := by
          by_contra hdn
          obtain ⟨d', hd', hdd'⟩ := hcom_u.2.2.1 du hdum hdn
          have heq := g.distinguished_unique hu hdu hd'
          subst d'; exact G.self_notMem_B u du hdd'
        rw [hBa_u, Finset.mem_singleton] at hdu_in
        subst du
        have hhx1 : 1 ≤ G.h u x := by have := hcom_u.2.2.2.1 x hdu; omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hhx1
        have e_kx : G.edge u k x := ⟨(mem_H.mp hk).1, hxT, (mem_H.mp hk).2⟩
        have hk_in : k ∈ S7 := hT_eq ▸ e_kx.1
        simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hk_in
        rcases hk_in with hkx | hka | hkp | hkq | hkw | hkb | hkc
        · subst k; exact edge_ne e_kx rfl
        · subst k; exact hqx (g.edge_unique hu e_aq e_kx)
        · subst k; exact hxa (g.edge_unique hu e_kx hpa_u)
        · subst k; exact hbx (g.edge_unique hu hqb e_kx)
        · subst k; exact hqx (g.edge_unique hu h_wq_u e_kx)
        · subst k; exact hbm_no ⟨x, e_kx⟩
        · subst k; exact hbx (g.edge_unique hu e_cb e_kx)
      obtain ⟨v, hbv⟩ := hb_out
      have hHub : G.H u b = {q, c} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hk
          have e_kb : G.edge u k b := ⟨(mem_H.mp hk).1, hbT, (mem_H.mp hk).2⟩
          have hk_in : k ∈ S7 := hT_eq ▸ e_kb.1
          simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hk_in
          rcases hk_in with hkx | hka | hkp | hkq | hkw | hkb | hkc
          · subst k; exact ((mem_missing.mp (g.B_subset_missing hu ha hxB_u)).2 ⟨b, e_kb⟩).elim
          · subst k; exact (hbq (g.edge_unique hu e_kb e_aq)).elim
          · subst k; exact (hba (g.edge_unique hu e_kb hpa_u)).elim
          · exact Or.inl hkq
          · subst k; exact (hbq (g.edge_unique hu e_kb h_wq_u)).elim
          · subst k; exact (edge_ne e_kb rfl).elim
          · exact Or.inr hkc
        · rintro (rfl | rfl)
          · exact edge_mem_H hqb
          · exact edge_mem_H e_cb
      have hhb2 : G.h u b = 2 := by
        simp [Board.h, hHub, Finset.card_pair hcq.symm]
      have hv_in : v ∈ S7 := hT_eq ▸ hbv.2.1
      simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with hvx | hva | hvp | hvq | hvw | hvb | hvc
      · -- `v = x`: `h u x = 1`, nonreciprocal descent `b → x`!
        subst v
        have hHux : G.H u x = {b} := by
          ext k
          simp only [Finset.mem_singleton]
          constructor
          · intro hk
            have e_kx : G.edge u k x := ⟨(mem_H.mp hk).1, hxT, (mem_H.mp hk).2⟩
            have hk_in : k ∈ S7 := hT_eq ▸ e_kx.1
            simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hk_in
            rcases hk_in with hkx | hka | hkp | hkq | hkw | hkb | hkc
            · subst k; exact (edge_ne e_kx rfl).elim
            · subst k; exact (hqx (g.edge_unique hu e_aq e_kx)).elim
            · subst k; exact (hxa (g.edge_unique hu e_kx hpa_u)).elim
            · subst k; exact (hbx (g.edge_unique hu hqb e_kx)).elim
            · subst k; exact (hqx (g.edge_unique hu h_wq_u e_kx)).elim
            · exact hkb
            · subst k; exact (hbx (g.edge_unique hu e_cb e_kx)).elim
          · rintro rfl; exact edge_mem_H hbv
        have hhx1 : G.h u x = 1 := by simp [Board.h, hHux]
        have hno_xb : ¬ G.edge u x b := fun h =>
          (mem_missing.mp (g.B_subset_missing hu ha hxB_u)).2 ⟨b, h⟩
        exact hnoNR_u ⟨b, x, hbv, hno_xb, by omega, hhx1⟩
      · -- `v = a`: contradicts `H u a = {p}`
        subst v
        have hbHa : b ∈ G.H u a := edge_mem_H hbv
        rw [hHu_a, Finset.mem_singleton] at hbHa
        exact hbp hbHa
      · -- `v = p`: `h u p = 1`, nonreciprocal descent `b → p`!
        subst v
        have hHup : G.H u p = {b} := by
          ext k
          simp only [Finset.mem_singleton]
          constructor
          · intro hk
            have e_kp : G.edge u k p := ⟨(mem_H.mp hk).1, hpT, (mem_H.mp hk).2⟩
            have hk_in : k ∈ S7 := hT_eq ▸ e_kp.1
            simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hk_in
            rcases hk_in with hkx | hka | hkp | hkq | hkw | hkb | hkc
            · subst k; exact ((mem_missing.mp (g.B_subset_missing hu ha hxB_u)).2 ⟨p, e_kp⟩).elim
            · subst k; exact (hqp (g.edge_unique hu e_aq e_kp)).elim
            · subst k; exact (edge_ne e_kp rfl).elim
            · subst k; exact (hbp (g.edge_unique hu hqb e_kp)).elim
            · subst k; exact (hqp (g.edge_unique hu h_wq_u e_kp)).elim
            · exact hkb
            · subst k; exact (hbp (g.edge_unique hu e_cb e_kp)).elim
          · rintro rfl; exact edge_mem_H hbv
        have hhp1 : G.h u p = 1 := by simp [Board.h, hHup]
        have hno_pb : ¬ G.edge u p b := fun h => hba (g.edge_unique hu h hpa_u)
        exact hnoNR_u ⟨b, p, hbv, hno_pb, by omega, hhp1⟩
      · -- `v = q`: contradicts `H u q = {a, w}`
        subst v
        have hbHq : b ∈ G.H u q := edge_mem_H hbv
        rw [hHu_q, Finset.mem_insert, Finset.mem_singleton] at hbHq
        rcases hbHq with rfl | rfl <;> contradiction
      · -- `v = w`: contradicts `H u w ⊆ {q}`
        subst v
        exact hbq (hHu_w_sub b (edge_mem_H hbv))
      · -- `v = b`
        subst v
        exact edge_ne hbv rfl
      · -- `v = c`: `b ↔ c` makes `IsShortPair G.K b c`, contradicting `z ∈ {b, c}` unpaired!
        subst v
        have hsp_bc : IsShortPair G.K b c := g.reciprocal_short hbv e_cb
        rcases hz_bc with hzb | hzc
        · exact g.unpaired c hcT (hzb ▸ hsp_bc)
        · exact g.unpaired b hbT (hzc ▸ Steps.isShortPair_symm hsp_bc)
    · -- `q` is missing at `u`: forces `du = x`, `B u x = {q}`, `z → x`, `IsEligible G.K x G.z`, contradicts `p`!
      have hqm : q ∈ G.missing u := mem_missing.mpr ⟨hqT, hq_out⟩
      have hq_not_Ba : q ∉ G.B u a := by rw [hBa_u]; simp [hqx]
      obtain ⟨du, hdu, hqBdu⟩ := hcom_u.2.2.1 q hqm hq_not_Ba
      have hmdu : 0 < G.m u du := Finset.card_pos.mpr ⟨q, hqBdu⟩
      have hdum : du ∈ G.missing u :=
        mem_missing.mpr ⟨hdu.1, fun ⟨v, hv⟩ => hnoDH_u ⟨du, v, hdu, hmdu, hv⟩⟩
      have hdu_in : du ∈ G.B u a := by
        by_contra hdn
        obtain ⟨d', hd', hdd'⟩ := hcom_u.2.2.1 du hdum hdn
        have heq := g.distinguished_unique hu hdu hd'
        subst d'; exact G.self_notMem_B u du hdd'
      rw [hBa_u, Finset.mem_singleton] at hdu_in
      subst du
      have hmx1 : G.m u x = 1 := by
        have hsum3 := three_terms_le G.T (G.h u) ha hqT hxT hqa.symm hxa.symm hqx
        have hsumr := g.sum_h_add_r hu
        have hsmall := g.small
        have hhx_ge := hcom_u.2.2.2.1 x hdu
        have hrm : G.m u a + G.m u x ≤ G.r u := by
          have hdisj := g.B_disjoint hu ha hxT hxa.symm
          have hsub := Finset.union_subset (g.B_subset_missing hu ha) (g.B_subset_missing hu hxT)
          have hc' := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at hc'
          exact hc'
        have hma1 : G.m u a = 1 := by simp [Board.m, hBa_u]
        omega
      have hBux : G.B u x = {q} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro k hk; simp only [Finset.mem_singleton] at hk; subst k; exact hqBdu
        · simp [Board.m] at hmx1 ⊢; omega
      have hzq : G.z ≠ q := fun h => g.unpaired w hwT (h ▸ Steps.isShortPair_symm hsp_wq)
      have hzH_u : G.z ∈ G.H u x := by
        by_contra hnh
        have hzB : G.z ∈ G.B u x := mem_B.mpr ⟨hdu.2, hnh⟩
        rw [hBux, Finset.mem_singleton] at hzB
        exact hzq hzB
      have hel_x : IsEligible G.K x G.z :=
        hcom_u.2.2.2.2 x hdu ⟨g.mem_z, hxT, (mem_H.mp hzH_u).2⟩ hmx1
      have hxp_eq := Steps.eligible_unique g.body g.boundary g.noTriple hxT hpT g.mem_z hel_x hel_d
      exact hpx hxp_eq.symm

theorem Good.mixed_halfPlan [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (hc : G.common t a)
    (hm : G.mixed t a) (hr : G.M₂a t a = 3) :
    ∃ i j, G.halfPlan t i j := by
  rcases mixed_outgoing g ht hc hm hr with he | ⟨d, hd, hmd, he⟩
  · exact halfPlan_of_first hc (Or.inl hm) hm.1.ge he
  · exact halfPlan_of_distinguished hc (Or.inl hm) hd hmd he

def deficit (G : Board E) (t a : E) : ℕ :=
  2 * G.m t a - G.M₂a t a

theorem Good.deficit_eq [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T) :
    G.M₂a t a + G.deficit t a = 2 * G.m t a := by
  unfold deficit
  have h := (g.receipt ht ha).le_m
  omega

theorem Good.sum_deficit [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) :
    G.M₂ t + (∑ a ∈ G.T, G.deficit t a) =
      2 * ∑ a ∈ G.T, G.m t a := by
  unfold M₂
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ ha => g.deficit_eq ht ha

theorem Good.M₂_le [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) : G.M₂ t ≤ 2 * G.r t := by
  have h₁ := g.sum_deficit ht
  have h₂ := g.sum_m_le ht
  omega

theorem Good.M₂_full [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (hf : G.r t = 0) :
    G.M₂ t = 0 := by
  have := g.M₂_le ht
  omega

theorem deficit_at_most {t a : E} (ha : a ∈ G.T) :
    G.deficit t a ≤ ∑ b ∈ G.T, G.deficit t b :=
  Finset.single_le_sum (f := G.deficit t) (fun _ _ => Nat.zero_le _) ha

theorem positive_deficit [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : ¬ G.distinguished t a) (hm : 0 < G.m t a) :
    1 ≤ G.deficit t a := by
  have h := (g.receipt ht ha).outside hd hm
  unfold deficit
  omega

theorem common_of_unique_deficit [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W)
    (hs : ∑ b ∈ G.T, G.m t b = G.r t)
    (ha : a ∈ G.T) (hd : ¬ G.distinguished t a)
    (hzero : ∀ b ∈ G.T, b ≠ a → G.deficit t b = 0) :
    G.common t a := by
  refine ⟨ha, hd, ?_, ?_, ?_⟩
  · intro k hk hka
    rw [← g.cover_missing ht hs] at hk
    obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk
    have hba : b ≠ a := by
      intro he
      subst b
      exact hka hkb
    refine ⟨b, ?_, hkb⟩
    by_contra hn
    have hm : 0 < G.m t b := Finset.card_pos.mpr ⟨k, hkb⟩
    have h₁ := positive_deficit g ht hb hn hm
    have h₂ := hzero b hb hba
    omega
  · intro d hd'
    have hda : d ≠ a := by
      intro he
      subst d
      exact hd hd'
    have hz := hzero d hd'.1 hda
    have he := g.deficit_eq ht hd'.1
    have hh := (g.receipt ht hd'.1).le_h
    omega
  · intro d hd' he hm
    have hda : d ≠ a := by
      intro h
      subst d
      exact hd hd'
    have hz := hzero d hd'.1 hda
    have h := g.deficit_eq ht hd'.1
    exact (g.receipt ht hd'.1).eligible hd' he hm (by omega)

theorem half_when_outside [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W)
    (hs : ∑ b ∈ G.T, G.m t b = G.r t)
    (hdef : ∑ b ∈ G.T, G.deficit t b ≤ 1)
    (ha : a ∈ G.T) (hd : ¬ G.distinguished t a)
    (hm : 0 < G.m t a) :
    1 ≤ G.P₂ t ∧ 1 ≤ ∑ b ∈ G.T, G.deficit t b := by
  have hpos := positive_deficit g ht ha hd hm
  have hle := deficit_at_most (G := G) (t := t) ha
  have hzero : ∀ b ∈ G.T, b ≠ a → G.deficit t b = 0 := by
    intro b hb hba
    have h := two_terms_le G.T (G.deficit t) hb ha hba
    omega
  have hc := common_of_unique_deficit g ht hs ha hd hzero
  have he := g.deficit_eq ht ha
  have hex := (g.receipt ht ha).exception hd hm (by omega)
  refine ⟨g.P₂_pos ht ?_, by omega⟩
  rcases hex with ⟨_, x, p, hchain, hnzp, _⟩ | ⟨hmix, hr⟩
  · exact g.chain_halfPlan ht hc hchain (fun h => hnzp h.2)
  · exact g.mixed_halfPlan ht hc hmix hr

theorem required_when_only_distinguished [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W)
    (hs : ∑ b ∈ G.T, G.m t b = G.r t)
    (hdef : ∑ b ∈ G.T, G.deficit t b ≤ 1)
    (hn : ¬ ∃ a ∈ G.T, ¬ G.distinguished t a ∧ 0 < G.m t a) :
    G.required t := by
  by_cases hf : G.r t = 0
  · exact Or.inl hf
  have hex : ∃ a ∈ G.T, 0 < G.m t a := by
    by_contra h
    have hz : ∑ a ∈ G.T, G.m t a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_contra hne
      exact h ⟨a, ha, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨a, ha, hm⟩ := hex
  have hd : G.distinguished t a := by
    by_contra h
    exact hn ⟨a, ha, h, hm⟩
  have he : ∑ b ∈ G.T, G.m t b = G.m t a := by
    apply Finset.sum_eq_single_of_mem a ha
    intro b hb hba
    by_contra hne
    have hdb : ¬ G.distinguished t b :=
      fun h => hba (g.distinguished_unique ht h hd)
    exact hn ⟨b, hb, hdb, Nat.pos_of_ne_zero hne⟩
  have h₁ := deficit_at_most (G := G) (t := t) ha
  have h₂ := g.deficit_eq ht ha
  have h₃ := (g.receipt ht ha).le_h
  exact Or.inr ⟨a, hd, by omega, by omega⟩

theorem Good.balance₂ [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) :
    G.M₂ t + 2 ≤ 2 * G.r t + G.P₂ t := by
  have hs := g.sum_deficit ht
  have hm := g.sum_m_le ht
  by_cases hlarge : G.M₂ t + 2 ≤ 2 * G.r t
  · omega
  have he : ∑ b ∈ G.T, G.m t b = G.r t := by omega
  have hdef : ∑ b ∈ G.T, G.deficit t b ≤ 1 := by omega
  by_cases hout : ∃ a ∈ G.T, ¬ G.distinguished t a ∧ 0 < G.m t a
  · obtain ⟨a, ha, hd, hm'⟩ := hout
    obtain ⟨hp, hd'⟩ := half_when_outside g ht he hdef ha hd hm'
    omega
  · have hr := required_when_only_distinguished g ht he hdef hout
    have hp := g.P₂_required ht hr
    omega

theorem Good.balance [FiniteDimensional ℝ E]
    (g : G.Good) (ht : t ∈ G.W) :
    G.M t - G.P t ≤ (G.r t : ℝ) - 1 := by
  have h : (G.M₂ t : ℝ) + 2 ≤ 2 * (G.r t : ℝ) + (G.P₂ t : ℝ) := by
    exact_mod_cast g.balance₂ ht
  unfold M P
  linarith

theorem transfer_sum_edge (G : Board E) (g : G.Good)
    (F : Finset E) (hW : G.W = (F : Set E)) (a b : E) :
    (∑ t ∈ F, G.weight₂ t a b) =
      ∑ s ∈ F, if G.edge s b a then G.weight₂ (s + a - b) a b else 0 := by
  have he :
      (∑ t ∈ F, G.weight₂ t a b) =
        ∑ t ∈ F.filter (fun t => G.edge t a b), G.weight₂ t a b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : G.edge t a b
    · simp [h]
    · have ht' : t ∈ G.W := by rw [hW]; exact ht
      simp [h, g.weight₂_zero ht' h]
  rw [he, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t + b - a) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    have ht' : t ∈ G.W := by rw [hW]; exact ht
    have hs := edge_target he
    rw [hW] at hs
    exact Finset.mem_filter.mpr ⟨hs, edge_reverse ht' he⟩
  · intro t₁ _ t₂ _ h
    exact add_right_cancel (sub_left_injective h)
  · intro s hs
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
    have hs' : s ∈ G.W := by rw [hW]; exact hs
    have ht := edge_target he
    rw [hW] at ht
    exact ⟨s + a - b, Finset.mem_filter.mpr ⟨ht, edge_reverse hs' he⟩, by abel⟩
  · intro t ht
    have h : t + b - a + a - b = t := by abel
    rw [h]

theorem Good.conservation₂ (g : G.Good) (F : Finset E)
    (hW : G.W = (F : Set E)) :
    ∑ t ∈ F, G.P₂ t = ∑ s ∈ F, G.M₂ s := by
  unfold P₂ M₂ M₂a
  rw [Finset.sum_comm, Finset.sum_comm (s := F) (t := G.T)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm, Finset.sum_comm (s := F) (t := G.T)]
  exact Finset.sum_congr rfl fun b _ => transfer_sum_edge G g F hW a b

theorem Good.conservation (g : G.Good) (F : Finset E)
    (hW : G.W = (F : Set E)) :
    ∑ t ∈ F, G.P t = ∑ s ∈ F, G.M s := by
  unfold P M
  rw [← Finset.sum_div, ← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum,
    g.conservation₂ F hW]

theorem Good.finite_missing [FiniteDimensional ℝ E]
    (g : G.Good) (F : Finset E) (hW : G.W = (F : Set E)) :
    F.card ≤ ∑ t ∈ F, G.r t := by
  have h :
      (∑ t ∈ F, (G.M₂ t + 2)) ≤
        ∑ t ∈ F, (2 * G.r t + G.P₂ t) := by
    apply Finset.sum_le_sum
    intro t ht
    apply g.balance₂
    rw [hW]
    exact ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, g.conservation₂ F hW] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

end Board

private theorem short_symm {K : Set E} {x y : E}
    (h : IsShortPair K x y) : IsShortPair K y x := by
  obtain ⟨hne, h⟩ := h
  obtain ⟨a, ha, b, hb, he⟩ := Set.mem_sub.mp h
  refine ⟨hne.symm, Set.mem_sub.mpr ⟨b, hb, a, ha, ?_⟩⟩
  rw [← neg_sub a b, he, ← smul_neg, neg_sub]

private theorem exists_unpaired_aux {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E)) (T : Finset E) :
    T ⊆ S → Odd T.card → ∃ z ∈ T, ∀ a ∈ T, ¬ IsShortPair K z a := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hTS hOdd
    by_cases hex : ∃ x ∈ T, ∃ y ∈ T, IsShortPair K x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hex
      let U := (T.erase x).erase y
      have hy' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.1.symm, hy⟩
      have hsub : U ⊆ T := by
        intro a ha
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
      have hlt : U ⊂ T := by
        refine ⟨hsub, ?_⟩
        intro h
        have hxu := h hx
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxu)).1 rfl
      have hcard : U.card = T.card - 1 - 1 := by
        unfold U
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
      have htwo := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy.1⟩
      have hOddU : Odd U.card := by
        obtain ⟨k, hk⟩ := hOdd
        exact ⟨k - 1, by omega⟩
      obtain ⟨z, hz, hfree⟩ := ih U hlt (Finset.Subset.trans hsub hTS) hOddU
      obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz'
      refine ⟨z, hzT, ?_⟩
      intro a ha hza
      by_cases hax : a = x
      · subst a
        have he := short_pairs_disjoint hK hS hNoT
          (hTS hx) (hTS hzT) (hTS hy) (short_symm hza) hxy
        exact hzy he
      by_cases hay : a = y
      · subst a
        have he := short_pairs_disjoint hK hS hNoT
          (hTS hy) (hTS hzT) (hTS hx) (short_symm hza) (short_symm hxy)
        exact hzx he
      exact hfree a (Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, ha⟩⟩) hza
    · have hp : 0 < T.card := by
        obtain ⟨k, hk⟩ := hOdd
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hp
      exact ⟨z, hz, fun a ha h => hex ⟨z, hz, a, ha, h⟩⟩

theorem exists_unpaired {K : Set E} (hK : IsConvexBody K)
    {S T : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    (hOdd : Odd T.card) :
    ∃ z ∈ T, ∀ a ∈ T, ¬ IsShortPair K z a :=
  exists_unpaired_aux hK hS hNoT T hTS hOdd

theorem exists_good_board {K : Set E} (hK : IsConvexBody K)
    {S T : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7)
    {W : Set E} (hW : W ⊆ interior K) :
    ∃ z, (Board.mk K W T z).Good := by
  obtain ⟨z, hz, hfree⟩ := exists_unpaired hK hS hNoT hTS hOdd
  refine ⟨z, hK, hW, ?_, ?_, hLe7, hz, hfree⟩
  · exact fun _ hx => hS (hTS hx)
  · intro u x hx y hy w hw
    exact hNoT u x (hTS hx) y (hTS hy) w (hTS hw)

private theorem finite_pair_count (F : Finset E) (i j : E) (hne : j ≠ i) :
    ((F.image (· + i)) ∩ (F.image (· + j))).card =
      ∑ t ∈ F, if hasArrow (F : Set E) t j i then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  let U := F.filter fun t => hasArrow (F : Set E) t j i
  have he : (F.image (· + i)) ∩ (F.image (· + j)) = U.image (· + i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hj
      have hmem : t + i - j ∈ (F : Set E) := by
        rw [← he, add_sub_cancel_right]
        exact hs
      exact Finset.mem_image.mpr ⟨t,
        Finset.mem_filter.mpr ⟨ht, hne, hmem⟩, rfl⟩
    · intro hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ht, _, hs⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨t, ht, rfl⟩,
          Finset.mem_image.mpr ⟨t + i - j, hs, sub_add_cancel _ _⟩⟩
  rw [he, Finset.card_image_of_injective _ (add_left_injective i)]

private theorem finite_arrow_sum (F T : Finset E) (i : E) (hi : i ∈ T) :
    (∑ j ∈ T.erase i, ((F.image (· + i)) ∩ (F.image (· + j))).card) =
      ∑ t ∈ F, (T.filter fun j => hasArrow (F : Set E) t j i).card := by
  calc
    _ = ∑ j ∈ T.erase i, ∑ t ∈ F,
          if hasArrow (F : Set E) t j i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact finite_pair_count F i j (Finset.mem_erase.mp hj).1
    _ = ∑ t ∈ F, ∑ j ∈ T.erase i,
          if hasArrow (F : Set E) t j i then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      have he :
          (T.erase i).filter (fun j => hasArrow (F : Set E) t j i) =
            T.filter (fun j => hasArrow (F : Set E) t j i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩
      rw [← Finset.sum_filter, he]
      simp

theorem finite_count_identity (G : Board E) (g : G.Good)
    (F : Finset E) (hW : G.W = (F : Set E)) :
    (∑ i ∈ G.T, ∑ j ∈ G.T.erase i,
      ((F.image (· + i)) ∩ (F.image (· + j))).card) +
      (∑ t ∈ F, G.r t) = G.T.card * F.card := by
  have he :
      (∑ i ∈ G.T, ∑ j ∈ G.T.erase i,
        ((F.image (· + i)) ∩ (F.image (· + j))).card) =
        ∑ t ∈ F, ∑ i ∈ G.T, G.h t i := by
    rw [Finset.sum_comm (s := F) (t := G.T)]
    apply Finset.sum_congr rfl
    intro i hi
    simpa [Board.h, Board.H, hW] using finite_arrow_sum F G.T i hi
  rw [he, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _t ∈ F, G.T.card := by
      apply Finset.sum_congr rfl
      intro t ht
      apply g.sum_h_add_r
      rw [hW]
      exact ht
    _ = _ := by simp [Nat.mul_comm]

theorem finite_odd_bound_le_seven {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {S T : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7)
    {F : Finset E} (hF : (F : Set E) ⊆ interior K) :
    (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i,
        (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ) ≤
      (((T.card : ℝ) - 1) / 2) * (F.card : ℝ) := by
  obtain ⟨z, hg⟩ := exists_good_board hK hS hNoT hTS hOdd hLe7 hF
  let G : Board E := ⟨K, (F : Set E), T, z⟩
  have g : G.Good := hg
  have hcount := finite_count_identity G g F rfl
  have hmiss := g.finite_missing F rfl
  have hn :
      (∑ i ∈ T, ∑ j ∈ T.erase i,
        ((F.image (· + i)) ∩ (F.image (· + j))).card) + F.card ≤
          T.card * F.card := by
    change (∑ i ∈ T, ∑ j ∈ T.erase i,
      ((F.image (· + i)) ∩ (F.image (· + j))).card) +
        (∑ t ∈ F, G.r t) = T.card * F.card at hcount
    omega
  have hr :
      (∑ i ∈ T, ∑ j ∈ T.erase i,
        (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ)) +
          (F.card : ℝ) ≤ (T.card : ℝ) * (F.card : ℝ) := by
    exact_mod_cast hn
  linarith

section MeasurePass

variable {d : ℕ}

private def shiftBox {ι : Type*} [Fintype ι]
    (v : ι → E) (n : ℕ) : Finset E :=
  (Finset.univ : Finset (ι → Fin (n + 1))).image
    (fun f => ∑ i, (f i).val • v i)

private theorem shiftBox_nonempty {ι : Type*} [Fintype ι]
    (v : ι → E) (n : ℕ) : (shiftBox v n).Nonempty := by
  let f : ι → Fin (n + 1) := fun _ => 0
  exact ⟨_, Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩

private theorem shiftBox_card {ι : Type*} [Fintype ι]
    (v : ι → E) (n : ℕ) :
    (shiftBox v n).card ≤ (n + 1) ^ Fintype.card ι := by
  unfold shiftBox
  apply Finset.card_image_le.trans
  simp [Fintype.card_fun]

private theorem shiftBox_mono {ι : Type*} [Fintype ι]
    (v : ι → E) (n : ℕ) : shiftBox v n ⊆ shiftBox v (n + 1) := by
  intro x hx
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  let g : ι → Fin (n + 1 + 1) := fun i => (f i).castSucc
  refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
  simp [g]

private theorem shiftBox_step {ι : Type*} [Fintype ι]
    (v : ι → E) (n : ℕ) (i : ι) (x : E) (hx : x ∈ shiftBox v n) :
    x + v i ∈ shiftBox v (n + 1) := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  let g : ι → Fin (n + 1 + 1) := fun j =>
    ⟨(f j).val + if j = i then 1 else 0, by
      have h := (f j).isLt
      split <;> omega⟩
  refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
  dsimp [g]
  simp only [add_smul, Finset.sum_add_distrib]
  simp

private theorem polynomial_growth_step (f : ℕ → ℕ) (k : ℕ)
    (hp : ∀ n, 0 < f n) (hb : ∀ n, f n ≤ (n + 1) ^ k)
    (C : ℝ) (hC : 1 < C) :
    ∃ n, (f (n + 1) : ℝ) ≤ C * (f n : ℝ) := by
  by_contra hn
  push_neg at hn
  have hC0 : 0 < C := by linarith
  have hpow : ∀ n : ℕ, C ^ n ≤ (f n : ℝ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast hp 0
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hC0.le).trans (hn n).le
  have hlim :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / C ^ n)
        Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k hC
  have he := hlim.eventually (gt_mem_nhds (inv_pos.mpr hC0))
  obtain ⟨n, hn0, hn'⟩ :=
    ((Filter.eventually_ge_atTop 1).and he).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h₁ := hpow m
  have h₂ : (f m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast hb m
  have h₃ : ((m + 1 : ℕ) : ℝ) ^ k < C ^ m := by
    change ((m + 1 : ℕ) : ℝ) ^ k / C ^ (m + 1) < C⁻¹ at hn'
    rw [div_lt_iff₀ (pow_pos hC0 _), pow_succ'] at hn'
    simpa [← mul_assoc, hC0.ne'] using hn'
  linarith

private theorem finite_shift_sets (T : Finset E) (C : ℝ) (hC : 1 < C) :
    ∃ F G : Finset E, F.Nonempty ∧ F ⊆ G ∧
      (∀ x ∈ F, ∀ i ∈ T, ∀ j ∈ T, x + i - j ∈ G) ∧
      (G.card : ℝ) ≤ C * (F.card : ℝ) := by
  let I := ↥T × ↥T
  let v : I → E := fun p => p.1.val - p.2.val
  obtain ⟨n, hn⟩ := polynomial_growth_step
    (fun n => (shiftBox v n).card) (Fintype.card I)
    (fun n => Finset.card_pos.mpr (shiftBox_nonempty v n))
    (shiftBox_card v) C hC
  refine ⟨shiftBox v n, shiftBox v (n + 1), shiftBox_nonempty v n,
    shiftBox_mono v n, ?_, hn⟩
  intro x hx i hi j hj
  have h := shiftBox_step v n (⟨i, hi⟩, ⟨j, hj⟩) x hx
  change x + (i - j) ∈ shiftBox v (n + 1) at h
  rwa [← add_sub_assoc] at h

private theorem finite_count_lower (F G T X : Finset E) (K : Set E) (t : E)
    (hFG : F ⊆ G)
    (hshift : ∀ x ∈ F, ∀ i ∈ T, ∀ j ∈ T, x + i - j ∈ G)
    (hX : ∀ x ∈ G, t + x ∈ K → x ∈ X)
    {i j : E} (hi : i ∈ T) (hj : j ∈ T) :
    (∑ x ∈ F, if t + (x + i) ∈ ((K + {i}) ∩ (K + {j})) then
      (1 : ℝ) else 0) ≤
      (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ) := by
  let A := F.filter fun x => t + (x + i) ∈ ((K + {i}) ∩ (K + {j}))
  have hs : A.image (· + i) ⊆ (X.image (· + i)) ∩ (X.image (· + j)) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hxF, hxi, hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, hu, i', hi', hui⟩ := Set.mem_add.mp hxi
    obtain ⟨v, hv, j', hj', hvj⟩ := Set.mem_add.mp hxj
    have hi'' : i' = i := hi'
    have hj'' : j' = j := hj'
    subst i'
    subst j'
    have he₁ : t + x = u := by
      apply add_right_cancel (b := i)
      rw [hui, add_assoc]
    have he₂ : t + (x + i - j) = v := by
      calc
        _ = t + (x + i) - j := by abel
        _ = v := by rw [← hvj, add_sub_cancel_right]
    have hxX := hX x (hFG hxF) (he₁.symm ▸ hu)
    have hyX := hX (x + i - j) (hshift x hxF i hi j hj) (he₂.symm ▸ hv)
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hxX, rfl⟩,
        Finset.mem_image.mpr ⟨x + i - j, hyX, sub_add_cancel _ _⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (add_left_injective i)] at hc
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

private theorem translate_compact {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    (i : Fin d → ℝ) : IsCompact (K + {i}) := by
  have he : K + {i} = (fun x => x + i) '' K := by
    ext y
    constructor
    · intro h
      obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_add.mp h
      have : z = i := hz
      subst z
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_add.mpr ⟨x, hx, i, rfl, rfl⟩
  rw [he]
  exact hK.isCompact.image (continuous_id.add continuous_const)

private theorem integral_shift_indicator {A : Set (Fin d → ℝ)}
    (hA : IsCompact A) (x : Fin d → ℝ) :
    Integrable (fun t => if t + x ∈ A then (1 : ℝ) else 0) volume ∧
    (∫ t, if t + x ∈ A then (1 : ℝ) else 0) = (volume A).toReal := by
  let U := (fun t => t + x) ⁻¹' A
  have hm : MeasurableSet U :=
    hA.measurableSet.preimage (continuous_id.add continuous_const).measurable
  have hv : volume U = volume A :=
    (measurePreserving_add_right volume x).measure_preimage
      hA.measurableSet.nullMeasurableSet
  have hf : volume U < ⊤ := by
    rw [hv]
    exact hA.measure_lt_top
  have he :
      (fun t => if t + x ∈ A then (1 : ℝ) else 0) =
        U.indicator (fun _ => (1 : ℝ)) := by
    ext t
    simp [Set.indicator, U]
  rw [he]
  constructor
  · exact (integrable_indicator_iff hm).mpr
      (integrableOn_const hf.ne)
  · rw [MeasureTheory.integral_indicator hm, setIntegral_const]
    simp [Measure.real, hv]

private theorem integral_finite_sum {α : Type*} (I : Finset α)
    (f : α → (Fin d → ℝ) → ℝ) (v : α → ℝ)
    (h : ∀ i ∈ I, Integrable (f i) volume ∧ (∫ t, f i t) = v i) :
    Integrable (fun t => ∑ i ∈ I, f i t) volume ∧
      (∫ t, ∑ i ∈ I, f i t) = ∑ i ∈ I, v i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]⟩

private theorem ae_avoid_frontier {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    (G : Finset (Fin d → ℝ)) :
    ∀ᵐ t ∂volume, ∀ x ∈ G, t + x ∈ K → t + x ∈ interior K := by
  have h : ∀ᵐ t ∂volume, ∀ x : ↥G, t + x.val ∉ frontier K := by
    rw [ae_all_iff]
    intro x
    rw [ae_iff]
    have hm : MeasurableSet (frontier K) := isClosed_frontier.measurableSet
    have hv := (measurePreserving_add_right volume x.val).measure_preimage
      hm.nullMeasurableSet
    simpa only [not_not, Set.preimage, hK.volume_frontier_zero] using hv
  filter_upwards [h] with t ht
  intro x hx hKx
  have hn := ht ⟨x, hx⟩
  rw [hK.frontier_eq_sdiff] at hn
  by_contra hni
  exact hn ⟨hKx, hni⟩

private theorem finite_translated_inequality
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7)
    (F G : Finset (Fin d → ℝ)) (hFG : F ⊆ G)
    (hshift : ∀ x ∈ F, ∀ i ∈ T, ∀ j ∈ T, x + i - j ∈ G) :
    ∀ᵐ t ∂volume,
      (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ x ∈ F,
        if t + (x + i) ∈ ((K + {i}) ∩ (K + {j})) then (1 : ℝ) else 0) ≤
        (((T.card : ℝ) - 1) / 2) *
          ∑ x ∈ G, if t + x ∈ K then (1 : ℝ) else 0 := by
  filter_upwards [ae_avoid_frontier hK G] with t ht
  let X := G.filter fun x => t + x ∈ K
  let Y := X.image (fun x => t + x)
  have hY : (Y : Set (Fin d → ℝ)) ⊆ interior K := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxG, hxK⟩ := Finset.mem_filter.mp hx
    exact ht x hxG hxK
  have hcard : Y.card = X.card :=
    Finset.card_image_of_injective _ (add_right_injective t)
  have hpair (i j : Fin d → ℝ) :
      ((Y.image (· + i)) ∩ (Y.image (· + j))).card =
        ((X.image (· + i)) ∩ (X.image (· + j))).card := by
    have he (i : Fin d → ℝ) :
        Y.image (· + i) = (X.image (· + i)).image (fun x => t + x) := by
      unfold Y
      simp only [Finset.image_image, Function.comp_def, add_assoc]
    have hinter : ((X.image (· + i)).image (fun x => t + x)) ∩
        ((X.image (· + j)).image (fun x => t + x)) =
        ((X.image (· + i)) ∩ (X.image (· + j))).image (fun x => t + x) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        have hab : b = a := add_right_injective t hba
        subst b
        exact ⟨a, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    rw [he, he, hinter, Finset.card_image_of_injective _ (add_right_injective t)]
  have hbound := finite_odd_bound_le_seven hK hS hNoT hTS hOdd hLe7 hY
  rw [hcard] at hbound
  have hbound' :
      (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i,
        (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ) ≤
        (((T.card : ℝ) - 1) / 2) * (X.card : ℝ) := by
    have heq_sum :
        (∑ i ∈ T, ∑ j ∈ T.erase i, (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)) =
        ∑ i ∈ T, ∑ j ∈ T.erase i, (((Y.image (· + i)) ∩ (Y.image (· + j))).card : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact_mod_cast (hpair i j).symm
    calc
      (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i,
          (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)
        = (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i,
            (((Y.image (· + i)) ∩ (Y.image (· + j))).card : ℝ) := by rw [heq_sum]
      _ ≤ (((T.card : ℝ) - 1) / 2) * (X.card : ℝ) := by
        convert hbound using 2
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr (by ext w; simp); intro j _
        congr 1; congr 1; ext w; simp
  have hx : ∀ x ∈ G, t + x ∈ K → x ∈ X :=
    fun x hx hk => Finset.mem_filter.mpr ⟨hx, hk⟩
  have hsum :
      (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ x ∈ F,
        if t + (x + i) ∈ ((K + {i}) ∩ (K + {j})) then (1 : ℝ) else 0) ≤
      ∑ i ∈ T, ∑ j ∈ T.erase i,
        (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    convert finite_count_lower F G T X K t hFG hshift hx hi
      (Finset.mem_of_mem_erase hj) using 2
    congr 1; ext w; simp
  have he :
      (∑ x ∈ G, if t + x ∈ K then (1 : ℝ) else 0) = (X.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [X]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hbound'

private theorem averaged_inequality
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7)
    (F G : Finset (Fin d → ℝ)) (hFG : F ⊆ G)
    (hshift : ∀ x ∈ F, ∀ i ∈ T, ∀ j ∈ T, x + i - j ∈ G) :
    (F.card : ℝ) * pairOverlapSum K T ≤
      (((T.card : ℝ) - 1) / 2) * (G.card : ℝ) := by
  let A := fun i j : Fin d → ℝ => (K + {i}) ∩ (K + {j})
  let f := fun i j x t : Fin d → ℝ =>
    if t + (x + i) ∈ A i j then (1 : ℝ) else 0
  let v := fun i j : Fin d → ℝ => (volume (A i j)).toReal
  have hp (i j : Fin d → ℝ) :
      Integrable (fun t => ∑ x ∈ F, f i j x t) volume ∧
      (∫ t, ∑ x ∈ F, f i j x t) = (F.card : ℝ) * v i j := by
    have hc : IsCompact (A i j) :=
      (translate_compact hK i).inter (translate_compact hK j)
    have h := integral_finite_sum F (f i j) (fun _ => v i j)
      (fun x _ => by dsimp only [f, v]; convert integral_shift_indicator hc (x + i))
    simpa using h
  have hq (i : Fin d → ℝ) :
      Integrable (fun t => ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) volume ∧
      (∫ t, ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) =
        ∑ j ∈ T.erase i, (F.card : ℝ) * v i j :=
    integral_finite_sum (T.erase i) (fun j t => ∑ x ∈ F, f i j x t)
      (fun j => (F.card : ℝ) * v i j) (fun j _ => hp i j)
  have hleft := integral_finite_sum T
    (fun i t => ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t)
    (fun i => ∑ j ∈ T.erase i, (F.card : ℝ) * v i j) (fun i _ => hq i)
  have hright := integral_finite_sum G
    (fun x t => if t + x ∈ K then (1 : ℝ) else 0)
    (fun _ => (volume K).toReal)
    (fun x _ => integral_shift_indicator hK.isCompact x)
  have hpoint := finite_translated_inequality hK hS hNoT hTS hOdd hLe7
    F G hFG hshift
  have hint := integral_mono_ae
    (hleft.1.const_mul (1 / 2 : ℝ))
    (hright.1.const_mul (((T.card : ℝ) - 1) / 2)) hpoint
  rw [integral_const_mul, integral_const_mul, hleft.2, hright.2] at hint
  simp only [Finset.sum_const, nsmul_eq_mul] at hint
  simp_rw [← Finset.mul_sum] at hint
  have hv := hK.volume_toReal_pos
  have hsum :
      pairOverlapSum K T =
        (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i, v i j) /
          (volume K).toReal := by
    unfold pairOverlapSum pairOverlap
    simp only [v, A, ← Finset.sum_div, mul_div_assoc]
  rw [hsum, ← mul_div_assoc, div_le_iff₀ hv]
  linarith

theorem theorem_1_2_part1_weak {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have hpos : 1 ≤ T.card := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  have hpos' : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hpos
  let B := ((T.card : ℝ) - 1) / 2
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have happrox : ∀ C : ℝ, 1 < C → pairOverlapSum K T ≤ B * C := by
    intro C hC
    obtain ⟨F, G, hF, hFG, hshift, hcard⟩ := finite_shift_sets T C hC
    have h := averaged_inequality hK hS hNoT hTS hOdd hLe7 F G hFG hshift
    have hFpos : (0 : ℝ) < F.card := by
      exact_mod_cast Finset.card_pos.mpr hF
    apply le_of_mul_le_mul_left _ hFpos
    calc
      _ ≤ B * (G.card : ℝ) := h
      _ ≤ B * (C * (F.card : ℝ)) := mul_le_mul_of_nonneg_left hcard hB
      _ = _ := by ring
  change pairOverlapSum K T ≤ B
  by_contra! hlt
  by_cases hzero : B = 0
  · have h := happrox 2 (by norm_num)
    rw [hzero, zero_mul] at h
    linarith
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hzero)
  let C := (pairOverlapSum K T + B) / (2 * B)
  have hC : 1 < C := by
    dsimp [C]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * B)]
    linarith
  have hh := happrox C hC
  have he : B * C = (pairOverlapSum K T + B) / 2 := by
    dsimp [C]
    field_simp
  rw [he] at hh
  linarith

end MeasurePass

end

end PairOverlaps.Seven
