-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Section 3 (Lemma 3.3): Edmonds' Matching Polytope Theorem

Self-contained proof of Lemma 3.3 (`\label{H-edmonds}`) via graph doubling, Krein–Milman
extreme points, and tight odd-cut contraction.
-/

open Finset Set
open scoped BigOperators Classical

@[expose] public section

namespace PairOverlaps.Edmonds

section MultigraphPerfectMatching

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- An edge `e` crosses `U : Finset V` if one endpoint is in `U` and the other is outside `U`. -/
private def crosses (ends : E → Sym2 V) (U : Finset V) (e : E) : Prop :=
  ∃ a ∈ U, ∃ b ∉ U, ends e = s(a, b)

/-- `M : Finset E` is a perfect matching if every vertex is incident to exactly one edge in `M`. -/
private def IsPerfMatching (ends : E → Sym2 V) (M : Finset E) : Prop :=
  ∀ v : V, (M.filter (fun e => v ∈ ends e)).card = 1

/-- The Edmonds perfect-matching polytope on a finite loopless multigraph `(V, E, ends)`. -/
private def InPM (ends : E → Sym2 V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧
  (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), x e = 1) ∧
  (∀ U : Finset V, Odd U.card →
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e)

/-- Indicator vector of an edge set `M : Finset E`. -/
private noncomputable def pmIndicator (M : Finset E) : E → ℝ :=
  fun e => if e ∈ M then 1 else 0

private lemma pmIndicator_injective : Function.Injective (pmIndicator (E := E)) := by
  intro M₁ M₂ h
  ext e
  have he := congr_fun h e
  unfold pmIndicator at he
  by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp [h1, h2] at he ⊢

/-- Set of indicator vectors of perfect matchings of `(V, E, ends)`. -/
private noncomputable def pmIndicators (ends : E → Sym2 V) : Set (E → ℝ) :=
  ((Finset.univ.filter (IsPerfMatching ends)).image pmIndicator : Set (E → ℝ))

private lemma exists_otherEnd {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    {e : E} {v : V} (hv : v ∈ ends e) :
    ∃! u : V, u ≠ v ∧ ends e = s(v, u) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : V, ends e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) (ends e)
  have hne : a ≠ b := fun h => hloop e (hab ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [hab, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · refine ⟨b, ⟨hne.symm, hab⟩, fun u ⟨huv, hu⟩ => ?_⟩
    rw [hab, Sym2.eq_iff] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl huv
  · refine ⟨a, ⟨hne, by rw [hab, Sym2.eq_swap]⟩, fun u ⟨huv, hu⟩ => ?_⟩
    rw [hab, Sym2.eq_swap, Sym2.eq_iff] at hu
    rcases hu with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl huv

private lemma crosses_compl (ends : E → Sym2 V) (U : Finset V) (e : E) :
    crosses ends (Finset.univ \ U) e ↔ crosses ends U e := by
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    have ha' : a ∉ U := (Finset.mem_sdiff.mp ha).2
    have hb' : b ∈ U := by
      by_contra h
      exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨b, hb', a, ha', by rw [heq, Sym2.eq_swap]⟩
  · rintro ⟨a, ha, b, hb, heq⟩
    exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, a,
      fun h => (Finset.mem_sdiff.mp h).2 ha, by rw [heq, Sym2.eq_swap]⟩

private lemma crosses_singleton {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    (v : V) (e : E) :
    crosses ends {v} e ↔ v ∈ ends e := by
  constructor
  · rintro ⟨a, ha, _, _, heq⟩
    rw [Finset.mem_singleton.mp ha] at heq
    rw [heq]; exact Sym2.mem_mk_left _ _
  · intro hv
    obtain ⟨u, ⟨huv, heq⟩, _⟩ := exists_otherEnd hloop hv
    exact ⟨v, Finset.mem_singleton_self v, u, by simp [huv], heq⟩

private lemma crosses_iff_one_mem {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    (U : Finset V) (e : E) :
    crosses ends U e ↔ (∃ v ∈ U, v ∈ ends e) ∧ (∃ w ∉ U, w ∈ ends e) := by
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    exact ⟨⟨a, ha, heq ▸ Sym2.mem_mk_left _ _⟩, ⟨b, hb, heq ▸ Sym2.mem_mk_right _ _⟩⟩
  · rintro ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    obtain ⟨u, ⟨_, heq⟩, _⟩ := exists_otherEnd hloop hae
    rw [heq, Sym2.mem_iff] at hbe
    rcases hbe with hba | hbu
    · exact absurd (hba ▸ ha) hb
    · exact ⟨a, ha, u, hbu ▸ hb, heq⟩

private lemma inPM_convex (ends : E → Sym2 V) : Convex ℝ {x : E → ℝ | InPM ends x} := by
  rintro x ⟨hx0, hxdeg, hxcut⟩ y ⟨hy0, hydeg, hycut⟩ a b ha hb hab
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx0 e)) (mul_nonneg hb (hy0 e)), fun v => ?_, fun U hU => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hxdeg v, hydeg v, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hxcut U hU) ha
    have h2 := mul_le_mul_of_nonneg_left (hycut U hU) hb
    linarith

private lemma inPM_isCompact {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag) :
    IsCompact {x : E → ℝ | InPM ends x} := by
  have hsub : {x : E → ℝ | InPM ends x} ⊆ Set.Icc (fun _ : E => (0 : ℝ)) (fun _ : E => (1 : ℝ)) := by
    intro x ⟨hx0, hxdeg, _⟩
    refine ⟨hx0, fun e => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : V, v ∈ ends e := Sym2.ind (fun a _ => ⟨a, Sym2.mem_mk_left _ _⟩) (ends e)
    calc x e ≤ ∑ f ∈ Finset.univ.filter (fun f => v ∈ ends f), x f :=
          Finset.single_le_sum (fun f _ => hx0 f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      _ = 1 := hxdeg v
  have hclosed : IsClosed {x : E → ℝ | InPM ends x} := by
    have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
      have : {x : E → ℝ | ∀ e, 0 ≤ x e} = ⋂ e : E, {x : E → ℝ | 0 ≤ x e} := by ext; simp
      rw [this]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    have hcont_sum : ∀ (A : Finset E), Continuous (fun x : E → ℝ => ∑ e ∈ A, x e) := fun A => by
      induction A using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a A ha ih =>
        have : (fun x : E → ℝ => ∑ e ∈ insert a A, x e) = fun x => x a + ∑ e ∈ A, x e := by
          ext x; exact Finset.sum_insert ha
        rw [this]
        exact (continuous_apply a).add ih
    have h2 : IsClosed {x : E → ℝ | ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), x e = 1} := by
      have : {x : E → ℝ | ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), x e = 1} =
          ⋂ v : V, {x : E → ℝ | ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), x e = 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_eq (hcont_sum _) continuous_const
    have h3 : IsClosed {x : E → ℝ | ∀ U : Finset V, Odd U.card →
        1 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e} := by
      have : {x : E → ℝ | ∀ U : Finset V, Odd U.card →
          1 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e} =
          ⋂ (U : Finset V) (_ : Odd U.card),
            {x : E → ℝ | 1 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e} := by ext; simp
      rw [this]
      exact isClosed_iInter fun U => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hcont_sum _)
    exact h1.inter (h2.inter h3)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma mem_convexHull_pmIndicators_elim {ends : E → Sym2 V} {x : E → ℝ}
    (hx : x ∈ convexHull ℝ (pmIndicators ends)) :
    ∃ (Ms : Finset (Finset E)) (p : Finset E → ℝ),
      (∀ M ∈ Ms, IsPerfMatching ends M ∧ 0 ≤ p M) ∧
      ∑ M ∈ Ms, p M = 1 ∧
      ∀ e : E, x e = ∑ M ∈ Ms, if e ∈ M then p M else 0 := by
  let Ms : Finset (Finset E) := Finset.univ.filter (IsPerfMatching ends)
  have hx' : x ∈ convexHull ℝ ((Ms.image pmIndicator : Finset (E → ℝ)) : Set (E → ℝ)) := hx
  rw [Finset.convexHull_eq] at hx'
  obtain ⟨w, hw0, hw1, hcm⟩ := hx'
  refine ⟨Ms, fun M => w (pmIndicator M), ?_, ?_, ?_⟩
  · intro M hM
    exact ⟨(Finset.mem_filter.mp hM).2, hw0 _ (Finset.mem_image_of_mem _ hM)⟩
  · rw [← Finset.sum_image (f := w) (g := pmIndicator) (fun a _ b _ h => pmIndicator_injective h)]
    exact hw1
  · intro e
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simp only [id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_image (fun a _ b _ h => pmIndicator_injective h)]
    refine Finset.sum_congr rfl fun M _ => ?_
    unfold pmIndicator
    split_ifs <;> ring

/-- Case B: An extreme point of `InPM` with no proper tight odd cut is a perfect matching indicator. -/
private lemma extreme_no_tight_cut_is_pm {ends : E → Sym2 V}
    (hloop : ∀ e, ¬ (ends e).IsDiag) (heven : Even (Fintype.card V))
    {x : E → ℝ} (hx_ext : x ∈ ({y : E → ℝ | InPM ends y}).extremePoints ℝ)
    (hno_tight : ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 3 ≤ (Finset.univ \ U).card →
      1 < ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e) :
    ∃ M : Finset E, IsPerfMatching ends M ∧ x = pmIndicator M := by
  have hx : InPM ends x := hx_ext.1
  rcases hx with ⟨hx0, hxdeg, hxcut⟩
  let F : Finset E := Finset.univ.filter (fun e => 0 < x e)
  -- Step B1: Incidence columns of `F` are linearly independent.
  have hlin_ind : ∀ c : E → ℝ, (∀ e, e ∉ F → c e = 0) →
      (∀ v : V, ∑ e ∈ F.filter (fun e => v ∈ ends e), c e = 0) → c = 0 := by
    intro c hc_supp hc_deg
    by_contra hc_ne
    -- Construct a small positive `ε` such that `x ± ε • c ∈ InPM`.
    have hdeg_all : ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), c e = 0 := by
      intro v
      have hsub : F.filter (fun e => v ∈ ends e) ⊆ Finset.univ.filter (fun e => v ∈ ends e) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      rw [← Finset.sum_subset hsub]
      · exact hc_deg v
      · intro e he hnot
        have hev : v ∈ ends e := (Finset.mem_filter.mp he).2
        have hnotF : e ∉ F := fun hF => hnot (Finset.mem_filter.mpr ⟨hF, hev⟩)
        exact hc_supp e hnotF
    let oddProper : Finset (Finset V) :=
      Finset.univ.filter (fun U : Finset V => Odd U.card ∧ 3 ≤ U.card ∧ 3 ≤ (Finset.univ \ U).card)
    let M₁ : Finset ℝ := F.image (fun e => x e / (|c e| + 1))
    let M₂ : Finset ℝ := oddProper.image (fun U =>
      ((∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e) - 1) /
        ((∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e|) + 1))
    let B : Finset ℝ := insert 1 (M₁ ∪ M₂)
    have hBne : B.Nonempty := Finset.insert_nonempty _ _
    let ε : ℝ := B.min' hBne
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr12
      · norm_num
      · rcases Finset.mem_union.mp hr12 with hr1 | hr2
        · obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hr1
          have hxe : 0 < x e := (Finset.mem_filter.mp heF).2
          positivity
        · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hr2
          obtain ⟨hUodd, hU3, hUc3⟩ := (Finset.mem_filter.mp hU).2
          have hgt := hno_tight U hUodd hU3 hUc3
          have hden : 0 < (∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e|) + 1 := by
            have : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
          exact div_pos (by linarith) hden
    have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → InPM ends (x + (sgn * ε) • c) := by
      intro sgn hsgn
      refine ⟨?_, ?_, ?_⟩
      · intro e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases heF : e ∈ F
        · have hle : ε ≤ x e / (|c e| + 1) :=
            Finset.min'_le B _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heF)))
          have hden : 0 < |c e| + 1 := by positivity
          have hmul : ε * (|c e| + 1) ≤ x e := (le_div_iff₀ hden).mp hle
          have habs : |sgn * ε * c e| ≤ ε * |c e| := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
          have h1 : -(ε * |c e|) ≤ sgn * ε * c e := neg_le_of_abs_le habs
          nlinarith
        · rw [hc_supp e heF, mul_zero, add_zero]
          exact hx0 e
      · intro v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          hxdeg v, hdeg_all v, mul_zero, add_zero]
      · intro U hUodd
        have hcomp_odd : Odd (Finset.univ \ U).card := by
          have hsum : U.card + (Finset.univ \ U).card = Fintype.card V := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            have : U.card ≤ Fintype.card V := Finset.card_le_univ U
            omega
          rcases heven with ⟨k, hk⟩
          rcases hUodd with ⟨m, hm⟩
          exact ⟨k - m - 1, by omega⟩
        by_cases hU1 : U.card = 1
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hU1
          have hfilt : Finset.univ.filter (fun e => crosses ends {v} e) =
              Finset.univ.filter (fun e => v ∈ ends e) := by
            ext e; simp [crosses_singleton hloop]
          rw [hfilt]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            hxdeg v, hdeg_all v, mul_zero, add_zero, le_refl]
        · by_cases hUc1 : (Finset.univ \ U).card = 1
          · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hUc1
            have hfilt : Finset.univ.filter (fun e => crosses ends U e) =
                Finset.univ.filter (fun e => v ∈ ends e) := by
              ext e; rw [Finset.mem_filter, Finset.mem_filter, ← crosses_compl, hv, crosses_singleton hloop]
            rw [hfilt]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
              hxdeg v, hdeg_all v, mul_zero, add_zero, le_refl]
          · have hU3 : 3 ≤ U.card := by rcases hUodd with ⟨m, hm⟩; omega
            have hUc3 : 3 ≤ (Finset.univ \ U).card := by rcases hcomp_odd with ⟨m, hm⟩; omega
            have hUmem : U ∈ oddProper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUodd, hU3, hUc3⟩
            have hle : ε ≤ ((∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e) - 1) /
                ((∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e|) + 1) :=
              Finset.min'_le B _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hUmem)))
            have hden : 0 < (∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e|) + 1 := by
              have : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith
            have hmul : ε * ((∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e|) + 1) ≤
                (∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e) - 1 := (le_div_iff₀ hden).mp hle
            have habs : |∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), c e| ≤
                ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e| :=
              Finset.abs_sum_le_sum_abs _ _
            have h1 : |sgn * ε * ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), c e| ≤
                ε * ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), |c e| := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
              exact mul_le_mul_of_nonneg_left habs hε_pos.le
            have h2 := neg_le_of_abs_le h1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            nlinarith
    have hplus : x + ((1 : ℝ) * ε) • c ∈ {y : E → ℝ | InPM ends y} := hmem_pm 1 (by norm_num)
    have hminus : x + ((-1 : ℝ) * ε) • c ∈ {y : E → ℝ | InPM ends y} := hmem_pm (-1) (by norm_num)
    have hseg : x ∈ openSegment ℝ (x + ((1 : ℝ) * ε) • c) (x + ((-1 : ℝ) * ε) • c) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext e; simp; ring
    have heq := hx_ext.2 hplus hminus hseg
    have hzero : ((1 : ℝ) * ε) • c = 0 := by
      have := congr_arg (fun y => y - x) heq
      simpa using this
    rcases smul_eq_zero.mp hzero with h1 | h2
    · linarith
    · exact hc_ne h2
  -- Step B2: Every vertex has degree ≥ 1 in `F`, and degree-1 vertices form isolated weight-1 edges.
  have hdeg_ge1 : ∀ v : V, 1 ≤ (F.filter (fun e => v ∈ ends e)).card := by
    intro v
    by_contra hlt
    have h0 : (F.filter (fun e => v ∈ ends e)).card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    have hsum0 : ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), x e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hv : v ∈ ends e := (Finset.mem_filter.mp he).2
      have hnotF : e ∉ F := fun hF => by
        have hmem : e ∈ F.filter (fun f => v ∈ ends f) := Finset.mem_filter.mpr ⟨hF, hv⟩
        rw [h0] at hmem; exact Finset.notMem_empty _ hmem
      have hle0 : x e ≤ 0 := not_lt.mp (fun hpos => hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
      exact le_antisymm hle0 (hx0 e)
    linarith [hxdeg v]
  let V₁ : Finset V := Finset.univ.filter (fun v => (F.filter (fun e => v ∈ ends e)).card = 1)
  have hdeg1_val : ∀ v ∈ V₁, ∀ e ∈ F, v ∈ ends e → x e = 1 := by
    intro v hv e heF hve
    have hc1 : (F.filter (fun f => v ∈ ends f)).card = 1 := (Finset.mem_filter.mp hv).2
    have hmem : e ∈ F.filter (fun f => v ∈ ends f) := Finset.mem_filter.mpr ⟨heF, hve⟩
    have hfilt_eq : F.filter (fun f => v ∈ ends f) = {e} := by
      obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hc1
      rw [he'] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
    have hsum_F : ∑ f ∈ F.filter (fun f => v ∈ ends f), x f = 1 := by
      rw [← hxdeg v]
      refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun f hf hnot => ?_
      have hfv : v ∈ ends f := (Finset.mem_filter.mp hf).2
      have hnotF : f ∉ F := fun hF => hnot (Finset.mem_filter.mpr ⟨hF, hfv⟩)
      exact le_antisymm (not_lt.mp fun hpos => hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) (hx0 f)
    rw [hfilt_eq, Finset.sum_singleton] at hsum_F
    exact hsum_F
  have hdeg1_closed : ∀ e ∈ F, ∀ u v : V, ends e = s(u, v) → u ∈ V₁ → v ∈ V₁ := by
    intro e heF u v heq hu
    have hxe : x e = 1 := hdeg1_val u hu e heF (heq ▸ Sym2.mem_mk_left _ _)
    have hve : v ∈ ends e := heq ▸ Sym2.mem_mk_right _ _
    have hfilt_v : F.filter (fun f => v ∈ ends f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hfF, hfv⟩
        by_contra hne
        have hpos_f : 0 < x f := (Finset.mem_filter.mp hfF).2
        have hsum_ge : x e + x f ≤ ∑ g ∈ Finset.univ.filter (fun g => v ∈ ends g), x g := by
          have hsub : ({e, f} : Finset E) ⊆ Finset.univ.filter (fun g => v ∈ ends g) := by
            intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩
            · rw [Finset.mem_singleton.mp hg']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
          calc x e + x f = ∑ g ∈ ({e, f} : Finset E), x g := (Finset.sum_pair (Ne.symm hne)).symm
            _ ≤ ∑ g ∈ Finset.univ.filter (fun g => v ∈ ends g), x g :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hx0 g
        linarith [hxdeg v]
      · rintro rfl; exact ⟨heF, hve⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt_v, Finset.card_singleton]⟩
  -- Step B3: Remaining vertices `V' = univ \ V₁` must be empty.
  let V' : Finset V := Finset.univ \ V₁
  let F' : Finset E := F.filter (fun e => ∀ v, v ∈ ends e → v ∈ V')
  have hF'_inc : ∀ v ∈ V', F'.filter (fun e => v ∈ ends e) = F.filter (fun e => v ∈ ends e) := by
    intro v hv
    ext e
    simp only [Finset.mem_filter, F']
    constructor
    · rintro ⟨⟨heF, _⟩, hve⟩; exact ⟨heF, hve⟩
    · rintro ⟨heF, hve⟩
      refine ⟨⟨heF, fun w hwe => ?_⟩, hve⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hw1 => ?_⟩
      obtain ⟨u, ⟨_, heq⟩, _⟩ := exists_otherEnd hloop hwe
      rw [heq, Sym2.mem_iff] at hve
      rcases hve with hvw | hvu
      · exact (Finset.mem_sdiff.mp hv).2 (hvw ▸ hw1)
      · exact (Finset.mem_sdiff.mp hv).2 (hvu ▸ hdeg1_closed e heF w u heq hw1)
  have hV'_empty : V' = ∅ := by
    by_contra hne
    have hV'ne : V'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    -- Every `v ∈ V'` has `deg_{F'}(v) ≥ 2`.
    have hdeg_ge2 : ∀ v ∈ V', 2 ≤ (F'.filter (fun e => v ∈ ends e)).card := by
      intro v hv
      rw [hF'_inc v hv]
      have h1 := hdeg_ge1 v
      have hne1 : (F.filter (fun e => v ∈ ends e)).card ≠ 1 := fun hc1 =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
      omega
    -- Linear independence of `F'` columns in `V' → ℝ` gives `F'.card ≤ V'.card`.
    let col : F' → (V' → ℝ) := fun e v => if v.1 ∈ ends e.1 then 1 else 0
    have hcol_li : LinearIndependent ℝ col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let c : E → ℝ := fun e => if h : e ∈ F' then g ⟨e, h⟩ else 0
      have hc_supp : ∀ e, e ∉ F → c e = 0 := fun e hnotF => by
        have hnotF' : e ∉ F' := fun h => hnotF (Finset.mem_filter.mp h).1
        simp [c, hnotF']
      have hc_deg : ∀ v : V, ∑ e ∈ F.filter (fun e => v ∈ ends e), c e = 0 := by
        intro v
        by_cases hv : v ∈ V'
        · have hgv := congr_fun hg ⟨v, hv⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col] at hgv
          rw [← hF'_inc v hv]
          have heq : ∑ e ∈ F'.filter (fun e => v ∈ ends e), c e =
              ∑ e : F', g e * if v ∈ ends e.1 then (1 : ℝ) else 0 := by
            rw [Finset.sum_filter, ← Finset.sum_attach F' (fun e => if v ∈ ends e then c e else 0)]
            change ∑ e : F', (if v ∈ ends e.1 then c e.1 else 0) =
              ∑ e : F', g e * if v ∈ ends e.1 then (1 : ℝ) else 0
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [c, e.2, ↓reduceDIte]
            split_ifs <;> ring
          rw [heq, hgv]
        · refine Finset.sum_eq_zero fun e he => ?_
          have hve : v ∈ ends e := (Finset.mem_filter.mp he).2
          have hnotF' : e ∉ F' := fun hF' => hv ((Finset.mem_filter.mp hF').2 v hve)
          simp [c, hnotF']
      have hc0 := hlin_ind c hc_supp hc_deg
      intro e
      have := congr_fun hc0 e.1
      simpa [c, e.2] using this
    have hcard_le : F'.card ≤ V'.card := by
      have h1 := hcol_li.fintype_card_le_finrank
      simp only [Module.finrank_pi, Fintype.card_coe] at h1
      exact h1
    -- Double counting gives `2 * V'.card ≤ ∑ deg_{F'}(v) = 2 * F'.card`, so `deg_{F'}(v) = 2` for all `v ∈ V'`.
    have hdouble : ∑ v ∈ V', (F'.filter (fun e => v ∈ ends e)).card = 2 * F'.card := by
      have h1 : ∀ v ∈ V', (F'.filter (fun e => v ∈ ends e)).card =
          ∑ e ∈ F', if v ∈ ends e then 1 else 0 := fun v _ => by
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ e ∈ F', (∑ v ∈ V', if v ∈ ends e then 1 else 0) = 2 := by
        intro e he
        obtain ⟨a, b, hab⟩ : ∃ a b : V, ends e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) (ends e)
        have hne_ab : a ≠ b := fun h => hloop e (hab ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have ha : a ∈ V' := (Finset.mem_filter.mp he).2 a (hab ▸ Sym2.mem_mk_left _ _)
        have hb : b ∈ V' := (Finset.mem_filter.mp he).2 b (hab ▸ Sym2.mem_mk_right _ _)
        rw [← Finset.card_filter]
        have hfilt : V'.filter (fun v => v ∈ ends e) = {a, b} := by
          ext v; simp [hab, Sym2.mem_iff]
          rintro (rfl | rfl) <;> assumption
        rw [hfilt, Finset.card_pair hne_ab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdeg_eq2 : ∀ v ∈ V', (F'.filter (fun e => v ∈ ends e)).card = 2 := by
      intro v hv
      by_contra hne2
      have hgt : 3 ≤ (F'.filter (fun e => v ∈ ends e)).card := by have := hdeg_ge2 v hv; omega
      have hsum_gt : 2 * V'.card < ∑ w ∈ V', (F'.filter (fun e => w ∈ ends e)).card := by
        have hsplit := Finset.add_sum_erase V' (fun w => (F'.filter (fun e => w ∈ ends e)).card) hv
        have hrest : ∑ w ∈ V'.erase v, 2 ≤ ∑ w ∈ V'.erase v, (F'.filter (fun e => w ∈ ends e)).card :=
          Finset.sum_le_sum fun w hw => hdeg_ge2 w (Finset.mem_of_mem_erase hw)
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv] at hrest
        have hVpos : 1 ≤ V'.card := Finset.card_pos.mpr hV'ne
        omega
      omega
    -- Step B4: Construct a simple cycle in the 2-regular multigraph `(V', F')` via the dart bijection.
    let Dart := {p : V' × F' // p.1.1 ∈ ends p.2.1}
    have hotherEdge : ∀ (v : V') (e : F'), v.1 ∈ ends e.1 →
        ∃! f : F', f ≠ e ∧ v.1 ∈ ends f.1 := by
      intro v e hve
      have hc2 := hdeg_eq2 v.1 v.2
      obtain ⟨a, b, hab, hfilt⟩ := Finset.card_eq_two.mp hc2
      have he_mem : e.1 ∈ F'.filter (fun f => v.1 ∈ ends f) := Finset.mem_filter.mpr ⟨e.2, hve⟩
      rw [hfilt] at he_mem
      have ha_mem : a ∈ F'.filter (fun f => v.1 ∈ ends f) := by rw [hfilt]; simp
      have hb_mem : b ∈ F'.filter (fun f => v.1 ∈ ends f) := by rw [hfilt]; simp
      rcases Finset.mem_insert.mp he_mem with hea | heb
      · refine ⟨⟨b, (Finset.mem_filter.mp hb_mem).1⟩,
          ⟨fun h => hab (hea.symm.trans (congr_arg Subtype.val h).symm), (Finset.mem_filter.mp hb_mem).2⟩, ?_⟩
        rintro ⟨f, hfF'⟩ ⟨hfne, hfv⟩
        have hf_mem : f ∈ F'.filter (fun g => v.1 ∈ ends g) := Finset.mem_filter.mpr ⟨hfF', hfv⟩
        rw [hfilt] at hf_mem
        rcases Finset.mem_insert.mp hf_mem with rfl | hfb
        · exact absurd (Subtype.ext hea.symm) hfne
        · exact Subtype.ext (Finset.mem_singleton.mp hfb)
      · have hbe : e.1 = b := Finset.mem_singleton.mp heb
        refine ⟨⟨a, (Finset.mem_filter.mp ha_mem).1⟩,
          ⟨fun h => hab ((congr_arg Subtype.val h).trans hbe), (Finset.mem_filter.mp ha_mem).2⟩, ?_⟩
        rintro ⟨f, hfF'⟩ ⟨hfne, hfv⟩
        have hf_mem : f ∈ F'.filter (fun g => v.1 ∈ ends g) := Finset.mem_filter.mpr ⟨hfF', hfv⟩
        rw [hfilt] at hf_mem
        rcases Finset.mem_insert.mp hf_mem with rfl | hfb
        · rfl
        · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hfb).trans hbe.symm)) hfne
    let nextDart (d : Dart) : Dart :=
      let v := d.1.1
      let e := d.1.2
      let u_ex := exists_otherEnd hloop d.2
      let u : V := u_ex.choose
      have hu_spec : u ≠ v.1 ∧ ends e.1 = s(v.1, u) := u_ex.choose_spec.1
      have huV' : u ∈ V' := (Finset.mem_filter.mp e.2).2 u (hu_spec.2 ▸ Sym2.mem_mk_right _ _)
      have hue : u ∈ ends e.1 := hu_spec.2 ▸ Sym2.mem_mk_right _ _
      let f_ex := hotherEdge ⟨u, huV'⟩ e hue
      ⟨(⟨u, huV'⟩, f_ex.choose), f_ex.choose_spec.1.2⟩
    have hnext_ends : ∀ d : Dart, ends d.1.2.1 = s(d.1.1.1, (nextDart d).1.1.1) := fun d =>
      (exists_otherEnd hloop d.2).choose_spec.1.2
    have hnext_ne_v : ∀ d : Dart, (nextDart d).1.1 ≠ d.1.1 := fun d h =>
      (exists_otherEnd hloop d.2).choose_spec.1.1 (congr_arg Subtype.val h)
    have hnext_ne_e : ∀ d : Dart, (nextDart d).1.2 ≠ d.1.2 := fun d => by
      let u_ex := exists_otherEnd hloop d.2
      let u : V := u_ex.choose
      have hu_spec : u ≠ d.1.1.1 ∧ ends d.1.2.1 = s(d.1.1.1, u) := u_ex.choose_spec.1
      have huV' : u ∈ V' := (Finset.mem_filter.mp d.1.2.2).2 u (hu_spec.2 ▸ Sym2.mem_mk_right _ _)
      have hue : u ∈ ends d.1.2.1 := hu_spec.2 ▸ Sym2.mem_mk_right _ _
      exact (hotherEdge ⟨u, huV'⟩ d.1.2 hue).choose_spec.1.1
    have hnext_inj : Function.Injective nextDart := by
      intro d₁ d₂ heq
      have hv_eq : (nextDart d₁).1.1 = (nextDart d₂).1.1 := congr_arg (fun d => d.1.1) heq
      have hf_eq : (nextDart d₁).1.2 = (nextDart d₂).1.2 := congr_arg (fun d => d.1.2) heq
      let w := (nextDart d₁).1.1
      let f := (nextDart d₁).1.2
      have hd1_inc : w.1 ∈ ends d₁.1.2.1 := (hnext_ends d₁) ▸ Sym2.mem_mk_right _ _
      have hd2_inc : w.1 ∈ ends d₂.1.2.1 := by
        have hw2 : w = (nextDart d₂).1.1 := hv_eq
        rw [hw2]
        exact (hnext_ends d₂) ▸ Sym2.mem_mk_right _ _
      have huniq_e := hotherEdge w f (nextDart d₁).2
      have he1 : d₁.1.2 = huniq_e.choose := huniq_e.choose_spec.2 d₁.1.2 ⟨(hnext_ne_e d₁).symm, hd1_inc⟩
      have he2 : d₂.1.2 = huniq_e.choose := huniq_e.choose_spec.2 d₂.1.2 ⟨(hf_eq ▸ hnext_ne_e d₂).symm, hd2_inc⟩
      have he_eq : d₁.1.2 = d₂.1.2 := he1.trans he2.symm
      have hv1_eq : ends d₁.1.2.1 = s(w.1, d₁.1.1.1) := by rw [hnext_ends d₁, Sym2.eq_swap]
      have hv2_eq : ends d₁.1.2.1 = s(w.1, d₂.1.1.1) := by rw [he_eq, hnext_ends d₂, ← hv_eq, Sym2.eq_swap]
      have hv_orig : d₁.1.1 = d₂.1.1 := by
        rw [hv1_eq, Sym2.eq_iff] at hv2_eq
        rcases hv2_eq with ⟨_, h⟩ | ⟨_, h⟩
        · exact Subtype.ext h
        · exact absurd (Subtype.ext h.symm) (hnext_ne_v d₁)
      exact Subtype.ext (Prod.ext hv_orig he_eq)
    -- Pick a starting dart `d₀` and take the minimal `k ≥ 1` with `(nextDart^[k] d₀).1.1 = d₀.1.1`.
    obtain ⟨v₀, hv₀⟩ := hV'ne
    have he₀_ex : (F'.filter (fun e => v₀ ∈ ends e)).Nonempty :=
      Finset.card_pos.mp (by rw [hdeg_eq2 v₀ hv₀]; omega)
    obtain ⟨e₀, he₀⟩ := he₀_ex
    let d₀ : Dart := ⟨(⟨v₀, hv₀⟩, ⟨e₀, (Finset.mem_filter.mp he₀).1⟩), (Finset.mem_filter.mp he₀).2⟩
    have hper : ∃ k ≥ 1, (nextDart^[k] d₀).1.1 = d₀.1.1 := by
      obtain ⟨a, b, hab, hiter⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => nextDart^[n] d₀)
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm hiter.symm (by omega)
      have hsub : nextDart^[b - a] d₀ = d₀ := by
        apply hnext_inj.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
        exact hiter.symm
      exact ⟨b - a, by omega, congr_arg (fun d => d.1.1) hsub⟩
    let k : ℕ := Nat.find hper
    have hk_spec : k ≥ 1 ∧ (nextDart^[k] d₀).1.1 = d₀.1.1 := Nat.find_spec hper
    have hk_min : ∀ m, 1 ≤ m → m < k → (nextDart^[m] d₀).1.1 ≠ d₀.1.1 := fun m hm1 hmk => by
      have := Nat.find_min hper hmk
      push Not at this
      exact this hm1
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have h1 := hk_spec.2
      rw [hk1, Function.iterate_one] at h1
      exact hnext_ne_v d₀ h1
    -- Helper: reversal symmetry of the walk.
    let revDart (d : Dart) : Dart :=
      let v := d.1.1
      let e := d.1.2
      let f_ex := hotherEdge v e d.2
      ⟨(v, f_ex.choose), f_ex.choose_spec.1.2⟩
    have hrev_inv : ∀ d : Dart, revDart (revDart d) = d := by
      intro d
      have huniq := hotherEdge d.1.1 (revDart d).1.2 (revDart d).2
      have h1 : d.1.2 = huniq.choose := huniq.choose_spec.2 d.1.2
        ⟨(hotherEdge d.1.1 d.1.2 d.2).choose_spec.1.1.symm, d.2⟩
      exact Subtype.ext (Prod.ext rfl h1.symm)
    have hnext_rev : ∀ d : Dart, nextDart (revDart (nextDart d)) = revDart d := by
      intro d
      let w := (nextDart d).1.1
      let f := (nextDart d).1.2
      have hrev_e : (revDart (nextDart d)).1.2 = d.1.2 := by
        have huniq := hotherEdge w f (nextDart d).2
        have h1 : d.1.2 = huniq.choose := huniq.choose_spec.2 d.1.2
          ⟨(hnext_ne_e d).symm, (hnext_ends d) ▸ Sym2.mem_mk_right _ _⟩
        exact h1.symm
      have hnext_v : (nextDart (revDart (nextDart d))).1.1 = d.1.1 := by
        have h1 := hnext_ends (revDart (nextDart d))
        rw [hrev_e] at h1
        have h2 := hnext_ends d
        rw [h2, Sym2.eq_iff] at h1
        rcases h1 with ⟨hw, _⟩ | ⟨h, _⟩
        · exact absurd (Subtype.ext hw.symm) (hnext_ne_v d)
        · exact Subtype.ext h.symm
      have hnext_e : (nextDart (revDart (nextDart d))).1.2 = (revDart d).1.2 := by
        have huniq := hotherEdge d.1.1 d.1.2 d.2
        have h2 : (nextDart (revDart (nextDart d))).1.2 ≠ d.1.2 := by
          have := hnext_ne_e (revDart (nextDart d)); rwa [hrev_e] at this
        have h3 : d.1.1.1 ∈ ends (nextDart (revDart (nextDart d))).1.2.1 :=
          hnext_v ▸ (nextDart (revDart (nextDart d))).2
        exact huniq.choose_spec.2 _ ⟨h2, h3⟩
      exact Subtype.ext (Prod.ext hnext_v hnext_e)
    -- Show vertices `v_j = (nextDart^[j] d₀).1.1` for `j < k` are pairwise distinct.
    have hv_inj : ∀ a b : ℕ, a < k → b < k →
        (nextDart^[a] d₀).1.1 = (nextDart^[b] d₀).1.1 → a = b := by
      intro a b ha hb heq
      wlog hab : a ≤ b generalizing a b
      · exact (this b a hb ha heq.symm (by omega)).symm
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · exfalso
        by_cases ha0 : a = 0
        · subst ha0; exact hk_min b (by omega) hb heq.symm
        · -- Both `d_a` and `d_b` are at the same vertex `v_a = v_b`.
          let d_a := nextDart^[a] d₀
          let d_b := nextDart^[b] d₀
          -- Either `d_b = d_a` or `d_b = revDart d_a`.
          have hcase : d_b = d_a ∨ d_b = revDart d_a := by
            by_cases he : d_b.1.2 = d_a.1.2
            · exact Or.inl (Subtype.ext (Prod.ext heq.symm he))
            · refine Or.inr (Subtype.ext (Prod.ext heq.symm ?_))
              have huniq := hotherEdge d_a.1.1 d_a.1.2 d_a.2
              exact huniq.choose_spec.2 d_b.1.2 ⟨he, heq ▸ d_b.2⟩
          rcases hcase with hsame | hrev
          · have hba : nextDart^[b - a] d₀ = d₀ := by
              have h1 : nextDart^[a] (nextDart^[b - a] d₀) = nextDart^[a] d₀ := by
                rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab]
                exact hsame
              exact (hnext_inj.iterate a) h1
            exact hk_min (b - a) (by omega) (by omega) (congr_arg (fun d => d.1.1) hba)
          · -- Reversal case: `nextDart^[b] d₀ = revDart (nextDart^[a] d₀)`.
            -- By induction on `t`, `nextDart^[b - t] d₀ = revDart (nextDart^[a + t] d₀)`?
            -- Actually: `nextDart (revDart (nextDart^[m] d₀)) = revDart (nextDart^[m - 1] d₀)`.
            -- Even simpler: prove by induction on `t` that `nextDart^[b - t] d₀ = revDart (nextDart^[a + t] d₀)`
            -- Wait: `nextDart (nextDart^[b - (t + 1)] d₀) = nextDart^[b - t] d₀ = revDart (nextDart^[a + t] d₀)`.
            -- Applying `nextDart ∘ revDart` to `nextDart^[a + t + 1] d₀` gives `revDart (nextDart^[a + t] d₀)`!
            -- Since `nextDart` is injective, `nextDart^[b - (t + 1)] d₀ = revDart (nextDart^[a + t + 1] d₀)`!!
            have hsym : ∀ t, t ≤ b - a →
                nextDart^[b - t] d₀ = revDart (nextDart^[a + t] d₀) := by
              intro t ht
              induction t with
              | zero => simpa using hrev
              | succ t ih =>
                have hprev := ih (by omega)
                have hstep1 : nextDart (nextDart^[b - (t + 1)] d₀) = nextDart^[b - t] d₀ := by
                  rw [← Function.iterate_succ_apply' nextDart (b - (t + 1))]
                  congr 1; omega
                have hstep2 : nextDart (revDart (nextDart^[a + (t + 1)] d₀)) =
                    revDart (nextDart^[a + t] d₀) := by
                  have : nextDart^[a + (t + 1)] d₀ = nextDart (nextDart^[a + t] d₀) := by
                    rw [← Function.iterate_succ_apply' nextDart (a + t)]; congr 1
                  rw [this, hnext_rev]
                exact hnext_inj (hstep1.trans (hprev.trans hstep2.symm))
            -- Now set `t = (b - a) / 2`!
            let t := (b - a) / 2
            have ht_le : t ≤ b - a := Nat.div_le_self _ _
            have hmid := hsym t ht_le
            by_cases hpar : Even (b - a)
            · rcases hpar with ⟨q, hq⟩
              have heq_idx : b - t = a + t := by omega
              rw [heq_idx] at hmid
              have hne_e := (hotherEdge (nextDart^[a + t] d₀).1.1 (nextDart^[a + t] d₀).1.2
                (nextDart^[a + t] d₀).2).choose_spec.1.1
              exact hne_e (congr_arg (fun d => d.1.2) hmid.symm)
            · rcases Nat.not_even_iff_odd.mp hpar with ⟨q, hq⟩
              have heq_idx : b - t = (a + t) + 1 := by omega
              rw [heq_idx, Function.iterate_succ_apply'] at hmid
              have hv_eq := congr_arg (fun d => d.1.1) hmid
              exact hnext_ne_v (nextDart^[a + t] d₀) hv_eq
    -- Also show `nextDart^[k] d₀ = d₀` (since `nextDart^[k] d₀` is at `v₀`, if it were `revDart d₀`
    -- the exact same midpoint contradiction applies with `a = 0, b = k`!).
    have hcycle_closed : nextDart^[k] d₀ = d₀ := by
      by_cases he : (nextDart^[k] d₀).1.2 = d₀.1.2
      · exact Subtype.ext (Prod.ext hk_spec.2 he)
      · exfalso
        have hrev : nextDart^[k] d₀ = revDart d₀ := by
          refine Subtype.ext (Prod.ext hk_spec.2 ?_)
          have huniq := hotherEdge d₀.1.1 d₀.1.2 d₀.2
          exact huniq.choose_spec.2 (nextDart^[k] d₀).1.2 ⟨he, hk_spec.2 ▸ (nextDart^[k] d₀).2⟩
        have hsym : ∀ t, t ≤ k → nextDart^[k - t] d₀ = revDart (nextDart^[t] d₀) := by
          intro t ht
          induction t with
          | zero => simpa using hrev
          | succ t ih =>
            have hprev := ih (by omega)
            have hstep1 : nextDart (nextDart^[k - (t + 1)] d₀) = nextDart^[k - t] d₀ := by
              rw [← Function.iterate_succ_apply' nextDart (k - (t + 1))]
              congr 1; omega
            have hstep2 : nextDart (revDart (nextDart^[t + 1] d₀)) = revDart (nextDart^[t] d₀) := by
              rw [Function.iterate_succ_apply' nextDart t, hnext_rev]
            exact hnext_inj (hstep1.trans (hprev.trans hstep2.symm))
        let t := k / 2
        have hmid := hsym t (Nat.div_le_self _ _)
        by_cases hpar : Even k
        · rcases hpar with ⟨q, hq⟩
          have heq_idx : k - t = t := by omega
          rw [heq_idx] at hmid
          have hne_e := (hotherEdge (nextDart^[t] d₀).1.1 (nextDart^[t] d₀).1.2
            (nextDart^[t] d₀).2).choose_spec.1.1
          exact hne_e (congr_arg (fun d => d.1.2) hmid.symm)
        · rcases Nat.not_even_iff_odd.mp hpar with ⟨q, hq⟩
          have heq_idx : k - t = t + 1 := by omega
          rw [heq_idx, Function.iterate_succ_apply'] at hmid
          exact hnext_ne_v (nextDart^[t] d₀) (congr_arg (fun d => d.1.1) hmid)
    -- Edges `e_j = (nextDart^[j] d₀).1.2` for `j < k` are also pairwise distinct!
    have he_inj : ∀ a b : ℕ, a < k → b < k →
        (nextDart^[a] d₀).1.2 = (nextDart^[b] d₀).1.2 → a = b := by
      intro a b ha hb heq
      have h1 := hnext_ends (nextDart^[a] d₀)
      have h2 := hnext_ends (nextDart^[b] d₀)
      rw [heq, h2, Sym2.eq_iff] at h1
      rcases h1 with ⟨hv1, _⟩ | ⟨hv1, hv2⟩
      · exact hv_inj a b ha hb (Subtype.ext hv1.symm)
      · -- `v_b = v_{a+1}` and `v_{b+1} = v_a`, so `b = (a + 1) % k` and `a = (b + 1) % k`, forcing `k = 2`!
        -- Wait: if `k = 2` and `a ≠ b`, then `e_1 = (nextDart d₀).1.2 ≠ d₀.1.2 = e_0` by `hnext_ne_e`!
        have hv1' : (nextDart^[b] d₀).1.1 = (nextDart^[(a + 1) % k] d₀).1.1 := by
          have : nextDart^[a + 1] d₀ = nextDart (nextDart^[a] d₀) :=
            Function.iterate_succ_apply' nextDart a d₀
          by_cases ha1 : a + 1 < k
          · rw [Nat.mod_eq_of_lt ha1, this]; exact Subtype.ext hv1
          · have ha1' : a + 1 = k := by omega
            rw [ha1', Nat.mod_self, Function.iterate_zero_apply]
            have : (nextDart (nextDart^[a] d₀)).1.1 = d₀.1.1 := by
              rw [← this, ha1', hcycle_closed]
            exact Subtype.ext (hv1.trans (congr_arg Subtype.val this))
        have hb_eq : b = (a + 1) % k := hv_inj b ((a + 1) % k) hb (Nat.mod_lt _ (by omega)) hv1'
        have hstep : (nextDart^[b] d₀).1.2 = (nextDart (nextDart^[a] d₀)).1.2 := by
          by_cases ha1 : a + 1 < k
          · rw [hb_eq, Nat.mod_eq_of_lt ha1, Function.iterate_succ_apply']
          · have ha1' : a + 1 = k := by omega
            rw [hb_eq, ha1', Nat.mod_self, Function.iterate_zero_apply]
            have : nextDart (nextDart^[a] d₀) = d₀ := by
              have hs : nextDart (nextDart^[a] d₀) = nextDart^[a + 1] d₀ :=
                (Function.iterate_succ_apply' nextDart a d₀).symm
              rw [hs, ha1', hcycle_closed]
            rw [this]
        exact absurd (heq.trans hstep).symm (hnext_ne_e (nextDart^[a] d₀))
    -- Let `U` be the vertex set of this cycle.
    let U : Finset V := (Finset.range k).image (fun j => (nextDart^[j] d₀).1.1.1)
    have hU_card : U.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb heq
      exact hv_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (Subtype.ext heq)
    have hU_sub : U ⊆ V' := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact (nextDart^[j] d₀).1.1.2
    -- Every edge of `F` incident to `v_j ∈ U` is either `e_j` or `e_{(j + k - 1) % k}`.
    have hinc_cycle : ∀ j < k, ∀ e ∈ F, (nextDart^[j] d₀).1.1.1 ∈ ends e →
        e = (nextDart^[j] d₀).1.2.1 ∨ e = (nextDart^[(j + k - 1) % k] d₀).1.2.1 := by
      intro j hj e heF hv
      let prev := (j + k - 1) % k
      have hprev_lt : prev < k := Nat.mod_lt _ (by omega)
      have hprev_next : nextDart (nextDart^[prev] d₀) = nextDart^[j] d₀ := by
        by_cases hj0 : j = 0
        · subst hj0
          have hpk : prev = k - 1 := by dsimp [prev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have hs : nextDart (nextDart^[k - 1] d₀) = nextDart^[k - 1 + 1] d₀ :=
            (Function.iterate_succ_apply' nextDart (k - 1) d₀).symm
          rw [hpk, hs, Nat.sub_add_cancel (by omega), hcycle_closed]
          rfl
        · have hpj : prev = j - 1 := by
            dsimp [prev]
            have : j + k - 1 = (j - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hs : nextDart (nextDart^[j - 1] d₀) = nextDart^[j - 1 + 1] d₀ :=
            (Function.iterate_succ_apply' nextDart (j - 1) d₀).symm
          rw [hpj, hs, Nat.sub_add_cancel (by omega)]
      have heF' : e ∈ F' := by
        have := hF'_inc (nextDart^[j] d₀).1.1.1 (nextDart^[j] d₀).1.1.2
        have hmem : e ∈ F.filter (fun f => (nextDart^[j] d₀).1.1.1 ∈ ends f) :=
          Finset.mem_filter.mpr ⟨heF, hv⟩
        rw [← this] at hmem
        exact (Finset.mem_filter.mp hmem).1
      have hne_prev : (nextDart^[prev] d₀).1.2 ≠ (nextDart^[j] d₀).1.2 := by
        have := hnext_ne_e (nextDart^[prev] d₀)
        rw [hprev_next] at this
        exact this.symm
      have hv_prev : (nextDart^[j] d₀).1.1.1 ∈ ends (nextDart^[prev] d₀).1.2.1 := by
        have := hnext_ends (nextDart^[prev] d₀)
        rw [hprev_next] at this
        exact this ▸ Sym2.mem_mk_right _ _
      by_cases hej : e = (nextDart^[j] d₀).1.2.1
      · exact Or.inl hej
      · refine Or.inr ?_
        have huniq := hotherEdge (nextDart^[j] d₀).1.1 (nextDart^[j] d₀).1.2 (nextDart^[j] d₀).2
        have h1 : (⟨e, heF'⟩ : F') = huniq.choose :=
          huniq.choose_spec.2 ⟨e, heF'⟩ ⟨fun h => hej (congr_arg Subtype.val h), hv⟩
        have h2 : (nextDart^[prev] d₀).1.2 = huniq.choose :=
          huniq.choose_spec.2 (nextDart^[prev] d₀).1.2 ⟨hne_prev, hv_prev⟩
        exact congr_arg Subtype.val (h1.trans h2.symm)
    -- Case 1: `Odd k` → no edge of `F` crosses `U`, contradicting `1 ≤ δ_x(U)`!
    by_cases hk_odd : Odd k
    · have hcut0 : ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), x e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hcross : crosses ends U e := (Finset.mem_filter.mp he).2
        by_contra hne0
        have heF : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hx0 e) (Ne.symm hne0)⟩
        obtain ⟨a, haU, b, hbU, hab⟩ := hcross
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haU
        have hjlt : j < k := Finset.mem_range.mp hj
        have ha_mem : (nextDart^[j] d₀).1.1.1 ∈ ends e := hab ▸ Sym2.mem_mk_left _ _
        have hboth_in_U : ∀ j' < k, ∀ w, w ∈ ends (nextDart^[j'] d₀).1.2.1 → w ∈ U := by
          intro j' hj' w hw
          rw [hnext_ends, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj', rfl⟩
          · refine Finset.mem_image.mpr ⟨(j' + 1) % k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
            by_cases hj1 : j' + 1 < k
            · rw [Nat.mod_eq_of_lt hj1, Function.iterate_succ_apply']
            · have hj1' : j' + 1 = k := by omega
              rw [hj1', Nat.mod_self, Function.iterate_zero_apply]
              have : nextDart (nextDart^[j'] d₀) = d₀ := by
                have hs : nextDart (nextDart^[j'] d₀) = nextDart^[j' + 1] d₀ :=
                  (Function.iterate_succ_apply' nextDart j' d₀).symm
                rw [hs, hj1', hcycle_closed]
              rw [this]
        rcases hinc_cycle j hjlt e heF ha_mem with heq | heq
        · exact hbU (hboth_in_U j hjlt b (heq ▸ hab ▸ Sym2.mem_mk_right _ _))
        · exact hbU (hboth_in_U ((j + k - 1) % k) (Nat.mod_lt _ (by omega)) b
            (heq ▸ hab ▸ Sym2.mem_mk_right _ _))
      have hge1 := hxcut U (hU_card.symm ▸ hk_odd)
      linarith
    · -- Case 2: `Even k` → alternating `+1, -1` on cycle edges contradicts `hlin_ind`!
      have hk_even : Even k := Nat.not_odd_iff_even.mp hk_odd
      let c : E → ℝ := fun e =>
        ∑ j ∈ Finset.range k, if e = (nextDart^[j] d₀).1.2.1 then (-1 : ℝ) ^ j else 0
      have hc_val : ∀ j < k, c (nextDart^[j] d₀).1.2.1 = (-1 : ℝ) ^ j := by
        intro j hj
        dsimp [c]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hne
          rw [if_neg]
          intro h
          exact hne (he_inj j i hj (Finset.mem_range.mp hi) (Subtype.ext h)).symm
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      have hc_supp : ∀ e, e ∉ F → c e = 0 := by
        intro e hnotF
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro h
        exact hnotF (h ▸ (Finset.mem_filter.mp (nextDart^[j] d₀).1.2.2).1)
      have hc_deg : ∀ v : V, ∑ e ∈ F.filter (fun e => v ∈ ends e), c e = 0 := by
        intro v
        by_cases hvU : v ∈ U
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvU
          have hjlt : j < k := Finset.mem_range.mp hj
          let prev := (j + k - 1) % k
          have hprev_lt : prev < k := Nat.mod_lt _ (by omega)
          let e₁ := (nextDart^[j] d₀).1.2.1
          let e₂ := (nextDart^[prev] d₀).1.2.1
          have hprev_next : nextDart (nextDart^[prev] d₀) = nextDart^[j] d₀ := by
            by_cases hj0 : j = 0
            · subst hj0
              have hpk : prev = k - 1 := by dsimp [prev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
              have hs : nextDart (nextDart^[k - 1] d₀) = nextDart^[k - 1 + 1] d₀ :=
                (Function.iterate_succ_apply' nextDart (k - 1) d₀).symm
              rw [hpk, hs, Nat.sub_add_cancel (by omega), hcycle_closed]
              rfl
            · have hpj : prev = j - 1 := by
                dsimp [prev]
                have : j + k - 1 = (j - 1) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hs : nextDart (nextDart^[j - 1] d₀) = nextDart^[j - 1 + 1] d₀ :=
                (Function.iterate_succ_apply' nextDart (j - 1) d₀).symm
              rw [hpj, hs, Nat.sub_add_cancel (by omega)]
          have he12 : e₁ ≠ e₂ := by
            intro h
            have := hnext_ne_e (nextDart^[prev] d₀)
            rw [hprev_next] at this
            exact this (Subtype.ext h)
          have hfilt : F.filter (fun e => (nextDart^[j] d₀).1.1.1 ∈ ends e) = {e₁, e₂} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨heF, hve⟩; exact hinc_cycle j hjlt e heF hve
            · rintro (rfl | rfl)
              · exact ⟨(Finset.mem_filter.mp (nextDart^[j] d₀).1.2.2).1, (nextDart^[j] d₀).2⟩
              · refine ⟨(Finset.mem_filter.mp (nextDart^[prev] d₀).1.2.2).1, ?_⟩
                have := hnext_ends (nextDart^[prev] d₀)
                rw [hprev_next] at this
                exact this ▸ Sym2.mem_mk_right _ _
          rw [hfilt, Finset.sum_pair he12, hc_val j hjlt, hc_val prev hprev_lt]
          -- Show `(-1)^j + (-1)^prev = 0` since `k` is even and `j` and `prev` have opposite parity!
          rcases hk_even with ⟨m, hm⟩
          have hpar : prev % 2 ≠ j % 2 := by
            by_cases hj0 : j = 0
            · subst hj0
              have : prev = 2 * m - 1 := by dsimp [prev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              omega
            · have : prev = j - 1 := by
                dsimp [prev]
                have h1 : j + k - 1 = (j - 1) + k := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          rcases Nat.even_or_odd j with hj_ev | hj_odd
          · have hp_odd : Odd prev := Nat.odd_iff.mpr (by have := Nat.even_iff.mp hj_ev; omega)
            rw [hj_ev.neg_one_pow, hp_odd.neg_one_pow]; ring
          · have hp_ev : Even prev := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hj_odd; omega)
            rw [hj_odd.neg_one_pow, hp_ev.neg_one_pow]; ring
        · refine Finset.sum_eq_zero fun e he => ?_
          have hve : v ∈ ends e := (Finset.mem_filter.mp he).2
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [if_neg]
          intro heq
          have hjlt : j < k := Finset.mem_range.mp hj
          rw [heq, hnext_ends, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact hvU (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          · refine hvU (Finset.mem_image.mpr ⟨(j + 1) % k, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩)
            by_cases hj1 : j + 1 < k
            · rw [Nat.mod_eq_of_lt hj1, Function.iterate_succ_apply']
            · have hj1' : j + 1 = k := by omega
              rw [hj1', Nat.mod_self, Function.iterate_zero_apply]
              have : nextDart (nextDart^[j] d₀) = d₀ := by
                have hs : nextDart (nextDart^[j] d₀) = nextDart^[j + 1] d₀ :=
                  (Function.iterate_succ_apply' nextDart j d₀).symm
                rw [hs, hj1', hcycle_closed]
              rw [this]
      have hc0 := hlin_ind c hc_supp hc_deg
      have h0 := congr_fun hc0 d₀.1.2.1
      have hval0 : c d₀.1.2.1 = 1 := by simpa using hc_val 0 (by omega)
      rw [hval0] at h0
      norm_num at h0
  -- Step B5: Since `V' = ∅`, every vertex is in `V₁`, so `F` is a perfect matching and `x = pmIndicator F`!
  have hall_V1 : ∀ v : V, v ∈ V₁ := fun v => by
    by_contra h
    have : v ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
    rw [hV'_empty] at this
    exact Finset.notMem_empty _ this
  refine ⟨F, fun v => (Finset.mem_filter.mp (hall_V1 v)).2, ?_⟩
  ext e
  unfold pmIndicator
  by_cases heF : e ∈ F
  · rw [if_pos heF]
    obtain ⟨v, hv⟩ : ∃ v : V, v ∈ ends e := Sym2.ind (fun a _ => ⟨a, Sym2.mem_mk_left _ _⟩) (ends e)
    exact hdeg1_val v (hall_V1 v) e heF hv
  · rw [if_neg heF]
    exact le_antisymm (not_lt.mp fun hpos => heF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) (hx0 e)

/-- Strong induction: every point in the perfect-matching polytope of an even-order loopless
multigraph lies in the convex hull of perfect-matching indicators. -/
private theorem edmonds_perfect_matching :
    ∀ n : ℕ, Even n →
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) → Fintype.card V = n →
      ∀ x : E → ℝ, InPM ends x → x ∈ convexHull ℝ (pmIndicators ends) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro heven V E _ _ _ _ ends hloop hcardV x hx
    -- By Krein–Milman + compactness of `convexHull ℝ (pmIndicators ends)`, it suffices to show
    -- every extreme point of `P = {y | InPM ends y}` lies in `convexHull ℝ (pmIndicators ends)`.
    let P : Set (E → ℝ) := {y | InPM ends y}
    have hP_comp : IsCompact P := inPM_isCompact hloop
    have hP_conv : Convex ℝ P := inPM_convex ends
    have hQ_fin : (pmIndicators ends).Finite := Finset.finite_toSet _
    have hQ_comp : IsCompact (convexHull ℝ (pmIndicators ends)) := hQ_fin.isCompact_convexHull (𝕜 := ℝ)
    suffices hext : P.extremePoints ℝ ⊆ convexHull ℝ (pmIndicators ends) by
      have hkm : P ⊆ closure (convexHull ℝ (P.extremePoints ℝ)) := by
        rw [closure_convexHull_extremePoints hP_comp hP_conv]
      have h1 : convexHull ℝ (P.extremePoints ℝ) ⊆ convexHull ℝ (pmIndicators ends) :=
        convexHull_min hext (convex_convexHull ℝ _)
      exact hQ_comp.isClosed.closure_subset_iff.mpr h1 (hkm hx)
    intro y hy_ext
    by_cases htight : ∃ U : Finset V, Odd U.card ∧ 3 ≤ U.card ∧ 3 ≤ (Finset.univ \ U).card ∧
        ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), y e = 1
    · -- Case A: Tight proper odd cut `U` → contract both shores and couple via IH!
      obtain ⟨U, hUodd, hU3, hUc3, hUtight⟩ := htight
      rcases hy_ext.1 with ⟨hy0, hydeg, hycut⟩
      -- Helper for contracting `V \ W` into `none : Option {v : V // v ∈ W}` for an odd shore `W`.
      let buildShore := fun (W : Finset V) (hWodd : Odd W.card) (hW3 : 3 ≤ W.card)
          (hWc3 : 3 ≤ (Finset.univ \ W).card)
          (hWtight : ∑ e ∈ Finset.univ.filter (fun e => crosses ends W e), y e = 1) => by
        let V₁ := Option {v : V // v ∈ W}
        let E₁ := {e : E // ∃ v ∈ W, v ∈ ends e}
        let mapV : V → V₁ := fun v => if hv : v ∈ W then some ⟨v, hv⟩ else none
        let ends₁ : E₁ → Sym2 V₁ := fun e => Sym2.map mapV (ends e.1)
        have hloop₁ : ∀ e : E₁, ¬ (ends₁ e).IsDiag := by
          intro ⟨e, v, hvW, hve⟩
          obtain ⟨u, ⟨huv, heq⟩, _⟩ := exists_otherEnd hloop hve
          show ¬ (Sym2.map mapV (ends e)).IsDiag
          rw [heq]
          change ¬ (s(mapV v, mapV u) : Sym2 V₁).IsDiag
          rw [Sym2.mk_isDiag_iff]
          intro h
          dsimp [mapV] at h
          rw [dif_pos hvW] at h
          by_cases huW : u ∈ W
          · rw [dif_pos huW] at h
            exact huv (congr_arg Subtype.val (Option.some.inj h)).symm
          · rw [dif_neg huW] at h
            cases h
        have hcard₁ : Fintype.card V₁ = W.card + 1 := by
          simp [V₁]
        have hlt₁ : W.card + 1 < n := by
          have hsum : W.card + (Finset.univ \ W).card = Fintype.card V := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            have : W.card ≤ Fintype.card V := Finset.card_le_univ W
            omega
          omega
        have heven₁ : Even (W.card + 1) := by rcases hWodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        let y₁ : E₁ → ℝ := fun e => y e.1
        have hy₁_pm : InPM ends₁ y₁ := by
          refine ⟨fun e => hy0 e.1, ?_, ?_⟩
          · intro v₁
            rcases v₁ with _ | ⟨v, hvW⟩
            · -- Degree of contracted vertex `none` equals `∑_{e crosses W} y e = 1`.
              have hbij : ∑ e ∈ Finset.univ.filter (fun e : E₁ => none ∈ ends₁ e), y₁ e =
                  ∑ e ∈ Finset.univ.filter (fun e : E => crosses ends W e), y e := by
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  have hnone : none ∈ ends₁ e := (Finset.mem_filter.mp he).2
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, (crosses_iff_one_mem hloop W e.1).mpr ⟨e.2, ?_⟩⟩
                  obtain ⟨w, hwe, hwmap⟩ := Sym2.mem_map.mp hnone
                  refine ⟨w, ?_, hwe⟩
                  intro hwW
                  dsimp [mapV] at hwmap
                  rw [dif_pos hwW] at hwmap
                  cases hwmap
                · intro a _ b _ h; exact Subtype.ext h
                · intro e he
                  have hcr := (crosses_iff_one_mem hloop W e).mp (Finset.mem_filter.mp he).2
                  refine ⟨⟨e, hcr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  obtain ⟨w, hwW, hwe⟩ := hcr.2
                  refine Sym2.mem_map.mpr ⟨w, hwe, ?_⟩
                  dsimp [mapV]; rw [dif_neg hwW]
              rw [hbij, hWtight]
            · -- Degree of uncontracted vertex `some ⟨v, hvW⟩` equals `deg_y(v) = 1`.
              have hbij : ∑ e ∈ Finset.univ.filter (fun e : E₁ => some ⟨v, hvW⟩ ∈ ends₁ e), y₁ e =
                  ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ ends e), y e := by
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  have hmem := (Finset.mem_filter.mp he).2
                  obtain ⟨w, hwe, hwmap⟩ := Sym2.mem_map.mp hmem
                  dsimp [mapV] at hwmap
                  split_ifs at hwmap with hwW
                  · have : w = v := congr_arg Subtype.val (Option.some.inj hwmap)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this ▸ hwe⟩
                · intro a _ b _ h; exact Subtype.ext h
                · intro e he
                  have hve := (Finset.mem_filter.mp he).2
                  refine ⟨⟨e, v, hvW, hve⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  refine Sym2.mem_map.mpr ⟨v, hve, ?_⟩
                  dsimp [mapV]; rw [dif_pos hvW]
              rw [hbij, hydeg v]
          · -- Every odd cut `A` in `V₁` lifts to an odd cut `A'` in `V` with the exact same crossing edges!
            intro A hAodd
            by_cases hnone : none ∈ A
            · -- Lift `A` to `A' = (W.filter (fun v => some ⟨v, ...⟩ ∈ A)) ∪ (univ \ W)`.
              let A_W : Finset V := W.filter (fun v => mapV v ∈ A)
              let A' : Finset V := A_W ∪ (Finset.univ \ W)
              have hdisj : Disjoint A_W (Finset.univ \ W) :=
                Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv2).2 (Finset.mem_filter.mp hv1).1
              have hA_W_card : A_W.card + 1 = A.card := by
                have hbij_A : A_W.card = (A.erase none).card := by
                  refine Finset.card_bij (fun v _ => mapV v) ?_ ?_ ?_
                  · intro v hv
                    obtain ⟨hvW, hvA⟩ := Finset.mem_filter.mp hv
                    refine Finset.mem_erase.mpr ⟨?_, hvA⟩
                    dsimp [mapV]; rw [dif_pos hvW]; exact Option.some_ne_none _
                  · intro a ha b hb h
                    have haW := (Finset.mem_filter.mp ha).1
                    have hbW := (Finset.mem_filter.mp hb).1
                    dsimp [mapV] at h; rw [dif_pos haW, dif_pos hbW] at h
                    exact congr_arg Subtype.val (Option.some.inj h)
                  · intro u hu
                    rcases u with _ | ⟨v, hvW⟩
                    · exact absurd rfl (Finset.ne_of_mem_erase hu)
                    · refine ⟨v, Finset.mem_filter.mpr ⟨hvW, ?_⟩, ?_⟩
                      · dsimp [mapV]; rw [dif_pos hvW]; exact Finset.mem_of_mem_erase hu
                      · dsimp [mapV]; rw [dif_pos hvW]
                rw [hbij_A, Finset.card_erase_add_one hnone]
              have hA'odd : Odd A'.card := by
                rw [Finset.card_union_of_disjoint hdisj]
                have hWc_odd : Odd (Finset.univ \ W).card := by
                  have hsum : W.card + (Finset.univ \ W).card = Fintype.card V := by
                    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
                    have : W.card ≤ Fintype.card V := Finset.card_le_univ W
                    omega
                  rcases heven with ⟨k, hk⟩; rcases hWodd with ⟨m, hm⟩
                  exact ⟨k - m - 1, by omega⟩
                rcases hAodd with ⟨a, ha⟩; rcases hWc_odd with ⟨b, hb⟩
                exact ⟨a + b, by omega⟩
              have hmap_mem : ∀ v : V, mapV v ∈ A ↔ v ∈ A' := fun v => by
                by_cases hvW : v ∈ W
                · simp [A', A_W, hvW]
                · simp [A', mapV, hvW, hnone]
              have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e : E₁ => crosses ends₁ A e), y₁ e =
                  ∑ e ∈ Finset.univ.filter (fun e : E => crosses ends A' e), y e := by
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  have hcr := (crosses_iff_one_mem hloop₁ A e).mp (Finset.mem_filter.mp he).2
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, (crosses_iff_one_mem hloop A' e.1).mpr ⟨?_, ?_⟩⟩
                  · obtain ⟨v₁, hv₁A, hv₁e⟩ := hcr.1
                    obtain ⟨w, hwe, rfl⟩ := Sym2.mem_map.mp hv₁e
                    exact ⟨w, (hmap_mem w).mp hv₁A, hwe⟩
                  · obtain ⟨v₁, hv₁A, hv₁e⟩ := hcr.2
                    obtain ⟨w, hwe, rfl⟩ := Sym2.mem_map.mp hv₁e
                    exact ⟨w, fun h => hv₁A ((hmap_mem w).mpr h), hwe⟩
                · intro a _ b _ h; exact Subtype.ext h
                · intro e he
                  have hcr := (crosses_iff_one_mem hloop A' e).mp (Finset.mem_filter.mp he).2
                  obtain ⟨w, hwA', hwe⟩ := hcr.2
                  have hwW : w ∈ W := by
                    by_contra hnotW
                    exact hwA' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩))
                  refine ⟨⟨e, w, hwW, hwe⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (crosses_iff_one_mem hloop₁ A ⟨e, w, hwW, hwe⟩).mpr ⟨?_, ?_⟩⟩, rfl⟩
                  · obtain ⟨u, huA', hue⟩ := hcr.1
                    exact ⟨mapV u, (hmap_mem u).mpr huA', Sym2.mem_map.mpr ⟨u, hue, rfl⟩⟩
                  · exact ⟨mapV w, fun h => hwA' ((hmap_mem w).mp h), Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
              rw [hsum_eq]
              exact hycut A' hA'odd
            · -- `none ∉ A`: lift `A` directly to `A' = W.filter (fun v => mapV v ∈ A) ⊆ W`.
              let A' : Finset V := W.filter (fun v => mapV v ∈ A)
              have hA'_card : A'.card = A.card := by
                refine Finset.card_bij (fun v _ => mapV v) ?_ ?_ ?_
                · intro v hv; exact (Finset.mem_filter.mp hv).2
                · intro a ha b hb h
                  have haW := (Finset.mem_filter.mp ha).1
                  have hbW := (Finset.mem_filter.mp hb).1
                  dsimp [mapV] at h; rw [dif_pos haW, dif_pos hbW] at h
                  exact congr_arg Subtype.val (Option.some.inj h)
                · intro u hu
                  rcases u with _ | ⟨v, hvW⟩
                  · exact absurd hu hnone
                  · refine ⟨v, Finset.mem_filter.mpr ⟨hvW, ?_⟩, ?_⟩
                    · dsimp [mapV]; rw [dif_pos hvW]; exact hu
                    · dsimp [mapV]; rw [dif_pos hvW]
              have hmap_mem : ∀ v : V, mapV v ∈ A ↔ v ∈ A' := fun v => by
                by_cases hvW : v ∈ W
                · simp [A', hvW]
                · simp [A', mapV, hvW, hnone]
              have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e : E₁ => crosses ends₁ A e), y₁ e =
                  ∑ e ∈ Finset.univ.filter (fun e : E => crosses ends A' e), y e := by
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro e he
                  have hcr := (crosses_iff_one_mem hloop₁ A e).mp (Finset.mem_filter.mp he).2
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, (crosses_iff_one_mem hloop A' e.1).mpr ⟨?_, ?_⟩⟩
                  · obtain ⟨v₁, hv₁A, hv₁e⟩ := hcr.1
                    obtain ⟨w, hwe, rfl⟩ := Sym2.mem_map.mp hv₁e
                    exact ⟨w, (hmap_mem w).mp hv₁A, hwe⟩
                  · obtain ⟨v₁, hv₁A, hv₁e⟩ := hcr.2
                    obtain ⟨w, hwe, rfl⟩ := Sym2.mem_map.mp hv₁e
                    exact ⟨w, fun h => hv₁A ((hmap_mem w).mpr h), hwe⟩
                · intro a _ b _ h; exact Subtype.ext h
                · intro e he
                  have hcr := (crosses_iff_one_mem hloop A' e).mp (Finset.mem_filter.mp he).2
                  obtain ⟨u, huA', hue⟩ := hcr.1
                  have huW : u ∈ W := (Finset.mem_filter.mp huA').1
                  refine ⟨⟨e, u, huW, hue⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (crosses_iff_one_mem hloop₁ A ⟨e, u, huW, hue⟩).mpr ⟨?_, ?_⟩⟩, rfl⟩
                  · exact ⟨mapV u, (hmap_mem u).mpr huA', Sym2.mem_map.mpr ⟨u, hue, rfl⟩⟩
                  · obtain ⟨w, hwA', hwe⟩ := hcr.2
                    exact ⟨mapV w, fun h => hwA' ((hmap_mem w).mp h), Sym2.mem_map.mpr ⟨w, hwe, rfl⟩⟩
              rw [hsum_eq]
              exact hycut A' (hA'_card.symm ▸ hAodd)
        exact mem_convexHull_pmIndicators_elim (ih (W.card + 1) hlt₁ heven₁ ends₁ hloop₁ hcard₁ y₁ hy₁_pm)
      -- Apply `buildShore` to `U` and `Uc = univ \ U`!
      let Uc : Finset V := Finset.univ \ U
      have hUcodd : Odd Uc.card := by
        have hsum : U.card + Uc.card = Fintype.card V := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have : U.card ≤ Fintype.card V := Finset.card_le_univ U
          omega
        rcases heven with ⟨k, hk⟩; rcases hUodd with ⟨m, hm⟩
        exact ⟨k - m - 1, by omega⟩
      have hUcc : Finset.univ \ Uc = U := by
        ext v; simp [Uc]
      have hUctight : ∑ e ∈ Finset.univ.filter (fun e => crosses ends Uc e), y e = 1 := by
        have hfilt : Finset.univ.filter (fun e => crosses ends Uc e) =
            Finset.univ.filter (fun e => crosses ends U e) := by
          ext e; simp [Uc, crosses_compl]
        rw [hfilt, hUtight]
      obtain ⟨Ms₁, p₁, hp₁_valid, hp₁_sum, hp₁_edge⟩ := buildShore U hUodd hU3 hUc3 hUtight
      obtain ⟨Ms₂, p₂, hp₂_valid, hp₂_sum, hp₂_edge⟩ :=
        buildShore Uc hUcodd hUc3 (hUcc.symm ▸ hU3) hUctight
      -- Now couple `(Ms₁, p₁)` and `(Ms₂, p₂)` along crossing edges `e ∈ C` with `0 < y e`.
      let C : Finset E := Finset.univ.filter (fun e => crosses ends U e ∧ 0 < y e)
      have hC_sum : ∑ e ∈ C, y e = 1 := by
        rw [← hUtight]
        refine Finset.sum_subset (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
          fun e he hnot => ?_
        have hcr := (Finset.mem_filter.mp he).2
        have hle0 : y e ≤ 0 := not_lt.mp fun hpos => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, hpos⟩)
        exact le_antisymm hle0 (hy0 e)
      -- Helpers to lift edge sets from `E₁`/`E₂` back to `E` and glue them.
      let lift₁ (M₁ : Finset {e : E // ∃ v ∈ U, v ∈ ends e}) : Finset E := M₁.image Subtype.val
      let lift₂ (M₂ : Finset {e : E // ∃ v ∈ Uc, v ∈ ends e}) : Finset E := M₂.image Subtype.val
      let mapU : V → Option {v : V // v ∈ U} := fun v => if hv : v ∈ U then some ⟨v, hv⟩ else none
      let mapUc : V → Option {v : V // v ∈ Uc} := fun v => if hv : v ∈ Uc then some ⟨v, hv⟩ else none
      -- Every `M₁ ∈ Ms₁` has a unique crossing edge in `lift₁ M₁` (the unique edge incident to `none`),
      -- and similarly for `M₂ ∈ Ms₂`.
      have hM₁_cross_uniq : ∀ M₁ ∈ Ms₁, ∀ e ∈ C, ∀ f ∈ C, e ∈ lift₁ M₁ → f ∈ lift₁ M₁ → e = f := by
        intro M₁ hM₁ e heC f hfC heM hfM
        obtain ⟨⟨e', he'U⟩, he'M, rfl⟩ := Finset.mem_image.mp heM
        obtain ⟨⟨f', hf'U⟩, hf'M, rfl⟩ := Finset.mem_image.mp hfM
        have hpm := (hp₁_valid M₁ hM₁).1 none
        have hcr_e := (crosses_iff_one_mem hloop U e').mp (Finset.mem_filter.mp heC).2.1
        have hcr_f := (crosses_iff_one_mem hloop U f').mp (Finset.mem_filter.mp hfC).2.1
        have he_none : none ∈ Sym2.map mapU (ends e') := by
          obtain ⟨w, hwU, hwe⟩ := hcr_e.2
          exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapU, hwU]⟩
        have hf_none : none ∈ Sym2.map mapU (ends f') := by
          obtain ⟨w, hwU, hwf⟩ := hcr_f.2
          exact Sym2.mem_map.mpr ⟨w, hwf, by simp [mapU, hwU]⟩
        obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm
        have h1' : (⟨e', he'U⟩ : {e : E // ∃ v ∈ U, v ∈ ends e}) ∈
            M₁.filter (fun e => none ∈ Sym2.map mapU (ends e.1)) :=
          Finset.mem_filter.mpr ⟨he'M, he_none⟩
        have h2' : (⟨f', hf'U⟩ : {e : E // ∃ v ∈ U, v ∈ ends e}) ∈
            M₁.filter (fun e => none ∈ Sym2.map mapU (ends e.1)) :=
          Finset.mem_filter.mpr ⟨hf'M, hf_none⟩
        rw [hg] at h1' h2'
        exact congr_arg Subtype.val ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm)
      have hM₁_has_cross : ∀ M₁ ∈ Ms₁, ∀ e ∈ lift₁ M₁, crosses ends U e →
          ∀ f ∈ lift₁ M₁, crosses ends U f → e = f := by
        intro M₁ hM₁ e heM hcre f hfM hcrf
        obtain ⟨⟨e', he'U⟩, he'M, rfl⟩ := Finset.mem_image.mp heM
        obtain ⟨⟨f', hf'U⟩, hf'M, rfl⟩ := Finset.mem_image.mp hfM
        have hpm := (hp₁_valid M₁ hM₁).1 none
        have he_none : none ∈ Sym2.map mapU (ends e') := by
          obtain ⟨w, hwU, hwe⟩ := (crosses_iff_one_mem hloop U e').mp hcre |>.2
          exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapU, hwU]⟩
        have hf_none : none ∈ Sym2.map mapU (ends f') := by
          obtain ⟨w, hwU, hwf⟩ := (crosses_iff_one_mem hloop U f').mp hcrf |>.2
          exact Sym2.mem_map.mpr ⟨w, hwf, by simp [mapU, hwU]⟩
        obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm
        have h1' : (⟨e', he'U⟩ : {e : E // ∃ v ∈ U, v ∈ ends e}) ∈
            M₁.filter (fun e => none ∈ Sym2.map mapU (ends e.1)) :=
          Finset.mem_filter.mpr ⟨he'M, he_none⟩
        have h2' : (⟨f', hf'U⟩ : {e : E // ∃ v ∈ U, v ∈ ends e}) ∈
            M₁.filter (fun e => none ∈ Sym2.map mapU (ends e.1)) :=
          Finset.mem_filter.mpr ⟨hf'M, hf_none⟩
        rw [hg] at h1' h2'
        exact congr_arg Subtype.val ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm)
      -- Gluing `M₁ ∈ Ms₁` and `M₂ ∈ Ms₂` sharing a crossing edge `e ∈ C` yields a perfect matching of `G`!
      have hglue_pm : ∀ M₁ ∈ Ms₁, ∀ M₂ ∈ Ms₂, ∀ e ∈ C, e ∈ lift₁ M₁ → e ∈ lift₂ M₂ →
          IsPerfMatching ends (lift₁ M₁ ∪ lift₂ M₂) := by
        intro M₁ hM₁ M₂ hM₂ e heC he1 he2 v
        have hcre := (Finset.mem_filter.mp heC).2.1
        by_cases hvU : v ∈ U
        · -- Every edge of `lift₂ M₂` incident to `v ∈ U` must cross `U`, hence equals `e` (which is in `lift₁ M₁`)!
          have hfilt_eq : (lift₁ M₁ ∪ lift₂ M₂).filter (fun f => v ∈ ends f) =
              (lift₁ M₁).filter (fun f => v ∈ ends f) := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hf1 | hf2, hfv⟩
              · exact ⟨hf1, hfv⟩
              · obtain ⟨⟨f', hf'Uc⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf2
                have hcrf : crosses ends U f' := by
                  refine (crosses_iff_one_mem hloop U f').mpr ⟨⟨v, hvU, hfv⟩, ?_⟩
                  obtain ⟨w, hwUc, hwf⟩ := hf'Uc
                  exact ⟨w, (Finset.mem_sdiff.mp hwUc).2, hwf⟩
                -- Both `e` and `f'` are in `lift₂ M₂` and cross `Uc`!
                obtain ⟨⟨e', he'Uc⟩, he'M, rfl⟩ := Finset.mem_image.mp he2
                have hpm2 := (hp₂_valid M₂ hM₂).1 none
                have he_none : none ∈ Sym2.map mapUc (ends e') := by
                  obtain ⟨w, hwU, hwe⟩ := (crosses_iff_one_mem hloop U e').mp hcre |>.1
                  exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapUc, Uc, hwU]⟩
                have hf_none : none ∈ Sym2.map mapUc (ends f') := by
                  exact Sym2.mem_map.mpr ⟨v, hfv, by simp [mapUc, Uc, hvU]⟩
                obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm2
                have h1' : (⟨e', he'Uc⟩ : {f : E // ∃ u ∈ Uc, u ∈ ends f}) ∈
                    M₂.filter (fun f => none ∈ Sym2.map mapUc (ends f.1)) :=
                  Finset.mem_filter.mpr ⟨he'M, he_none⟩
                have h2' : (⟨f', hf'Uc⟩ : {f : E // ∃ u ∈ Uc, u ∈ ends f}) ∈
                    M₂.filter (fun f => none ∈ Sym2.map mapUc (ends f.1)) :=
                  Finset.mem_filter.mpr ⟨hf'M, hf_none⟩
                rw [hg] at h1' h2'
                have hfe : f' = e' := congr_arg Subtype.val ((Finset.mem_singleton.mp h2').trans (Finset.mem_singleton.mp h1').symm)
                exact ⟨hfe ▸ he1, hfv⟩
            · rintro ⟨hf1, hfv⟩; exact ⟨Or.inl hf1, hfv⟩
          rw [hfilt_eq]
          have hbij : ((lift₁ M₁).filter (fun f => v ∈ ends f)).card =
              (M₁.filter (fun f => some ⟨v, hvU⟩ ∈ Sym2.map mapU (ends f.1))).card := by
            refine Finset.card_bij (fun f hf => ⟨f, v, hvU, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_
            · intro f hf
              obtain ⟨hf1, hfv⟩ := Finset.mem_filter.mp hf
              obtain ⟨⟨f', hf'U⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf1
              exact Finset.mem_filter.mpr ⟨hf'M, Sym2.mem_map.mpr ⟨v, hfv, by simp [mapU, hvU]⟩⟩
            · intro a _ b _ h; exact congr_arg Subtype.val h
            · intro f hf
              obtain ⟨hfM, hfv⟩ := Finset.mem_filter.mp hf
              obtain ⟨w, hwf, hwmap⟩ := Sym2.mem_map.mp hfv
              dsimp [mapU] at hwmap
              split_ifs at hwmap with hwU
              · have : w = v := congr_arg Subtype.val (Option.some.inj hwmap)
                exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val hfM, this ▸ hwf⟩, Subtype.ext rfl⟩
          rw [hbij]
          exact (hp₁_valid M₁ hM₁).1 (some ⟨v, hvU⟩)
        · -- Symmetric case `v ∈ Uc`.
          have hvUc : v ∈ Uc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
          have hfilt_eq : (lift₁ M₁ ∪ lift₂ M₂).filter (fun f => v ∈ ends f) =
              (lift₂ M₂).filter (fun f => v ∈ ends f) := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hf1 | hf2, hfv⟩
              · obtain ⟨⟨f', hf'U⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf1
                have hcrf : crosses ends U f' := (crosses_iff_one_mem hloop U f').mpr ⟨hf'U, ⟨v, hvU, hfv⟩⟩
                have hfe : f' = e := hM₁_has_cross M₁ hM₁ f' (Finset.mem_image_of_mem Subtype.val hf'M) hcrf e he1 hcre
                exact ⟨hfe ▸ he2, hfv⟩
              · exact ⟨hf2, hfv⟩
            · rintro ⟨hf2, hfv⟩; exact ⟨Or.inr hf2, hfv⟩
          rw [hfilt_eq]
          have hbij : ((lift₂ M₂).filter (fun f => v ∈ ends f)).card =
              (M₂.filter (fun f => some ⟨v, hvUc⟩ ∈ Sym2.map mapUc (ends f.1))).card := by
            refine Finset.card_bij (fun f hf => ⟨f, v, hvUc, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_
            · intro f hf
              obtain ⟨hf2, hfv⟩ := Finset.mem_filter.mp hf
              obtain ⟨⟨f', hf'Uc⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf2
              exact Finset.mem_filter.mpr ⟨hf'M, Sym2.mem_map.mpr ⟨v, hfv, by simp [mapUc, hvUc]⟩⟩
            · intro a _ b _ h; exact congr_arg Subtype.val h
            · intro f hf
              obtain ⟨hfM, hfv⟩ := Finset.mem_filter.mp hf
              obtain ⟨w, hwf, hwmap⟩ := Sym2.mem_map.mp hfv
              dsimp [mapUc] at hwmap
              split_ifs at hwmap with hwUc
              · have : w = v := congr_arg Subtype.val (Option.some.inj hwmap)
                exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val hfM, this ▸ hwf⟩, Subtype.ext rfl⟩
          rw [hbij]
          exact (hp₂_valid M₂ hM₂).1 (some ⟨v, hvUc⟩)
      -- Express `y` as a convex combination of `pmIndicator (lift₁ M₁ ∪ lift₂ M₂)` over `I = {(e, M₁, M₂) | ...}`!
      let I := (C ×ˢ (Ms₁ ×ˢ Ms₂)).filter (fun t => t.1 ∈ lift₁ t.2.1 ∧ t.1 ∈ lift₂ t.2.2)
      let wt : E × Finset {e : E // ∃ v ∈ U, v ∈ ends e} × Finset {e : E // ∃ v ∈ Uc, v ∈ ends e} → ℝ :=
        fun t => p₁ t.2.1 * p₂ t.2.2 / y t.1
      have hwt_nn : ∀ t ∈ I, 0 ≤ wt t := by
        intro t ht
        have ht0 := (Finset.mem_filter.mp ht).1
        have heC := (Finset.mem_product.mp ht0).1
        have hM12 := Finset.mem_product.mp (Finset.mem_product.mp ht0).2
        have h1 := (hp₁_valid t.2.1 hM12.1).2
        have h2 := (hp₂_valid t.2.2 hM12.2).2
        have hypos : 0 < y t.1 := (Finset.mem_filter.mp heC).2.2
        exact div_nonneg (mul_nonneg h1 h2) hypos.le
      have hmarg₁ : ∀ e ∈ C, (∑ M₁ ∈ Ms₁, if e ∈ lift₁ M₁ then p₁ M₁ else 0) = y e := by
        intro e heC
        have hcr := (crosses_iff_one_mem hloop U e).mp (Finset.mem_filter.mp heC).2.1
        have h1 := hp₁_edge ⟨e, hcr.1⟩
        rw [h1]
        refine Finset.sum_congr rfl fun M₁ _ => ?_
        have hiff : e ∈ lift₁ M₁ ↔ (⟨e, hcr.1⟩ : {f : E // ∃ v ∈ U, v ∈ ends f}) ∈ M₁ := by
          constructor
          · intro hm; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
            have hx_eq : x = ⟨e, hcr.1⟩ := Subtype.ext hxe
            exact hx_eq ▸ hx
          · intro hm; exact Finset.mem_image_of_mem Subtype.val hm
        simp [hiff]
      have hmarg₂ : ∀ e ∈ C, (∑ M₂ ∈ Ms₂, if e ∈ lift₂ M₂ then p₂ M₂ else 0) = y e := by
        intro e heC
        have hcr := (crosses_iff_one_mem hloop U e).mp (Finset.mem_filter.mp heC).2.1
        have heUc : ∃ v ∈ Uc, v ∈ ends e := by
          obtain ⟨w, hwU, hwe⟩ := hcr.2
          exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, hwe⟩
        have h2 := hp₂_edge ⟨e, heUc⟩
        rw [h2]
        refine Finset.sum_congr rfl fun M₂ _ => ?_
        have hiff : e ∈ lift₂ M₂ ↔ (⟨e, heUc⟩ : {f : E // ∃ v ∈ Uc, v ∈ ends f}) ∈ M₂ := by
          constructor
          · intro hm; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
            have hx_eq : x = ⟨e, heUc⟩ := Subtype.ext hxe
            exact hx_eq ▸ hx
          · intro hm; exact Finset.mem_image_of_mem Subtype.val hm
        simp [hiff]
      have hwt_sum : ∑ t ∈ I, wt t = 1 := by
        have h1 : ∑ t ∈ I, wt t = ∑ e ∈ C, ∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
            if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then p₁ M₁ * p₂ M₂ / y e else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_product _ _ _
        rw [h1]
        have h2 : ∀ e ∈ C, (∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
            if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then p₁ M₁ * p₂ M₂ / y e else 0) = y e := by
          intro e heC
          have hypos : 0 < y e := (Finset.mem_filter.mp heC).2.2
          have hfactor : ∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
              (if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then p₁ M₁ * p₂ M₂ / y e else 0) =
              ((∑ M₁ ∈ Ms₁, if e ∈ lift₁ M₁ then p₁ M₁ else 0) *
                (∑ M₂ ∈ Ms₂, if e ∈ lift₂ M₂ then p₂ M₂ else 0)) / y e := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun M₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun M₂ _ => ?_
            by_cases h1 : e ∈ lift₁ M₁ <;> by_cases h2 : e ∈ lift₂ M₂ <;> simp [h1, h2]
          rw [hfactor, hmarg₁ e heC, hmarg₂ e heC]
          field_simp [hypos.ne']
        rw [Finset.sum_congr rfl h2, hC_sum]
      have hwt_comb : ∑ t ∈ I, wt t • pmIndicator (lift₁ t.2.1 ∪ lift₂ t.2.2) = y := by
        ext f
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hrewrite : (∑ t ∈ I, wt t * pmIndicator (lift₁ t.2.1 ∪ lift₂ t.2.2) f) =
            ∑ e ∈ C, ∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
              if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then
                (p₁ M₁ * p₂ M₂ / y e) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_product _ _ _
        rw [hrewrite]
        by_cases hcr : crosses ends U f
        · -- `f` crosses `U`: for `t ∈ I`, `f ∈ lift₁ M₁ ∪ lift₂ M₂` iff `f = e`!
          by_cases hfpos : 0 < y f
          · have hfC : f ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr, hfpos⟩
            rw [Finset.sum_eq_single f]
            · have hfactor : (∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
                  if f ∈ lift₁ M₁ ∧ f ∈ lift₂ M₂ then
                    (p₁ M₁ * p₂ M₂ / y f) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0) =
                  ((∑ M₁ ∈ Ms₁, if f ∈ lift₁ M₁ then p₁ M₁ else 0) *
                    (∑ M₂ ∈ Ms₂, if f ∈ lift₂ M₂ then p₂ M₂ else 0)) / y f := by
                rw [Finset.sum_mul, Finset.sum_div]
                refine Finset.sum_congr rfl fun M₁ _ => ?_
                rw [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun M₂ _ => ?_
                by_cases h1 : f ∈ lift₁ M₁ <;> by_cases h2 : f ∈ lift₂ M₂ <;> simp [h1, h2]
              rw [hfactor, hmarg₁ f hfC, hmarg₂ f hfC]
              field_simp [hfpos.ne']
            · intro e heC hne
              refine Finset.sum_eq_zero fun M₁ hM₁ => Finset.sum_eq_zero fun M₂ hM₂ => ?_
              split_ifs with h12 hfU
              · exfalso
                rcases Finset.mem_union.mp hfU with hf1 | hf2
                · exact hne (hM₁_has_cross M₁ hM₁ e h12.1 (Finset.mem_filter.mp heC).2.1 f hf1 hcr)
                · -- Symmetric uniqueness in `Ms₂`!
                  obtain ⟨⟨e', he'Uc⟩, he'M, rfl⟩ := Finset.mem_image.mp h12.2
                  obtain ⟨⟨f', hf'Uc⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf2
                  have hpm2 := (hp₂_valid M₂ hM₂).1 none
                  have he_none : none ∈ Sym2.map mapUc (ends e') := by
                    obtain ⟨w, hwU, hwe⟩ := (crosses_iff_one_mem hloop U e').mp (Finset.mem_filter.mp heC).2.1 |>.1
                    exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapUc, Uc, hwU]⟩
                  have hf_none : none ∈ Sym2.map mapUc (ends f') := by
                    obtain ⟨w, hwU, hwf⟩ := (crosses_iff_one_mem hloop U f').mp hcr |>.1
                    exact Sym2.mem_map.mpr ⟨w, hwf, by simp [mapUc, Uc, hwU]⟩
                  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm2
                  have h1' : (⟨e', he'Uc⟩ : {g : E // ∃ u ∈ Uc, u ∈ ends g}) ∈
                      M₂.filter (fun g => none ∈ Sym2.map mapUc (ends g.1)) :=
                    Finset.mem_filter.mpr ⟨he'M, he_none⟩
                  have h2' : (⟨f', hf'Uc⟩ : {g : E // ∃ u ∈ Uc, u ∈ ends g}) ∈
                      M₂.filter (fun g => none ∈ Sym2.map mapUc (ends g.1)) :=
                    Finset.mem_filter.mpr ⟨hf'M, hf_none⟩
                  rw [hg] at h1' h2'
                  exact hne (congr_arg Subtype.val ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm))
              · simp
              · rfl
            · intro h; exact absurd hfC h
          · -- `y f = 0`: every `M₁` with `p₁ M₁ > 0` cannot contain `f`, and same for `M₂`!
            have hyf0 : y f = 0 := le_antisymm (not_lt.mp hfpos) (hy0 f)
            rw [hyf0]
            refine Finset.sum_eq_zero fun e heC => Finset.sum_eq_zero fun M₁ hM₁ =>
              Finset.sum_eq_zero fun M₂ hM₂ => ?_
            split_ifs with h12 hfU
            · have hne : e ≠ f := fun h => hfpos (h ▸ (Finset.mem_filter.mp heC).2.2)
              rcases Finset.mem_union.mp hfU with hf1 | hf2
              · exact absurd (hM₁_has_cross M₁ hM₁ e h12.1 (Finset.mem_filter.mp heC).2.1 f hf1 hcr) hne
              · exfalso
                obtain ⟨⟨e', he'Uc⟩, he'M, rfl⟩ := Finset.mem_image.mp h12.2
                obtain ⟨⟨f', hf'Uc⟩, hf'M, rfl⟩ := Finset.mem_image.mp hf2
                have hpm2 := (hp₂_valid M₂ hM₂).1 none
                have he_none : none ∈ Sym2.map mapUc (ends e') := by
                  obtain ⟨w, hwU, hwe⟩ := (crosses_iff_one_mem hloop U e').mp (Finset.mem_filter.mp heC).2.1 |>.1
                  exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapUc, Uc, hwU]⟩
                have hf_none : none ∈ Sym2.map mapUc (ends f') := by
                  obtain ⟨w, hwU, hwf⟩ := (crosses_iff_one_mem hloop U f').mp hcr |>.1
                  exact Sym2.mem_map.mpr ⟨w, hwf, by simp [mapUc, Uc, hwU]⟩
                obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm2
                have h1' : (⟨e', he'Uc⟩ : {g : E // ∃ u ∈ Uc, u ∈ ends g}) ∈
                    M₂.filter (fun g => none ∈ Sym2.map mapUc (ends g.1)) :=
                  Finset.mem_filter.mpr ⟨he'M, he_none⟩
                have h2' : (⟨f', hf'Uc⟩ : {g : E // ∃ u ∈ Uc, u ∈ ends g}) ∈
                    M₂.filter (fun g => none ∈ Sym2.map mapUc (ends g.1)) :=
                  Finset.mem_filter.mpr ⟨hf'M, hf_none⟩
                rw [hg] at h1' h2'
                exact hne (congr_arg Subtype.val ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm))
            · simp
            · rfl
        · -- `f` does not cross `U`: either internal to `U` or internal to `Uc`!
          by_cases hfU : ∃ v ∈ U, v ∈ ends f
          · have hf_not_Uc : ∀ M₂, f ∉ lift₂ M₂ := by
              intro M₂ hf2
              obtain ⟨⟨f', w, hwUc, hwf⟩, _, hf'eq⟩ := Finset.mem_image.mp hf2
              change f' = f at hf'eq
              rw [hf'eq] at hwf
              exact hcr ((crosses_iff_one_mem hloop U f).mpr ⟨hfU, ⟨w, (Finset.mem_sdiff.mp hwUc).2, hwf⟩⟩)
            have hsimp : ∀ e ∈ C, (∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
                if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then
                  (p₁ M₁ * p₂ M₂ / y e) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0) =
                ∑ M₁ ∈ Ms₁, if e ∈ lift₁ M₁ ∧ f ∈ lift₁ M₁ then p₁ M₁ else 0 := by
              intro e heC
              have hypos : 0 < y e := (Finset.mem_filter.mp heC).2.2
              refine Finset.sum_congr rfl fun M₁ _ => ?_
              by_cases h1 : e ∈ lift₁ M₁ ∧ f ∈ lift₁ M₁
              · rw [if_pos h1]
                have hinner : (∑ M₂ ∈ Ms₂, if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then
                    (p₁ M₁ * p₂ M₂ / y e) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0) =
                    p₁ M₁ * (∑ M₂ ∈ Ms₂, if e ∈ lift₂ M₂ then p₂ M₂ else 0) / y e := by
                  rw [Finset.mul_sum, Finset.sum_div]
                  refine Finset.sum_congr rfl fun M₂ _ => ?_
                  by_cases h2 : e ∈ lift₂ M₂ <;> simp [h1.1, h1.2, h2]
                rw [hinner, hmarg₂ e heC]
                field_simp [hypos.ne']
              · rw [if_neg h1]
                refine Finset.sum_eq_zero fun M₂ _ => ?_
                by_cases he1 : e ∈ lift₁ M₁
                · have hnotf1 : f ∉ lift₁ M₁ := fun hf1 => h1 ⟨he1, hf1⟩
                  simp [he1, hnotf1, hf_not_Uc M₂]
                · simp [he1]
            rw [Finset.sum_congr rfl hsimp, Finset.sum_comm]
            have hsum_e : ∀ M₁ ∈ Ms₁, (∑ e ∈ C, if e ∈ lift₁ M₁ ∧ f ∈ lift₁ M₁ then p₁ M₁ else 0) =
                if f ∈ lift₁ M₁ then p₁ M₁ else 0 := by
              intro M₁ hM₁
              by_cases hf1 : f ∈ lift₁ M₁
              · rw [if_pos hf1]
                -- `M₁` has a unique edge `e₀` incident to `none`; if `y e₀ = 0` then `p₁ M₁ = 0`!
                have hpm1 := (hp₁_valid M₁ hM₁).1 none
                obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm1
                have hg_in : g ∈ M₁.filter (fun e => none ∈ Sym2.map mapU (ends e.1)) := by
                  rw [hg]; exact Finset.mem_singleton_self g
                have hgM : g ∈ M₁ := (Finset.mem_filter.mp hg_in).1
                have hgnone : none ∈ Sym2.map mapU (ends g.1) :=
                  (Finset.mem_filter.mp hg_in).2
                have hg_cross : crosses ends U g.1 := by
                  refine (crosses_iff_one_mem hloop U g.1).mpr ⟨g.2, ?_⟩
                  obtain ⟨w, hwg, hwmap⟩ := Sym2.mem_map.mp hgnone
                  refine ⟨w, fun hwU => ?_, hwg⟩
                  dsimp [mapU] at hwmap; rw [dif_pos hwU] at hwmap; cases hwmap
                by_cases hgpos : 0 < y g.1
                · have hgC : g.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_cross, hgpos⟩
                  have hg_lift : g.1 ∈ lift₁ M₁ := Finset.mem_image_of_mem Subtype.val hgM
                  rw [Finset.sum_eq_single g.1]
                  · simp [hg_lift, hf1]
                  · intro e heC hne
                    rw [if_neg]
                    rintro ⟨he1, _⟩
                    exact hne (hM₁_cross_uniq M₁ hM₁ e heC g.1 hgC he1 hg_lift)
                  · intro h; exact absurd hgC h
                · have hyg0 : y g.1 = 0 := le_antisymm (not_lt.mp hgpos) (hy0 g.1)
                  have hp0 : p₁ M₁ = 0 := by
                    have hsum0 := hp₁_edge g
                    rw [hyg0] at hsum0
                    have hle : p₁ M₁ ≤ ∑ M ∈ Ms₁, if g ∈ M then p₁ M else 0 := by
                      have h1 := Finset.single_le_sum (f := fun M => if g ∈ M then p₁ M else 0)
                        (fun M hM => by split_ifs; exact (hp₁_valid M hM).2; exact le_rfl) hM₁
                      simpa [hgM] using h1
                    linarith [(hp₁_valid M₁ hM₁).2]
                  simp [hp0]
              · simp [hf1]
            rw [Finset.sum_congr rfl hsum_e]
            have h1 := hp₁_edge ⟨f, hfU⟩
            rw [h1]
            refine Finset.sum_congr rfl fun M₁ _ => ?_
            have hiff : f ∈ lift₁ M₁ ↔ (⟨f, hfU⟩ : {e : E // ∃ v ∈ U, v ∈ ends e}) ∈ M₁ := by
              constructor
              · intro hm; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
                have hx_eq : x = ⟨f, hfU⟩ := Subtype.ext hxe
                exact hx_eq ▸ hx
              · intro hm; exact Finset.mem_image_of_mem Subtype.val hm
            simp [hiff]
          · -- Internal to `Uc`!
            have hfUc : ∃ v ∈ Uc, v ∈ ends f := by
              obtain ⟨v, hvf⟩ : ∃ v : V, v ∈ ends f := Sym2.ind (fun a _ => ⟨a, Sym2.mem_mk_left _ _⟩) (ends f)
              exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU => hfU ⟨v, hvU, hvf⟩⟩, hvf⟩
            have hf_not_U : ∀ M₁, f ∉ lift₁ M₁ := by
              intro M₁ hf1
              obtain ⟨⟨_, w, hwU, hwf⟩, _, rfl⟩ := Finset.mem_image.mp hf1
              exact hfU ⟨w, hwU, hwf⟩
            have hsimp : ∀ e ∈ C, (∑ M₁ ∈ Ms₁, ∑ M₂ ∈ Ms₂,
                if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then
                  (p₁ M₁ * p₂ M₂ / y e) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0) =
                ∑ M₂ ∈ Ms₂, if e ∈ lift₂ M₂ ∧ f ∈ lift₂ M₂ then p₂ M₂ else 0 := by
              intro e heC
              have hypos : 0 < y e := (Finset.mem_filter.mp heC).2.2
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun M₂ _ => ?_
              by_cases h2 : e ∈ lift₂ M₂ ∧ f ∈ lift₂ M₂
              · rw [if_pos h2]
                have hinner : (∑ M₁ ∈ Ms₁, if e ∈ lift₁ M₁ ∧ e ∈ lift₂ M₂ then
                    (p₁ M₁ * p₂ M₂ / y e) * (if f ∈ lift₁ M₁ ∪ lift₂ M₂ then 1 else 0) else 0) =
                    (∑ M₁ ∈ Ms₁, if e ∈ lift₁ M₁ then p₁ M₁ else 0) * p₂ M₂ / y e := by
                  rw [Finset.sum_mul, Finset.sum_div]
                  refine Finset.sum_congr rfl fun M₁ _ => ?_
                  by_cases h1 : e ∈ lift₁ M₁ <;> simp [h1, h2.1, h2.2]
                rw [hinner, hmarg₁ e heC]
                field_simp [hypos.ne']
              · rw [if_neg h2]
                refine Finset.sum_eq_zero fun M₁ _ => ?_
                by_cases he2 : e ∈ lift₂ M₂
                · have hnotf2 : f ∉ lift₂ M₂ := fun hf2 => h2 ⟨he2, hf2⟩
                  simp [he2, hnotf2, hf_not_U M₁]
                · simp [he2]
            rw [Finset.sum_congr rfl hsimp, Finset.sum_comm]
            have hsum_e : ∀ M₂ ∈ Ms₂, (∑ e ∈ C, if e ∈ lift₂ M₂ ∧ f ∈ lift₂ M₂ then p₂ M₂ else 0) =
                if f ∈ lift₂ M₂ then p₂ M₂ else 0 := by
              intro M₂ hM₂
              by_cases hf2 : f ∈ lift₂ M₂
              · rw [if_pos hf2]
                have hpm2 := (hp₂_valid M₂ hM₂).1 none
                obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm2
                have hg_in : g ∈ M₂.filter (fun e => none ∈ Sym2.map mapUc (ends e.1)) := by
                  rw [hg]; exact Finset.mem_singleton_self g
                have hgM : g ∈ M₂ := (Finset.mem_filter.mp hg_in).1
                have hgnone : none ∈ Sym2.map mapUc (ends g.1) :=
                  (Finset.mem_filter.mp hg_in).2
                have hg_cross : crosses ends U g.1 := by
                  refine (crosses_iff_one_mem hloop U g.1).mpr ⟨?_, ?_⟩
                  · obtain ⟨w, hwg, hwmap⟩ := Sym2.mem_map.mp hgnone
                    refine ⟨w, ?_, hwg⟩
                    by_contra hwU
                    dsimp [mapUc] at hwmap
                    rw [dif_pos (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩)] at hwmap
                    cases hwmap
                  · obtain ⟨w, hwUc, hwg⟩ := g.2
                    exact ⟨w, (Finset.mem_sdiff.mp hwUc).2, hwg⟩
                by_cases hgpos : 0 < y g.1
                · have hgC : g.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_cross, hgpos⟩
                  have hg_lift : g.1 ∈ lift₂ M₂ := Finset.mem_image_of_mem Subtype.val hgM
                  rw [Finset.sum_eq_single g.1]
                  · simp [hg_lift, hf2]
                  · intro e heC hne
                    rw [if_neg]
                    rintro ⟨he2, _⟩
                    obtain ⟨⟨e', he'Uc⟩, he'M, rfl⟩ := Finset.mem_image.mp he2
                    have he_none : none ∈ Sym2.map mapUc (ends e') := by
                      obtain ⟨w, hwU, hwe⟩ := (crosses_iff_one_mem hloop U e').mp (Finset.mem_filter.mp heC).2.1 |>.1
                      exact Sym2.mem_map.mpr ⟨w, hwe, by simp [mapUc, Uc, hwU]⟩
                    have h1' : (⟨e', he'Uc⟩ : {h : E // ∃ u ∈ Uc, u ∈ ends h}) ∈
                        M₂.filter (fun h => none ∈ Sym2.map mapUc (ends h.1)) :=
                      Finset.mem_filter.mpr ⟨he'M, he_none⟩
                    rw [hg] at h1'
                    exact hne (congr_arg Subtype.val (Finset.mem_singleton.mp h1'))
                  · intro h; exact absurd hgC h
                · have hyg0 : y g.1 = 0 := le_antisymm (not_lt.mp hgpos) (hy0 g.1)
                  have hp0 : p₂ M₂ = 0 := by
                    have hsum0 := hp₂_edge g
                    rw [hyg0] at hsum0
                    have hle : p₂ M₂ ≤ ∑ M ∈ Ms₂, if g ∈ M then p₂ M else 0 := by
                      have h1 := Finset.single_le_sum (f := fun M => if g ∈ M then p₂ M else 0)
                        (fun M hM => by split_ifs; exact (hp₂_valid M hM).2; exact le_rfl) hM₂
                      simpa [hgM] using h1
                    linarith [(hp₂_valid M₂ hM₂).2]
                  simp [hp0]
              · simp [hf2]
            rw [Finset.sum_congr rfl hsum_e]
            have h2 := hp₂_edge ⟨f, hfUc⟩
            rw [h2]
            refine Finset.sum_congr rfl fun M₂ _ => ?_
            have hiff : f ∈ lift₂ M₂ ↔ (⟨f, hfUc⟩ : {e : E // ∃ v ∈ Uc, v ∈ ends e}) ∈ M₂ := by
              constructor
              · intro hm; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
                have hx_eq : x = ⟨f, hfUc⟩ := Subtype.ext hxe
                exact hx_eq ▸ hx
              · intro hm; exact Finset.mem_image_of_mem Subtype.val hm
            simp [hiff]
      rw [← hwt_comb]
      refine (convex_convexHull ℝ (pmIndicators ends)).sum_mem hwt_nn hwt_sum fun t ht => ?_
      refine subset_convexHull ℝ _ ?_
      have ht0 := (Finset.mem_filter.mp ht).1
      have heC := (Finset.mem_product.mp ht0).1
      have hM12 := Finset.mem_product.mp (Finset.mem_product.mp ht0).2
      have h12 := (Finset.mem_filter.mp ht).2
      have hpm := hglue_pm t.2.1 hM12.1 t.2.2 hM12.2 t.1 heC h12.1 h12.2
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm⟩, rfl⟩)
    · -- Case B: No proper tight odd cut → `y` is a single perfect-matching indicator!
      have hno_tight : ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 3 ≤ (Finset.univ \ U).card →
          1 < ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), y e := by
        intro U hUodd hU3 hUc3
        have hge := hy_ext.1.2.2 U hUodd
        have hne : ∑ e ∈ Finset.univ.filter (fun e => crosses ends U e), y e ≠ 1 :=
          fun h => htight ⟨U, hUodd, hU3, hUc3, h⟩
        exact lt_of_le_of_ne hge hne.symm
      obtain ⟨M, hMpm, rfl⟩ := extreme_no_tight_cut_is_pm hloop (hcardV.symm ▸ heven) hy_ext hno_tight
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMpm⟩, rfl⟩))

end MultigraphPerfectMatching

/-- **Lemma 3.3 (`\label{H-edmonds}`):** Nonnegative symmetric weights `w` on unordered pairs
of distinct vertices of a finite set `S` (zero on diagonal) are the edge probabilities of a
random matching on `S` if and only if every vertex has weighted degree at most `1` and every
odd subset `T ⊆ S` has total internal weight at most `(#T - 1) / 2`. -/
theorem lemma_3_3_edmonds {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → α → ℝ) (hsym : ∀ a b, w a b = w b a) (hdiag : ∀ a, w a a = 0) :
    (∃ (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ),
      IsRandomMatching S Ms p ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → matchingEdgeProb Ms p a b = w a b) ↔
    ((∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ w a b) ∧
     (∀ a ∈ S, ∑ b ∈ S.erase a, w a b ≤ 1) ∧
     (∀ T : Finset α, T ⊆ S → Odd T.card →
       (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ ((T.card : ℝ) - 1) / 2)) := by
  constructor
  · -- Direction (→): Necessity.
    rintro ⟨Ms, p, ⟨hMs, hp1⟩, hmarg⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [← hmarg a ha b hb hab]
      exact Finset.sum_nonneg fun M hM => by split_ifs; exact (hMs M hM).2; exact le_rfl
    · intro a ha
      have h1 : ∑ b ∈ S.erase a, w a b =
          ∑ M ∈ Ms, ∑ b ∈ S.erase a, if s(a, b) ∈ M then p M else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← hmarg a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm]
        unfold matchingEdgeProb
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases h : s(a, b) ∈ M <;> simp [h]
      rw [h1, ← hp1]
      refine Finset.sum_le_sum fun M hM => ?_
      have hmatch := (hMs M hM).1
      have hpnn := (hMs M hM).2
      by_cases hex : ∃ b ∈ S.erase a, s(a, b) ∈ M
      · obtain ⟨b₀, hb₀, hmem⟩ := hex
        rw [Finset.sum_eq_single b₀]
        · rw [if_pos hmem]
        · intro b _ hne
          rw [if_neg]
          intro hmem'
          have heq : s(a, b) = s(a, b₀) := by
            by_contra hne_e
            exact hmatch.2 _ hmem' _ hmem hne_e a (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne h
          · exact (Finset.ne_of_mem_erase hb₀) h.symm
        · intro h; exact absurd hb₀ h
      · push Not at hex
        rw [Finset.sum_eq_zero fun b hb => if_neg (hex b hb)]
        exact hpnn
    · intro T hTS hTodd
      have h1 : (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, w a b =
          ∑ M ∈ Ms, p M * ((1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, if s(a, b) ∈ M then (1 : ℝ) else 0) := by
        have hswap : ∑ a ∈ T, ∑ b ∈ T.erase a, w a b =
            ∑ M ∈ Ms, ∑ a ∈ T, ∑ b ∈ T.erase a, if s(a, b) ∈ M then p M else 0 := by
          have : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b =
              ∑ M ∈ Ms, ∑ b ∈ T.erase a, if s(a, b) ∈ M then p M else 0 := fun a ha => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [← hmarg a (hTS ha) b (hTS (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm]
            unfold matchingEdgeProb
            refine Finset.sum_congr rfl fun M _ => ?_
            by_cases h : s(a, b) ∈ M <;> simp [h]
          rw [Finset.sum_congr rfl this, Finset.sum_comm]
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        have hinner : ∑ a ∈ T, ∑ b ∈ T.erase a, (if s(a, b) ∈ M then p M else 0) =
            p M * ∑ a ∈ T, ∑ b ∈ T.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        rw [hinner]; ring
      rw [h1]
      calc ∑ M ∈ Ms, p M * ((1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, if s(a, b) ∈ M then (1 : ℝ) else 0)
          ≤ ∑ M ∈ Ms, p M * (((T.card : ℝ) - 1) / 2) := by
            refine Finset.sum_le_sum fun M hM => mul_le_mul_of_nonneg_left ?_ (hMs M hM).2
            have hmatch := (hMs M hM).1
            let M_T : Finset (Sym2 α) := M.filter (fun e => ∀ x ∈ e, x ∈ T)
            have h2k : 2 * M_T.card ≤ T.card := by
              have hdisj : (M_T : Set (Sym2 α)).PairwiseDisjoint (fun e => T.filter (fun x => x ∈ e)) := by
                intro e₁ he₁ e₂ he₂ hne
                show Disjoint _ _
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                exact hmatch.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne x
                  (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
              have hsub : M_T.biUnion (fun e => T.filter (fun x => x ∈ e)) ⊆ T := by
                intro x hx
                obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
                exact (Finset.mem_filter.mp hx').1
              have h2 : ∀ e ∈ M_T, (T.filter (fun x => x ∈ e)).card = 2 := by
                intro e he
                obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
                have hne : a ≠ b := fun h => (hmatch.1 _ (Finset.mem_filter.mp he).1).1 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
                have haT : a ∈ T := (Finset.mem_filter.mp he).2 a (Sym2.mem_mk_left _ _)
                have hbT : b ∈ T := (Finset.mem_filter.mp he).2 b (Sym2.mem_mk_right _ _)
                have hfilt : T.filter (fun x => x ∈ s(a, b)) = {a, b} := by
                  ext x; simp [Sym2.mem_iff]
                  rintro (rfl | rfl) <;> assumption
                rw [hfilt, Finset.card_pair hne]
              calc 2 * M_T.card = ∑ e ∈ M_T, (T.filter (fun x => x ∈ e)).card := by
                    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
                _ = (M_T.biUnion (fun e => T.filter (fun x => x ∈ e))).card :=
                    (Finset.card_biUnion hdisj).symm
                _ ≤ T.card := Finset.card_le_card hsub
            have hcount : ∑ a ∈ T, ∑ b ∈ T.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) =
                2 * (M_T.card : ℝ) := by
              have h1 : ∀ a ∈ T, ∑ b ∈ T.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) =
                  ∑ e ∈ M_T, if a ∈ e then (1 : ℝ) else 0 := by
                intro a haT
                by_cases hex : ∃ b ∈ T.erase a, s(a, b) ∈ M
                · obtain ⟨b₀, hb₀, hmem⟩ := hex
                  have heT : s(a, b₀) ∈ M_T := Finset.mem_filter.mpr ⟨hmem, fun x hx => by
                    rw [Sym2.mem_iff] at hx
                    rcases hx with rfl | rfl
                    · exact haT
                    · exact Finset.mem_of_mem_erase hb₀⟩
                  rw [Finset.sum_eq_single b₀, if_pos hmem, Finset.sum_eq_single (s(a, b₀)),
                    if_pos (Sym2.mem_mk_left _ _)]
                  · intro e heM hne
                    rw [if_neg]
                    intro hae
                    exact hmatch.2 e (Finset.mem_filter.mp heM).1 _ hmem hne a hae (Sym2.mem_mk_left _ _)
                  · intro h; exact absurd heT h
                  · intro b _ hne
                    rw [if_neg]
                    intro hmem'
                    have heq : s(a, b) = s(a, b₀) := by
                      by_contra hne_e
                      exact hmatch.2 _ hmem' _ hmem hne_e a (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                    · exact hne h
                    · exact (Finset.ne_of_mem_erase hb₀) h.symm
                  · intro h; exact absurd hb₀ h
                · push Not at hex
                  rw [Finset.sum_eq_zero fun b hb => if_neg (hex b hb)]
                  symm
                  refine Finset.sum_eq_zero fun e he => ?_
                  rw [if_neg]
                  intro hae
                  obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) e
                  have hne : x ≠ y := fun h => (hmatch.1 _ (Finset.mem_filter.mp he).1).1 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
                  rw [Sym2.mem_iff] at hae
                  rcases hae with rfl | rfl
                  · exact hex y (Finset.mem_erase.mpr ⟨hne.symm, (Finset.mem_filter.mp he).2 y (Sym2.mem_mk_right _ _)⟩)
                      (Finset.mem_filter.mp he).1
                  · exact hex x (Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp he).2 x (Sym2.mem_mk_left _ _)⟩)
                      (by rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp he).1)
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              have h2 : ∀ e ∈ M_T, (∑ a ∈ T, if a ∈ e then (1 : ℝ) else 0) = 2 := by
                intro e he
                obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
                have hne : a ≠ b := fun h => (hmatch.1 _ (Finset.mem_filter.mp he).1).1 (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
                have haT : a ∈ T := (Finset.mem_filter.mp he).2 a (Sym2.mem_mk_left _ _)
                have hbT : b ∈ T := (Finset.mem_filter.mp he).2 b (Sym2.mem_mk_right _ _)
                have hfilt : T.filter (fun x => x ∈ s(a, b)) = {a, b} := by
                  ext x; simp [Sym2.mem_iff]
                  rintro (rfl | rfl) <;> assumption
                rw [Finset.sum_boole, hfilt, Finset.card_pair hne]; norm_num
              rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hcount]
            have h2k_odd : 2 * M_T.card + 1 ≤ T.card := by
              rcases hTodd with ⟨m, hm⟩; omega
            have hreal : (2 * M_T.card + 1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2k_odd
            linarith
        _ = (∑ M ∈ Ms, p M) * (((T.card : ℝ) - 1) / 2) := (Finset.sum_mul _ _ _).symm
        _ = ((T.card : ℝ) - 1) / 2 := by rw [hp1, one_mul]
  · -- Direction (←): Sufficiency via graph doubling into `V = Fin m ⊕ Fin m`!
    rintro ⟨hw_nn, hw_deg, hw_odd⟩
    let m := S.card
    let eS : Fin m ≃ S := S.equivFin.symm
    let V := Fin m ⊕ Fin m
    let EdgePair := {e : Sym2 (Fin m) // ¬ e.IsDiag}
    let E := EdgePair ⊕ EdgePair ⊕ Fin m
    let ends : E → Sym2 V := fun e =>
      match e with
      | Sum.inl ⟨p, _⟩ => Sym2.map Sum.inl p
      | Sum.inr (Sum.inl ⟨p, _⟩) => Sym2.map Sum.inr p
      | Sum.inr (Sum.inr i) => s(Sum.inl i, Sum.inr i)
    have hloop : ∀ e : E, ¬ (ends e).IsDiag := by
      intro e
      rcases e with ⟨p, hp⟩ | ⟨p, hp⟩ | i
      · obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
        show ¬ (s(Sum.inl a, Sum.inl b) : Sym2 V).IsDiag
        rw [Sym2.mk_isDiag_iff, Sum.inl.injEq]
        exact fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
        show ¬ (s(Sum.inr a, Sum.inr b) : Sym2 V).IsDiag
        rw [Sym2.mk_isDiag_iff, Sum.inr.injEq]
        exact fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · simp [ends, Sym2.mk_isDiag_iff]
    let wPair : Sym2 (Fin m) → ℝ := Sym2.lift ⟨fun i j => w (eS i).1 (eS j).1, fun i j => hsym _ _⟩
    let degS : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, w (eS i).1 (eS j).1
    have hdegS_eq : ∀ i : Fin m, degS i = ∑ b ∈ S.erase (eS i).1, w (eS i).1 b := by
      intro i
      refine Finset.sum_bij (fun j _ => (eS j).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        refine Finset.mem_erase.mpr ⟨?_, (eS j).2⟩
        intro h
        exact Finset.ne_of_mem_erase hj (eS.injective (Subtype.ext h))
      · intro a _ b _ h; exact eS.injective (Subtype.ext h)
      · intro b hb
        refine ⟨eS.symm ⟨b, Finset.mem_of_mem_erase hb⟩, ?_, by simp⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have := congr_arg (fun x => (eS x).1) h
        simp only [Equiv.apply_symm_apply] at this
        exact Finset.ne_of_mem_erase hb this
    let x : E → ℝ := fun e =>
      match e with
      | Sum.inl ⟨p, _⟩ => wPair p
      | Sum.inr (Sum.inl ⟨p, _⟩) => wPair p
      | Sum.inr (Sum.inr i) => 1 - degS i
    have hx_pm : InPM ends x := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rcases e with ⟨p, hp⟩ | ⟨p, hp⟩ | i
        · obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
          have hab : a ≠ b := fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          exact hw_nn _ (eS a).2 _ (eS b).2 (fun h => hab (eS.injective (Subtype.ext h)))
        · obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
          have hab : a ≠ b := fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          exact hw_nn _ (eS a).2 _ (eS b).2 (fun h => hab (eS.injective (Subtype.ext h)))
        · dsimp [x]; rw [hdegS_eq]; linarith [hw_deg (eS i).1 (eS i).2]
      · -- Every vertex `v ∈ V` has weighted degree `degS i + (1 - degS i) = 1`.
        intro v
        have hsum_split : ∀ f : E → ℝ, ∑ e : E, f e =
            (∑ p : EdgePair, f (Sum.inl p)) +
            ((∑ p : EdgePair, f (Sum.inr (Sum.inl p))) +
             (∑ j : Fin m, f (Sum.inr (Sum.inr j)))) := fun f => by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hdeg_pair : ∀ i : Fin m,
            (∑ p : EdgePair, if i ∈ p.1 then wPair p.1 else 0) = degS i := by
          intro i
          rw [← Finset.sum_filter]
          dsimp [degS]
          refine Finset.sum_bij (fun p hp =>
            (exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (Finset.mem_filter.mp hp).2).choose) ?_ ?_ ?_ ?_
          · intro p hp
            have hspec := (exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (Finset.mem_filter.mp hp).2).choose_spec.1
            exact Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ _⟩
          · intro p₁ hp₁ p₂ hp₂ h
            have h1 := (exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (Finset.mem_filter.mp hp₁).2).choose_spec.1.2
            have h2 := (exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (Finset.mem_filter.mp hp₂).2).choose_spec.1.2
            exact Subtype.ext (h1.trans (h ▸ h2.symm))
          · intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            let p : EdgePair := ⟨s(i, j), fun h => hji (Sym2.mk_isDiag_iff.mp h).symm⟩
            refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩, ?_⟩
            have huniq := exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (e := p) (v := i) (Sym2.mem_mk_left _ _)
            exact (huniq.choose_spec.2 j ⟨hji, rfl⟩).symm
          · intro p hp
            have h1 := (exists_otherEnd (ends := fun q : EdgePair => q.1) (fun q => q.2)
              (Finset.mem_filter.mp hp).2).choose_spec.1.2
            exact congr_arg wPair h1
        rw [Finset.sum_filter, hsum_split]
        rcases v with i | i
        · have h1 : (∑ p : EdgePair, if Sum.inl i ∈ ends (Sum.inl p) then x (Sum.inl p) else 0) = degS i := by
            rw [← hdeg_pair i]
            refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
            have hiff : (Sum.inl i : V) ∈ Sym2.map (Sum.inl : Fin m → V) p ↔ i ∈ p := by
              constructor
              · intro h; obtain ⟨a, ha, hai⟩ := Sym2.mem_map.mp h
                exact (Sum.inl.inj hai) ▸ ha
              · intro h; exact Sym2.mem_map.mpr ⟨i, h, rfl⟩
            dsimp [ends, x]
            simp [hiff]
          have h2 : (∑ p : EdgePair, if Sum.inl i ∈ ends (Sum.inr (Sum.inl p)) then x (Sum.inr (Sum.inl p)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => if_neg ?_
            intro h; obtain ⟨_, _, hne⟩ := Sym2.mem_map.mp h; cases hne
          have h3 : (∑ j : Fin m, if Sum.inl i ∈ ends (Sum.inr (Sum.inr j)) then x (Sum.inr (Sum.inr j)) else 0) = 1 - degS i := by
            rw [Finset.sum_eq_single i]
            · simp [ends, x]
            · intro j _ hne
              rw [if_neg]; simp [ends, Sym2.mem_iff, hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h1, h2, h3]; ring
        · have h1 : (∑ p : EdgePair, if Sum.inr i ∈ ends (Sum.inl p) then x (Sum.inl p) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => if_neg ?_
            intro h; obtain ⟨_, _, hne⟩ := Sym2.mem_map.mp h; cases hne
          have h2 : (∑ p : EdgePair, if Sum.inr i ∈ ends (Sum.inr (Sum.inl p)) then x (Sum.inr (Sum.inl p)) else 0) = degS i := by
            rw [← hdeg_pair i]
            refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
            have hiff : (Sum.inr i : V) ∈ Sym2.map (Sum.inr : Fin m → V) p ↔ i ∈ p := by
              constructor
              · intro h; obtain ⟨a, ha, hai⟩ := Sym2.mem_map.mp h
                exact (Sum.inr.inj hai) ▸ ha
              · intro h; exact Sym2.mem_map.mpr ⟨i, h, rfl⟩
            dsimp [ends, x]
            simp [hiff]
          have h3 : (∑ j : Fin m, if Sum.inr i ∈ ends (Sum.inr (Sum.inr j)) then x (Sum.inr (Sum.inr j)) else 0) = 1 - degS i := by
            rw [Finset.sum_eq_single i]
            · simp [ends, x]
            · intro j _ hne
              rw [if_neg]; simp [ends, Sym2.mem_iff, hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h1, h2, h3]; ring
      · -- Odd cuts of `V = Fin m ⊕ Fin m`.
        intro U hUodd
        let A : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inl i ∈ U)
        let B : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inr i ∈ U)
        let C : Finset (Fin m) := symmDiff A B
        have hUcard : U.card = A.card + B.card := by
          have h1 : U = A.image Sum.inl ∪ B.image Sum.inr := by
            ext v
            rcases v with i | i
            · simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h; exact Or.inl ⟨i, h, rfl⟩
              · rintro (⟨a, ha, h⟩ | ⟨_, _, h⟩); cases h; exact ha; cases h
            · simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h; exact Or.inr ⟨i, h, rfl⟩
              · rintro (⟨_, _, h⟩ | ⟨a, ha, h⟩); cases h; cases h; exact ha
          have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv2
            cases h
          rw [h1, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
        have hCodd : Odd C.card := by
          have h1 : C = (A \ B) ∪ (B \ A) := rfl
          have hdisj : Disjoint (A \ B) (B \ A) :=
            Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          have hAB1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
          have hAB2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
          have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
          have hCcard : C.card + 2 * (A ∩ B).card = U.card := by
            rw [h1, Finset.card_union_of_disjoint hdisj]; omega
          rcases hUodd with ⟨k, hk⟩
          exact ⟨k - (A ∩ B).card, by omega⟩
        have hsum_split : ∀ f : E → ℝ, ∑ e : E, f e =
            (∑ p : EdgePair, f (Sum.inl p)) +
            ((∑ p : EdgePair, f (Sum.inr (Sum.inl p))) +
             (∑ j : Fin m, f (Sum.inr (Sum.inr j)))) := fun f => by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        let crossesF (D : Finset (Fin m)) (p : EdgePair) : Prop :=
          ∃ a ∈ D, ∃ b ∉ D, p.1 = s(a, b)
        have hcr_inl : ∀ p : EdgePair, crosses ends U (Sum.inl p) ↔ crossesF A p := by
          rintro ⟨p, hp⟩
          constructor
          · rintro ⟨u, huU, v, hvU, heq⟩
            obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
            change s(Sum.inl a, Sum.inl b) = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩, b,
                fun hb => hvU (Finset.mem_filter.mp hb).2, rfl⟩
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩, a,
                fun ha => hvU (Finset.mem_filter.mp ha).2, Sym2.eq_swap⟩
          · rintro ⟨a, haA, b, hbA, hp_eq⟩
            refine ⟨Sum.inl a, (Finset.mem_filter.mp haA).2, Sum.inl b,
              fun h => hbA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), ?_⟩
            change Sym2.map Sum.inl p = s(Sum.inl a, Sum.inl b)
            change p = s(a, b) at hp_eq
            rw [hp_eq]; rfl
        have hcr_inr : ∀ p : EdgePair, crosses ends U (Sum.inr (Sum.inl p)) ↔ crossesF B p := by
          rintro ⟨p, hp⟩
          constructor
          · rintro ⟨u, huU, v, hvU, heq⟩
            obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
            change s(Sum.inr a, Sum.inr b) = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩, b,
                fun hb => hvU (Finset.mem_filter.mp hb).2, rfl⟩
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩, a,
                fun ha => hvU (Finset.mem_filter.mp ha).2, Sym2.eq_swap⟩
          · rintro ⟨a, haB, b, hbB, hp_eq⟩
            refine ⟨Sum.inr a, (Finset.mem_filter.mp haB).2, Sum.inr b,
              fun h => hbB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), ?_⟩
            change Sym2.map Sum.inr p = s(Sum.inr a, Sum.inr b)
            change p = s(a, b) at hp_eq
            rw [hp_eq]; rfl
        have hcr_twin : ∀ i : Fin m, crosses ends U (Sum.inr (Sum.inr i)) ↔ i ∈ C := by
          intro i
          simp only [crosses, ends, Sym2.eq_iff, C, Finset.mem_symmDiff, A, B, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨hu, hv⟩
            · exact Or.inr ⟨hu, hv⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨Sum.inl i, h1, Sum.inr i, h2, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨Sum.inr i, h1, Sum.inl i, h2, Or.inr ⟨rfl, rfl⟩⟩
        have hcr_AB_ge_C : ∀ p : EdgePair,
            (if crossesF C p then wPair p.1 else 0) ≤
              (if crossesF A p then wPair p.1 else 0) + (if crossesF B p then wPair p.1 else 0) := by
          intro p
          have hwp : 0 ≤ wPair p.1 := by
            obtain ⟨a, b, hab⟩ : ∃ a b, p.1 = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p.1
            have hne : a ≠ b := fun h => p.2 (hab ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl)
            rw [hab]
            exact hw_nn _ (eS a).2 _ (eS b).2 (fun h => hne (eS.injective (Subtype.ext h)))
          by_cases hC : crossesF C p
          · obtain ⟨a, haC, b, hbC, hp⟩ := hC
            have hAB : crossesF A p ∨ crossesF B p := by
              rw [Finset.mem_symmDiff] at haC hbC
              by_cases hbA : b ∈ A
              · have hbB : b ∈ B := by tauto
                rcases haC with ⟨_, haB⟩ | ⟨_, haA⟩
                · exact Or.inr ⟨b, hbB, a, haB, by rw [hp, Sym2.eq_swap]⟩
                · exact Or.inl ⟨b, hbA, a, haA, by rw [hp, Sym2.eq_swap]⟩
              · have hbB : b ∉ B := by tauto
                rcases haC with ⟨haA, _⟩ | ⟨haB, _⟩
                · exact Or.inl ⟨a, haA, b, hbA, hp⟩
                · exact Or.inr ⟨a, haB, b, hbB, hp⟩
            rcases hAB with hA | hB
            · rw [if_pos ⟨a, haC, b, hbC, hp⟩, if_pos hA]; split_ifs <;> linarith
            · rw [if_pos ⟨a, haC, b, hbC, hp⟩, if_pos hB]; split_ifs <;> linarith
          · rw [if_neg hC]; split_ifs <;> linarith
        have hcut_C_eq : (∑ p : EdgePair, if crossesF C p then wPair p.1 else 0) =
            ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, w (eS i).1 (eS j).1 := by
          rw [← Finset.sum_filter, ← Finset.sum_product']
          refine Finset.sum_bij (fun p hp =>
            let h := (Finset.mem_filter.mp hp).2
            (h.choose, h.choose_spec.2.choose)) ?_ ?_ ?_ ?_
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact Finset.mem_product.mpr ⟨h.choose_spec.1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.choose_spec.2.choose_spec.1⟩⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2.choose_spec.2.choose_spec.2
            have h2 := (Finset.mem_filter.mp hp₂).2.choose_spec.2.choose_spec.2
            dsimp only at heq
            have ha := congr_arg Prod.fst heq
            have hb := congr_arg Prod.snd heq
            dsimp only at ha hb
            have hs : s((Finset.mem_filter.mp hp₁).2.choose, (Finset.mem_filter.mp hp₁).2.choose_spec.2.choose) =
                s((Finset.mem_filter.mp hp₂).2.choose, (Finset.mem_filter.mp hp₂).2.choose_spec.2.choose) := by
              congr 1
            exact Subtype.ext (h1.trans (hs.trans h2.symm))
          · rintro ⟨i, j⟩ hij
            obtain ⟨hiC, hjC⟩ := Finset.mem_product.mp hij
            have hjnotC : j ∉ C := (Finset.mem_sdiff.mp hjC).2
            have hij_ne : i ≠ j := fun h => hjnotC (h ▸ hiC)
            let p : EdgePair := ⟨s(i, j), fun h => hij_ne (Sym2.mk_isDiag_iff.mp h)⟩
            have hpcr : crossesF C p := ⟨i, hiC, j, hjnotC, rfl⟩
            refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpcr⟩, ?_⟩
            have hspec := hpcr.choose_spec.2.choose_spec.2
            dsimp only [p] at hspec
            rw [Sym2.eq_iff] at hspec
            rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1.symm h2.symm
            · exfalso; exact hjnotC (h2 ▸ hpcr.choose_spec.1)
          · intro p hp
            have h := (Finset.mem_filter.mp hp).2
            exact congr_arg wPair h.choose_spec.2.choose_spec.2
        have hdeg_split : ∑ i ∈ C, degS i =
            (∑ i ∈ C, ∑ j ∈ C.erase i, w (eS i).1 (eS j).1) +
            (∑ i ∈ C, ∑ j ∈ Finset.univ \ C, w (eS i).1 (eS j).1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hiC => ?_
          dsimp [degS]
          have hdisj : Disjoint (C.erase i) (Finset.univ \ C) :=
            Finset.disjoint_left.mpr fun j hj1 hj2 =>
              (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
          have hunion : Finset.univ.erase i = (C.erase i) ∪ (Finset.univ \ C) := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff, true_and]
            by_cases hjC : j ∈ C
            · simp [hjC]
            · simp only [hjC, and_false, not_false_eq_true, or_true, iff_true]
              intro h; exact hjC (h ▸ hiC)
          rw [hunion, Finset.sum_union hdisj]
        let T : Finset α := C.image (fun i => (eS i).1)
        have hTS : T ⊆ S := by
          intro a ha
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact (eS i).2
        have hTcard : T.card = C.card :=
          Finset.card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h))
        have hTsum : ∑ a ∈ T, ∑ b ∈ T.erase a, w a b =
            ∑ i ∈ C, ∑ j ∈ C.erase i, w (eS i).1 (eS j).1 := by
          rw [Finset.sum_image (fun a _ b _ h => eS.injective (Subtype.ext h))]
          refine Finset.sum_congr rfl fun i _ => ?_
          have herase : T.erase (eS i).1 = (C.erase i).image (fun j => (eS j).1) := by
            ext b
            simp only [Finset.mem_erase, Finset.mem_image, T]
            constructor
            · rintro ⟨hne, j, hjC, rfl⟩
              exact ⟨j, ⟨fun h => hne (by rw [h]), hjC⟩, rfl⟩
            · rintro ⟨j, ⟨hji, hjC⟩, rfl⟩
              exact ⟨fun h => hji (eS.injective (Subtype.ext h)), j, hjC, rfl⟩
          rw [herase, Finset.sum_image (fun a _ b _ h => eS.injective (Subtype.ext h))]
        have hodd_T := hw_odd T hTS (hTcard.symm ▸ hCodd)
        rw [hTcard, hTsum] at hodd_T
        rw [Finset.sum_filter, hsum_split]
        have hA_eq : (∑ p : EdgePair, if crosses ends U (Sum.inl p) then x (Sum.inl p) else 0) =
            ∑ p : EdgePair, if crossesF A p then wPair p.1 else 0 :=
          Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by simp [hcr_inl, x]
        have hB_eq : (∑ p : EdgePair, if crosses ends U (Sum.inr (Sum.inl p)) then x (Sum.inr (Sum.inl p)) else 0) =
            ∑ p : EdgePair, if crossesF B p then wPair p.1 else 0 :=
          Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by simp [hcr_inr, x]
        have hTwin_eq : (∑ i : Fin m, if crosses ends U (Sum.inr (Sum.inr i)) then x (Sum.inr (Sum.inr i)) else 0) =
            (C.card : ℝ) - ∑ i ∈ C, degS i := by
          have : (∑ i : Fin m, if crosses ends U (Sum.inr (Sum.inr i)) then x (Sum.inr (Sum.inr i)) else 0) =
              ∑ i ∈ C, (1 - degS i) := by
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun i : Fin m => crosses ends U (Sum.inr (Sum.inr i))) = C := by
              ext i; simp [hcr_twin]
            rw [hfilt]
          rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hA_eq, hB_eq, hTwin_eq]
        have hge_C : (∑ p : EdgePair, if crossesF C p then wPair p.1 else 0) ≤
            (∑ p : EdgePair, if crossesF A p then wPair p.1 else 0) +
            (∑ p : EdgePair, if crossesF B p then wPair p.1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => hcr_AB_ge_C p
        rw [hcut_C_eq] at hge_C
        linarith
    -- Apply Edmonds' perfect-matching theorem to `(V, E, ends, x)`.
    have hVcard : Fintype.card V = 2 * m := by simp [V, two_mul]
    have hVeven : Even (2 * m) := ⟨m, by omega⟩
    obtain ⟨Ms₀, p₀, hp₀_valid, hp₀_sum, hp₀_edge⟩ :=
      mem_convexHull_pmIndicators_elim (edmonds_perfect_matching (2 * m) hVeven ends hloop hVcard x hx_pm)
    -- Restrict each perfect matching `M : Finset E` to its Copy-1 edges on `S`.
    let projEdge (e : E) : Option (Sym2 α) :=
      match e with
      | Sum.inl ⟨p, _⟩ => some (Sym2.map (fun i => (eS i).1) p)
      | _ => none
    let proj (M : Finset E) : Finset (Sym2 α) := M.biUnion fun e =>
      match projEdge e with
      | some q => {q}
      | none => ∅
    have hproj_mem : ∀ (M : Finset E) (i j : Fin m) (hne : i ≠ j),
        s((eS i).1, (eS j).1) ∈ proj M ↔
          Sum.inl ⟨s(i, j), fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩ ∈ M := by
      intro M i j hne
      simp only [proj, Finset.mem_biUnion]
      constructor
      · rintro ⟨e, heM, hmem⟩
        rcases e with ⟨p, hp⟩ | ⟨p, hp⟩ | k
        · simp only [projEdge, Finset.mem_singleton] at hmem
          obtain ⟨a, b, hab⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
          rw [hab] at hmem
          change s((eS i).1, (eS j).1) = s((eS a).1, (eS b).1) at hmem
          rw [Sym2.eq_iff] at hmem
          have hp_eq : p = s(i, j) := by
            rw [hab]
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi : a = i := eS.injective (Subtype.ext h1.symm)
              have hj : b = j := eS.injective (Subtype.ext h2.symm)
              rw [hi, hj]
            · have hi : a = j := eS.injective (Subtype.ext h2.symm)
              have hj : b = i := eS.injective (Subtype.ext h1.symm)
              rw [hi, hj, Sym2.eq_swap]
          have : (⟨p, hp⟩ : EdgePair) = ⟨s(i, j), fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩ :=
            Subtype.ext hp_eq
          rwa [← this]
        · simp [projEdge] at hmem
        · simp [projEdge] at hmem
      · intro hmem
        exact ⟨Sum.inl ⟨s(i, j), fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩, hmem, by simp [projEdge]⟩
    have hproj_match : ∀ M : Finset E, IsPerfMatching ends M → IsMatchingOn S (proj M) := by
      intro M hM
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨e, _, hmem⟩ := Finset.mem_biUnion.mp hq
        rcases e with ⟨p, hp⟩ | _ | _
        · simp only [projEdge, Finset.mem_singleton] at hmem
          subst hmem
          obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) p
          have hab : a ≠ b := fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          refine ⟨?_, fun y hy => ?_⟩
          · show ¬ (s((eS a).1, (eS b).1) : Sym2 α).IsDiag
            rw [Sym2.mk_isDiag_iff]
            exact fun h => hab (eS.injective (Subtype.ext h))
          · change y ∈ s((eS a).1, (eS b).1) at hy
            rw [Sym2.mem_iff] at hy
            rcases hy with rfl | rfl
            · exact (eS a).2
            · exact (eS b).2
        · simp [projEdge] at hmem
        · simp [projEdge] at hmem
      · intro q₁ hq₁ q₂ hq₂ hne y hy₁ hy₂
        obtain ⟨e₁, he₁M, hmem₁⟩ := Finset.mem_biUnion.mp hq₁
        obtain ⟨e₂, he₂M, hmem₂⟩ := Finset.mem_biUnion.mp hq₂
        rcases e₁ with ⟨p₁, hp₁⟩ | _ | _
        · rcases e₂ with ⟨p₂, hp₂⟩ | _ | _
          · simp only [projEdge, Finset.mem_singleton] at hmem₁ hmem₂
            subst hmem₁; subst hmem₂
            obtain ⟨i₁, hi₁, hy₁'⟩ := Sym2.mem_map.mp hy₁
            obtain ⟨i₂, hi₂, hy₂'⟩ := Sym2.mem_map.mp hy₂
            have hi12 : i₁ = i₂ := eS.injective (Subtype.ext (hy₁'.trans hy₂'.symm))
            subst hi12
            have hpm := hM (Sum.inl i₁)
            have h1 : Sum.inl ⟨p₁, hp₁⟩ ∈ M.filter (fun e => Sum.inl i₁ ∈ ends e) :=
              Finset.mem_filter.mpr ⟨he₁M, Sym2.mem_map.mpr ⟨i₁, hi₁, rfl⟩⟩
            have h2 : Sum.inl ⟨p₂, hp₂⟩ ∈ M.filter (fun e => Sum.inl i₁ ∈ ends e) :=
              Finset.mem_filter.mpr ⟨he₂M, Sym2.mem_map.mpr ⟨i₁, hi₂, rfl⟩⟩
            obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hpm
            rw [hg] at h1 h2
            have heq : (Sum.inl ⟨p₁, hp₁⟩ : E) = (Sum.inl ⟨p₂, hp₂⟩ : E) :=
              (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
            have hp_eq : p₁ = p₂ := congr_arg Subtype.val (Sum.inl.inj heq)
            exact hne (by rw [hp_eq])
          · simp [projEdge] at hmem₂
          · simp [projEdge] at hmem₂
        · simp [projEdge] at hmem₁
        · simp [projEdge] at hmem₁
    let Ms : Finset (Finset (Sym2 α)) := Ms₀.image proj
    let p : Finset (Sym2 α) → ℝ := fun N => ∑ M ∈ Ms₀.filter (fun M => proj M = N), p₀ M
    refine ⟨Ms, p, ⟨?_, ?_⟩, ?_⟩
    · intro N hN
      obtain ⟨M, hMMs₀, rfl⟩ := Finset.mem_image.mp hN
      refine ⟨hproj_match M (hp₀_valid M hMMs₀).1, ?_⟩
      exact Finset.sum_nonneg fun M' hM' => (hp₀_valid M' (Finset.mem_filter.mp hM').1).2
    · rw [← hp₀_sum]
      exact Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_image_of_mem _ hM) p₀
    · intro a ha b hb hab
      let i : Fin m := eS.symm ⟨a, ha⟩
      let j : Fin m := eS.symm ⟨b, hb⟩
      have hij : i ≠ j := fun h => hab (by
        have := congr_arg (fun k => (eS k).1) h
        simpa [i, j] using this)
      let e₀ : E := Sum.inl ⟨s(i, j), fun h => hij (Sym2.mk_isDiag_iff.mp h)⟩
      have ha_eq : (eS i).1 = a := by simp [i]
      have hb_eq : (eS j).1 = b := by simp [j]
      have h1 : ∑ N ∈ Ms, (if s(a, b) ∈ N then p N else 0) =
          ∑ N ∈ Ms, ∑ M ∈ Ms₀.filter (fun M => proj M = N), if e₀ ∈ M then p₀ M else 0 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        by_cases hN : s(a, b) ∈ N
        · rw [if_pos hN]
          refine Finset.sum_congr rfl fun M hM => ?_
          have hproj_eq : proj M = N := (Finset.mem_filter.mp hM).2
          have he₀_mem : e₀ ∈ M := by
            rw [← hproj_mem M i j hij, ha_eq, hb_eq, hproj_eq]
            exact hN
          rw [if_pos he₀_mem]
        · rw [if_neg hN]
          symm
          refine Finset.sum_eq_zero fun M hM => ?_
          have hproj_eq : proj M = N := (Finset.mem_filter.mp hM).2
          rw [if_neg]
          intro he₀_mem
          apply hN
          rw [← hproj_eq, ← ha_eq, ← hb_eq, hproj_mem M i j hij]
          exact he₀_mem
      have h0 : matchingEdgeProb Ms p a b = ∑ N ∈ Ms, if s(a, b) ∈ N then p N else 0 := by
        unfold matchingEdgeProb
        refine Finset.sum_congr rfl fun N _ => ?_
        by_cases h : s(a, b) ∈ N <;> simp [h]
      rw [h0, h1, Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_image_of_mem _ hM)
        (fun M => if e₀ ∈ M then p₀ M else 0), ← hp₀_edge e₀]
      simp [e₀, x, wPair, ha_eq, hb_eq]

end PairOverlaps.Edmonds
