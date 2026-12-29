-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.Steps
public import PairOverlaps.ShortPair
public import PairOverlaps.Seven
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Abel

/-!
# Appendix E: Strictness for Extreme Points (`n ∈ {3, 5, 7}`)

Proves `theorem_1_2_part1_strict`: for odd `T ⊆ S` with `3 ≤ #T ≤ 7` and `T ⊆ ext(K)`,
`w(T) < (#T - 1) / 2`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Strict

private abbrev Point (d : ℕ) := Fin d → ℝ

private theorem short_symm {d : ℕ} {K : Set (Point d)} {x y : Point d}
    (h : IsShortPair K x y) : IsShortPair K y x := by
  obtain ⟨hne, a, ha, b, hb, hab⟩ := h
  refine ⟨hne.symm, b, hb, a, ha, ?_⟩
  change a - b = (2 : ℝ) • (x - y) at hab
  change b - a = (2 : ℝ) • (y - x)
  rw [← neg_sub a b, hab, ← smul_neg, neg_sub]

private theorem short_pair_card_three {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hcard : T.card = 3) :
    AtMostOneShortPair K (T : Set (Point d)) := by
  intro a ha b hb c hc e he hab hce
  change a ∈ T at ha
  change b ∈ T at hb
  change c ∈ T at hc
  change e ∈ T at he
  by_cases hac : a = c
  · subst c
    have hbe := Steps.short_pairs_disjoint hK hT hNo ha hb he hab hce
    rw [hbe]
  by_cases hae : a = e
  · subst e
    have hbc := Steps.short_pairs_disjoint hK hT hNo ha hb hc hab (short_symm hce)
    subst c
    ext x
    simp [or_comm]
  by_cases hbc : b = c
  · subst c
    have hae' := Steps.short_pairs_disjoint hK hT hNo hb ha he (short_symm hab) hce
    subst e
    ext x
    simp [or_comm]
  by_cases hbe : b = e
  · subst e
    have hac' := Steps.short_pairs_disjoint hK hT hNo hb ha hc
      (short_symm hab) (short_symm hce)
    rw [hac']
  have hs : ({a, b, c, e} : Finset (Point d)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact he
  have hfour : ({a, b, c, e} : Finset (Point d)).card = 4 := by
    simp [hab.1, hce.1, hac, hae, hbc, hbe]
  have hle := Finset.card_le_card hs
  omega

private theorem exists_unpaired {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (A : Finset (Point d)) (hAT : A ⊆ T) (hOdd : Odd A.card) :
    ∃ z ∈ A, ∀ y ∈ A, ¬ IsShortPair K z y := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨k, hk⟩ := hOdd
    have hpos : 0 < A.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    by_cases hp : ∃ y ∈ A, IsShortPair K x y
    · obtain ⟨y, hy, hxy⟩ := hp
      have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hxy.1.symm, hy⟩
      let B := (A.erase x).erase y
      have hBA : B ⊆ A := by
        intro a ha
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
      have hss : B ⊂ A := by
        refine ⟨hBA, ?_⟩
        intro h
        have hm : x ∈ A.erase x := Finset.mem_of_mem_erase (h hx)
        exact Finset.notMem_erase x A hm
      have hcard : B.card = A.card - 1 - 1 := by
        dsimp [B]
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
      have htwo : 2 ≤ A.card := by
        have h1 := Finset.card_pos.mpr ⟨y, hy'⟩
        rw [Finset.card_erase_of_mem hx] at h1
        omega
      have hBo : Odd B.card := by
        refine ⟨k - 1, ?_⟩
        omega
      obtain ⟨z, hz, hz'⟩ := ih B hss (fun _ h => hAT (hBA h)) hBo
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
      refine ⟨z, hBA hz, ?_⟩
      intro w hw hzw
      by_cases hwx : w = x
      · subst w
        exact hzy (Steps.short_pairs_disjoint hK hT hNo
          (hAT hx) (hAT (hBA hz)) (hAT hy) (short_symm hzw) hxy)
      by_cases hwy : w = y
      · subst w
        exact hzx (Steps.short_pairs_disjoint hK hT hNo
          (hAT hy) (hAT (hBA hz)) (hAT hx) (short_symm hzw) (short_symm hxy))
      exact hz' w (Finset.mem_erase.mpr
        ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩) hzw
    · refine ⟨x, hx, ?_⟩
      intro y hy hxy
      exact hp ⟨y, hy, hxy⟩

private theorem open_finset_forall {α X : Type*} [TopologicalSpace X]
    (A : Finset α) (P : α → X → Prop)
    (h : ∀ a ∈ A, IsOpen {t | P a t}) :
    IsOpen {t | ∀ a ∈ A, P a t} := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have heq : {t | ∀ b ∈ insert a A, P b t} =
        {t | P a t} ∩ {t | ∀ b ∈ A, P b t} := by
      ext t
      simp
    rw [heq]
    exact (h a (Finset.mem_insert_self a A)).inter
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem separate_extreme {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {z : Point d} (hz : z ∈ K.extremePoints ℝ)
    (A : Finset (Point d)) (hA : (A : Set (Point d)) ⊆ K) :
    ∃ f : Point d →L[ℝ] ℝ, ∀ a ∈ A, a ≠ z → f z < f a := by
  have hc : Convex ℝ (K \ {z}) := by
    intro x hx y hy a b ha hb hab
    refine ⟨hK.convex hx.1 hy.1 ha hb hab, ?_⟩
    intro he
    change a • x + b • y = z at he
    rcases ha.eq_or_lt with ha' | ha'
    · subst a
      have hb' : b = 1 := by linarith
      subst b
      exact hy.2 (by simpa using he)
    rcases hb.eq_or_lt with hb' | hb'
    · subst b
      have ha'' : a = 1 := by linarith
      subst a
      exact hx.2 (by simpa using he)
    have hm : z ∈ openSegment ℝ x y := ⟨a, b, ha', hb', hab, he⟩
    have hext := hz.2 hx.1 hy.1 hm
    first
    | exact hx.2 hext
    | exact hx.2 hext.symm
    | exact hx.2 hext.1
    | exact hx.2 hext.1.symm
  have hsub : ((A.erase z : Finset (Point d)) : Set (Point d)) ⊆ K \ {z} := by
    intro a ha
    exact ⟨hA (Finset.mem_of_mem_erase ha), (Finset.mem_erase.mp ha).1⟩
  have hnot : z ∉ convexHull ℝ ((A.erase z : Finset (Point d)) : Set (Point d)) := by
    intro h
    exact (convexHull_min hsub hc h).2 rfl
  have hcomp :
      IsCompact (convexHull ℝ ((A.erase z : Finset (Point d)) : Set (Point d))) :=
    (A.erase z).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hzu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) hcomp.isClosed hnot
  refine ⟨f, ?_⟩
  intro a ha haz
  exact hzu.trans (hu a (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨haz, ha⟩)))

private def region {d : ℕ} (K : Set (Point d)) (x y : Point d) : Set (Point d) :=
  {t | t ∈ interior K ∧ t + y - x ∈ interior K}

private theorem region_open {d : ℕ} (K : Set (Point d)) (x y : Point d) :
    IsOpen (region K x y) := by
  exact isOpen_interior.inter
    (isOpen_interior.preimage ((continuous_id.add continuous_const).sub continuous_const))

private theorem region_subset {d : ℕ} (K : Set (Point d)) (x y : Point d) :
    region K x y ⊆ interior K := fun _ h => h.1

private theorem region_nonempty_iff {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {x y : Point d} (hx : x ∈ K) (hy : y ∈ K)
    (hne : x ≠ y) :
    (region K x y).Nonempty ↔ AreCompatible K x y := by
  rw [areCompatible_iff_sub_mem_interior_sub hK hx hy hne]
  constructor
  · rintro ⟨t, ht, hty⟩
    exact ⟨t, ht, t + y - x, hty, by abel⟩
  · rintro ⟨t, ht, s, hs, he⟩
    change t - s = x - y at he
    refine ⟨t, ht, ?_⟩
    have hts : t + y - x = s := by
      calc
        t + y - x = t - (x - y) := by abel
        _ = s := by rw [← he, sub_sub_cancel]
    rw [hts]
    exact hs

private theorem mem_translate_iff {d : ℕ} {K : Set (Point d)} {t x : Point d} :
    t ∈ K + {x} ↔ t - x ∈ K := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change b = x at hb
    subst b
    simpa using ha
  · intro h
    exact ⟨t - x, h, x, rfl, sub_add_cancel t x⟩

private theorem translated_volume {d : ℕ} (A : Set (Point d)) (v : Point d) :
    volume ((fun t : Point d => t + v) ⁻¹' A) = volume A := by
  apply measure_preimage_add_right

private theorem region_volume {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) (x y : Point d) :
    volume (region K x y) = volume ((K + {x}) ∩ (K + {y})) := by
  have hav : ∀ v : Point d, ∀ᵐ t ∂volume, t + v ∉ frontier K := by
    intro v
    apply ae_iff.mpr
    have he : {t : Point d | ¬ t + v ∉ frontier K} =
        (fun t : Point d => t + v) ⁻¹' frontier K := by
      ext t
      simp
    rw [he, translated_volume, hK.volume_frontier_zero]
  let A : Set (Point d) := (K + {x}) ∩ (K + {y})
  refine Eq.trans ?_ (translated_volume A y)
  apply measure_congr
  filter_upwards [hav 0, hav (y - x)] with t ht hty
  rw [add_zero, hK.frontier_eq_sdiff] at ht
  rw [← add_sub_assoc, hK.frontier_eq_sdiff] at hty
  change (t ∈ interior K ∧ t + y - x ∈ interior K) ↔
    (t + y ∈ K + {x} ∧ t + y ∈ K + {y})
  rw [mem_translate_iff, mem_translate_iff, add_sub_cancel_right]
  constructor
  · exact fun h => ⟨interior_subset h.2, interior_subset h.1⟩
  · intro h
    exact ⟨Classical.byContradiction fun hn => ht ⟨h.2, hn⟩,
      Classical.byContradiction fun hn => hty ⟨h.1, hn⟩⟩

private theorem pair_eq_region {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) (x y : Point d) :
    pairOverlap K x y * (volume K).toReal = (volume (region K x y)).toReal := by
  rw [region_volume hK, pairOverlap, div_mul_cancel₀ _ hK.volume_toReal_pos.ne']

private theorem pair_zero_of_incompatible {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {x y : Point d}
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (h : ¬ AreCompatible K x y) :
    pairOverlap K x y = 0 := by
  have hempty : region K x y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact h ((region_nonempty_iff hK hx hy hne).mp ⟨t, ht⟩)
  unfold pairOverlap
  rw [← region_volume hK x y, hempty]
  simp

private noncomputable def tick {d : ℕ} (A : Set (Point d)) : Point d → ℝ :=
  A.indicator (fun _ => 1)

private theorem tick_of_mem {d : ℕ} {A : Set (Point d)} {t : Point d} (ht : t ∈ A) :
    tick A t = 1 := by
  simp [tick, ht]

private theorem tick_of_notMem {d : ℕ} {A : Set (Point d)} {t : Point d} (ht : t ∉ A) :
    tick A t = 0 := by
  simp [tick, ht]

private theorem tick_integrable {d : ℕ} {A : Set (Point d)}
    (hm : MeasurableSet A) (hf : volume A < ⊤) :
    Integrable (tick A) volume := by
  unfold tick
  apply (integrable_indicator_iff hm).mpr
  exact integrableOn_const hf.ne

private theorem integral_tick {d : ℕ} {A : Set (Point d)}
    (hm : MeasurableSet A) :
    (∫ t, tick A t ∂volume) = (volume A).toReal := by
  unfold tick
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] <;> rfl

private theorem finite_integrals {d : ℕ} {ι : Type*} (A : Finset ι)
    (g : ι → Point d → ℝ) (w : ι → ℝ)
    (h : ∀ i ∈ A, Integrable (g i) volume ∧ (∫ t, g i t ∂volume) = w i) :
    Integrable (fun t => ∑ i ∈ A, g i t) volume ∧
      (∫ t, ∑ i ∈ A, g i t ∂volume) = ∑ i ∈ A, w i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have h₁ := h a (Finset.mem_insert_self a A)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    refine ⟨h₁.1.add h₂.1, ?_⟩
    rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]

private noncomputable def row {d : ℕ} (K : Set (Point d))
    (T : Finset (Point d)) (x t : Point d) : ℝ :=
  ∑ y ∈ T.erase x, tick (region K x y) t

private theorem row_integrals {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) (T : Finset (Point d)) (x : Point d) :
    Integrable (row K T x) volume ∧
      (∫ t, row K T x t ∂volume) =
        (∑ y ∈ T.erase x, pairOverlap K x y) * (volume K).toReal := by
  unfold row
  rw [Finset.sum_mul]
  apply finite_integrals
  intro y hy
  have hm := (region_open K x y).measurableSet
  have hf : volume (region K x y) < ⊤ :=
    lt_of_le_of_lt (measure_mono
      (Set.Subset.trans (region_subset K x y) interior_subset)) hK.volume_lt_top
  exact ⟨tick_integrable hm hf, (integral_tick hm).trans (pair_eq_region hK x y).symm⟩

private theorem arrow_light {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {x y t : Point d} (hy : y ∈ frontier K) (ht : t ∈ region K x y) :
    Illuminates K (t - x) y := by
  have hne : y ≠ t + y - x := by
    intro he
    have hni : y ∉ interior K := by
      rw [hK.frontier_eq_sdiff] at hy
      exact hy.2
    exact hni (he.symm ▸ ht.2)
  rw [show t - x = t + y - x - y by abel]
  exact illuminates_sub_of_mem_interior hne ht.2

private theorem unique_arrow {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    {x y z t : Point d} (hx : x ∈ T) (hy : y ∈ T.erase x) (hz : z ∈ T.erase x)
    (hty : t ∈ region K x y) (htz : t ∈ region K x z) :
    y = z := by
  obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
  have hxt : x ≠ t := by
    intro he
    have hxf := hT hx
    rw [hK.frontier_eq_sdiff] at hxf
    exact hxf.2 (he.symm ▸ hty.1)
  have h := hNo (t - x) x hx y hyT z hzT
    (illuminates_sub_of_mem_interior hxt hty.1)
    (arrow_light hK (hT hyT) hty) (arrow_light hK (hT hzT) htz)
  exact h.resolve_left hyx.symm |>.resolve_left hzx.symm

private theorem row_zero {d : ℕ} {K : Set (Point d)} {T : Finset (Point d)}
    {x t : Point d} (h : ∀ y ∈ T.erase x, t ∉ region K x y) :
    row K T x t = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  exact tick_of_notMem (h y hy)

private theorem row_le_one {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d))) {x : Point d} (hx : x ∈ T)
    (t : Point d) :
    row K T x t ≤ 1 := by
  by_cases h : ∃ y ∈ T.erase x, t ∈ region K x y
  · obtain ⟨y, hy, hty⟩ := h
    unfold row
    rw [Finset.sum_eq_single_of_mem y hy]
    · exact le_of_eq (tick_of_mem hty)
    · intro z hz hzy
      apply tick_of_notMem
      intro htz
      exact hzy (unique_arrow hK hT hNo hx hz hy htz hty)
  · have hz : ∀ y ∈ T.erase x, t ∉ region K x y :=
      fun y hy hty => h ⟨y, hy, hty⟩
    rw [row_zero hz]
    exact zero_le_one

private theorem extreme_cap {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    {x : Point d} (hx : x ∈ K.extremePoints ℝ) :
    ∃ B : Set (Point d), IsOpen B ∧ B.Nonempty ∧ B ⊆ interior K ∧
      ∀ t ∈ B, ∀ y ∈ T.erase x, t + y - x ∉ K := by
  obtain ⟨f, hf⟩ := separate_extreme hK hx T (Set.Subset.trans hT hK.frontier_subset)
  obtain ⟨m, hm, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty f.continuous.continuousOn
  let V := {t : Point d | ∀ y ∈ T.erase x, t + y - x ∉ K}
  have hV : IsOpen V := by
    apply open_finset_forall (T.erase x) (fun y t => t + y - x ∉ K)
    intro y hy
    exact hK.isClosed.isOpen_compl.preimage
      ((continuous_id.add continuous_const).sub continuous_const)
  have hmV : m ∈ V := by
    intro y hy hmem
    have hf' := hf y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1
    have hle : f (m + y - x) ≤ f m := hmax hmem
    rw [map_sub, map_add] at hle
    linarith
  have hmcl : m ∈ closure (interior K) := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.interior_nonempty]
    exact subset_closure hm
  have hne := mem_closure_iff.mp hmcl V hV hmV
  exact ⟨V ∩ interior K, hV.inter isOpen_interior, hne,
    fun _ ht => ht.2, fun _ ht => ht.1⟩

private theorem extreme_row_strict {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    {x : Point d} (hx : x ∈ T) (hext : x ∈ K.extremePoints ℝ) :
    (∑ y ∈ T.erase x, pairOverlap K x y) < 1 := by
  obtain ⟨B, hB, hne, hsub, hmiss⟩ := extreme_cap hK hT hext
  have hf : volume B < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.Subset.trans hsub interior_subset)) hK.volume_lt_top
  have hp : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (hB.measure_pos volume hne).ne' hf.ne
  have hI := row_integrals hK T x
  have hIB := tick_integrable hB.measurableSet hf
  have hIU := tick_integrable (isOpen_interior (s := K)).measurableSet
    (show volume (interior K) < ⊤ by rw [hK.volume_interior_eq]; exact hK.volume_lt_top)
  have hpt : ∀ t, row K T x t + tick B t ≤ tick (interior K) t := by
    intro t
    by_cases ht : t ∈ B
    · have hz : ∀ y ∈ T.erase x, t ∉ region K x y := by
        intro y hy hty
        exact hmiss t ht y hy (interior_subset hty.2)
      rw [row_zero hz, tick_of_mem ht, tick_of_mem (hsub ht), zero_add]
    · rw [tick_of_notMem ht, add_zero]
      by_cases htu : t ∈ interior K
      · rw [tick_of_mem htu]
        exact row_le_one hK hT hNo hx t
      · have hz : ∀ y ∈ T.erase x, t ∉ region K x y :=
          fun _ _ hty => htu hty.1
        rw [row_zero hz, tick_of_notMem htu]
  have hi : (∫ t, row K T x t + tick B t ∂volume) ≤
      ∫ t, tick (interior K) t ∂volume :=
    integral_mono (hI.1.add hIB) hIU hpt
  rw [integral_add hI.1 hIB, hI.2, integral_tick hB.measurableSet,
    integral_tick isOpen_interior.measurableSet, hK.volume_interior_eq] at hi
  by_contra h
  have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt h) hK.volume_toReal_pos.le
  linarith

private theorem pair_symm {d : ℕ} (K : Set (Point d)) (x y : Point d) :
    pairOverlap K x y = pairOverlap K y x := by
  unfold pairOverlap
  rw [Set.inter_comm]

private theorem sum_erase_vertex {d : ℕ} (K : Set (Point d))
    {T : Finset (Point d)} {x : Point d} (hx : x ∈ T) :
    pairOverlapSum K T = pairOverlapSum K (T.erase x) +
      ∑ y ∈ T.erase x, pairOverlap K x y := by
  have hrow : ∀ i ∈ T.erase x,
      (∑ j ∈ T.erase i, pairOverlap K i j) =
        (∑ j ∈ (T.erase x).erase i, pairOverlap K i j) + pairOverlap K x i := by
    intro i hi
    have hxi : x ∈ T.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hx⟩
    have he : (T.erase i).erase x = (T.erase x).erase i := by
      ext j
      simp only [Finset.mem_erase]
      tauto
    have h := Finset.sum_erase_add (T.erase i) (pairOverlap K i) hxi
    rw [he, pair_symm K i x] at h
    exact h.symm
  have heq :
      (∑ i ∈ T.erase x, ∑ j ∈ T.erase i, pairOverlap K i j) =
      ∑ i ∈ T.erase x,
        ((∑ j ∈ (T.erase x).erase i, pairOverlap K i j) + pairOverlap K x i) :=
    Finset.sum_congr rfl hrow
  unfold pairOverlapSum
  rw [← Finset.sum_erase_add T (fun i => ∑ j ∈ T.erase i, pairOverlap K i j) hx,
    heq, Finset.sum_add_distrib]
  linarith

private theorem low_degree_strict {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Point d)} (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7) (hGe3 : 3 ≤ T.card)
    (hExt : (T : Set (Point d)) ⊆ K.extremePoints ℝ)
    {v u : Point d} (hv : v ∈ T) (hu : u ∈ T.erase v)
    (hiso : ∀ y ∈ (T.erase v).erase u, ¬ AreCompatible K u y) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  let R := (T.erase v).erase u
  have hRT : R ⊆ T := by
    intro y hy
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
  have hc : R.card = T.card - 1 - 1 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv]
  have hROdd : Odd R.card := by
    obtain ⟨k, hk⟩ := hOdd
    exact ⟨k - 1, by omega⟩
  have hRle : R.card ≤ 7 := by omega
  have hweak := Seven.theorem_1_2_part1_weak hd hK hT hNo hRT hROdd hRle
  have hrow := extreme_row_strict hK hT hNo hv (hExt hv)
  have hz : (∑ y ∈ (T.erase v).erase u, pairOverlap K u y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    exact pair_zero_of_incompatible hK
      (hK.frontier_subset (hT (Finset.mem_of_mem_erase hu)))
      (hK.frontier_subset (hT (hRT hy)))
      (Finset.mem_erase.mp hy).1.symm (hiso y hy)
  have hc' : R.card + 2 = T.card := by omega
  have hr : (R.card : ℝ) + 2 = (T.card : ℝ) := by exact_mod_cast hc'
  rw [sum_erase_vertex K hv, sum_erase_vertex K hu, hz, add_zero]
  change pairOverlapSum K R + (∑ y ∈ T.erase v, pairOverlap K v y) <
    ((T.card : ℝ) - 1) / 2
  linarith

private def Wide {d : ℕ} (K : Set (Point d)) (T : Finset (Point d)) : Prop :=
  ∀ v ∈ T, ∀ u ∈ T.erase v, ∃ y ∈ (T.erase v).erase u, AreCompatible K u y

private theorem order_at_extreme {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    {z : Point d} (hz : z ∈ K.extremePoints ℝ) :
    ∃ f : Point d →L[ℝ] ℝ,
      (∀ a ∈ T, a ≠ z → f z < f a) ∧
      ∀ a ∈ T, ∀ b ∈ T, Steps.hasArrow K z a b → f a < f b := by
  let A := (T ∪ (T ×ˢ T).image (fun p => z + p.2 - p.1)).filter (· ∈ K)
  have hA : (A : Set (Point d)) ⊆ K := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  obtain ⟨f, hf⟩ := separate_extreme hK hz A hA
  refine ⟨f, ?_, ?_⟩
  · intro a ha hne
    apply hf a _ hne
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ ha, hK.frontier_subset (hT ha)⟩
  · intro a ha b hb hab
    have hmem : z + b - a ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_union_right _ ?_, hab.2⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hne : z + b - a ≠ z := by
      intro he
      apply hab.1
      calc
        a = z + b - (z + b - a) := by abel
        _ = b := by rw [he]; abel
    have h := hf _ hmem hne
    rw [map_sub, map_add] at h
    linarith

private def orderedSet {d : ℕ} (K : Set (Point d)) (T : Finset (Point d))
    (f : Point d →L[ℝ] ℝ) : Set (Point d) :=
  {t | ∀ a ∈ T, ∀ b ∈ T, Steps.hasArrow K t a b → f a < f b}

private theorem orderedSet_open {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    (T : Finset (Point d)) (f : Point d →L[ℝ] ℝ) :
    IsOpen (orderedSet K T f) := by
  unfold orderedSet
  apply open_finset_forall T
  intro a ha
  apply open_finset_forall T
  intro b hb
  by_cases hab : a = b
  · simp [Steps.hasArrow, hab]
  by_cases hlt : f a < f b
  · simp [hlt]
  have heq : {t | Steps.hasArrow K t a b → f a < f b} =
      {t | t + b - a ∉ K} := by
    ext t
    simp [Steps.hasArrow, hab, hlt]
  rw [heq]
  exact hK.isClosed.isOpen_compl.preimage
    ((continuous_id.add continuous_const).sub continuous_const)

private theorem incompatible_successor {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {z a b : Point d}
    (hz : z ∈ frontier K) (ha : a ∈ frontier K) (hb : b ∈ frontier K)
    (haz : a ≠ z) (hinc : ¬ AreCompatible K z a)
    (har : Steps.hasArrow K z a b) :
    b ≠ z ∧ ¬ AreCompatible K z b := by
  obtain ⟨hzK, haK, f, hlt, hf⟩ :=
    (not_areCompatible_iff_areAntipodal hK hz ha haz.symm).mp hinc
  have h₁ := (hf (z + b - a) har.2).1
  have h₂ := (hf b (hK.frontier_subset hb)).2
  rw [map_sub, map_add] at h₁
  have heq : f b = f a := by linarith
  have hne : b ≠ z := by
    intro he
    rw [he] at heq
    exact hlt.ne heq
  refine ⟨hne, not_areCompatible_of_areAntipodal ?_⟩
  refine ⟨hzK, hK.frontier_subset hb, f, ?_, ?_⟩
  · rw [heq]
    exact hlt
  · intro t ht
    rw [heq]
    exact hf t ht

private theorem choose_sink {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hcard : 5 ≤ T.card) {z : Point d} (hz : z ∈ T)
    (f : Point d →L[ℝ] ℝ)
    (hmin : ∀ a ∈ T, a ≠ z → f z < f a)
    (hord : ∀ a ∈ T, ∀ b ∈ T, Steps.hasArrow K z a b → f a < f b) :
    ∃ x ∈ T.erase z, (∀ b ∈ T, ¬ Steps.hasArrow K z x b) ∧
      (¬ AreCompatible K z x ∨ ∀ b ∈ T.erase z, AreCompatible K z b) := by
  let A := (T.erase z).filter (fun a => ¬ AreCompatible K z a)
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image A f hA
    obtain ⟨hx', hinc⟩ := Finset.mem_filter.mp hx
    have hxT := Finset.mem_of_mem_erase hx'
    refine ⟨x, hx', ?_, Or.inl hinc⟩
    intro b hb har
    obtain ⟨hbz, hbi⟩ := incompatible_successor hK (hT hz) (hT hxT) (hT hb)
      (Finset.mem_erase.mp hx').1 hinc har
    have hbA : b ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbz, hb⟩, hbi⟩
    exact (not_lt_of_ge (hmax b hbA)) (hord x hxT b hb har)
  · have hne : (T.erase z).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hz]
      omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (T.erase z) f hne
    have hxT := Finset.mem_of_mem_erase hx
    refine ⟨x, hx, ?_, Or.inr ?_⟩
    · intro b hb har
      have hlt := hord x hxT b hb har
      by_cases hbz : b = z
      · subst b
        exact (not_lt_of_ge (hmin x hxT (Finset.mem_erase.mp hx).1).le) hlt
      · exact (not_lt_of_ge (hmax b (Finset.mem_erase.mpr ⟨hbz, hb⟩))) hlt
    · intro b hb
      by_contra h
      exact hA ⟨b, Finset.mem_filter.mpr ⟨hb, h⟩⟩

private theorem choose_compatible {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hcard : 5 ≤ T.card) (hwide : Wide K T)
    {z x : Point d} (hz : z ∈ T) (hx : x ∈ T.erase z)
    (hchoice : ¬ AreCompatible K z x ∨ ∀ b ∈ T.erase z, AreCompatible K z b) :
    ∃ i ∈ T, i ≠ x ∧ AreCompatible K z i ∧ ¬ Steps.IsEligible K i z := by
  have htwo : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧
      AreCompatible K z a ∧ AreCompatible K z b := by
    rcases hchoice with hinc | hall
    · have hxT := Finset.mem_of_mem_erase hx
      have hzx : z ∈ T.erase x :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, hz⟩
      obtain ⟨a, ha, hza⟩ := hwide x hxT z hzx
      have ha' := Finset.mem_of_mem_erase ha
      have haT := Finset.mem_of_mem_erase ha'
      have hax := (Finset.mem_erase.mp ha').1
      have hza' : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza.1, hz⟩
      obtain ⟨b, hb, hzb⟩ := hwide a haT z hza'
      have hb' := Finset.mem_of_mem_erase hb
      have hbT := Finset.mem_of_mem_erase hb'
      have hbx : b ≠ x := by
        intro he
        subst b
        exact hinc hzb
      exact ⟨a, haT, b, hbT, (Finset.mem_erase.mp hb').1.symm, hax, hbx, hza, hzb⟩
    · have hc : 1 < ((T.erase z).erase x).card := by
        rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hz]
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
      have ha' := Finset.mem_of_mem_erase ha
      have hb' := Finset.mem_of_mem_erase hb
      exact ⟨a, Finset.mem_of_mem_erase ha', b, Finset.mem_of_mem_erase hb', hab,
        (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hall a ha', hall b hb'⟩
  obtain ⟨a, ha, b, hb, hab, hax, hbx, hza, hzb⟩ := htwo
  by_cases hel : Steps.IsEligible K a z
  · refine ⟨b, hb, hbx, hzb, ?_⟩
    intro hel'
    exact hab (Steps.eligible_unique hK hT hNo ha hb hz hel hel')
  · exact ⟨a, ha, hax, hza, hel⟩

private theorem closure_region {d : ℕ} {K : Set (Point d)}
    (hK : IsConvexBody K) {z i : Point d} (hz : z ∈ K) (hi : i ∈ K)
    (hzi : AreCompatible K z i) :
    z ∈ closure (region K z i) := by
  let C := {t : Point d | t ∈ K ∧ t + i - z ∈ K}
  have hc : Convex ℝ C := by
    intro a ha b hb u v hu hv huv
    refine ⟨hK.convex ha.1 hb.1 hu hv huv, ?_⟩
    have he : (u • a + v • b) + i - z =
        u • (a + i - z) + v • (b + i - z) := by
      have hi' : u • i + v • i = i := by rw [← add_smul, huv, one_smul]
      have hz' : u • z + v • z = z := by rw [← add_smul, huv, one_smul]
      rw [smul_sub, smul_add, smul_sub, smul_add]
      calc
        u • a + v • b + i - z =
            u • a + v • b + (u • i + v • i) - (u • z + v • z) := by
              rw [hi', hz']
        _ = _ := by abel
    rw [he]
    exact hK.convex ha.2 hb.2 hu hv huv
  have hsub : region K z i ⊆ interior C := by
    apply interior_maximal _ (region_open K z i)
    intro t ht
    exact ⟨interior_subset ht.1, interior_subset ht.2⟩
  have hne : (interior C).Nonempty :=
    ((region_nonempty_iff hK hz hi hzi.1).mpr hzi).mono hsub
  have hrev : interior C ⊆ region K z i := by
    intro t ht
    have hsub₁ : C ⊆ K := fun _ h => h.1
    refine ⟨interior_mono hsub₁ ht, ?_⟩
    let V := (fun s : Point d => s + z - i) ⁻¹' interior C
    have ho : IsOpen V :=
      isOpen_interior.preimage ((continuous_id.add continuous_const).sub continuous_const)
    have hV : V ⊆ K := by
      intro s hs
      have hm : s + z - i ∈ C := interior_subset hs
      have he : s + z - i + i - z = s := by abel
      exact he ▸ hm.2
    apply interior_maximal hV ho
    change t + i - z + z - i ∈ interior C
    rw [show t + i - z + z - i = t by abel]
    exact ht
  have hzC : z ∈ C := by
    refine ⟨hz, ?_⟩
    rw [show z + i - z = i by abel]
    exact hi
  apply closure_mono hrev
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure hzC

private theorem constant_open_data {α X : Type*} [TopologicalSpace X]
    (A : Finset α) (P : α → X → Prop)
    (hP : ∀ a ∈ A, IsOpen {t | P a t})
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ a ∈ A, ∀ t ∈ W, ∀ s ∈ W, P a t ↔ P a s := by
  induction A using Finset.induction_on generalizing V with
  | empty =>
    exact ⟨V, hV, hne, Set.Subset.rfl, by simp⟩
  | @insert a A ha ih =>
    have hA := fun b (hb : b ∈ A) => hP b (Finset.mem_insert_of_mem hb)
    by_cases hm : (V ∩ {t | P a t}).Nonempty
    · obtain ⟨W, hW, hWne, hsub, hconst⟩ :=
        ih hA (hV.inter (hP a (Finset.mem_insert_self a A))) hm
      refine ⟨W, hW, hWne, fun _ h => (hsub h).1, ?_⟩
      intro b hb t ht s hs
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact iff_of_true (hsub ht).2 (hsub hs).2
      · exact hconst b hb t ht s hs
    · obtain ⟨W, hW, hWne, hsub, hconst⟩ := ih hA hV hne
      refine ⟨W, hW, hWne, hsub, ?_⟩
      intro b hb t ht s hs
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact iff_of_false (fun h => hm ⟨t, hsub ht, h⟩) (fun h => hm ⟨s, hsub hs, h⟩)
      · exact hconst b hb t ht s hs

private def Patch {d : ℕ} (K : Set (Point d)) (T : Finset (Point d))
    (z x i : Point d) (f : Point d →L[ℝ] ℝ) (Ω : Set (Point d)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Ω ⊆ interior K ∧
  (∀ t ∈ Ω, Steps.hasArrow (interior K) t z i) ∧
  (∀ t ∈ Ω, ∀ a ∈ T, ∀ b ∈ T, Steps.hasArrow (interior K) t a b → f a < f b) ∧
  (∀ t ∈ Ω, ∀ a ∈ T, ¬ Steps.hasArrow (interior K) t a z) ∧
  (∀ t ∈ Ω, ∀ b ∈ T, ¬ Steps.hasArrow (interior K) t x b) ∧
  (∀ t ∈ Ω, ∀ a ∈ T, ¬ Steps.hasArrow (interior K) (t + i - z) a i) ∧
  (∀ a ∈ T, ∀ b ∈ T, ∀ t ∈ Ω, ∀ s ∈ Ω,
    Steps.hasArrow (interior K) t a b ↔ Steps.hasArrow (interior K) s a b)

private theorem make_patch {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    {T : Finset (Point d)} (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hcard : 5 ≤ T.card) (hExt : (T : Set (Point d)) ⊆ K.extremePoints ℝ)
    (hwide : Wide K T) {z : Point d} (hz : z ∈ T) :
    ∃ x ∈ T.erase z, ∃ i ∈ T, i ≠ x ∧ AreCompatible K z i ∧
      ¬ Steps.IsEligible K i z ∧
      ∃ (f : Point d →L[ℝ] ℝ) (Ω : Set (Point d)), Patch K T z x i f Ω := by
  obtain ⟨f, hfmin, hford⟩ := order_at_extreme hK hT (hExt hz)
  obtain ⟨x, hx, hsink, hchoice⟩ := choose_sink hK hT hcard hz f hfmin hford
  obtain ⟨i, hi, hix, hzi, hel⟩ :=
    choose_compatible hK hT hNo hcard hwide hz hx hchoice
  obtain ⟨g, hgmin, hgord⟩ := order_at_extreme hK hT (hExt hi)
  let V₁ := {t : Point d | ∀ b ∈ T, ¬ Steps.hasArrow K t x b}
  have hV₁ : IsOpen V₁ := by
    apply open_finset_forall T (fun b t => ¬ Steps.hasArrow K t x b)
    intro b hb
    by_cases hxb : x = b
    · simp [Steps.hasArrow, hxb]
    have heq : {t | ¬ Steps.hasArrow K t x b} = {t | t + b - x ∉ K} := by
      ext t
      simp [Steps.hasArrow, hxb]
    rw [heq]
    exact hK.isClosed.isOpen_compl.preimage
      ((continuous_id.add continuous_const).sub continuous_const)
  let V := (orderedSet K T f ∩ V₁) ∩
    ((fun t : Point d => t + i - z) ⁻¹' orderedSet K T g)
  have hV : IsOpen V :=
    ((orderedSet_open hK T f).inter hV₁).inter
      ((orderedSet_open hK T g).preimage
        ((continuous_id.add continuous_const).sub continuous_const))
  have hzV : z ∈ V := by
    refine ⟨⟨hford, hsink⟩, ?_⟩
    change z + i - z ∈ orderedSet K T g
    rw [show z + i - z = i by abel]
    exact hgord
  have hzcl := closure_region hK (hK.frontier_subset (hT hz))
    (hK.frontier_subset (hT hi)) hzi
  have hne := mem_closure_iff.mp hzcl V hV hzV
  let P := fun p : Point d × Point d =>
    fun t => Steps.hasArrow (interior K) t p.1 p.2
  have hP : ∀ p ∈ T ×ˢ T, IsOpen {t | P p t} := by
    intro p hp
    by_cases h : p.1 = p.2
    · simp [P, Steps.hasArrow, h]
    have heq : {t | P p t} = {t | t + p.2 - p.1 ∈ interior K} := by
      ext t
      simp [P, Steps.hasArrow, h]
    rw [heq]
    exact isOpen_interior.preimage
      ((continuous_id.add continuous_const).sub continuous_const)
  obtain ⟨Ω, hΩ, hΩne, hΩsub, hconst⟩ :=
    constant_open_data (T ×ˢ T) P hP (hV.inter (region_open K z i)) hne
  refine ⟨x, hx, i, hi, hix, hzi, hel, f, Ω, hΩ, hΩne,
    fun _ ht => (hΩsub ht).2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hzi.1, (hΩsub ht).2.2⟩
  · intro t ht a ha b hb har
    exact (hΩsub ht).1.1.1 a ha b hb ⟨har.1, interior_subset har.2⟩
  · intro t ht a ha har
    have hlt := (hΩsub ht).1.1.1 a ha z hz ⟨har.1, interior_subset har.2⟩
    exact (not_lt_of_ge (hfmin a ha har.1).le) hlt
  · intro t ht b hb har
    exact (hΩsub ht).1.1.2 b hb ⟨har.1, interior_subset har.2⟩
  · intro t ht a ha har
    have horder : t + i - z ∈ orderedSet K T g := (hΩsub ht).1.2
    have hlt := horder a ha i hi ⟨har.1, interior_subset har.2⟩
    exact (not_lt_of_ge (hgmin a ha har.1).le) hlt
  · intro a ha b hb t ht s hs
    exact hconst (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩) t ht s hs

/-! ### Small separating ball and finite-set strictness pass -/

private noncomputable def dispSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Finset E) (x i : E) : Finset E :=
  ({0} ∪ ((T ×ˢ T).image fun p => p.2 - p.1)) ∪
    (T.image fun p => x + i - (2 : ℝ) • p)

private theorem make_small_ball {d : ℕ} {Ω : Set (Point d)}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (T : Finset (Point d)) (x i : Point d) :
    ∃ B : Set (Point d), IsOpen B ∧ B.Nonempty ∧ B ⊆ Ω ∧
      ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ v₁ ∈ dispSet T x i, ∀ v₂ ∈ dispSet T x i,
        y₁ + v₁ = y₂ + v₂ → y₁ = y₂ ∧ v₁ = v₂ := by
  obtain ⟨t₀, ht₀⟩ := hΩne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hΩ t₀ ht₀
  let Δ := dispSet T x i
  let P := (Δ ×ˢ Δ).filter fun p => p.1 ≠ p.2
  let D := P.image fun p => dist p.1 p.2
  let r : ℝ := min r₀ (if h : D.Nonempty then D.min' h / 2 else 1)
  have hr_pos : 0 < r := by
    apply lt_min hr₀
    split_ifs with h
    · have hmem := Finset.min'_mem D h
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hpos : 0 < dist p.1 p.2 := dist_pos.mpr hne
      linarith
    · norm_num
  refine ⟨Metric.ball t₀ (r / 2), Metric.isOpen_ball,
    ⟨t₀, Metric.mem_ball_self (by linarith)⟩, ?_, ?_⟩
  · intro y hy
    apply hball₀
    rw [Metric.mem_ball] at hy ⊢
    have : r ≤ r₀ := min_le_left _ _
    linarith
  · intro y₁ hy₁ y₂ hy₂ v₁ hv₁ v₂ hv₂ heq
    have hv_eq : v₁ = v₂ := by
      by_contra hne
      have hp : (v₁, v₂) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩
      have hd_mem : dist v₁ v₂ ∈ D := Finset.mem_image.mpr ⟨(v₁, v₂), hp, rfl⟩
      have hDne : D.Nonempty := ⟨dist v₁ v₂, hd_mem⟩
      have hmin : D.min' hDne ≤ dist v₁ v₂ := Finset.min'_le D _ hd_mem
      have hr_le : r ≤ D.min' hDne / 2 := by
        dsimp [r]
        exact (min_le_right _ _).trans (by rw [dif_pos hDne])
      have hdist_eq : dist v₁ v₂ = dist y₂ y₁ := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        rw [sub_eq_sub_iff_add_eq_add, add_comm v₁ y₁]
        exact heq
      rw [Metric.mem_ball] at hy₁ hy₂
      have htri : dist y₂ y₁ ≤ dist y₂ t₀ + dist t₀ y₁ := dist_triangle y₂ t₀ y₁
      rw [dist_comm t₀ y₁] at htri
      linarith
    subst hv_eq
    exact ⟨add_right_cancel heq, rfl⟩

/-! ### Part 1: Strictness when `r ≥ 2` on `Ω` (Appendix `K-many`) -/

section Many

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def extraUnit (G : Seven.Board E) (t a b : E) : Prop :=
  ¬ G.required t ∧ G.edge t a b ∧ 1 ≤ G.h t a ∧ 4 ≤ G.h t a + G.m t a

private def extraHalf1 (G : Seven.Board E) (t a b : E) : Prop :=
  G.edge t a b ∧ 1 ≤ G.h t a ∧ 3 ≤ G.h t a + G.m t a

private def extraHalf2 (G : Seven.Board E) (t a b : E) : Prop :=
  G.edge t a b ∧ 3 ≤ G.h t a ∧ G.h t b < G.h t a

private def extraHalf3 (G : Seven.Board E) (t y q : E) : Prop :=
  G.edge t y q ∧ ∃ p b,
    G.H t y = {p} ∧ IsShortPair G.K p y ∧ G.B t y = {b} ∧ q ≠ p ∧ q ≠ b ∧
    (G.h t q = 1 ∨
      (G.h t q = 2 ∧ ¬ ∃ c ∈ G.H (t + q - y) y, c ≠ q ∧
        ¬ G.distinguished (t + q - y) y ∧
        G.r (t + q - y + y - c) = 0 ∧ G.h (t + q - y + y - c) y = 2 ∧
        G.weight₂ (t + q - y + y - c) y c = 2) ∨
      (3 ≤ G.h t q ∧ q ∈ G.missing t ∧ Steps.hasLight G.K t q b))

private def extraHalf (G : Seven.Board E) (t a b : E) : Prop :=
  extraHalf1 G t a b ∨ extraHalf2 G t a b ∨ extraHalf3 G t a b

private def manyPaymentSpec (G : Seven.Board E) (t : E) (f : E → E → ℕ) : Prop :=
  if G.required t then f = G.weight₂ t
  else if ∃ a b, extraUnit G t a b then
    ∃ a b, extraUnit G t a b ∧ f = fun i j => 2 * Seven.Board.ticket a b i j
  else if ∃ a b, G.halfPlan t a b then f = G.weight₂ t
  else if ∃ a b, extraHalf G t a b then
    ∃ a b, extraHalf G t a b ∧ f = Seven.Board.ticket a b
  else f = fun _ _ => 0

private noncomputable def manyWeight₂ (G : Seven.Board E) (t : E) : E → E → ℕ :=
  if h : ∃ f, manyPaymentSpec G t f then h.choose else fun _ _ => 0

private noncomputable def manyP₂ (G : Seven.Board E) (t : E) : ℕ :=
  ∑ a ∈ G.T, ∑ b ∈ G.T, manyWeight₂ G t a b

private noncomputable def manyM₂a (G : Seven.Board E) (s a : E) : ℕ :=
  ∑ b ∈ G.T, if G.edge s b a then manyWeight₂ G (s + a - b) a b else 0

private noncomputable def manyM₂ (G : Seven.Board E) (s : E) : ℕ :=
  ∑ a ∈ G.T, manyM₂a G s a

private theorem manyPaymentSpec_exists (G : Seven.Board E) (t : E) :
    ∃ f, manyPaymentSpec G t f := by
  unfold manyPaymentSpec
  split_ifs with h1 h2 h3 h4
  · exact ⟨G.weight₂ t, rfl⟩
  · obtain ⟨a, b, h⟩ := h2; exact ⟨_, a, b, h, rfl⟩
  · exact ⟨G.weight₂ t, rfl⟩
  · obtain ⟨a, b, h⟩ := h4; exact ⟨_, a, b, h, rfl⟩
  · exact ⟨_, rfl⟩

private theorem manyWeight₂_spec (G : Seven.Board E) (t : E) :
    manyPaymentSpec G t (manyWeight₂ G t) := by
  unfold manyWeight₂
  rw [dif_pos (manyPaymentSpec_exists G t)]
  exact Classical.choose_spec (manyPaymentSpec_exists G t)

private theorem manyTicket_sum (T : Finset E) {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    ∑ a ∈ T, ∑ b ∈ T, Seven.Board.ticket x y a b = 1 := by
  simp [Seven.Board.ticket, hx, hy]

private theorem manyWeight₂_zero {G : Seven.Board E} (g : G.Good) {t a b : E}
    (ht : t ∈ G.W) (hn : ¬ G.edge t a b) : manyWeight₂ G t a b = 0 := by
  have hs := manyWeight₂_spec G t
  unfold manyPaymentSpec at hs
  split_ifs at hs with h1 h2 h3 h4
  · rw [hs]; exact g.weight₂_zero ht hn
  · obtain ⟨x, y, hx, he⟩ := hs
    rw [he]
    by_cases hax : a = x
    · subst hax
      by_cases hby : b = y
      · subst hby; exact (hn hx.2.1).elim
      · simp [Seven.Board.ticket, hby]
    · simp [Seven.Board.ticket, hax]
  · rw [hs]; exact g.weight₂_zero ht hn
  · obtain ⟨x, y, hx, he⟩ := hs
    have hedge : G.edge t x y := by rcases hx with h | h | h <;> exact h.1
    rw [he]
    by_cases hax : a = x
    · subst hax
      by_cases hby : b = y
      · subst hby; exact (hn hedge).elim
      · simp [Seven.Board.ticket, hby]
    · simp [Seven.Board.ticket, hax]
  · rw [hs]

private theorem manyP₂_le {G : Seven.Board E} (g : G.Good) {t : E} (ht : t ∈ G.W) :
    manyP₂ G t ≤ 2 := by
  have hs := manyWeight₂_spec G t
  unfold manyPaymentSpec at hs
  unfold manyP₂
  split_ifs at hs with h1 h2 h3 h4
  · rw [hs]; exact g.P₂_le ht
  · obtain ⟨x, y, hx, he⟩ := hs
    rw [he]
    simp_rw [← Finset.mul_sum]
    rw [manyTicket_sum G.T hx.2.1.1 hx.2.1.2.1]
    norm_num
  · rw [hs]; exact g.P₂_le ht
  · obtain ⟨x, y, hx, he⟩ := hs
    have hedge : G.edge t x y := by rcases hx with h | h | h <;> exact h.1
    rw [he, manyTicket_sum G.T hedge.1 hedge.2.1]
    omega
  · rw [hs]; simp

private theorem manyP₂_ge_base {G : Seven.Board E} (g : G.Good) {t : E} (ht : t ∈ G.W) :
    G.P₂ t ≤ manyP₂ G t := by
  have hs := manyWeight₂_spec G t
  unfold manyPaymentSpec at hs
  unfold manyP₂
  split_ifs at hs with h1 h2 h3 h4
  · rw [hs]; rfl
  · obtain ⟨x, y, hx, he⟩ := hs
    rw [he]
    simp_rw [← Finset.mul_sum]
    rw [manyTicket_sum G.T hx.2.1.1 hx.2.1.2.1]
    norm_num
    have := g.P₂_le ht
    omega
  · rw [hs]; rfl
  · obtain ⟨x, y, hx, he⟩ := hs
    have hedge : G.edge t x y := by rcases hx with h | h | h <;> exact h.1
    rw [he, manyTicket_sum G.T hedge.1 hedge.2.1]
    have hsp := g.weight₂_spec ht
    rw [Seven.Board.paymentSpec, if_neg h1, if_neg h3] at hsp
    simp [Seven.Board.P₂, hsp]
  · have hsp := g.weight₂_spec ht
    rw [Seven.Board.paymentSpec, if_neg h1, if_neg h3] at hsp
    simp [Seven.Board.P₂, hsp]

private theorem manyP₂_of_extraUnit {G : Seven.Board E} (g : G.Good) {t a b : E}
    (ht : t ∈ G.W) (hu : extraUnit G t a b) : manyP₂ G t = 2 := by
  have hs := manyWeight₂_spec G t
  unfold manyPaymentSpec at hs
  rw [if_neg hu.1, if_pos ⟨a, b, hu⟩] at hs
  obtain ⟨x, y, hx, he⟩ := hs
  unfold manyP₂
  rw [he]
  simp_rw [← Finset.mul_sum]
  rw [manyTicket_sum G.T hx.2.1.1 hx.2.1.2.1]
  norm_num

private theorem manyP₂_of_extraHalf {G : Seven.Board E} (g : G.Good) {t a b : E}
    (ht : t ∈ G.W) (hh : extraHalf G t a b) : 1 ≤ manyP₂ G t := by
  have hs := manyWeight₂_spec G t
  unfold manyPaymentSpec at hs
  by_cases hreq : G.required t
  · rw [if_pos hreq] at hs
    have := g.P₂_required ht hreq
    unfold manyP₂; rw [hs]; change 1 ≤ G.P₂ t; omega
  rw [if_neg hreq] at hs
  by_cases hu : ∃ x y, extraUnit G t x y
  · obtain ⟨x, y, hxy⟩ := hu
    have := manyP₂_of_extraUnit g ht hxy
    omega
  rw [if_neg hu] at hs
  by_cases hhp : ∃ x y, G.halfPlan t x y
  · rw [if_pos hhp] at hs
    have := g.P₂_half ht hreq hhp
    unfold manyP₂; rw [hs]; change 1 ≤ G.P₂ t; omega
  rw [if_neg hhp, if_pos ⟨a, b, hh⟩] at hs
  obtain ⟨x, y, hx, he⟩ := hs
  have hedge : G.edge t x y := by rcases hx with h | h | h <;> exact h.1
  unfold manyP₂
  rw [he, manyTicket_sum G.T hedge.1 hedge.2.1]

private theorem manyWeight₂_le {G : Seven.Board E} (g : G.Good) {t a b : E}
    (ht : t ∈ G.W) (ha : a ∈ G.T) (hb : b ∈ G.T) : manyWeight₂ G t a b ≤ 2 := by
  have h1 : manyWeight₂ G t a b ≤ ∑ j ∈ G.T, manyWeight₂ G t a j :=
    Finset.single_le_sum (f := manyWeight₂ G t a) (fun _ _ => Nat.zero_le _) hb
  have h2 : (∑ j ∈ G.T, manyWeight₂ G t a j) ≤ manyP₂ G t :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ G.T, manyWeight₂ G t i j)
      (fun _ _ => Nat.zero_le _) ha
  exact h1.trans (h2.trans (manyP₂_le g ht))

private theorem manyM₂a_eq_sum_H {G : Seven.Board E} {t a : E} (ha : a ∈ G.T) :
    manyM₂a G t a = ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b := by
  unfold manyM₂a Seven.Board.H
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  simp [Seven.Board.edge, hb, ha]

private theorem manyM₂a_le_h {G : Seven.Board E} (g : G.Good) {t a : E} (ha : a ∈ G.T) :
    manyM₂a G t a ≤ 2 * G.h t a := by
  rw [manyM₂a_eq_sum_H ha]
  calc
    _ ≤ ∑ _b ∈ G.H t a, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro b hb
      exact manyWeight₂_le g (Seven.Board.src_mem_W hb) ha (Seven.Board.mem_H.mp hb).1
    _ = 2 * G.h t a := by simp [Seven.Board.h, Nat.mul_comm]

private theorem manyConservation₂ {G : Seven.Board E} (g : G.Good)
    (F : Finset E) (hW : G.W = (F : Set E)) :
    ∑ t ∈ F, manyP₂ G t = ∑ s ∈ F, manyM₂ G s := by
  unfold manyP₂ manyM₂ manyM₂a
  rw [Finset.sum_comm, Finset.sum_comm (s := F) (t := G.T)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.sum_comm (s := F) (t := G.T)]
  apply Finset.sum_congr rfl
  intro b _
  have he :
      (∑ t ∈ F, manyWeight₂ G t a b) =
        ∑ t ∈ F.filter (fun t => G.edge t a b), manyWeight₂ G t a b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : G.edge t a b
    · simp [h]
    · have ht' : t ∈ G.W := by rw [hW]; exact ht
      simp [h, manyWeight₂_zero g ht' h]
  rw [he, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t + b - a) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htF, hed⟩ := Finset.mem_filter.mp ht
    have ht' : t ∈ G.W := by rw [hW]; exact htF
    have hs := Seven.Board.edge_target hed
    rw [hW] at hs
    exact Finset.mem_filter.mpr ⟨hs, Seven.Board.edge_reverse ht' hed⟩
  · intro t₁ _ t₂ _ h
    exact add_right_cancel (sub_left_injective h)
  · intro s hs
    obtain ⟨hsF, hed⟩ := Finset.mem_filter.mp hs
    have hs' : s ∈ G.W := by rw [hW]; exact hsF
    have ht := Seven.Board.edge_target hed
    rw [hW] at ht
    exact ⟨s + a - b, Finset.mem_filter.mpr ⟨ht, Seven.Board.edge_reverse hs' hed⟩, by abel⟩
  · intro t _
    have h : t + b - a + a - b = t := by abel
    rw [h]

private inductive ManyArrivalInfo (G : Seven.Board E) (s a b : E) : Prop where
  | base (hw : manyWeight₂ G (s + a - b) a b = G.weight₂ (s + a - b) a b)
      (hinfo : G.ArrivalInfo s a b)
  | exUnit (hw : manyWeight₂ G (s + a - b) a b = 2) (hm : 3 ≤ G.m s a)
      (hfl : G.m s a = 3 → G.flagged s a b)
  | exHalf1 (hw : manyWeight₂ G (s + a - b) a b = 1) (hm : 2 ≤ G.m s a)
      (hfl : G.m s a = 2 → G.flagged s a b)
  | exHalf2 (hw : manyWeight₂ G (s + a - b) a b = 1) (hm : 2 ≤ G.m s a)
      (hm2 : G.m s a = 2 → G.flagged s a b ∧ IsShortPair G.K a b ∧ G.h s a ≤ 2)
  | exHalf3 (hw : manyWeight₂ G (s + a - b) a b = 1) (hm : 2 ≤ G.m s a)
      (hfl : ¬ G.flagged s a b)
      (p_mate : E) (hpB : p_mate ∈ G.B s a) (hsp : IsShortPair G.K a p_mate)
      (h2 : G.h s a = 2 → ¬ G.distinguished s a →
        ∀ c ∈ G.H s a, c ≠ b →
          ¬ (G.r (s + a - c) = 0 ∧ G.h (s + a - c) a = 2 ∧
            G.weight₂ (s + a - c) a c = 2))
      (h3 : 3 ≤ G.h s a → ∃ c ∈ G.B s a, p_mate ≠ c ∧ Steps.hasLight G.K (s + a - b) b c)

private theorem many_arrival_classify {G : Seven.Board E} (g : G.Good)
    {s a b : E} (hs : s ∈ G.W) (ha : a ∈ G.T) (hb : b ∈ G.H s a)
    (hpos : 0 < manyWeight₂ G (s + a - b) a b) :
    ManyArrivalInfo G s a b := by
  set t := s + a - b
  have ht : t ∈ G.W := Seven.Board.src_mem_W hb
  have e_ab : G.edge t a b := Seven.Board.edge_of_mem_H hs ha hb
  have hbT : b ∈ G.T := e_ab.2.1
  have h_ex : G.h s a = G.h t b := by
    have := g.h_exchange ht e_ab
    rwa [Seven.Board.src_add_eq] at this
  have hm_low : G.h t a + G.m t a ≤ G.m s a + 1 := by
    have := g.m_image_lower ht e_ab
    rwa [Seven.Board.src_add_eq] at this
  have hm_unfl : ¬ G.flagged s a b → G.h t a + G.m t a ≤ G.m s a := by
    intro hnf
    have hna : b ∉ G.A t a := fun h => hnf ⟨hb, h⟩
    have := g.m_image_lower_unflagged ht e_ab hna
    rwa [Seven.Board.src_add_eq] at this
  have hspec := manyWeight₂_spec G t
  unfold manyPaymentSpec at hspec
  split_ifs at hspec with h1 h2 h3 h4
  · have hw : manyWeight₂ G t a b = G.weight₂ t a b := by rw [hspec]
    exact ManyArrivalInfo.base hw (Seven.Board.arrival_classify g hs ha hb (hw ▸ hpos))
  · obtain ⟨x, y, hx, he⟩ := hspec
    rw [he] at hpos
    dsimp only at hpos
    have hpos1 : 0 < Seven.Board.ticket x y a b := by omega
    obtain ⟨hx_eq, hy_eq, ht1⟩ := Seven.Board.ticket_eq_one_of_pos hpos1
    subst x; subst y
    have hw2 : manyWeight₂ G t a b = 2 := by rw [he]; dsimp only; omega
    have h4 := hx.2.2.2
    refine ManyArrivalInfo.exUnit hw2 (by omega) ?_
    intro hm3
    by_contra hnf
    have := hm_unfl hnf
    omega
  · have hw : manyWeight₂ G t a b = G.weight₂ t a b := by rw [hspec]
    exact ManyArrivalInfo.base hw (Seven.Board.arrival_classify g hs ha hb (hw ▸ hpos))
  · obtain ⟨x, y, hx, he⟩ := hspec
    rw [he] at hpos
    obtain ⟨hx_eq, hy_eq, ht1⟩ := Seven.Board.ticket_eq_one_of_pos hpos
    subst x; subst y
    have hw1 : manyWeight₂ G t a b = 1 := by rw [he, ht1]
    rcases hx with h1' | h2' | h3'
    · have h3sum := h1'.2.2
      refine ManyArrivalInfo.exHalf1 hw1 (by omega) ?_
      intro hm2
      by_contra hnf
      have := hm_unfl hnf
      omega
    · have hha := h2'.2.1
      have hlt := h2'.2.2
      refine ManyArrivalInfo.exHalf2 hw1 (by omega) ?_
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
        exact hbm (Seven.Board.mem_B.mpr ⟨hfl.2, hnh⟩)
      have e_ba : G.edge t b a := ⟨hbT, ha, (Seven.Board.mem_H.mp hbH).2⟩
      exact ⟨hfl, g.reciprocal_short e_ab e_ba, by omega⟩
    · obtain ⟨_, p, b₀, hHta, hsp_pa, hBta, hbp, hbb₀, hbranch⟩ := h3'
      have hpH : p ∈ G.H t a := by rw [hHta]; simp
      have hb₀B : b₀ ∈ G.B t a := by rw [hBta]; simp
      have hnf : ¬ G.flagged s a b := by
        intro hf
        by_cases hbH : b ∈ G.H t a
        · rw [hHta, Finset.mem_singleton] at hbH; exact hbp hbH
        · have hbB : b ∈ G.B t a := Seven.Board.mem_B.mpr ⟨hf.2, hbH⟩
          rw [hBta, Finset.mem_singleton] at hbB; exact hbb₀ hbB
      have hpBs : p ∈ G.B s a := by
        have := g.persist_B ht e_ab (g.H_subset_A ht a hpH) (Ne.symm hbp)
        rwa [Seven.Board.src_add_eq] at this
      have hb₀Bs : b₀ ∈ G.B s a := by
        have := g.persist_B ht e_ab (Seven.Board.mem_B.mp hb₀B).1 (Ne.symm hbb₀)
        rwa [Seven.Board.src_add_eq] at this
      have hpb₀ : p ≠ b₀ := fun h => (Seven.Board.mem_B.mp hb₀B).2 (h ▸ hpH)
      have hm2 : 2 ≤ G.m s a := by
        have hsub : ({p, b₀} : Finset E) ⊆ G.B s a := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hpb₀] at hc
        exact hc
      refine ManyArrivalInfo.exHalf3 hw1 hm2 hnf p hpBs (Steps.isShortPair_symm hsp_pa) ?_ ?_
      · intro hh2 hnd c hcH hcb
        rcases hbranch with hq1 | ⟨_, hnoc⟩ | ⟨hq3, _⟩
        · omega
        · have hs_eq : t + b - a = s := Seven.Board.src_add_eq s a b
          rw [hs_eq] at hnoc
          intro hbad
          exact hnoc ⟨c, hcH, hcb, hnd, hbad⟩
        · omega
      · intro hh3
        rcases hbranch with hq1 | ⟨hq2, _⟩ | ⟨_, _, hlb⟩
        · omega
        · omega
        · exact ⟨b₀, hb₀Bs, hpb₀, hlb⟩
  · simp [hspec] at hpos

private theorem many_arrival_m_pos {G : Seven.Board E} (g : G.Good)
    {s a b : E} (hs : s ∈ G.W) (ha : a ∈ G.T) (hb : b ∈ G.H s a)
    (hpos : 0 < manyWeight₂ G (s + a - b) a b) : 1 ≤ G.m s a := by
  cases many_arrival_classify g hs ha hb hpos with
  | base hw hinfo =>
    exact Seven.Board.arrival_m_pos g hs ha hb (hw ▸ hpos)
  | exUnit _ hm => omega
  | exHalf1 _ hm => omega
  | exHalf2 _ hm => omega
  | exHalf3 _ hm => omega

private theorem many_le_base_of_m1 {G : Seven.Board E} (g : G.Good)
    {t a : E} (ht : t ∈ G.W) (ha : a ∈ G.T) (hm1 : G.m t a = 1) :
    manyM₂a G t a ≤ G.M₂a t a := by
  rw [manyM₂a_eq_sum_H ha, Seven.Board.M₂a_eq_sum_H ha]
  apply Finset.sum_le_sum
  intro b hb
  by_cases hp : 0 < manyWeight₂ G (t + a - b) a b
  · cases many_arrival_classify g ht ha hb hp with
    | base hw => omega
    | exUnit _ hm => omega
    | exHalf1 _ hm => omega
    | exHalf2 _ hm => omega
    | exHalf3 _ hm => omega
  · omega

private theorem unflagged_turn_ex3_unique {G : Seven.Board E} (g : G.Good)
    {t a b₁ b₂ p₁ p₂ c₁ c₂ : E} (ha : a ∈ G.T) (hm2 : G.m t a = 2)
    (hb₁ : b₁ ∈ G.H t a) (hb₂ : b₂ ∈ G.H t a)
    (hp₁ : p₁ ∈ G.B t a) (hsp₁ : IsShortPair G.K a p₁)
    (hc₁ : c₁ ∈ G.B t a) (hpc₁ : p₁ ≠ c₁) (hl₁ : Steps.hasLight G.K (t + a - b₁) b₁ c₁)
    (hp₂ : p₂ ∈ G.B t a) (hsp₂ : IsShortPair G.K a p₂)
    (hc₂ : c₂ ∈ G.B t a) (hpc₂ : p₂ ≠ c₂) (hl₂ : Steps.hasLight G.K (t + a - b₂) b₂ c₂) :
    b₁ = b₂ := by
  have hp₁T : p₁ ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hp₁).1).1
  have hp₂T : p₂ ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hp₂).1).1
  have hp_eq : p₁ = p₂ :=
    Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hp₁T hp₂T hsp₁ hsp₂
  subst hp_eq
  have hB_eq : G.B t a = {p₁, c₁} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    · rw [Finset.card_pair hpc₁]; exact hm2.le
  have hc₂_in : c₂ ∈ ({p₁, c₁} : Finset E) := hB_eq ▸ hc₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc₂_in
  have hc_eq : c₂ = c₁ := hc₂_in.resolve_left hpc₂.symm
  subst hc_eq
  exact Seven.Board.turn_diversion_unique g ha hc₁ hb₁ hb₂ hl₁ hl₂

private theorem sum_le_two_of_flagged_or_unique {α : Type*} (S : Finset α)
    (f : α → ℕ) (P Q : α → Prop)
    (hsplit : ∀ x ∈ S, 0 < f x → (P x ∧ f x ≤ 1) ∨ (Q x ∧ f x ≤ 1))
    (hP : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x = y)
    (hQ : ∀ x ∈ S, ∀ y ∈ S, Q x → Q y → x = y) :
    ∑ x ∈ S, f x ≤ 2 := by
  have hle : ∀ x ∈ S, f x ≤ (if P x then 1 else 0) + (if Q x then 1 else 0) := by
    intro x hx
    by_cases hp : 0 < f x
    · rcases hsplit x hx hp with ⟨hpx, hfx⟩ | ⟨hqx, hfx⟩
      · rw [if_pos hpx]; omega
      · rw [if_pos hqx]; omega
    · omega
  calc
    ∑ x ∈ S, f x ≤ ∑ x ∈ S, ((if P x then 1 else 0) + (if Q x then 1 else 0)) :=
      Finset.sum_le_sum hle
    _ = (∑ x ∈ S, if P x then 1 else 0) + (∑ x ∈ S, if Q x then 1 else 0) :=
      Finset.sum_add_distrib
    _ ≤ 1 + 1 := by
      have h1 : (∑ x ∈ S, if P x then 1 else 0) ≤ 1 := by
        apply Seven.Board.sum_le_of_atMostOne_pos S _ 1
        · intro x _; split_ifs <;> omega
        · intro x hx y hy hxp hyp
          have hpx : P x := by by_contra h; simp [h] at hxp
          have hpy : P y := by by_contra h; simp [h] at hyp
          exact hP x hx y hy hpx hpy
      have h2 : (∑ x ∈ S, if Q x then 1 else 0) ≤ 1 := by
        apply Seven.Board.sum_le_of_atMostOne_pos S _ 1
        · intro x _; split_ifs <;> omega
        · intro x hx y hy hxq hyq
          have hqx : Q x := by by_contra h; simp [h] at hxq
          have hqy : Q y := by by_contra h; simp [h] at hyq
          exact hQ x hx y hy hqx hqy
      omega

private theorem many_distinguished_receipt [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t a : E} (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : G.distinguished t a) :
    manyM₂a G t a ≤ 2 * G.m t a ∧
      (G.edge t G.z a → G.m t a = 1 → manyM₂a G t a = 2 → Steps.IsEligible G.K a G.z) := by
  have hsum_eq := manyM₂a_eq_sum_H (G := G) (t := t) ha
  have hsix := g.six ht ha
  have hw_le : ∀ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤ 2 := fun b hb =>
    manyWeight₂_le g (Seven.Board.src_mem_W hb) ha (Seven.Board.mem_H.mp hb).1
  refine ⟨?_, ?_⟩
  · by_cases hm0 : G.m t a = 0
    · rw [hsum_eq, hm0, Nat.mul_zero]
      have hz : ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        by_contra hne
        have := many_arrival_m_pos g ht ha hb (Nat.pos_of_ne_zero hne)
        omega
      omega
    by_cases hle : G.h t a ≤ G.m t a
    · have := manyM₂a_le_h g (t := t) ha
      omega
    by_cases hm1 : G.m t a = 1
    · have h1 := many_le_base_of_m1 g ht ha hm1
      have h2 := (g.receipt ht ha).le_m
      omega
    have hm2 : G.m t a = 2 := by omega
    rw [hsum_eq, hm2]
    by_cases hh4 : G.h t a = 4
    · -- At `h = 4, m = 2`, every positive arrival is flagged (`≤ 2`) or `exHalf3` (`≤ 1`, unique).
      let P : E → Prop := fun b => G.flagged t a b
      let Q : E → Prop := fun b =>
        ∃ p c, p ∈ G.B t a ∧ IsShortPair G.K a p ∧ c ∈ G.B t a ∧ p ≠ c ∧
          Steps.hasLight G.K (t + a - b) b c
      have hsplit : ∀ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤
          (if P b then 2 else 0) + (if Q b then 1 else 0) := by
        intro b hb
        by_cases hp : 0 < manyWeight₂ G (t + a - b) a b
        · cases many_arrival_classify g ht ha hb hp with
          | base hw hinfo =>
            cases hinfo with
            | ord _ _ _ hfl => rw [if_pos (hfl (by omega))]; have := hw_le b hb; omega
            | addit _ hh => omega
            | distHalf _ _ _ hunfl =>
              have hfl : G.flagged t a b := by by_contra h; have := (hunfl h).2; omega
              rw [if_pos hfl]; have := hw_le b hb; omega
            | descHigh _ _ hfl => rw [if_pos (hfl (by omega))]; have := hw_le b hb; omega
            | recHigh _ hh => omega
            | sep hh => omega
            | chainArr _ _ hfl => rw [if_pos hfl]; have := hw_le b hb; omega
            | firstH _ hc =>
              have hfl : G.flagged t a b := hc.elim (fun h => by omega) (fun ⟨_, h, _⟩ => h)
              rw [if_pos hfl]; have := hw_le b hb; omega
            | nonrecH _ hh => omega
            | highH _ hh => omega
            | turnDiv _ hh => omega
          | exUnit _ hm3 => omega
          | exHalf1 hw _ hfl => rw [if_pos (hfl hm2)]; omega
          | exHalf2 hw _ hm2' => rw [if_pos (hm2' hm2).1]; omega
          | exHalf3 hw _ _ pm hpmB hsp _ h3 =>
            obtain ⟨c, hcB, hpc, hlc⟩ := h3 (by omega)
            rw [if_pos (show Q b from ⟨pm, c, hpmB, hsp, hcB, hpc, hlc⟩)]
            omega
        · omega
      have hsum_le : ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤
          (∑ b ∈ G.H t a, if P b then 2 else 0) +
          (∑ b ∈ G.H t a, if Q b then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hsplit
      have hP1 : (∑ b ∈ G.H t a, if P b then 2 else 0) ≤ 2 := by
        apply Seven.Board.sum_le_of_atMostOne_pos (G.H t a) _ 2
        · intro b _; split_ifs <;> omega
        · intro b₁ _ b₂ _ h1 h2
          have hp1 : P b₁ := by by_contra h; simp [h] at h1
          have hp2 : P b₂ := by by_contra h; simp [h] at h2
          exact g.flag_unique ha hp1 hp2
      have hQ1 : (∑ b ∈ G.H t a, if Q b then 1 else 0) ≤ 1 := by
        apply Seven.Board.sum_le_of_atMostOne_pos (G.H t a) _ 1
        · intro b _; split_ifs <;> omega
        · intro b₁ hb₁ b₂ hb₂ h1 h2
          have hq1 : Q b₁ := by by_contra h; simp [h] at h1
          have hq2 : Q b₂ := by by_contra h; simp [h] at h2
          obtain ⟨p₁, c₁, hp₁, hsp₁, hc₁, hpc₁, hl₁⟩ := hq1
          obtain ⟨p₂, c₂, hp₂, hsp₂, hc₂, hpc₂, hl₂⟩ := hq2
          exact unflagged_turn_ex3_unique g ha hm2 hb₁ hb₂ hp₁ hsp₁ hc₁ hpc₁ hl₁
            hp₂ hsp₂ hc₂ hpc₂ hl₂
      omega
    · have hh3 : G.h t a = 3 := by omega
      have hle4 := Seven.Board.sum_le_card_add_one (G.H t a)
        (fun b => manyWeight₂ G (t + a - b) a b) hw_le (by
          intro b₁ hb₁ b₂ hb₂ h1 h2
          have hfl_of : ∀ b ∈ G.H t a, 1 < manyWeight₂ G (t + a - b) a b → G.flagged t a b := by
            intro b hb hgt
            cases many_arrival_classify g ht ha hb (by omega) with
            | base hw hinfo =>
              cases hinfo with
              | ord _ _ _ hfl => exact hfl (by omega)
              | addit _ hh => omega
              | distHalf _ hw' => omega
              | descHigh _ _ hfl => exact hfl (by omega)
              | recHigh hw' => omega
              | sep hh => omega
              | chainArr hw' => omega
              | firstH hw' => omega
              | nonrecH hw' => omega
              | highH hw' => omega
              | turnDiv hw' => omega
            | exUnit _ hm3 => omega
            | exHalf1 hw' => omega
            | exHalf2 hw' => omega
            | exHalf3 hw' => omega
          exact g.flag_unique ha (hfl_of b₁ hb₁ h1) (hfl_of b₂ hb₂ h2))
      change ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤ G.h t a + 1 at hle4
      omega
  · intro hz hm1 hM2
    have h1 := many_le_base_of_m1 g ht ha hm1
    have h2 := (g.receipt ht ha).le_m
    exact (g.receipt ht ha).eligible hd hz hm1 (by omega)

private theorem many_outside_receipt_core [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t a : E} (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hno_dist : ¬ G.distinguished t a ∨ (G.edge t G.z a ∧ ¬ Steps.IsEligible G.K a G.z)) :
    manyM₂a G t a ≤ 2 * G.m t a ∧
    (0 < G.m t a → manyM₂a G t a + 1 ≤ 2 * G.m t a) ∧
    (0 < G.m t a → manyM₂a G t a + 1 = 2 * G.m t a →
      ((G.m t a = 1 ∧ ∃ x p, G.chain t a x p ∧ ¬ G.edge t G.z p ∧ ¬ G.edge t G.z a) ∨
        (G.mixed t a ∧ manyM₂a G t a = 3 ∧
          ∃ b p, b ∈ G.H t a ∧ p ∈ G.T ∧ G.H t a = {b, p} ∧ IsShortPair G.K b p ∧
            (¬ G.distinguished t a → G.M₂a t a = 3)))) := by
  have hsum_eq := manyM₂a_eq_sum_H (G := G) (t := t) ha
  have hsix := g.six ht ha
  have hw_le : ∀ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤ 2 := fun b hb =>
    manyWeight₂_le g (Seven.Board.src_mem_W hb) ha (Seven.Board.mem_H.mp hb).1
  have hkill_ord : ∀ b, G.distinguished t a →
      (G.edge t G.z a → b = G.z ∧ G.flagged t a b) → False := by
    intro b hd' hz
    rcases hno_dist with hnd | ⟨hze, hnel⟩
    · exact hnd hd'
    · obtain ⟨rfl, hfl⟩ := hz hze
      exact hnel (Seven.Board.flagged_eligible g ht hfl)
  have hkill_add : G.distinguished t a → G.z ∈ G.B t a → False := by
    intro hd' hzB
    rcases hno_dist with hnd | ⟨hze, _⟩
    · exact hnd hd'
    · exact (Seven.Board.mem_B.mp hzB).2 (Seven.Board.edge_mem_H hze)
  by_cases hm0 : G.m t a = 0
  · have hM0 : manyM₂a G t a = 0 := by
      rw [hsum_eq]
      apply Finset.sum_eq_zero
      intro b hb; by_contra hne
      have := many_arrival_m_pos g ht ha hb (Nat.pos_of_ne_zero hne); omega
    exact ⟨by omega, fun h => by omega, fun h => by omega⟩
  have hm_pos : 0 < G.m t a := Nat.pos_of_ne_zero hm0
  by_cases hlt : G.h t a < G.m t a
  · have := manyM₂a_le_h g (t := t) ha
    exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
  by_cases hm1 : G.m t a = 1
  · have hch_all : ∀ b ∈ G.H t a, 0 < manyWeight₂ G (t + a - b) a b →
        manyWeight₂ G (t + a - b) a b = 1 ∧ G.flagged t a b ∧
        ¬ G.edge t G.z b ∧ ¬ G.edge t G.z a ∧ ∃ x, G.chain t a x b := by
      intro b hb hp
      cases many_arrival_classify g ht ha hb hp with
      | base hw hinfo =>
        cases hinfo with
        | ord hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
        | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
        | distHalf hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
        | descHigh _ hm2 => omega
        | recHigh _ _ hm2 => omega
        | sep _ hm2 => omega
        | chainArr hw' _ hfl _ hnzb hnza h1 => exact ⟨by omega, hfl, hnzb, hnza, h1 hm1⟩
        | firstH _ hca => rcases hca with h | ⟨h, _⟩ <;> omega
        | nonrecH _ _ hm2 => omega
        | highH _ _ hm2 => omega
        | turnDiv _ _ hm2 => omega
      | exUnit _ hm3 => omega
      | exHalf1 _ hm2 => omega
      | exHalf2 _ hm2 => omega
      | exHalf3 _ hm2 => omega
    have hM1 : manyM₂a G t a ≤ 1 := by
      rw [hsum_eq]
      apply Seven.Board.sum_le_of_atMostOne_pos (G.H t a) _ 1
      · intro b hb
        by_cases hp : 0 < manyWeight₂ G (t + a - b) a b
        · exact (hch_all b hb hp).1.le
        · omega
      · intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
        exact g.flag_unique ha (hch_all b₁ hb₁ hp₁).2.1 (hch_all b₂ hb₂ hp₂).2.1
    refine ⟨by omega, fun _ => by omega, fun _ heq => ?_⟩
    left; refine ⟨hm1, ?_⟩
    rw [hsum_eq] at heq
    have hex : ∃ b ∈ G.H t a, 0 < manyWeight₂ G (t + a - b) a b := by
      by_contra hn
      have hz0 : ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b = 0 := by
        apply Finset.sum_eq_zero; intro b hb; by_contra hne
        exact hn ⟨b, hb, Nat.pos_of_ne_zero hne⟩
      omega
    obtain ⟨b, hb, hp⟩ := hex
    obtain ⟨_, _, hnzb, hnza, x, hx⟩ := hch_all b hb hp
    exact ⟨x, b, hx, hnzb, hnza⟩
  by_cases hm2 : G.m t a = 2
  · by_cases hmate : ∃ b ∈ G.H t a, 0 < manyWeight₂ G (t + a - b) a b ∧
        G.flagged t a b ∧ IsShortPair G.K a b
    · obtain ⟨b₀, hb₀, _, _, hsp₀⟩ := hmate
      have hb₀T : b₀ ∈ G.T := (Seven.Board.mem_H.mp hb₀).1
      have hfl_all : ∀ b ∈ G.H t a, 0 < manyWeight₂ G (t + a - b) a b → G.flagged t a b := by
        intro b hb hp
        cases many_arrival_classify g ht ha hb hp with
        | base hw hinfo =>
          cases hinfo with
          | ord hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
          | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
          | distHalf hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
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
            · have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hb₀T ha
                (Seven.Board.mem_H.mp hb).1 (Steps.isShortPair_symm hsp₀)
                (Steps.isShortPair_symm hsp_bp)
              exact (Seven.Board.edge_ne (Seven.Board.edge_of_mem_H ht ha hb) heq).elim
          | chainArr _ _ hfl => exact hfl
          | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
          | nonrecH _ hh => omega
          | highH _ _ _ h2 => exact (h2 hm2).1
          | turnDiv _ _ _ _ pm hpmB hsp_m =>
            have hpmT : pm ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hpmB).1).1
            have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hb₀T hpmT hsp₀ hsp_m
            subst heq; exact ((Seven.Board.mem_B.mp hpmB).2 hb₀).elim
        | exUnit _ hm3 => omega
        | exHalf1 _ _ hfl => exact hfl hm2
        | exHalf2 _ _ hm2' => exact (hm2' hm2).1
        | exHalf3 _ _ _ pm hpmB hsp_m =>
          have hpmT : pm ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hpmB).1).1
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hb₀T hpmT hsp₀ hsp_m
          subst heq; exact ((Seven.Board.mem_B.mp hpmB).2 hb₀).elim
      have hM2 : manyM₂a G t a ≤ 2 := by
        rw [hsum_eq]
        exact Seven.Board.sum_le_of_atMostOne_pos (G.H t a) _ 2 hw_le
          (fun b₁ hb₁ b₂ hb₂ hp₁ hp₂ => g.flag_unique ha (hfl_all b₁ hb₁ hp₁) (hfl_all b₂ hb₂ hp₂))
      exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
    · by_cases hh34 : 3 ≤ G.h t a
      · let P : E → Prop := fun b => G.flagged t a b
        let Q : E → Prop := fun b =>
          ∃ p c, p ∈ G.B t a ∧ IsShortPair G.K a p ∧ c ∈ G.B t a ∧ p ≠ c ∧
            Steps.hasLight G.K (t + a - b) b c
        have hM2 : manyM₂a G t a ≤ 2 := by
          rw [hsum_eq]
          apply sum_le_two_of_flagged_or_unique (G.H t a) _ P Q
          · intro b hb hp
            cases many_arrival_classify g ht ha hb hp with
            | base hw hinfo =>
              cases hinfo with
              | ord hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
              | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
              | distHalf hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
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
              | turnDiv hw' hh _ _ pm hpmB hsp h3 =>
                have hh3 : G.h t a = 3 := by omega
                obtain ⟨c, hcB, hpc, hlc⟩ := h3 hh3 hm2
                exact Or.inr ⟨⟨pm, c, hpmB, hsp, hcB, hpc, hlc⟩, by omega⟩
            | exUnit _ hm3 => omega
            | exHalf1 hw' _ hfl => exact Or.inl ⟨hfl hm2, by omega⟩
            | exHalf2 _ _ hm2' => exact (hmate ⟨b, hb, hp, (hm2' hm2).1, (hm2' hm2).2.1⟩).elim
            | exHalf3 hw' _ _ pm hpmB hsp _ h3 =>
              obtain ⟨c, hcB, hpc, hlc⟩ := h3 hh34
              exact Or.inr ⟨⟨pm, c, hpmB, hsp, hcB, hpc, hlc⟩, by omega⟩
          · intro b₁ _ b₂ _ hp₁ hp₂; exact g.flag_unique ha hp₁ hp₂
          · intro b₁ hb₁ b₂ hb₂ hq₁ hq₂
            obtain ⟨p₁, c₁, hp₁, hsp₁, hc₁, hpc₁, hl₁⟩ := hq₁
            obtain ⟨p₂, c₂, hp₂, hsp₂, hc₂, hpc₂, hl₂⟩ := hq₂
            exact unflagged_turn_ex3_unique g ha hm2 hb₁ hb₂ hp₁ hsp₁ hc₁ hpc₁ hl₁
              hp₂ hsp₂ hc₂ hpc₂ hl₂
        exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
      · have hh2 : G.h t a = 2 := by omega
        by_cases hsep2 : ∃ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b = 2
        · obtain ⟨b, hb, hwb2⟩ := hsep2
          have hsep_info : ∃ p ∈ G.T, G.H t a = {b, p} ∧ p ≠ b ∧ p ≠ a ∧
              IsShortPair G.K b p ∧ G.reciprocal (t + a - b) b p ∧
              G.r (t + a - b) = 0 ∧ G.h (t + a - b) a = 2 ∧
              G.weight₂ (t + a - b) a b = 2 ∧
              ((t + a - b) + (2 : ℝ) • (b - p) ∉ G.W) := by
            cases many_arrival_classify g ht ha hb (by omega) with
            | base hw hinfo =>
              cases hinfo with
              | ord hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
              | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
              | distHalf hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
              | descHigh _ _ _ h2 => exact (hmate ⟨b, hb, by omega, h2 hm2⟩).elim
              | recHigh hw' => omega
              | chainArr hw' => omega
              | firstH hw' => omega
              | nonrecH hw' => omega
              | highH hw' => omega
              | turnDiv hw' => omega
              | sep _ _ _ h2 =>
                obtain ⟨p, hpT, hH, hpb, hpa, hsp, hrec, hr0, hha2, hns⟩ := h2 hh2
                exact ⟨p, hpT, hH, hpb, hpa, hsp, hrec, hr0, hha2, by omega, hns (by omega)⟩
            | exUnit _ hm3 => omega
            | exHalf1 hw' => omega
            | exHalf2 hw' => omega
            | exHalf3 hw' => omega
          obtain ⟨p, hpT, hH, hpb, hpa, hsp, hrec, hr0, hha2, hwb2_base, hns⟩ := hsep_info
          have hpH : p ∈ G.H t a := by rw [hH]; simp
          have hbT : b ∈ G.T := (Seven.Board.mem_H.mp hb).1
          have hnf_p : ¬ G.flagged t a p :=
            Seven.Board.mate_not_flagged g ht ha hpT hbT (Steps.isShortPair_symm hsp)
              (Seven.Board.edge_ne (Seven.Board.edge_of_mem_H ht ha hb)).symm
          have hwp1 : manyWeight₂ G (t + a - p) a p ≤ 1 ∧
              (¬ G.distinguished t a → manyWeight₂ G (t + a - p) a p ≤ G.weight₂ (t + a - p) a p) := by
            by_cases hpp : 0 < manyWeight₂ G (t + a - p) a p
            · cases many_arrival_classify g ht ha hpH hpp with
              | base hw hinfo =>
                refine ⟨?_, fun _ => by omega⟩
                by_contra hgt
                have hwp2 : G.weight₂ (t + a - p) a p = 2 := by have := hw_le p hpH; omega
                cases hinfo with
                | ord hd' _ _ _ hz => exact (hkill_ord p hd' hz).elim
                | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
                | distHalf hd' _ _ _ hz => exact (hkill_ord p hd' hz).elim
                | descHigh _ _ _ h2' => exact hmate ⟨p, hpH, by omega, h2' hm2⟩
                | recHigh hw' => omega
                | chainArr hw' => omega
                | firstH hw' => omega
                | nonrecH hw' => omega
                | highH hw' => omega
                | turnDiv hw' => omega
                | sep _ _ _ h2p =>
                  obtain ⟨q, _, hHq, hqp, _, _, hrec_p, _⟩ := h2p hh2
                  have hqb : q = b := by
                    have hb' : b ∈ ({p, q} : Finset E) := by rw [← hHq]; exact hb
                    simp [hpb.symm] at hb'; exact hb'.symm
                  rw [hqb] at hrec_p
                  have h2bp : (t + a - b) + (2 : ℝ) • (b - p) ∈ G.W := by
                    convert Seven.Board.edge_target hrec_p.1 using 1; module
                  exact hns h2bp
              | exUnit _ hm3 => omega
              | exHalf1 _ _ hfl => exact (hnf_p (hfl hm2)).elim
              | exHalf2 _ _ hm2' => exact (hnf_p (hm2' hm2).1).elim
              | exHalf3 hw' _ _ _ _ _ h2 _ =>
                refine ⟨by omega, fun hnd => ?_⟩
                exact (h2 hh2 hnd b hb hpb.symm ⟨hr0, hha2, hwb2_base⟩).elim
            · exact ⟨by omega, fun _ => by omega⟩
          have hM_eq : manyM₂a G t a = manyWeight₂ G (t + a - b) a b + manyWeight₂ G (t + a - p) a p := by
            rw [hsum_eq, hH, Finset.sum_pair hpb.symm]
          refine ⟨by omega, fun _ => by omega, fun _ heq => Or.inr ?_⟩
          refine ⟨⟨hh2, hm2⟩, by omega, b, p, hb, hpT, hH, hsp, fun hnd => ?_⟩
          have hbase_eq : G.M₂a t a = G.weight₂ (t + a - b) a b + G.weight₂ (t + a - p) a p := by
            rw [Seven.Board.M₂a_eq_sum_H ha, hH, Finset.sum_pair hpb.symm]
          have hle_b := (g.receipt ht ha).outside hnd hm_pos
          have := hwp1.2 hnd
          omega
        · have hM2 : manyM₂a G t a ≤ 2 := by
            rw [hsum_eq]
            calc
              _ ≤ ∑ _b ∈ G.H t a, (1 : ℕ) := by
                apply Finset.sum_le_sum
                intro b hb
                have := hw_le b hb
                by_contra hgt
                exact hsep2 ⟨b, hb, by omega⟩
              _ = G.h t a := by simp [Seven.Board.h]
              _ = 2 := hh2
          exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩
  · have hm3 : G.m t a = 3 := by omega
    have hh3 : G.h t a = 3 := by omega
    have hM4 : manyM₂a G t a ≤ 4 := by
      rw [hsum_eq]
      have h := Seven.Board.sum_le_card_add_one (G.H t a) _ hw_le (by
        intro b₁ hb₁ b₂ hb₂ h1 h2
        have hfl_of : ∀ b ∈ G.H t a, 1 < manyWeight₂ G (t + a - b) a b → G.flagged t a b := by
          intro b hb hgt
          cases many_arrival_classify g ht ha hb (by omega) with
          | base hw hinfo =>
            cases hinfo with
            | ord hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
            | addit hd' _ _ hzB => exact (hkill_add hd' hzB).elim
            | distHalf hd' _ _ _ hz => exact (hkill_ord b hd' hz).elim
            | descHigh _ _ hfl => exact hfl (by omega)
            | recHigh hw' => omega
            | sep hh => omega
            | chainArr hw' => omega
            | firstH hw' => omega
            | nonrecH hw' => omega
            | highH hw' => omega
            | turnDiv hw' => omega
          | exUnit _ _ hfl => exact hfl hm3
          | exHalf1 hw' => omega
          | exHalf2 hw' => omega
          | exHalf3 hw' => omega
        exact g.flag_unique ha (hfl_of b₁ hb₁ h1) (hfl_of b₂ hb₂ h2))
      change ∑ b ∈ G.H t a, manyWeight₂ G (t + a - b) a b ≤ G.h t a + 1 at h
      omega
    exact ⟨by omega, fun _ => by omega, fun _ _ => by omega⟩

private theorem many_outside_receipt [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t a : E} (ht : t ∈ G.W) (ha : a ∈ G.T)
    (hd : ¬ G.distinguished t a) :
    manyM₂a G t a ≤ 2 * G.m t a ∧
    (0 < G.m t a → manyM₂a G t a + 1 ≤ 2 * G.m t a) ∧
    (0 < G.m t a → manyM₂a G t a + 1 = 2 * G.m t a →
      ((G.m t a = 1 ∧ ∃ x p, G.chain t a x p ∧ ¬ G.edge t G.z p ∧ ¬ G.edge t G.z a) ∨
        (G.mixed t a ∧ G.M₂a t a = 3))) := by
  have hcore := many_outside_receipt_core g ht ha (Or.inl hd)
  refine ⟨hcore.1, hcore.2.1, fun hm heq => ?_⟩
  rcases hcore.2.2 hm heq with h1 | ⟨hmix, _, _, _, _, _, _, _, hM3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hmix, hM3 hd⟩

private theorem many_local_i_receipt [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t i : E} (ht : t ∈ G.W) (hi : i ∈ G.T)
    (hz_edge : G.edge t G.z i) (hnel : ¬ Steps.IsEligible G.K i G.z) :
    manyM₂a G t i ≤ 2 * G.m t i ∧
      (0 < G.m t i → manyM₂a G t i + 2 ≤ 2 * G.m t i) := by
  have hcore := many_outside_receipt_core g ht hi (Or.inr ⟨hz_edge, hnel⟩)
  refine ⟨hcore.1, fun hm => ?_⟩
  have h1 := hcore.2.1 hm
  by_contra hlt
  have heq : manyM₂a G t i + 1 = 2 * G.m t i := by omega
  rcases hcore.2.2 hm heq with ⟨_, _, _, _, _, hno_zi⟩ | ⟨_, _, b, p, hb, hpT, hH, hsp, _⟩
  · exact hno_zi hz_edge
  · have hzH : G.z ∈ G.H t i := Seven.Board.edge_mem_H hz_edge
    rw [hH, Finset.mem_insert, Finset.mem_singleton] at hzH
    rcases hzH with rfl | rfl
    · exact g.unpaired p hpT hsp
    · exact g.unpaired b (Seven.Board.mem_H.mp hb).1 (Steps.isShortPair_symm hsp)

private noncomputable def manyDeficit (G : Seven.Board E) (t a : E) : ℕ :=
  2 * G.m t a - manyM₂a G t a

private theorem manyDeficit_eq [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t a : E} (ht : t ∈ G.W) (ha : a ∈ G.T) :
    manyM₂a G t a + manyDeficit G t a = 2 * G.m t a := by
  unfold manyDeficit
  by_cases hd : G.distinguished t a
  · have := (many_distinguished_receipt g ht ha hd).1; omega
  · have := (many_outside_receipt g ht ha hd).1; omega

private theorem many_sum_deficit [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t : E} (ht : t ∈ G.W) :
    manyM₂ G t + (∑ a ∈ G.T, manyDeficit G t a) = 2 * ∑ a ∈ G.T, G.m t a := by
  unfold manyM₂
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ ha => manyDeficit_eq g ht ha

private theorem manyBalance₂ [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {t : E} (ht : t ∈ G.W) :
    manyM₂ G t + 2 ≤ 2 * G.r t + manyP₂ G t := by
  have hs := many_sum_deficit g ht
  have hm := g.sum_m_le ht
  have hPge := manyP₂_ge_base g ht
  by_cases hlarge : manyM₂ G t + 2 ≤ 2 * G.r t
  · omega
  have he : ∑ b ∈ G.T, G.m t b = G.r t := by omega
  have hdef : ∑ b ∈ G.T, manyDeficit G t b ≤ 1 := by omega
  by_cases hout : ∃ a ∈ G.T, ¬ G.distinguished t a ∧ 0 < G.m t a
  · obtain ⟨a, ha, hd, hma⟩ := hout
    have hpos : 1 ≤ manyDeficit G t a := by
      have := (many_outside_receipt g ht ha hd).2.1 hma
      unfold manyDeficit; omega
    have hle : manyDeficit G t a ≤ ∑ b ∈ G.T, manyDeficit G t b :=
      Finset.single_le_sum (f := manyDeficit G t) (fun _ _ => Nat.zero_le _) ha
    have hzero : ∀ b ∈ G.T, b ≠ a → manyDeficit G t b = 0 := by
      intro b hb hba
      have h := Seven.Board.two_terms_le G.T (manyDeficit G t) hb ha hba
      omega
    have hcom : G.common t a := by
      refine ⟨ha, hd, ?_, ?_, ?_⟩
      · intro k hk hka
        rw [← g.cover_missing ht he] at hk
        obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk
        have hba : b ≠ a := fun h => hka (h ▸ hkb)
        refine ⟨b, ?_, hkb⟩
        by_contra hn
        have hmb : 0 < G.m t b := Finset.card_pos.mpr ⟨k, hkb⟩
        have h1 : 1 ≤ manyDeficit G t b := by
          have := (many_outside_receipt g ht hb hn).2.1 hmb
          unfold manyDeficit; omega
        have h2 := hzero b hb hba
        omega
      · intro d hd'
        have hda : d ≠ a := fun h => hd (h ▸ hd')
        have hz := hzero d hd'.1 hda
        have hdeq := manyDeficit_eq g ht hd'.1
        have hh := manyM₂a_le_h g (t := t) hd'.1
        omega
      · intro d hd' hze hm1
        have hda : d ≠ a := fun h => hd (h ▸ hd')
        have hz := hzero d hd'.1 hda
        have hdeq := manyDeficit_eq g ht hd'.1
        exact (many_distinguished_receipt g ht hd'.1 hd').2 hze hm1 (by omega)
    have hdeq := manyDeficit_eq g ht ha
    have hex := (many_outside_receipt g ht ha hd).2.2 hma (by omega)
    have hhp : ∃ i j, G.halfPlan t i j := by
      rcases hex with ⟨_, x, p, hchain, hnzp, _⟩ | ⟨hmix, hr⟩
      · exact g.chain_halfPlan ht hcom hchain (fun h => hnzp h.2)
      · exact g.mixed_halfPlan ht hcom hmix hr
    have hp := g.P₂_pos ht hhp
    omega
  · have hreq : G.required t := by
      by_cases hf : G.r t = 0
      · exact Or.inl hf
      have hex : ∃ a ∈ G.T, 0 < G.m t a := by
        by_contra h
        have hz : ∑ a ∈ G.T, G.m t a = 0 := by
          apply Finset.sum_eq_zero; intro a ha; by_contra hne
          exact h ⟨a, ha, Nat.pos_of_ne_zero hne⟩
        omega
      obtain ⟨a, ha, hma⟩ := hex
      have hd : G.distinguished t a := by
        by_contra h; exact hout ⟨a, ha, h, hma⟩
      have heq : ∑ b ∈ G.T, G.m t b = G.m t a := by
        apply Finset.sum_eq_single_of_mem a ha
        intro b hb hba; by_contra hne
        have hdb : ¬ G.distinguished t b := fun h => hba (g.distinguished_unique ht h hd)
        exact hout ⟨b, hb, hdb, Nat.pos_of_ne_zero hne⟩
      have h1 : manyDeficit G t a ≤ ∑ b ∈ G.T, manyDeficit G t b :=
        Finset.single_le_sum (f := manyDeficit G t) (fun _ _ => Nat.zero_le _) ha
      have h2 := manyDeficit_eq g ht ha
      have h3 := manyM₂a_le_h g (t := t) ha
      exact Or.inr ⟨a, hd, by omega, by omega⟩
    have hp := g.P₂_required ht hreq
    omega

private theorem manyStrictOnY0 [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {y i : E} (f : E →L[ℝ] ℝ)
    (hy : y ∈ G.W) (hi : i ∈ G.T)
    (hsize : G.T.card = 5 ∨ G.T.card = 7)
    (hr2 : 2 ≤ G.r y)
    (hzi : G.edge y G.z i)
    (hnel : ¬ Steps.IsEligible G.K i G.z)
    (hacyc : ∀ a ∈ G.T, ∀ b ∈ G.T, G.edge y a b → f a < f b)
    (hhz0 : G.h y G.z = 0) :
    manyM₂ G y + 3 ≤ 2 * G.r y + manyP₂ G y := by
  by_contra hlt
  have hsd := many_sum_deficit g hy
  have hsm := g.sum_m_le hy
  have hd_i : G.distinguished y i := ⟨hi, g.H_subset_A hy i (Seven.Board.edge_mem_H hzi)⟩
  have hdef_ge : ∀ a ∈ G.T, 0 < G.m y a → 1 ≤ manyDeficit G y a := by
    intro a ha hma
    by_cases hai : a = i
    · subst hai
      have := (many_local_i_receipt g hy hi hzi hnel).2 hma
      unfold manyDeficit; omega
    · have hnd : ¬ G.distinguished y a := fun hd => hai (g.distinguished_unique hy hd hd_i)
      have := (many_outside_receipt g hy ha hnd).2.1 hma
      unfold manyDeficit; omega
  have hdef_i : 0 < G.m y i → 2 ≤ manyDeficit G y i := by
    intro hmi
    have := (many_local_i_receipt g hy hi hzi hnel).2 hmi
    unfold manyDeficit; omega
  have hsm_eq : ∑ a ∈ G.T, G.m y a = G.r y := by
    by_contra hne
    by_cases hzero : ∑ a ∈ G.T, G.m y a = 0
    · omega
    have hex : ∃ a ∈ G.T, 0 < G.m y a := by
      by_contra h
      have hz : ∑ a ∈ G.T, G.m y a = 0 := by
        apply Finset.sum_eq_zero; intro a ha; by_contra h0
        exact h ⟨a, ha, Nat.pos_of_ne_zero h0⟩
      exact hzero hz
    obtain ⟨a, ha, hma⟩ := hex
    have h1 := hdef_ge a ha hma
    have hle : manyDeficit G y a ≤ ∑ b ∈ G.T, manyDeficit G y b :=
      Finset.single_le_sum (f := manyDeficit G y) (fun _ _ => Nat.zero_le _) ha
    omega
  have hdef_sum : (∑ a ∈ G.T, manyDeficit G y a) + manyP₂ G y ≤ 2 := by omega
  let R := G.T.filter fun a => 0 < G.m y a
  have hR_sum : ∑ a ∈ R, manyDeficit G y a ≤ ∑ a ∈ G.T, manyDeficit G y a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hR_card : R.card ≤ ∑ a ∈ R, manyDeficit G y a := by
    calc
      R.card = ∑ _a ∈ R, (1 : ℕ) := by simp
      _ ≤ ∑ a ∈ R, manyDeficit G y a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨haT, hma⟩ := Finset.mem_filter.mp ha
        exact hdef_ge a haT hma
  have hR_ne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∑ a ∈ G.T, G.m y a = 0 := by
      apply Finset.sum_eq_zero; intro a ha; by_contra h0
      have : a ∈ R := Finset.mem_filter.mpr ⟨ha, Nat.pos_of_ne_zero h0⟩
      rw [hemp] at this; exact Finset.notMem_empty a this
    omega
  have hR_le2 : R.card ≤ 2 := by omega
  -- Helper: if `a ∈ R` is defined (`a ∉ missing y`), and `1 ≤ h y a`, then `3 ≤ h + m` gives `1 ≤ manyP₂`.
  have hno_rec_pair : ∀ u ∈ G.T, ∀ v ∈ G.T, G.edge y u v → ¬ G.edge y v u := by
    intro u hu v hv huv hvu
    have h1 := hacyc u hu v hv huv
    have h2 := hacyc v hv u hu hvu
    linarith
  by_cases hR1 : R.card = 1
  · obtain ⟨a, hRa⟩ := Finset.card_eq_one.mp hR1
    have haR : a ∈ R := by rw [hRa]; simp
    obtain ⟨haT, hma_pos⟩ := Finset.mem_filter.mp haR
    have hm_a_eq : G.m y a = G.r y := by
      rw [← hsm_eq]
      symm
      apply Finset.sum_eq_single_of_mem a haT
      intro b hb hba
      by_contra h0
      have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero h0⟩
      rw [hRa, Finset.mem_singleton] at hbR
      exact hba hbR
    have hBa_eq : G.B y a = G.missing y := g.B_eq_missing hy haT hm_a_eq
    have ha_not_miss : a ∉ G.missing y := hBa_eq ▸ G.self_notMem_B y a
    obtain ⟨q, hq⟩ := Seven.Board.outgoing_of_not_missing haT ha_not_miss
    have hM_a_eq : manyM₂a G y a = manyM₂ G y := by
      unfold manyM₂
      symm
      apply Finset.sum_eq_single_of_mem a haT
      intro b hb hba
      have hmb0 : G.m y b = 0 := by
        by_contra h0
        have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero h0⟩
        rw [hRa, Finset.mem_singleton] at hbR
        exact hba hbR
      have hdeq := manyDeficit_eq g hy hb
      omega
    have hha_pos : 1 ≤ G.h y a := by
      have := manyM₂a_le_h g (t := y) haT
      omega
    have hP1 : 1 ≤ manyP₂ G y :=
      manyP₂_of_extraHalf g hy (Or.inl ⟨hq, hha_pos, by omega⟩)
    have hdef_a : manyDeficit G y a ≤ 1 := by
      have hle : manyDeficit G y a ≤ ∑ b ∈ G.T, manyDeficit G y b :=
        Finset.single_le_sum (f := manyDeficit G y) (fun _ _ => Nat.zero_le _) haT
      omega
    have hai : a ≠ i := by
      intro he; subst he; have := hdef_i hma_pos; omega
    have hnd_a : ¬ G.distinguished y a := fun hd => hai (g.distinguished_unique hy hd hd_i)
    have hdeq_a := manyDeficit_eq g hy haT
    have hex := (many_outside_receipt g hy haT hnd_a).2.2 hma_pos (by omega)
    rcases hex with ⟨hm1, _⟩ | ⟨hmix, _⟩
    · omega
    · have hnot_req : ¬ G.required y := by
        rintro (hr0 | ⟨d, hd, hmd, _⟩)
        · omega
        · have hdi : d = i := g.distinguished_unique hy hd hd_i
          subst d
          have hmi0 : G.m y i = 0 := by
            by_contra h0
            have hiR : i ∈ R := Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h0⟩
            rw [hRa, Finset.mem_singleton] at hiR
            exact hai hiR.symm
          omega
      have hP2 : manyP₂ G y = 2 :=
        manyP₂_of_extraUnit g hy ⟨hnot_req, hq, by have := hmix.1; omega,
          by have := hmix.1; have := hmix.2; omega⟩
      have h1 := hdef_ge a haT hma_pos
      have hle : manyDeficit G y a ≤ ∑ b ∈ G.T, manyDeficit G y b :=
        Finset.single_le_sum (f := manyDeficit G y) (fun _ _ => Nat.zero_le _) haT
      omega
  · -- `R.card = 2`, say `R = {a₁, a₂}` with `a₁ ≠ a₂`.
    have hR2 : R.card = 2 := by
      have := Finset.card_pos.mpr hR_ne
      omega
    obtain ⟨a₁, a₂, ha₁₂, hR_eq⟩ := Finset.card_eq_two.mp hR2
    have ha₁R : a₁ ∈ R := by rw [hR_eq]; simp
    have ha₂R : a₂ ∈ R := by rw [hR_eq]; simp
    obtain ⟨ha₁T, hm₁_pos⟩ := Finset.mem_filter.mp ha₁R
    obtain ⟨ha₂T, hm₂_pos⟩ := Finset.mem_filter.mp ha₂R
    have hd1 : 1 ≤ manyDeficit G y a₁ := hdef_ge a₁ ha₁T hm₁_pos
    have hd2 : 1 ≤ manyDeficit G y a₂ := hdef_ge a₂ ha₂T hm₂_pos
    have htwo := Seven.Board.two_terms_le G.T (manyDeficit G y) ha₁T ha₂T ha₁₂
    have hP0 : manyP₂ G y = 0 := by omega
    have hdef1 : manyDeficit G y a₁ = 1 := by omega
    have hdef2 : manyDeficit G y a₂ = 1 := by omega
    have ha₁_ne_i : a₁ ≠ i := fun h => by subst h; have := hdef_i hm₁_pos; omega
    have ha₂_ne_i : a₂ ≠ i := fun h => by subst h; have := hdef_i hm₂_pos; omega
    have hnd₁ : ¬ G.distinguished y a₁ := fun hd => ha₁_ne_i (g.distinguished_unique hy hd hd_i)
    have hnd₂ : ¬ G.distinguished y a₂ := fun hd => ha₂_ne_i (g.distinguished_unique hy hd hd_i)
    have hex₁ := (many_outside_receipt g hy ha₁T hnd₁).2.2 hm₁_pos
      (by have := manyDeficit_eq g hy ha₁T; omega)
    have hex₂ := (many_outside_receipt g hy ha₂T hnd₂).2.2 hm₂_pos
      (by have := manyDeficit_eq g hy ha₂T; omega)
    have hmiss_union : G.missing y = G.B y a₁ ∪ G.B y a₂ := by
      rw [← g.cover_missing hy hsm_eq]
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨b, hbT, hkb⟩
        have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hbT, Finset.card_pos.mpr ⟨k, hkb⟩⟩
        rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hbR
        rcases hbR with rfl | rfl
        · exact Or.inl hkb
        · exact Or.inr hkb
      · rintro (h | h)
        · exact ⟨a₁, ha₁T, h⟩
        · exact ⟨a₂, ha₂T, h⟩
    have hr_eq : G.r y = G.m y a₁ + G.m y a₂ := by
      unfold Seven.Board.r Seven.Board.m
      rw [hmiss_union, Finset.card_union_of_disjoint (g.B_disjoint hy ha₁T ha₂T ha₁₂)]
    -- Helper: a defined exception must be a chain with `h = 1, m = 1`.
    have hdef_is_chain : ∀ a ∈ G.T, a ∉ G.missing y →
        ((G.m y a = 1 ∧ ∃ x p, G.chain y a x p ∧ ¬ G.edge y G.z p ∧ ¬ G.edge y G.z a) ∨
          (G.mixed y a ∧ G.M₂a y a = 3)) →
        G.h y a = 1 ∧ G.m y a = 1 ∧
          ∃ x p, G.chain y a x p ∧ ¬ G.edge y G.z p ∧ ¬ G.edge y G.z a := by
      intro a haT hna hex
      obtain ⟨q, hq⟩ := Seven.Board.outgoing_of_not_missing haT hna
      rcases hex with ⟨hm1, x, p, hch, hnzp, hnza⟩ | ⟨hmix, _⟩
      · have hha1 : 1 ≤ G.h y a := Seven.Board.edge_pos hch.choose_spec.choose_spec.2.2.2.1
        have hha_le1 : G.h y a ≤ 1 := by
          by_contra h2
          have := manyP₂_of_extraHalf g hy (Or.inl ⟨hq, hha1, by omega⟩)
          omega
        exact ⟨by omega, hm1, x, p, hch, hnzp, hnza⟩
      · have := manyP₂_of_extraHalf g hy (Or.inl ⟨hq, by have := hmix.1; omega,
          by have := hmix.1; have := hmix.2; omega⟩)
        omega
    -- Not both `a₁, a₂` can be missing!
    have hnot_both_miss : ¬ (a₁ ∈ G.missing y ∧ a₂ ∈ G.missing y) := by
      rintro ⟨hm₁, hm₂⟩
      have ha₁B₂ : a₁ ∈ G.B y a₂ := by
        rw [hmiss_union, Finset.mem_union] at hm₁
        exact hm₁.resolve_left (G.self_notMem_B y a₁)
      have ha₂B₁ : a₂ ∈ G.B y a₁ := by
        rw [hmiss_union, Finset.mem_union] at hm₂
        exact hm₂.resolve_right (G.self_notMem_B y a₂)
      rcases hex₁ with ⟨_, x₁, p₁, hch₁, _⟩ | ⟨hmix₁, _⟩
      · have hch₁' := hch₁
        obtain ⟨_, _, _, _, _, _, hB₁⟩ := hch₁'
        have hx₁ : a₂ = x₁ := by rw [hB₁, Finset.mem_singleton] at ha₂B₁; exact ha₂B₁
        subst x₁
        have hl := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp ha₁B₂).1).2
        exact g.chain_exclusion hy hch₁ ⟨ha₁T, ha₂T, hl⟩
      · rcases hex₂ with ⟨_, x₂, p₂, hch₂, _⟩ | ⟨hmix₂, _⟩
        · have hch₂' := hch₂
          obtain ⟨_, _, _, _, _, _, hB₂⟩ := hch₂'
          have hx₂ : a₁ = x₂ := by rw [hB₂, Finset.mem_singleton] at ha₁B₂; exact ha₁B₂
          subst x₂
          have hl := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp ha₂B₁).1).2
          exact g.chain_exclusion hy hch₂ ⟨ha₂T, ha₁T, hl⟩
        · have h3 := Seven.Board.three_terms_le G.T (G.h y) ha₁T ha₂T hi ha₁₂ ha₁_ne_i ha₂_ne_i
          have hhi := Seven.Board.edge_pos hzi
          have hsr := g.sum_h_add_r hy
          have hsm7 := g.small
          have := hmix₁.1; have := hmix₁.2; have := hmix₂.1; have := hmix₂.2
          omega
    -- Symmetry lemma: WLOG `a` is defined and `b` is the other element of `R`.
    have hsym : ∀ a b, a ∈ G.T → b ∈ G.T → a ≠ b → a ≠ i → b ≠ i →
        a ∉ G.missing y →
        G.missing y = G.B y a ∪ G.B y b →
        G.r y = G.m y a + G.m y b →
        ((G.m y a = 1 ∧ ∃ x p, G.chain y a x p ∧ ¬ G.edge y G.z p ∧ ¬ G.edge y G.z a) ∨
          (G.mixed y a ∧ G.M₂a y a = 3)) →
        ((G.m y b = 1 ∧ ∃ x p, G.chain y b x p ∧ ¬ G.edge y G.z p ∧ ¬ G.edge y G.z b) ∨
          (G.mixed y b ∧ G.M₂a y b = 3)) →
        False := by
      intro a b haT hbT hab hai hbi ha_def hmu hreq hex_a hex_b
      obtain ⟨hha1, hma1, x₁, p₁, hch₁, hnzp₁, hnza₁⟩ := hdef_is_chain a haT ha_def hex_a
      obtain ⟨t₀₁, l₁, hl₁, hs₀₁, ht₁, hp₁a, hBa⟩ := hch₁
      have hp₁T : p₁ ∈ G.T := hp₁a.1
      have hsp₁ : IsShortPair G.K a p₁ :=
        g.reciprocal_short hs₀₁.2.2.2.2.2.2.1.1 hs₀₁.2.2.2.2.2.2.1.2
      have hHa_eq : G.H y a = {p₁} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; subst hw; exact Seven.Board.edge_mem_H hp₁a
        · simp [Seven.Board.h] at hha1 ⊢; omega
      have hza : G.z ≠ a := fun h => g.unpaired p₁ hp₁T (h ▸ hsp₁)
      have hzp₁ : G.z ≠ p₁ := fun h => g.unpaired a haT (h ▸ Steps.isShortPair_symm hsp₁)
      have hp₁_not_miss : p₁ ∉ G.missing y := fun h =>
        (Seven.Board.mem_missing.mp h).2 ⟨a, hp₁a⟩
      have hz_not_miss : G.z ∉ G.missing y := fun h =>
        (Seven.Board.mem_missing.mp h).2 ⟨i, hzi⟩
      -- First rule out `b` being `mixed`!
      rcases hex_b with ⟨hmb1, x₂, p₂, hch₂, hnzp₂, hnzb⟩ | ⟨hmix_b, hMb3⟩
      · -- Both `a` and `b` are chains (`m = 1` each, so `r = 2`).
        obtain ⟨t₀₂, l₂, hl₂, hs₀₂, ht₂, hp₂b, hBb⟩ := hch₂
        have hp₂T : p₂ ∈ G.T := hp₂b.1
        have hsp₂ : IsShortPair G.K b p₂ :=
          g.reciprocal_short hs₀₂.2.2.2.2.2.2.1.1 hs₀₂.2.2.2.2.2.2.1.2
        have hzb : G.z ≠ b := fun h => g.unpaired p₂ hp₂T (h ▸ hsp₂)
        have hzp₂ : G.z ≠ p₂ := fun h => g.unpaired b hbT (h ▸ Steps.isShortPair_symm hsp₂)
        have hp₂_not_miss : p₂ ∉ G.missing y := fun h =>
          (Seven.Board.mem_missing.mp h).2 ⟨b, hp₂b⟩
        have hap₁ : a ≠ p₁ := (Seven.Board.edge_ne hp₁a).symm
        have hbp₂ : b ≠ p₂ := (Seven.Board.edge_ne hp₂b).symm
        have hp₁p₂ : p₁ ≠ p₂ := fun h => hab (g.edge_unique hy hp₁a (h ▸ hp₂b))
        have hap₂ : a ≠ p₂ := by
          intro h; subst h
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple haT hp₁T hbT
            hsp₁ (Steps.isShortPair_symm hsp₂)
          subst heq
          exact hno_rec_pair a haT p₁ hp₁T hp₂b hp₁a
        have hbp₁ : b ≠ p₁ := by
          intro h; subst b
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hbT hp₂T haT
            hsp₂ (Steps.isShortPair_symm hsp₁)
          rw [heq] at hp₂b
          exact hno_rec_pair a haT p₁ hp₁T hp₂b hp₁a
        have hr_val : G.r y = 2 := by omega
        have hx₁_miss : x₁ ∈ G.missing y := g.B_subset_missing hy haT (by rw [hBa]; simp)
        have hx₂_miss : x₂ ∈ G.missing y := g.B_subset_missing hy hbT (by rw [hBb]; simp)
        have hx₁x₂ : x₁ ≠ x₂ := by
          intro h
          have h1 : x₁ ∈ G.B y a := by rw [hBa]; simp
          have h2 : x₁ ∈ G.B y b := by rw [hBb, h]; simp
          exact Finset.disjoint_left.mp (g.B_disjoint hy haT hbT hab) h1 h2
        have hmiss_pair : G.missing y = {x₁, x₂} := by
          rw [hmu, hBa, hBb]; ext w; simp
        have h6 : ({a, p₁, p₂, G.z, x₁, x₂} : Finset E).card = 6 := by
          have ha_x₁ : a ≠ x₁ := fun h => ha_def (h ▸ hx₁_miss)
          have ha_x₂ : a ≠ x₂ := fun h => ha_def (h ▸ hx₂_miss)
          have hp₁_x₁ : p₁ ≠ x₁ := fun h => hp₁_not_miss (h ▸ hx₁_miss)
          have hp₁_x₂ : p₁ ≠ x₂ := fun h => hp₁_not_miss (h ▸ hx₂_miss)
          have hp₂_x₁ : p₂ ≠ x₁ := fun h => hp₂_not_miss (h ▸ hx₁_miss)
          have hp₂_x₂ : p₂ ≠ x₂ := fun h => hp₂_not_miss (h ▸ hx₂_miss)
          have hz_x₁ : G.z ≠ x₁ := fun h => hz_not_miss (h ▸ hx₁_miss)
          have hz_x₂ : G.z ≠ x₂ := fun h => hz_not_miss (h ▸ hx₂_miss)
          simp [Finset.card_insert_of_notMem, hap₁, hap₂, hza.symm, ha_x₁, ha_x₂,
            hp₁p₂, hzp₁.symm, hp₁_x₁, hp₁_x₂, hzp₂.symm, hp₂_x₁, hp₂_x₂, hz_x₁, hz_x₂, hx₁x₂]
        have h6_sub : ({a, p₁, p₂, G.z, x₁, x₂} : Finset E) ⊆ G.T := by
          intro w hw; simp at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          · exact haT
          · exact hp₁T
          · exact hp₂T
          · exact g.mem_z
          · exact (Seven.Board.mem_missing.mp hx₁_miss).1
          · exact (Seven.Board.mem_missing.mp hx₂_miss).1
        have hcard6 := Finset.card_le_card h6_sub
        have hcard7 : G.T.card = 7 := by omega
        have hsum_h5 : ∑ w ∈ G.T, G.h y w = 5 := by
          have := g.sum_h_add_r hy; omega
        have hip₁ : i ≠ p₁ := fun h => hnzp₁ (h ▸ hzi)
        have hip₂ : i ≠ p₂ := fun h => hnzp₂ (h ▸ hzi)
        have hiz : i ≠ G.z := (Seven.Board.edge_ne hzi).symm
        obtain ⟨q₁, hq₁⟩ := Seven.Board.outgoing_of_not_missing haT ha_def
        have hq₁a : q₁ ≠ a := (Seven.Board.edge_ne hq₁).symm
        have hq₁p₁ : q₁ ≠ p₁ := fun h => hno_rec_pair a haT p₁ hp₁T (h ▸ hq₁) hp₁a
        have hq₁x₁ : q₁ ≠ x₁ := fun h =>
          g.chain_exclusion hy ⟨t₀₁, l₁, hl₁, hs₀₁, ht₁, hp₁a, hBa⟩ (h ▸ g.edge_light hy hq₁)
        have hq₁z : q₁ ≠ G.z := fun h => by
          have := Seven.Board.edge_pos (h ▸ hq₁); omega
        by_cases hb_def : b ∉ G.missing y
        · -- Subcase 2a: `b` is also defined!
          obtain ⟨hhb1, _, _, _, _, _, _⟩ := hdef_is_chain b hbT hb_def
            (Or.inl ⟨hmb1, x₂, p₂, ⟨t₀₂, l₂, hl₂, hs₀₂, ht₂, hp₂b, hBb⟩, hnzp₂, hnzb⟩)
          have hHb_eq : G.H y b = {p₂} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro w hw; simp at hw; subst hw; exact Seven.Board.edge_mem_H hp₂b
            · simp [Seven.Board.h] at hhb1 ⊢; omega
          obtain ⟨q₂, hq₂⟩ := Seven.Board.outgoing_of_not_missing hbT hb_def
          have hq₂b : q₂ ≠ b := (Seven.Board.edge_ne hq₂).symm
          have hq₂p₂ : q₂ ≠ p₂ := fun h => hno_rec_pair b hbT p₂ hp₂T (h ▸ hq₂) hp₂b
          have hq₂x₂ : q₂ ≠ x₂ := fun h =>
            g.chain_exclusion hy ⟨t₀₂, l₂, hl₂, hs₀₂, ht₂, hp₂b, hBb⟩ (h ▸ g.edge_light hy hq₂)
          have hq₂z : q₂ ≠ G.z := fun h => by
            have := Seven.Board.edge_pos (h ▸ hq₂); omega
          have hq₁b : q₁ ≠ b := by
            intro h
            have haHb : a ∈ G.H y b := Seven.Board.edge_mem_H (h ▸ hq₁)
            rw [hHb_eq, Finset.mem_singleton] at haHb
            exact hap₂ haHb
          have hq₂a : q₂ ≠ a := by
            intro h
            have hbHa : b ∈ G.H y a := Seven.Board.edge_mem_H (h ▸ hq₂)
            rw [hHa_eq, Finset.mem_singleton] at hbHa
            exact hbp₁ hbHa
          have hT7 : G.T = {b, a, p₁, p₂, G.z, x₁, x₂} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hbT
              · exact haT
              · exact hp₁T
              · exact hp₂T
              · exact g.mem_z
              · exact (Seven.Board.mem_missing.mp hx₁_miss).1
              · exact (Seven.Board.mem_missing.mp hx₂_miss).1
            · have hb_not : b ∉ ({a, p₁, p₂, G.z, x₁, x₂} : Finset E) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨hab.symm, hbp₁, hbp₂, hzb.symm, ?_, ?_⟩
                · exact fun h => hb_def (h ▸ hx₁_miss)
                · exact fun h => hb_def (h ▸ hx₂_miss)
              rw [Finset.card_insert_of_notMem hb_not, h6, hcard7]
          have hi_in : i = x₁ ∨ i = x₂ := by
            have hi7 : i ∈ ({b, a, p₁, p₂, G.z, x₁, x₂} : Finset E) := hT7 ▸ hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi7
            rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hbi rfl).elim
            · exact (hai rfl).elim
            · exact (hip₁ rfl).elim
            · exact (hip₂ rfl).elim
            · exact (hiz rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hq₁_in : q₁ = p₂ ∨ q₁ = x₂ := by
            have hq7 : q₁ ∈ ({b, a, p₁, p₂, G.z, x₁, x₂} : Finset E) := hT7 ▸ hq₁.2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq7
            rcases hq7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hq₁b rfl).elim
            · exact (hq₁a rfl).elim
            · exact (hq₁p₁ rfl).elim
            · exact Or.inl rfl
            · exact (hq₁z rfl).elim
            · exact (hq₁x₁ rfl).elim
            · exact Or.inr rfl
          have hq₂_in : q₂ = p₁ ∨ q₂ = x₁ := by
            have hq7 : q₂ ∈ ({b, a, p₁, p₂, G.z, x₁, x₂} : Finset E) := hT7 ▸ hq₂.2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq7
            rcases hq7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hq₂b rfl).elim
            · exact (hq₂a rfl).elim
            · exact Or.inl rfl
            · exact (hq₂p₂ rfl).elim
            · exact (hq₂z rfl).elim
            · exact Or.inr rfl
            · exact (hq₂x₂ rfl).elim
          -- Count incoming edges of `q₁` when `i = x₁`, or `q₂` when `i = x₂`!
          rcases hi_in with rfl | rfl
          · -- `i = x₁`: only `a` enters `q₁`, so `h y q₁ = 1`!
            have hHq₁ : G.H y q₁ = {a} := by
              ext w; simp only [Finset.mem_singleton]
              constructor
              · intro hw
                have e_wq : G.edge y w q₁ := ⟨(Seven.Board.mem_H.mp hw).1, hq₁.2.1, (Seven.Board.mem_H.mp hw).2⟩
                have hw7 : w ∈ ({b, a, p₁, p₂, G.z, i, x₂} : Finset E) := hT7 ▸ e_wq.1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw7
                rcases hw7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · have hqq : q₁ = q₂ := g.edge_unique hy e_wq hq₂
                  rcases hq₁_in with h1 | h1 <;> rcases hq₂_in with h2 | h2
                  · exact (hp₁p₂ (h2.symm.trans (hqq.symm.trans h1))).elim
                  · exact (hip₂ (h2.symm.trans (hqq.symm.trans h1))).elim
                  · exact (hp₁_not_miss ((h2.symm.trans (hqq.symm.trans h1)) ▸ hx₂_miss)).elim
                  · exact (hx₁x₂ (h2.symm.trans (hqq.symm.trans h1))).elim
                · rfl
                · exact (hq₁a (g.edge_unique hy e_wq hp₁a)).elim
                · exact (hq₁b (g.edge_unique hy e_wq hp₂b)).elim
                · have hqi : q₁ = i := g.edge_unique hy e_wq hzi
                  rcases hq₁_in with h1 | h1
                  · exact (hip₂ (hqi.symm.trans h1)).elim
                  · exact (hx₁x₂ (hqi.symm.trans h1)).elim
                · exact ((Seven.Board.mem_missing.mp hx₁_miss).2 ⟨q₁, e_wq⟩).elim
                · exact ((Seven.Board.mem_missing.mp hx₂_miss).2 ⟨q₁, e_wq⟩).elim
              · rintro rfl; exact Seven.Board.edge_mem_H hq₁
            have hh1 : G.h y q₁ = 1 := by simp [Seven.Board.h, hHq₁]
            have := manyP₂_of_extraHalf g hy (Or.inr (Or.inr ⟨hq₁, p₁, i, hHa_eq,
              Steps.isShortPair_symm hsp₁, hBa, hq₁p₁, hq₁x₁, Or.inl hh1⟩))
            omega
          · -- `i = x₂`: only `b` enters `q₂`, so `h y q₂ = 1`!
            have hHq₂ : G.H y q₂ = {b} := by
              ext w; simp only [Finset.mem_singleton]
              constructor
              · intro hw
                have e_wq : G.edge y w q₂ := ⟨(Seven.Board.mem_H.mp hw).1, hq₂.2.1, (Seven.Board.mem_H.mp hw).2⟩
                have hw7 : w ∈ ({b, a, p₁, p₂, G.z, x₁, i} : Finset E) := hT7 ▸ e_wq.1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw7
                rcases hw7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rfl
                · have hqq : q₂ = q₁ := g.edge_unique hy e_wq hq₁
                  rcases hq₂_in with h2 | h2 <;> rcases hq₁_in with h1 | h1
                  · exact (hp₁p₂ (h2.symm.trans (hqq.trans h1))).elim
                  · exact (hp₁_not_miss ((h2.symm.trans (hqq.trans h1)) ▸ hx₂_miss)).elim
                  · exact (hp₂_not_miss ((h1.symm.trans (hqq.symm.trans h2)) ▸ hx₁_miss)).elim
                  · exact (hx₁x₂ (h2.symm.trans (hqq.trans h1))).elim
                · exact (hq₂a (g.edge_unique hy e_wq hp₁a)).elim
                · exact (hq₂b (g.edge_unique hy e_wq hp₂b)).elim
                · have hqi : q₂ = i := g.edge_unique hy e_wq hzi
                  rcases hq₂_in with h2 | h2
                  · exact (hip₁ (hqi.symm.trans h2)).elim
                  · exact (hx₁x₂ (h2.symm.trans hqi)).elim
                · exact ((Seven.Board.mem_missing.mp hx₁_miss).2 ⟨q₂, e_wq⟩).elim
                · exact ((Seven.Board.mem_missing.mp hx₂_miss).2 ⟨q₂, e_wq⟩).elim
              · rintro rfl; exact Seven.Board.edge_mem_H hq₂
            have hh1 : G.h y q₂ = 1 := by simp [Seven.Board.h, hHq₂]
            have := manyP₂_of_extraHalf g hy (Or.inr (Or.inr ⟨hq₂, p₂, i, hHb_eq,
              Steps.isShortPair_symm hsp₂, hBb, hq₂p₂, hq₂x₂, Or.inl hh1⟩))
            omega
        · -- Subcase 2b: `b` is missing!
          push_neg at hb_def
          have hbx₁ : b = x₁ := by
            rw [hmiss_pair, Finset.mem_insert, Finset.mem_singleton] at hb_def
            refine hb_def.resolve_right ?_
            intro h; subst h
            exact G.self_notMem_B y b (by rw [hBb]; simp)
          subst hbx₁
          have hhq₁_pos : 1 ≤ G.h y q₁ := Seven.Board.edge_pos hq₁
          by_cases hh1 : G.h y q₁ = 1
          · have := manyP₂_of_extraHalf g hy (Or.inr (Or.inr ⟨hq₁, p₁, b, hHa_eq,
              Steps.isShortPair_symm hsp₁, hBa, hq₁p₁, hq₁x₁, Or.inl hh1⟩))
            omega
          by_cases hh3 : 3 ≤ G.h y q₁
          · by_cases hqm : q₁ ∈ G.missing y
            · have hqx₂ : q₁ = x₂ := by
                rw [hmiss_pair, Finset.mem_insert, Finset.mem_singleton] at hqm
                exact hqm.resolve_left hq₁x₁
              subst hqx₂
              have hl : Steps.hasLight G.K y q₁ b :=
                (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp (by rw [hBb]; simp)).1).2
              have := manyP₂_of_extraHalf g hy (Or.inr (Or.inr ⟨hq₁, p₁, b, hHa_eq,
                Steps.isShortPair_symm hsp₁, hBa, hq₁p₁, hq₁x₁, Or.inr (Or.inr ⟨hh3, hqm, hl⟩)⟩))
              omega
            · obtain ⟨q', hq'⟩ := Seven.Board.outgoing_of_not_missing hq₁.2.1 hqm
              have hq'q₁ : q' ≠ q₁ := (Seven.Board.edge_ne hq').symm
              have hq'a : q' ≠ a := fun h => hno_rec_pair a haT q₁ hq₁.2.1 hq₁ (h ▸ hq')
              have hlt : G.h y q' < G.h y q₁ := by
                have h3 := Seven.Board.three_terms_le G.T (G.h y) hq₁.2.1 haT hq'.2.1 hq₁a hq'q₁.symm hq'a.symm
                omega
              have := manyP₂_of_extraHalf g hy (Or.inr (Or.inl ⟨hq', hh3, hlt⟩))
              omega
          · -- `G.h y q₁ = 2`!
            have hh2 : G.h y q₁ = 2 := by omega
            have hcomp : ∃ c ∈ G.H (y + q₁ - a) a, c ≠ q₁ ∧
                ¬ G.distinguished (y + q₁ - a) a ∧
                G.r (y + q₁ - a + a - c) = 0 ∧ G.h (y + q₁ - a + a - c) a = 2 ∧
                G.weight₂ (y + q₁ - a + a - c) a c = 2 := by
              by_contra hno
              have := manyP₂_of_extraHalf g hy (Or.inr (Or.inr ⟨hq₁, p₁, b, hHa_eq,
                Steps.isShortPair_symm hsp₁, hBa, hq₁p₁, hq₁x₁, Or.inr (Or.inl ⟨hh2, hno⟩)⟩))
              omega
            obtain ⟨c, hcH_s, hcq₁, hnd_s, hr0_src, hha2_src, hw2_src⟩ := hcomp
            set s := y + q₁ - a
            have hs : s ∈ G.W := Seven.Board.edge_target hq₁
            have hHs_eq : G.H s a = insert q₁ ((G.H y q₁).erase a) := g.H_exchange hy hq₁
            have hhs2 : G.h s a = 2 := by rw [g.h_exchange hy hq₁]; exact hh2
            have hcHy : c ∈ G.H y q₁ := by
              rw [hHs_eq, Finset.mem_insert] at hcH_s
              exact Finset.mem_of_mem_erase (hcH_s.resolve_left hcq₁)
            have hcT : c ∈ G.T := (Seven.Board.mem_H.mp hcHy).1
            have e_cq₁ : G.edge y c q₁ := ⟨hcT, hq₁.2.1, (Seven.Board.mem_H.mp hcHy).2⟩
            have hc_not_miss : c ∉ G.missing y := fun h =>
              (Seven.Board.mem_missing.mp h).2 ⟨q₁, e_cq₁⟩
            have hsp_cq₁ : IsShortPair G.K c q₁ := by
              cases Seven.Board.arrival_classify g hs haT hcH_s (by omega) with
              | ord hd' => exact (hnd_s hd').elim
              | addit hd' => exact (hnd_s hd').elim
              | distHalf hd' => exact (hnd_s hd').elim
              | descHigh _ _ _ _ _ _ _ hha3 => omega
              | recHigh hw' => omega
              | chainArr hw' => omega
              | firstH hw' => omega
              | nonrecH hw' => omega
              | highH hw' => omega
              | turnDiv hw' => omega
              | sep _ _ _ h2 =>
                obtain ⟨p', _, hHs', hp'c, _, hsp_cp', _⟩ := h2 hhs2
                have hq₁_in' : q₁ ∈ ({c, p'} : Finset E) := by
                  rw [← hHs', hHs_eq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁_in'
                have hp'q₁ : p' = q₁ := (hq₁_in'.resolve_left hcq₁.symm).symm
                exact hp'q₁ ▸ hsp_cp'
            -- Also `G.H y c ⊆ {q₁}` because shifting `y` along `c → q₁` reaches full `src`!
            have hHc_sub : G.H y c ⊆ {q₁} := by
              intro w hw
              simp only [Finset.mem_singleton]
              by_contra hwq₁
              have hwB : w ∈ G.B (y + q₁ - c) c :=
                g.persist_B hy e_cq₁ (g.H_subset_A hy c hw) hwq₁
              have hwm := g.B_subset_missing (Seven.Board.edge_target e_cq₁) hcT hwB
              have heq_src : y + q₁ - c = s + a - c := by dsimp [s]; abel
              rw [heq_src] at hwm
              have hr1 : 1 ≤ G.r (s + a - c) := Finset.card_pos.mpr ⟨w, hwm⟩
              omega
            -- Now identify the 7th element `g₀` of `G.T`:
            have hnot_in6 : ∃ g₀ ∈ G.T, g₀ ∉ ({a, p₁, p₂, G.z, b, x₂} : Finset E) := by
              by_contra hall
              push_neg at hall
              have hsub : G.T ⊆ {a, p₁, p₂, G.z, b, x₂} := hall
              have hc := Finset.card_le_card hsub
              omega
            obtain ⟨g₀, hg₀T, hg₀_not⟩ := hnot_in6
            have hT7 : G.T = {g₀, a, p₁, p₂, G.z, b, x₂} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro w hw; simp at hw
                rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hg₀T
                · exact haT
                · exact hp₁T
                · exact hp₂T
                · exact g.mem_z
                · exact hbT
                · exact (Seven.Board.mem_missing.mp hx₂_miss).1
              · rw [Finset.card_insert_of_notMem hg₀_not, h6, hcard7]
            have hq₁_in : q₁ = p₂ ∨ q₁ = x₂ ∨ q₁ = g₀ := by
              have h7 : q₁ ∈ ({g₀, a, p₁, p₂, G.z, b, x₂} : Finset E) := hT7 ▸ hq₁.2.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at h7
              rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact (hq₁a rfl).elim
              · exact (hq₁p₁ rfl).elim
              · exact Or.inl rfl
              · exact (hq₁z rfl).elim
              · exact (hq₁x₁ rfl).elim
              · exact Or.inr (Or.inl rfl)
            have hg₀_ne : g₀ ≠ a ∧ g₀ ≠ p₁ ∧ g₀ ≠ p₂ ∧ g₀ ≠ G.z ∧ g₀ ≠ b ∧ g₀ ≠ x₂ := by
              simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hg₀_not
            rcases hq₁_in with hq1 | hq1 | hq1
            · -- `q₁ = p₂`: mate of `p₂` is `b`, so `c = b`, contradicting `c ∉ missing`!
              subst q₁
              have hcb : c = b := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp₂T hcT hbT
                (Steps.isShortPair_symm hsp_cq₁) (Steps.isShortPair_symm hsp₂)
              exact hc_not_miss (hcb ▸ hx₁_miss)
            · -- `q₁ = x₂`: `c` must be `g₀`, `H y x₂ = {a, g₀}`, `H y g₀ = ∅`, so `i` has nowhere to be!
              subst q₁
              have hcg₀ : c = g₀ := by
                have hc7 : c ∈ ({g₀, a, p₁, p₂, G.z, b, x₂} : Finset E) := hT7 ▸ hcT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc7
                rcases hc7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rfl
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple haT hq₁.2.1 hp₁T
                    hsp_cq₁ hsp₁
                  exact (hp₁_not_miss (this ▸ hx₂_miss)).elim
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp₁T hq₁.2.1 haT
                    hsp_cq₁ (Steps.isShortPair_symm hsp₁)
                  exact (ha_def (this ▸ hx₂_miss)).elim
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp₂T hq₁.2.1 hbT
                    hsp_cq₁ (Steps.isShortPair_symm hsp₂)
                  exact (hx₁x₂ this.symm).elim
                · exact (g.unpaired x₂ hq₁.2.1 hsp_cq₁).elim
                · exact (hc_not_miss hx₁_miss).elim
                · exact (hcq₁ rfl).elim
              subst c
              have hHx₂ : G.H y x₂ = {a, g₀} := by
                symm
                apply Finset.eq_of_subset_of_card_le
                · intro w hw; simp at hw
                  rcases hw with rfl | rfl
                  · exact Seven.Board.edge_mem_H hq₁
                  · exact hcHy
                · rw [Finset.card_pair hg₀_ne.1.symm]; exact hh2.le
              have hHg₀ : G.H y g₀ = ∅ := by
                apply Finset.eq_empty_iff_forall_notMem.mpr
                intro w hw
                have hwx₂ : w = x₂ := Finset.mem_singleton.mp (hHc_sub hw)
                subst w
                exact (Seven.Board.mem_missing.mp hx₂_miss).2 ⟨g₀, hq₁.2.1, hg₀T, (Seven.Board.mem_H.mp hw).2⟩
              have hi7 : i ∈ ({g₀, a, p₁, p₂, G.z, b, x₂} : Finset E) := hT7 ▸ hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi7
              rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · have := Seven.Board.edge_mem_H hzi
                rw [hHg₀] at this; exact Finset.notMem_empty _ this
              · exact hai rfl
              · exact hip₁ rfl
              · exact hip₂ rfl
              · exact hiz rfl
              · exact hbi rfl
              · have := Seven.Board.edge_mem_H hzi
                rw [hHx₂, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h
                · exact hza h
                · exact hg₀_ne.2.2.2.1 h.symm
            · -- `q₁ = g₀`: only possible mate of `g₀` is `x₂`, contradicting `c ∉ missing`!
              subst q₁
              have hcx₂ : c = x₂ := by
                have hc7 : c ∈ ({g₀, a, p₁, p₂, G.z, b, x₂} : Finset E) := hT7 ▸ hcT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc7
                rcases hc7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact (hcq₁ rfl).elim
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple haT hg₀T hp₁T
                    hsp_cq₁ hsp₁
                  exact (hg₀_ne.2.1 this).elim
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp₁T hg₀T haT
                    hsp_cq₁ (Steps.isShortPair_symm hsp₁)
                  exact (hg₀_ne.1 this).elim
                · have := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp₂T hg₀T hbT
                    hsp_cq₁ (Steps.isShortPair_symm hsp₂)
                  exact (hg₀_ne.2.2.2.2.1 this).elim
                · exact (g.unpaired g₀ hg₀T hsp_cq₁).elim
                · exact (hc_not_miss hx₁_miss).elim
                · rfl
              exact hc_not_miss (hcx₂ ▸ hx₂_miss)
      · -- `b` is `mixed` (`h b = 2, m b = 2, M₂a b = 3`), hence `b` is missing (`r = 3`).
        have hmb2 : G.m y b = 2 := hmix_b.2
        have hhb2 : G.h y b = 2 := hmix_b.1
        have hnd_b : ¬ G.distinguished y b := fun hd => hbi (g.distinguished_unique hy hd hd_i)
        -- Obtain `H y b = {u, v}` with `IsShortPair K u v` from `G.M₂a y b = 3`!
        have hHb_mates : ∃ u ∈ G.H y b, ∃ v ∈ G.H y b, u ≠ v ∧ IsShortPair G.K u v := by
          have hsum_b := Seven.Board.M₂a_eq_sum_H (G := G) (t := y) hbT
          rw [hsum_b] at hMb3
          have hex2 : ∃ u ∈ G.H y b, G.weight₂ (y + b - u) b u = 2 := by
            by_contra hno
            have hle2 : ∑ u ∈ G.H y b, G.weight₂ (y + b - u) b u ≤ 2 := by
              calc
                _ ≤ ∑ _u ∈ G.H y b, (1 : ℕ) := by
                  apply Finset.sum_le_sum
                  intro u hu
                  have := g.weight₂_le (Seven.Board.src_mem_W hu) hbT (Seven.Board.mem_H.mp hu).1
                  by_contra hgt; exact hno ⟨u, hu, by omega⟩
                _ = G.h y b := by simp [Seven.Board.h]
                _ = 2 := hhb2
            omega
          obtain ⟨u, hu, hwu2⟩ := hex2
          cases Seven.Board.arrival_classify g hy hbT hu (by omega) with
          | ord hd' => exact (hnd_b hd').elim
          | addit hd' => exact (hnd_b hd').elim
          | distHalf hd' => exact (hnd_b hd').elim
          | descHigh _ _ _ h2 =>
            -- Mate-flagged `descHigh` at `m = 2` forces `M₂a ≤ 2`, contradicting `M₂a = 3`!
            obtain ⟨hfl_u, hsp_u⟩ := h2 hmb2
            have huT : u ∈ G.T := (Seven.Board.mem_H.mp hu).1
            have hle2 : ∑ w ∈ G.H y b, G.weight₂ (y + b - w) b w ≤ 2 := by
              apply Seven.Board.sum_le_of_atMostOne_pos (G.H y b) _ 2
                (fun w hw => g.weight₂_le (Seven.Board.src_mem_W hw) hbT (Seven.Board.mem_H.mp hw).1)
              intro w₁ hw₁ w₂ hw₂ hp₁ hp₂
              have hfl_of : ∀ w ∈ G.H y b, 0 < G.weight₂ (y + b - w) b w → G.flagged y b w := by
                intro w hw hp
                cases Seven.Board.arrival_classify g hy hbT hw hp with
                | ord hd' => exact (hnd_b hd').elim
                | addit hd' => exact (hnd_b hd').elim
                | distHalf hd' => exact (hnd_b hd').elim
                | descHigh _ _ _ h2' => exact (h2' hmb2).1
                | recHigh _ _ _ hfl => exact hfl
                | sep _ _ _ h2' =>
                  obtain ⟨p', hp'T, hHb', hp'w, hp'b, hsp_wp', _⟩ := h2' hhb2
                  have hu_in : u ∈ ({w, p'} : Finset E) := hHb' ▸ hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
                  rcases hu_in with rfl | rfl
                  · exact (hp'b (Steps.short_pairs_disjoint g.body g.boundary g.noTriple huT hbT hp'T
                      (Steps.isShortPair_symm hsp_u) hsp_wp').symm).elim
                  · exact (Seven.Board.edge_ne (Seven.Board.edge_of_mem_H hy hbT hw)
                      (Steps.short_pairs_disjoint g.body g.boundary g.noTriple huT hbT
                        (Seven.Board.mem_H.mp hw).1 (Steps.isShortPair_symm hsp_u)
                        (Steps.isShortPair_symm hsp_wp'))).elim
                | chainArr _ _ hfl => exact hfl
                | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
                | nonrecH _ hh => omega
                | highH _ _ _ h2' => exact (h2' hmb2).1
                | turnDiv _ _ _ _ pm hpmB hsp_m =>
                  have hpmT : pm ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hpmB).1).1
                  have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hbT huT hpmT hsp_u hsp_m
                  subst heq; exact ((Seven.Board.mem_B.mp hpmB).2 hu).elim
              exact g.flag_unique hbT (hfl_of w₁ hw₁ hp₁) (hfl_of w₂ hw₂ hp₂)
            omega
          | recHigh hw' => omega
          | chainArr hw' => omega
          | firstH hw' => omega
          | nonrecH hw' => omega
          | highH hw' => omega
          | turnDiv hw' => omega
          | sep _ _ _ h2 =>
            obtain ⟨v, hvT, hHb', hvu, _, hsp_uv, _⟩ := h2 hhb2
            exact ⟨u, hu, v, by rw [hHb']; simp, hvu.symm, hsp_uv⟩
        obtain ⟨u, huH, v, hvH, huv, hsp_uv⟩ := hHb_mates
        have huT : u ∈ G.T := (Seven.Board.mem_H.mp huH).1
        have hvT : v ∈ G.T := (Seven.Board.mem_H.mp hvH).1
        have e_ub : G.edge y u b := ⟨huT, hbT, (Seven.Board.mem_H.mp huH).2⟩
        have e_vb : G.edge y v b := ⟨hvT, hbT, (Seven.Board.mem_H.mp hvH).2⟩
        have hu_not_miss : u ∉ G.missing y := fun h => (Seven.Board.mem_missing.mp h).2 ⟨b, e_ub⟩
        have hv_not_miss : v ∉ G.missing y := fun h => (Seven.Board.mem_missing.mp h).2 ⟨b, e_vb⟩
        -- Count 8 distinct elements in `G.T`: `missing y` (3) ∪ `{u, v, a, p₁, z}` (5)!
        have hap₁ : a ≠ p₁ := (Seven.Board.edge_ne hp₁a).symm
        have hzu : G.z ≠ u := fun h => g.unpaired v hvT (h ▸ hsp_uv)
        have hzv : G.z ≠ v := fun h => g.unpaired u huT (h ▸ Steps.isShortPair_symm hsp_uv)
        have hup₁ : u ≠ p₁ := fun h => hab (g.edge_unique hy (h ▸ e_ub) hp₁a).symm
        have hvp₁ : v ≠ p₁ := fun h => hab (g.edge_unique hy (h ▸ e_vb) hp₁a).symm
        have hua : u ≠ a := by
          intro h; subst h
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple haT hvT hp₁T hsp_uv hsp₁
          exact hvp₁ heq
        have hva : v ≠ a := by
          intro h; subst h
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple haT huT hp₁T
            (Steps.isShortPair_symm hsp_uv) hsp₁
          exact hup₁ heq
        let S5 : Finset E := {u, v, a, p₁, G.z}
        have hS5_card : S5.card = 5 := by
          simp [S5, Finset.card_insert_of_notMem, huv, hua, hup₁, hzu.symm,
            hva, hvp₁, hzv.symm, hap₁, hza.symm, hzp₁.symm]
        have hdisj : Disjoint (G.missing y) S5 := by
          apply Finset.disjoint_right.mpr
          intro w hw; simp [S5] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact hu_not_miss
          · exact hv_not_miss
          · exact ha_def
          · exact hp₁_not_miss
          · exact hz_not_miss
        have hsub : G.missing y ∪ S5 ⊆ G.T := by
          apply Finset.union_subset
          · intro w hw; exact (Seven.Board.mem_missing.mp hw).1
          · intro w hw; simp [S5] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact huT | exact hvT | exact haT | exact hp₁T | exact g.mem_z
        have hc8 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hS5_card] at hc8
        have hr3 : G.r y = 3 := by omega
        have hsmall := g.small
        change G.r y + 5 ≤ G.T.card at hc8
        omega
    by_cases ha₁_def : a₁ ∉ G.missing y
    · exact hsym a₁ a₂ ha₁T ha₂T ha₁₂ ha₁_ne_i ha₂_ne_i ha₁_def hmiss_union hr_eq hex₁ hex₂
    · push_neg at ha₁_def
      have ha₂_def : a₂ ∉ G.missing y := fun h => hnot_both_miss ⟨ha₁_def, h⟩
      exact hsym a₂ a₁ ha₂T ha₁T ha₁₂.symm ha₂_ne_i ha₁_ne_i ha₂_def
        (by rw [hmiss_union, Finset.union_comm]) (by omega) hex₂ hex₁

private theorem finite_strict_many [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) (Y Y₀ : Finset E) (hW : G.W = (Y : Set E))
    (hY₀ : Y₀ ⊆ Y) {i : E} (f : E →L[ℝ] ℝ) (hi : i ∈ G.T)
    (hsize : G.T.card = 5 ∨ G.T.card = 7)
    (hnel : ¬ Steps.IsEligible G.K i G.z)
    (hlocal : ∀ y ∈ Y₀, 2 ≤ G.r y ∧ G.edge y G.z i ∧ G.h y G.z = 0 ∧
      (∀ a ∈ G.T, ∀ b ∈ G.T, G.edge y a b → f a < f b)) :
    2 * Y.card + Y₀.card ≤ 2 * ∑ y ∈ Y, G.r y := by
  have hsum :
      (∑ y ∈ Y, (manyM₂ G y + 2 + if y ∈ Y₀ then 1 else 0)) ≤
        ∑ y ∈ Y, (2 * G.r y + manyP₂ G y) := by
    apply Finset.sum_le_sum
    intro y hy
    have hyW : y ∈ G.W := by rw [hW]; exact hy
    by_cases hy0 : y ∈ Y₀
    · rw [if_pos hy0]
      obtain ⟨hr2, hzi, hhz0, hacyc⟩ := hlocal y hy0
      exact manyStrictOnY0 g f hyW hi hsize hr2 hzi hnel hacyc hhz0
    · rw [if_neg hy0, add_zero]
      exact manyBalance₂ g hyW
  have hY0_sum : (∑ y ∈ Y, if y ∈ Y₀ then (1 : ℕ) else 0) = Y₀.card := by
    rw [← Finset.sum_filter]
    have heq : Y.filter (fun y => y ∈ Y₀) = Y₀ := by
      ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hY₀ h
    rw [heq]; simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, manyConservation₂ g Y hW, hY0_sum] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  omega

end Many

/-! ### Part 2: Strictness when `r = 1` on `Ω` (Appendix `K-one`) -/

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Modifying incoming receipts at a single middle `a₀` (and only decreasing other middles)
preserves `balance₂` whenever `a₀` satisfies the non-exceptional receipt bounds. -/
private theorem balance₂_of_one_middle_mod [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s a₀ : E} (hs : s ∈ G.W) (ha₀ : a₀ ∈ G.T)
    (M' : E → ℕ)
    (hother : ∀ a ∈ G.T, a ≠ a₀ → M' a ≤ G.M₂a s a)
    (hle_m : M' a₀ ≤ 2 * G.m s a₀)
    (hle_h : M' a₀ ≤ 2 * G.h s a₀)
    (helig : G.distinguished s a₀ → G.edge s G.z a₀ →
      G.m s a₀ = 1 → M' a₀ = 2 → Steps.IsEligible G.K a₀ G.z)
    (hout : ¬ G.distinguished s a₀ → 0 < G.m s a₀ → M' a₀ + 2 ≤ 2 * G.m s a₀) :
    (∑ a ∈ G.T, M' a) + 2 ≤ 2 * G.r s + G.P₂ s := by
  let def' : E → ℕ := fun a => 2 * G.m s a - M' a
  have hle_all : ∀ a ∈ G.T, M' a ≤ 2 * G.m s a := by
    intro a ha
    by_cases h : a = a₀
    · exact h ▸ hle_m
    · exact (hother a ha h).trans (g.receipt hs ha).le_m
  have hsum_def : (∑ a ∈ G.T, M' a) + (∑ a ∈ G.T, def' a) = 2 * ∑ a ∈ G.T, G.m s a := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have := hle_all a ha
    dsimp [def']; omega
  have hsm := g.sum_m_le hs
  by_cases hlarge : (∑ a ∈ G.T, M' a) + 2 ≤ 2 * G.r s
  · omega
  have he : ∑ a ∈ G.T, G.m s a = G.r s := by omega
  have hdef_le1 : ∑ a ∈ G.T, def' a ≤ 1 := by omega
  have hdef_ge : ∀ a ∈ G.T, ¬ G.distinguished s a → 0 < G.m s a → 1 ≤ def' a := by
    intro a ha hnd hma
    by_cases h : a = a₀
    · subst h; have := hout hnd hma; dsimp only [def']; omega
    · have h1 := hother a ha h
      have h2 := (g.receipt hs ha).outside hnd hma
      dsimp only [def']; omega
  by_cases hex_out : ∃ a ∈ G.T, ¬ G.distinguished s a ∧ 0 < G.m s a
  · obtain ⟨a, ha, hnd, hma⟩ := hex_out
    have ha_ne : a ≠ a₀ := by
      intro h; subst h
      have h2 := hout hnd hma
      have hle : def' a ≤ ∑ b ∈ G.T, def' b :=
        Finset.single_le_sum (f := def') (fun _ _ => Nat.zero_le _) ha
      have hdef_a_eq : def' a = 2 * G.m s a - M' a := rfl
      omega
    have hdef_a : 1 ≤ def' a := hdef_ge a ha hnd hma
    have hle_a : def' a ≤ ∑ b ∈ G.T, def' b :=
      Finset.single_le_sum (f := def') (fun _ _ => Nat.zero_le _) ha
    have hzero : ∀ b ∈ G.T, b ≠ a → def' b = 0 := by
      intro b hb hba
      have h := Seven.Board.two_terms_le G.T def' hb ha hba
      omega
    have hcom : G.common s a := by
      refine ⟨ha, hnd, ?_, ?_, ?_⟩
      · intro k hk hka
        rw [← g.cover_missing hs he] at hk
        obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk
        have hba : b ≠ a := fun h => hka (h ▸ hkb)
        refine ⟨b, ?_, hkb⟩
        by_contra hn
        have h1 := hdef_ge b hb hn (Finset.card_pos.mpr ⟨k, hkb⟩)
        have h2 := hzero b hb hba
        omega
      · intro d hd'
        have hda : d ≠ a := fun h => hnd (h ▸ hd')
        have hz := hzero d hd'.1 hda
        have hMd : M' d ≤ 2 * G.h s d := by
          by_cases h : d = a₀
          · exact h ▸ hle_h
          · exact (hother d hd'.1 h).trans (g.receipt hs hd'.1).le_h
        have hdm := hle_all d hd'.1
        dsimp [def'] at hz; omega
      · intro d hd' hze hm1
        have hda : d ≠ a := fun h => hnd (h ▸ hd')
        have hz := hzero d hd'.1 hda
        have hdm := hle_all d hd'.1
        dsimp [def'] at hz
        by_cases h : d = a₀
        · subst h; exact helig hd' hze hm1 (by omega)
        · have h1 := hother d hd'.1 h
          have h2 := (g.receipt hs hd'.1).le_m
          exact (g.receipt hs hd'.1).eligible hd' hze hm1 (by omega)
    have hMa_eq : G.M₂a s a + 1 = 2 * G.m s a := by
      have h1 := hother a ha ha_ne
      have h2 := (g.receipt hs ha).outside hnd hma
      have h3 := hle_all a ha
      have hdef_a_eq : def' a = 2 * G.m s a - M' a := rfl
      omega
    have hhp : ∃ i j, G.halfPlan s i j := by
      rcases (g.receipt hs ha).exception hnd hma hMa_eq with
        ⟨_, x, p, hch, hnzp, _⟩ | ⟨hmix, hr⟩
      · exact g.chain_halfPlan hs hcom hch (fun h => hnzp h.2)
      · exact g.mixed_halfPlan hs hcom hmix hr
    have hp := g.P₂_pos hs hhp
    omega
  · have hreq : G.required s := by
      by_cases hf : G.r s = 0
      · exact Or.inl hf
      have hex : ∃ a ∈ G.T, 0 < G.m s a := by
        by_contra h
        have hz : ∑ a ∈ G.T, G.m s a = 0 := by
          apply Finset.sum_eq_zero; intro a ha; by_contra h0
          exact h ⟨a, ha, Nat.pos_of_ne_zero h0⟩
        omega
      obtain ⟨a, ha, hma⟩ := hex
      have hd : G.distinguished s a := by
        by_contra h; exact hex_out ⟨a, ha, h, hma⟩
      have heq : ∑ b ∈ G.T, G.m s b = G.m s a := by
        apply Finset.sum_eq_single_of_mem a ha
        intro b hb hba; by_contra h0
        have hdb : ¬ G.distinguished s b := fun h => hba (g.distinguished_unique hs h hd)
        exact hex_out ⟨b, hb, hdb, Nat.pos_of_ne_zero h0⟩
      have h1 : def' a ≤ ∑ b ∈ G.T, def' b :=
        Finset.single_le_sum (f := def') (fun _ _ => Nat.zero_le _) ha
      have h2 := hle_all a ha
      have h3 : M' a ≤ 2 * G.h s a := by
        by_cases h : a = a₀
        · exact h ▸ hle_h
        · exact (hother a ha h).trans (g.receipt hs ha).le_h
      have hdef_a_eq : def' a = 2 * G.m s a - M' a := rfl
      exact Or.inr ⟨a, hd, by omega, by omega⟩
    have hp := g.P₂_required hs hreq
    omega

/-- At `h = 3, m = 2` outside `d`, base receipts satisfy `G.M₂a s a ≤ 1`. -/
private theorem base_M₂a_h3_m2_outside [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s a : E} (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hnd : ¬ G.distinguished s a) (hh3 : G.h s a = 3) (hm2 : G.m s a = 2) :
    G.M₂a s a ≤ 1 := by
  rw [Seven.Board.M₂a_eq_sum_H ha]
  by_cases hmate : ∃ b ∈ G.H s a, 0 < G.weight₂ (s + a - b) a b ∧
      G.flagged s a b ∧ IsShortPair G.K a b
  · obtain ⟨b₀, hb₀, _, _, hsp₀⟩ := hmate
    have hb₀T : b₀ ∈ G.T := (Seven.Board.mem_H.mp hb₀).1
    apply Seven.Board.sum_le_of_atMostOne_pos (G.H s a) _ 1
    · intro b hb
      by_cases hp : 0 < G.weight₂ (s + a - b) a b
      · cases Seven.Board.arrival_classify g hs ha hb hp with
        | ord hd' => exact (hnd hd').elim
        | addit hd' => exact (hnd hd').elim
        | distHalf hd' => exact (hnd hd').elim
        | descHigh _ _ _ _ h2h => have := h2h hm2; omega
        | recHigh hw => omega
        | sep hh => omega
        | chainArr hw => omega
        | firstH hw => omega
        | nonrecH hw => omega
        | highH hw => omega
        | turnDiv hw => omega
      · omega
    · intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
      have hfl_of : ∀ b ∈ G.H s a, 0 < G.weight₂ (s + a - b) a b → G.flagged s a b := by
        intro b hb hp
        cases Seven.Board.arrival_classify g hs ha hb hp with
        | ord hd' => exact (hnd hd').elim
        | addit hd' => exact (hnd hd').elim
        | distHalf hd' => exact (hnd hd').elim
        | descHigh _ _ _ h2 => exact (h2 hm2).1
        | recHigh _ _ _ hfl => exact hfl
        | sep hh => omega
        | chainArr _ _ hfl => exact hfl
        | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
        | nonrecH _ hh => omega
        | highH _ hh => omega
        | turnDiv _ _ _ _ pm hpmB hsp_m =>
          have hpmT : pm ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hpmB).1).1
          have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple ha hb₀T hpmT hsp₀ hsp_m
          subst heq; exact ((Seven.Board.mem_B.mp hpmB).2 hb₀).elim
      exact g.flag_unique ha (hfl_of b₁ hb₁ hp₁) (hfl_of b₂ hb₂ hp₂)
  · apply Seven.Board.sum_le_of_atMostOne_pos (G.H s a) _ 1
    · intro b hb
      by_cases hp : 0 < G.weight₂ (s + a - b) a b
      · cases Seven.Board.arrival_classify g hs ha hb hp with
        | ord hd' => exact (hnd hd').elim
        | addit hd' => exact (hnd hd').elim
        | distHalf hd' => exact (hnd hd').elim
        | descHigh _ _ _ _ h2h => have := h2h hm2; omega
        | recHigh hw => omega
        | sep hh => omega
        | chainArr hw => omega
        | firstH hw => omega
        | nonrecH hw => omega
        | highH hw => omega
        | turnDiv hw => omega
      · omega
    · intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
      have htd : ∀ b ∈ G.H s a, 0 < G.weight₂ (s + a - b) a b →
          ∃ p c, p ∈ G.B s a ∧ IsShortPair G.K a p ∧ c ∈ G.B s a ∧ p ≠ c ∧
            Steps.hasLight G.K (s + a - b) b c := by
        intro b hb hp
        cases Seven.Board.arrival_classify g hs ha hb hp with
        | ord hd' => exact (hnd hd').elim
        | addit hd' => exact (hnd hd').elim
        | distHalf hd' => exact (hnd hd').elim
        | descHigh _ _ _ h2 => exact (hmate ⟨b, hb, hp, h2 hm2⟩).elim
        | recHigh _ _ _ hfl hsp => exact (hmate ⟨b, hb, hp, hfl, hsp⟩).elim
        | sep hh => omega
        | chainArr _ _ hfl hsp => exact (hmate ⟨b, hb, hp, hfl, hsp⟩).elim
        | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, hsp⟩ => (hmate ⟨b, hb, hp, hfl, hsp⟩).elim)
        | nonrecH _ hh => omega
        | highH _ hh => omega
        | turnDiv _ _ _ _ pm hpmB hsp h3 =>
          obtain ⟨c, hcB, hpc, hlc⟩ := h3 hh3 hm2
          exact ⟨pm, c, hpmB, hsp, hcB, hpc, hlc⟩
      obtain ⟨p₁, c₁, hp₁', hsp₁, hc₁, hpc₁, hl₁⟩ := htd b₁ hb₁ hp₁
      obtain ⟨p₂, c₂, hp₂', hsp₂, hc₂, hpc₂, hl₂⟩ := htd b₂ hb₂ hp₂
      exact unflagged_turn_ex3_unique g ha hm2 hb₁ hb₂ hp₁' hsp₁ hc₁ hpc₁ hl₁
        hp₂' hsp₂ hc₂ hpc₂ hl₂

/-- At `h = 4, m = 2`, base receipts satisfy `G.M₂a s a ≤ 2`. -/
private theorem base_M₂a_h4_m2 [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s a : E} (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hh4 : G.h s a = 4) (hm2 : G.m s a = 2) : G.M₂a s a ≤ 2 := by
  rw [Seven.Board.M₂a_eq_sum_H ha]
  apply Seven.Board.sum_le_of_atMostOne_pos (G.H s a) _ 2
    (fun b hb => g.weight₂_le (Seven.Board.src_mem_W hb) ha (Seven.Board.mem_H.mp hb).1)
  intro b₁ hb₁ b₂ hb₂ hp₁ hp₂
  have hfl_of : ∀ b ∈ G.H s a, 0 < G.weight₂ (s + a - b) a b → G.flagged s a b := by
    intro b hb hp
    cases Seven.Board.arrival_classify g hs ha hb hp with
    | ord _ _ _ hfl => exact hfl (by omega)
    | addit _ hh => omega
    | distHalf _ _ _ hunfl => by_contra h; have := (hunfl h).2; omega
    | descHigh _ _ hfl => exact hfl (by omega)
    | recHigh _ hh => omega
    | sep hh => omega
    | chainArr _ _ hfl => exact hfl
    | firstH _ hc => exact hc.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
    | nonrecH _ hh => omega
    | highH _ hh => omega
    | turnDiv _ hh => omega
  exact g.flag_unique ha (hfl_of b₁ hb₁ hp₁) (hfl_of b₂ hb₂ hp₂)

/-- At `h = 3, m = 2` (or `h = 3, m = 3` outside `d`), at most one position in `H s a` has base weight `> 1`. -/
private theorem base_sum_erase_le_three [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s a b : E} (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hb : b ∈ G.H s a) (hh3 : G.h s a = 3)
    (hcase : G.m s a = 2 ∨ (¬ G.distinguished s a ∧ G.m s a = 3)) :
    (∑ c ∈ (G.H s a).erase b, G.weight₂ (s + a - c) a c) ≤ 3 := by
  have hle := Seven.Board.sum_le_card_add_one ((G.H s a).erase b)
    (fun c => G.weight₂ (s + a - c) a c)
    (fun c hc => g.weight₂_le (Seven.Board.src_mem_W (Finset.mem_of_mem_erase hc)) ha
      (Seven.Board.mem_H.mp (Finset.mem_of_mem_erase hc)).1)
    (by
      intro c₁ hc₁ c₂ hc₂ h1 h2
      have hfl_of : ∀ c ∈ (G.H s a).erase b, 1 < G.weight₂ (s + a - c) a c → G.flagged s a c := by
        intro c hc hgt
        have hcH := Finset.mem_of_mem_erase hc
        cases Seven.Board.arrival_classify g hs ha hcH (by omega) with
        | ord _ _ _ hfl =>
          rcases hcase with hm2 | ⟨hnd, _⟩
          · exact hfl (by omega)
          · exact (hnd ‹G.distinguished s a›).elim
        | addit _ hh => omega
        | distHalf _ hw => omega
        | descHigh _ _ hfl =>
          rcases hcase with hm2 | ⟨_, hm3⟩
          · exact hfl (by omega)
          · exact hfl (by omega)
        | recHigh hw => omega
        | sep hh => omega
        | chainArr hw => omega
        | firstH hw => omega
        | nonrecH hw => omega
        | highH hw => omega
        | turnDiv hw => omega
      exact g.flag_unique ha (hfl_of c₁ hc₁ h1) (hfl_of c₂ hc₂ h2))
  have hcard : ((G.H s a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem hb]; unfold Seven.Board.h at hh3; omega
  omega

/-- Pattern F: when `H s a = {b, c}` and `t' = s + a - c` has `0 < G.m t' c`,
`G.weight₂ t' a c ≤ 1` whenever `m s a = 1` (distinguished) or `m s a = 2` (outside `d`). -/
private theorem base_weight_le1_of_pred_missing [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s a c : E} (hs : s ∈ G.W) (ha : a ∈ G.T)
    (hh2 : G.h s a = 2)
    (hc : c ∈ G.H s a) (hmc : 0 < G.m (s + a - c) c)
    (hcase : G.m s a = 1 ∨ (¬ G.distinguished s a ∧ G.m s a = 2)) :
    G.weight₂ (s + a - c) a c ≤ 1 := by
  have ht' : s + a - c ∈ G.W := Seven.Board.src_mem_W hc
  have e_ac : G.edge (s + a - c) a c := Seven.Board.edge_of_mem_H hs ha hc
  have hcT : c ∈ G.T := e_ac.2.1
  have hca : c ≠ a := (Seven.Board.edge_ne e_ac).symm
  have hr_pos : 1 ≤ G.r (s + a - c) := by
    have := g.m_le_r ht' hcT; omega
  by_contra hgt
  have hw2 : G.weight₂ (s + a - c) a c = 2 := by
    have := g.weight₂_le ht' ha hcT; omega
  cases Seven.Board.arrival_classify g hs ha hc (by omega) with
  | ord _ _ _ _ _ hreq_src hd_src =>
    rcases hcase with hm1 | ⟨hnd, _⟩
    · rcases hreq_src with hr0 | ⟨d', hd', hmd', _⟩
      · omega
      · have hda : d' = a := g.distinguished_unique ht' hd' hd_src
        subst d'
        have hBa := g.B_eq_missing ht' ha hmd'
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hmc
        have hkm : k ∈ G.missing (s + a - c) := g.B_subset_missing ht' hcT hk
        rw [← hBa] at hkm
        exact Finset.disjoint_left.mp (g.B_disjoint ht' ha hcT hca.symm) hkm hk
    · exact hnd ‹G.distinguished s a›
  | addit _ _ _ _ _ _ _ _ _ _ _ _ hr0 => omega
  | distHalf _ hw => omega
  | descHigh _ hm2 _ hm2_fl _ hreq_src hnoOrd_src hha_src =>
    rcases hcase with hm1 | ⟨hnd, hm2_eq⟩
    · omega
    · rcases hreq_src with hr0 | ⟨d', hd', hmd', _⟩
      · omega
      · have hd'c : d' = c := by
          have hBd := g.B_eq_missing ht' hd'.1 hmd'
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hmc
          have hkm : k ∈ G.B (s + a - c) d' := hBd ▸ g.B_subset_missing ht' hcT hk
          by_contra hne
          exact Finset.disjoint_left.mp (g.B_disjoint ht' hd'.1 hcT hne) hkm hk
        subst d'
        have hfl := (hm2_fl hm2_eq).1
        have hm_low := g.m_image_lower ht' e_ac
        rw [Seven.Board.src_add_eq] at hm_low
        have hm_ta0 : G.m (s + a - c) a = 0 := by omega
        have hcH_t' : c ∈ G.H (s + a - c) a := by
          by_contra hnh
          have hcB : c ∈ G.B (s + a - c) a := Seven.Board.mem_B.mpr ⟨hfl.2, hnh⟩
          have : 1 ≤ G.m (s + a - c) a := Finset.card_pos.mpr ⟨c, hcB⟩
          omega
        have e_ca : G.edge (s + a - c) c a := ⟨hcT, ha, (Seven.Board.mem_H.mp hcH_t').2⟩
        exact hnoOrd_src ⟨c, a, hd', e_ca, Or.inl (g.H_subset_A ht' c (Seven.Board.edge_mem_H e_ac))⟩
  | recHigh hw => omega
  | sep _ _ _ h2 =>
    rcases hcase with hm1 | ⟨_, hm2_eq⟩
    · omega
    · obtain ⟨_, _, _, _, _, _, _, hr0, _⟩ := h2 hh2
      omega
  | chainArr hw => omega
  | firstH hw => omega
  | nonrecH hw => omega
  | highH hw => omega
  | turnDiv hw => omega

/-- At `m = 2`, if `¬ G.distinguished s p` and `i ∈ G.H s p` is flagged and short-paired
with `p`, the total base weight at the other positions in `G.H s p` is zero. -/
private theorem base_sum_erase_eq_zero_of_mate_flag [FiniteDimensional ℝ E]
    {G : Seven.Board E} (g : G.Good) {s p i : E} (hs : s ∈ G.W) (hp : p ∈ G.T)
    (hnd : ¬ G.distinguished s p) (hm2 : G.m s p = 2)
    (hiH : i ∈ G.H s p) (hfl_i : G.flagged s p i) (hsp_i : IsShortPair G.K p i) :
    (∑ c ∈ (G.H s p).erase i, G.weight₂ (s + p - c) p c) = 0 := by
  have hiT : i ∈ G.T := (Seven.Board.mem_H.mp hiH).1
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨hci, hcH⟩ := Finset.mem_erase.mp hc
  by_contra hne
  have hp_pos : 0 < G.weight₂ (s + p - c) p c := Nat.pos_of_ne_zero hne
  have hfl_c : G.flagged s p c := by
    cases Seven.Board.arrival_classify g hs hp hcH hp_pos with
    | ord hd' => exact (hnd hd').elim
    | addit hd' => exact (hnd hd').elim
    | distHalf hd' => exact (hnd hd').elim
    | descHigh _ _ _ h2 => exact (h2 hm2).1
    | recHigh _ _ _ hfl => exact hfl
    | sep _ _ _ h2 =>
      have hhh2 : G.h s p = 2 := by
        have h2' : 2 ≤ G.h s p := by
          have hsub : ({i, c} : Finset E) ⊆ G.H s p := by
            intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub; rw [Finset.card_pair hci.symm] at this; exact this
        have := ‹G.h s p ≤ 2›; omega
      obtain ⟨q, hqT, hHs, hqc, hqp, hsp_cq, _⟩ := h2 hhh2
      have hi_in : i ∈ ({c, q} : Finset E) := hHs ▸ hiH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
      rcases hi_in with rfl | rfl
      · exact (hci rfl).elim
      · have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hiT hp
          (Seven.Board.mem_H.mp hcH).1 (Steps.isShortPair_symm hsp_i)
          (Steps.isShortPair_symm hsp_cq)
        exact (Seven.Board.edge_ne (Seven.Board.edge_of_mem_H hs hp hcH) heq).elim
    | chainArr _ _ hfl => exact hfl
    | firstH _ hc' => exact hc'.elim (fun h => by omega) (fun ⟨_, hfl, _⟩ => hfl)
    | nonrecH _ hh =>
      have : 2 ≤ G.h s p := by
        have hsub : ({i, c} : Finset E) ⊆ G.H s p := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; rw [Finset.card_pair hci.symm] at this; exact this
      omega
    | highH _ _ _ h2 => exact (h2 hm2).1
    | turnDiv _ _ _ _ pm hpmB hsp_m =>
      have hpmT : pm ∈ G.T := (Seven.Board.mem_A.mp (Seven.Board.mem_B.mp hpmB).1).1
      have heq := Steps.short_pairs_disjoint g.body g.boundary g.noTriple hp hiT hpmT hsp_i hsp_m
      subst heq; exact ((Seven.Board.mem_B.mp hpmB).2 hiH).elim
  exact hci (g.flag_unique hp hfl_c hfl_i)

/-- Local modification for a single point `y ∈ Y₀` in the `r = 1` case. -/
private structure LocalMod (G : Seven.Board E) (x i y : E) where
  src : Finset E
  w : E → E → E → ℕ
  src_sub_W : ∀ t ∈ src, t ∈ G.W
  src_disp : ∀ t ∈ src, ∃ v ∈ dispSet G.T x i, t = y + v
  w_zero_of_not_edge : ∀ t ∈ src, ∀ a b, ¬ G.edge t a b → w t a b = 0
  w_le_two : ∀ t ∈ src, ∀ a b, w t a b ≤ 2
  img_disp : ∀ t ∈ src, ∀ a ∈ G.T, ∀ b ∈ G.T,
    w t a b ≠ G.weight₂ t a b →
      ∃ v ∈ dispSet G.T x i, v ≠ 0 ∧ t + b - a = y + v
  y_surplus : G.M₂ y + 3 ≤ 2 * G.r y +
    ∑ a ∈ G.T, ∑ b ∈ G.T, (if y ∈ src then w y a b else G.weight₂ y a b)
  other_src_ok : ∀ t ∈ src, t ≠ y →
    G.M₂ t + 2 ≤ 2 * G.r t + ∑ a ∈ G.T, ∑ b ∈ G.T, w t a b
  img_ok : ∀ s ∈ G.W,
    (∃ t ∈ src, ∃ a ∈ G.T, ∃ b ∈ G.T,
      G.edge s b a ∧ s + a - b = t ∧ w t a b ≠ G.weight₂ t a b) →
    s ∉ src ∧
    (∑ a ∈ G.T, ∑ b ∈ G.T,
      if G.edge s b a then
        (if s + a - b ∈ src then w (s + a - b) a b else G.weight₂ (s + a - b) a b)
      else 0) + 2 ≤ 2 * G.r s + G.P₂ s

/-- Helper: trivial `LocalMod` when `y` already has surplus (`src = ∅`). -/
private def mk_empty_mod {G : Seven.Board E} {x i y : E}
    (hsurp : G.M₂ y + 3 ≤ 2 * G.r y + G.P₂ y) : LocalMod G x i y where
  src := ∅
  w := fun _ _ _ => 0
  src_sub_W := by simp
  src_disp := by simp
  w_zero_of_not_edge := by simp
  w_le_two := by simp
  img_disp := by simp
  y_surplus := by simpa [Seven.Board.P₂] using hsurp
  other_src_ok := by simp
  img_ok := by simp

/-- Helper: single-source `LocalMod` at `src = {y}` where at most ONE edge `(a₀, b₀)`
gets increased (`w_y a₀ b₀ = δ ≤ 2`) and all other edges have `w_y a b ≤ G.weight₂ y a b`. -/
private def mk_single_mod [FiniteDimensional ℝ E] {G : Seven.Board E} (g : G.Good)
    {x i y a₀ b₀ : E} (hy : y ∈ G.W)
    (e₀ : G.edge y a₀ b₀)
    (w_y : E → E → ℕ)
    (hw_zero : ∀ a b, ¬ G.edge y a b → w_y a b = 0)
    (hw_le2 : ∀ a b, w_y a b ≤ 2)
    (hw_other_le : ∀ a b, (a, b) ≠ (a₀, b₀) → w_y a b ≤ G.weight₂ y a b)
    (hsurp : G.M₂ y + 3 ≤ 2 * G.r y + ∑ a ∈ G.T, ∑ b ∈ G.T, w_y a b)
    (himg_ok :
      let s₀ := y + b₀ - a₀
      let M₀ := (∑ c ∈ (G.H s₀ a₀).erase b₀, G.weight₂ (s₀ + a₀ - c) a₀ c) + w_y a₀ b₀
      M₀ ≤ 2 * G.m s₀ a₀ ∧
      M₀ ≤ 2 * G.h s₀ a₀ ∧
      (G.distinguished s₀ a₀ → G.edge s₀ G.z a₀ → G.m s₀ a₀ = 1 → M₀ = 2 →
        Steps.IsEligible G.K a₀ G.z) ∧
      (¬ G.distinguished s₀ a₀ → 0 < G.m s₀ a₀ → M₀ + 2 ≤ 2 * G.m s₀ a₀)) :
    LocalMod G x i y where
  src := {y}
  w := fun _ => w_y
  src_sub_W := by intro t ht; simp at ht; subst t; exact hy
  src_disp := by
    intro t ht; simp at ht; subst t
    exact ⟨0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0)), by abel⟩
  w_zero_of_not_edge := by intro t ht a b h; simp at ht; subst t; exact hw_zero a b h
  w_le_two := by intro _ _ a b; exact hw_le2 a b
  img_disp := by
    intro t ht a ha b hb hne
    simp at ht; subst t
    have hedge : G.edge y a b := by
      by_contra h
      exact hne ((hw_zero a b h).trans (g.weight₂_zero hy h).symm)
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Seven.Board.edge_ne hedge).symm
    refine ⟨b - a, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)), hba_ne, by abel⟩
  y_surplus := by simpa using hsurp
  other_src_ok := by intro t ht hty; simp at ht; exact (hty ht).elim
  img_ok := by
    intro s hs ⟨t, ht, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩
    have hty : t = y := Finset.mem_singleton.mp ht
    have hsrc_y : s + a₁ - b₁ = y := hsrc.trans hty
    have hs_ne_y : s ≠ y := by
      intro h
      have h1 : y + a₁ - b₁ = y := h ▸ hsrc_y
      have h2 : a₁ - b₁ = 0 := by
        have := congrArg (fun u => u - y) h1
        rwa [add_sub_assoc, add_sub_cancel_left, sub_self] at this
      exact Seven.Board.edge_ne hed (sub_eq_zero.mp h2).symm
    refine ⟨by simp [hs_ne_y], ?_⟩
    let M' : E → ℕ := fun a =>
      ∑ b ∈ G.T, if G.edge s b a then
        (if s + a - b ∈ ({y} : Finset E) then w_y a b else G.weight₂ (s + a - b) a b)
      else 0
    change (∑ a ∈ G.T, M' a) + 2 ≤ 2 * G.r s + G.P₂ s
    by_cases hs0 : s = y + b₀ - a₀
    · subst hs0
      have hM_eq : M' a₀ = (∑ c ∈ (G.H (y + b₀ - a₀) a₀).erase b₀,
          G.weight₂ ((y + b₀ - a₀) + a₀ - c) a₀ c) + w_y a₀ b₀ := by
        have hb₀H : b₀ ∈ G.H (y + b₀ - a₀) a₀ :=
          Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy e₀)
        have hM_H : M' a₀ = ∑ c ∈ G.H (y + b₀ - a₀) a₀,
            if (y + b₀ - a₀) + a₀ - c = y then w_y a₀ c
            else G.weight₂ ((y + b₀ - a₀) + a₀ - c) a₀ c := by
          dsimp only [M']; unfold Seven.Board.H
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro c hc
          simp [Seven.Board.edge, hc, e₀.1]
        rw [hM_H, ← Finset.add_sum_erase _ _ hb₀H, add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro c hc
          obtain ⟨hcb, _⟩ := Finset.mem_erase.mp hc
          have hne_y : (y + b₀ - a₀) + a₀ - c ≠ y := by
            intro h; apply hcb
            have : b₀ - c = 0 := by
              have := congrArg (fun u => u - y) h
              abel_nf at this ⊢; exact this
            exact (sub_eq_zero.mp this).symm
          rw [if_neg hne_y]
        · rw [if_pos (by abel)]
      apply balance₂_of_one_middle_mod g hs e₀.1 M'
      · intro a ha ha_ne
        dsimp only [M']; unfold Seven.Board.M₂a
        apply Finset.sum_le_sum; intro b hb
        split_ifs with h1 h2
        · have heq_src : y + b₀ - a₀ + a - b = y := Finset.mem_singleton.mp h2
          have hpair_ne : (a, b) ≠ (a₀, b₀) := fun h => ha_ne (congrArg Prod.fst h)
          exact (hw_other_le a b hpair_ne).trans (by rw [heq_src])
        · exact le_rfl
        · exact le_rfl
      · rw [hM_eq]; exact himg_ok.1
      · rw [hM_eq]; exact himg_ok.2.1
      · rw [hM_eq]; exact himg_ok.2.2.1
      · rw [hM_eq]; exact himg_ok.2.2.2
    · -- `s ≠ y + b₀ - a₀`: EVERY middle only decreased, so `g.balance₂` applies immediately!
      have hle_sum : ∑ a ∈ G.T, M' a ≤ G.M₂ s := by
        unfold Seven.Board.M₂ Seven.Board.M₂a
        apply Finset.sum_le_sum; intro a ha
        apply Finset.sum_le_sum; intro b hb
        split_ifs with h1 h2
        · have heq_src : s + a - b = y := Finset.mem_singleton.mp h2
          have hpair_ne : (a, b) ≠ (a₀, b₀) := by
            intro hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            apply hs0; rw [← heq_src]; abel
          exact (hw_other_le a b hpair_ne).trans (by rw [heq_src])
        · exact le_rfl
        · exact le_rfl
      have hbal := g.balance₂ hs
      omega

/-- Core existence of a `LocalMod` for a single `y ∈ Y₀` in the `r = 1` case. -/
private theorem exists_localMod [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T : Finset E}
    (hT : (T : Set E) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set E))
    (hsize : T.card = 5 ∨ T.card = 7)
    (hExt : (T : Set E) ⊆ K.extremePoints ℝ)
    {z x i : E} (hz : z ∈ T) (hfree : ∀ a ∈ T, ¬ IsShortPair K z a)
    (hxT : x ∈ T) (hxz : x ≠ z) (hi : i ∈ T) (hix : i ≠ x)
    (hnel : ¬ Steps.IsEligible K i z)
    {f : E →L[ℝ] ℝ}
    {Y : Finset E} (hY : (Y : Set E) ⊆ interior K)
    {y : E} (hyY : y ∈ Y)
    (hmiss_y : (Seven.Board.mk K (Y : Set E) T z).missing y = {x})
    (hzi : (Seven.Board.mk K (Y : Set E) T z).edge y z i)
    (hhz0 : (Seven.Board.mk K (Y : Set E) T z).h y z = 0)
    (hacyc : ∀ a ∈ T, ∀ b ∈ T,
      (Seven.Board.mk K (Y : Set E) T z).edge y a b → f a < f b) :
    Nonempty (LocalMod (Seven.Board.mk K (Y : Set E) T z) x i y) := by
  let G : Seven.Board E := ⟨K, (Y : Set E), T, z⟩
  have hLe7 : T.card ≤ 7 := by omega
  have g : G.Good := ⟨hK, hY, hT, hNo, hLe7, hz, hfree⟩
  have hhz0' : G.h y z = 0 := hhz0
  have hmiss_y' : G.missing y = {x} := hmiss_y
  have hzi' : G.edge y z i := hzi
  have hy : y ∈ G.W := hyY
  have hr1 : G.r y = 1 := by simp [Seven.Board.r, hmiss_y']
  have hd_i : G.distinguished y i := ⟨hi, g.H_subset_A hy i (Seven.Board.edge_mem_H hzi)⟩
  have hno_rec : ∀ u ∈ T, ∀ v ∈ T, G.edge y u v → ¬ G.edge y v u := by
    intro u hu v hv huv hvu
    have h1 := hacyc u hu v hv huv; have h2 := hacyc v hv u hu hvu; linarith
  have hsum_h : ∑ a ∈ T, G.h y a = T.card - 1 := by
    have := g.sum_h_add_r hy; change (∑ a ∈ T, G.h y a) + G.r y = T.card at this; omega
  have hdef_out : ∀ a ∈ T, a ≠ x → ∃ b, G.edge y a b := by
    intro a ha hax
    apply Seven.Board.outgoing_of_not_missing ha
    change a ∉ G.missing y; rw [hmiss_y, Finset.mem_singleton]; exact hax
  -- Base receipt at `i` is 0 (no distinguished arrival, no exception, `m ≤ 1`)!
  have hMi0 : G.M₂a y i = 0 := by
    by_cases hmi0 : G.m y i = 0
    · rw [Seven.Board.M₂a_eq_sum_H hi]
      apply Finset.sum_eq_zero; intro b hb; by_contra hne
      have := Seven.Board.arrival_m_pos g hy hi hb (Nat.pos_of_ne_zero hne); omega
    · have hmi1 : G.m y i = 1 := by have := g.m_le_r hy hi; omega
      rw [Seven.Board.M₂a_eq_sum_H hi]
      apply Finset.sum_eq_zero; intro b hb; by_contra hne
      cases Seven.Board.arrival_classify g hy hi hb (Nat.pos_of_ne_zero hne) with
      | ord _ _ _ _ hz' =>
        obtain ⟨rfl, hfl⟩ := hz' hzi
        exact hnel (Seven.Board.flagged_eligible g hy hfl)
      | addit _ _ _ hzB => exact (Seven.Board.mem_B.mp hzB).2 (Seven.Board.edge_mem_H hzi)
      | distHalf _ _ _ _ hz' =>
        obtain ⟨rfl, hfl⟩ := hz' hzi
        exact hnel (Seven.Board.flagged_eligible g hy hfl)
      | descHigh _ hm2 => omega
      | recHigh _ _ hm2 => omega
      | sep _ hm2 => omega
      | chainArr _ _ _ _ _ hno_zi => exact hno_zi hzi
      | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
      | nonrecH _ _ hm2 => omega
      | highH _ _ hm2 => omega
      | turnDiv _ _ hm2 => omega
  -- Helper: `y` already has surplus?
  by_cases hsurp0 : G.M₂ y + 3 ≤ 2 * G.r y + G.P₂ y
  · exact ⟨mk_empty_mod hsurp0⟩
  -- Helper: at `y`, every `a` with `G.m y a > 0` has `G.B y a = {x}` (unique!).
  -- And `G.M₂ y ≤ 1` (since `M₂a y i = 0` and at most one `a ≠ i` has `m y a = 1`, giving `M₂a ≤ 1`)!
  have hM_le1 : G.M₂ y ≤ 1 := by
    by_cases hex : ∃ a ∈ T, 0 < G.m y a
    · obtain ⟨a, ha, hma⟩ := hex
      have hma1 : G.m y a = 1 := by have := g.m_le_r hy ha; omega
      have hBa : G.B y a = {x} := (g.B_eq_missing hy ha (by omega)).trans hmiss_y
      have hM_eq : G.M₂ y = G.M₂a y a := by
        unfold Seven.Board.M₂
        apply Finset.sum_eq_single_of_mem a ha
        intro b hb hba
        have hmb0 : G.m y b = 0 := by
          by_contra h0
          obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hkx : k = x := by
            have := g.B_subset_missing hy hb hk
            rw [hmiss_y, Finset.mem_singleton] at this; exact this
          subst k
          exact Finset.disjoint_left.mp (g.B_disjoint hy ha hb hba.symm)
            (by rw [hBa]; simp) hk
        have := (g.receipt hy hb).le_m; omega
      rw [hM_eq]
      by_cases hai : a = i
      · subst a; omega
      · have hnd : ¬ G.distinguished y a := fun hd => hai (g.distinguished_unique hy hd hd_i)
        have := (g.receipt hy ha).outside hnd hma; omega
    · push_neg at hex
      have hM0 : G.M₂ y = 0 := by
        unfold Seven.Board.M₂
        apply Finset.sum_eq_zero; intro a ha
        have := (g.receipt hy ha).le_m; have := hex a ha; omega
      omega
  -- Helper: check `m (y + b - a) a ≥ h y a` ALWAYS by acyclicity!
  have hm_ge_h : ∀ {a b}, G.edge y a b → G.h y a ≤ G.m (y + b - a) a := by
    intro a b hab
    have hsrc_eq : y + b - a + a - b = y := by abel
    by_cases hfl : G.flagged (y + b - a) a b
    · have hbH : b ∉ G.H y a := fun h =>
        hno_rec a hab.1 b hab.2.1 hab ⟨hab.2.1, hab.1, (Seven.Board.mem_H.mp h).2⟩
      have hbA : b ∈ G.A y a := by have := hfl.2; rwa [hsrc_eq] at this
      have hbB : b ∈ G.B y a := Seven.Board.mem_B.mpr ⟨hbA, hbH⟩
      have hmy1 : 1 ≤ G.m y a := Finset.card_pos.mpr ⟨b, hbB⟩
      have hlow := g.m_image_lower hy hab
      omega
    · have hna : b ∉ G.A y a := fun h =>
        hfl ⟨Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hab), by rwa [hsrc_eq]⟩
      have hlow := g.m_image_lower_unflagged hy hab hna
      omega
  -- Helper: check `z ∈ B (y + j - i) i` (so `i` distinguished and `¬ edge z i` at image of `i → j`)!
  have hz_in_Bi : ∀ {j}, G.edge y i j →
      G.z ∈ G.B (y + j - i) i ∧ G.distinguished (y + j - i) i ∧
      ¬ G.edge (y + j - i) G.z i ∧ 1 ≤ G.m (y + j - i) i := by
    intro j hij
    have hjz : j ≠ z := fun h => by
      have := Seven.Board.edge_pos (h ▸ hij); omega
    have hzB : z ∈ G.B (y + j - i) i :=
      g.persist_B hy hij (g.H_subset_A hy i (Seven.Board.edge_mem_H hzi)) hjz.symm
    exact ⟨hzB, ⟨hi, (Seven.Board.mem_B.mp hzB).1⟩,
      fun he => (Seven.Board.mem_B.mp hzB).2 (Seven.Board.edge_mem_H he),
      Finset.card_pos.mpr ⟨z, hzB⟩⟩
  -- Helper: build a `+1` single-mod on `a → b` when `G.weight₂ y a b = 0`!
  have mk_add_half : ∀ {a b}, (hab : G.edge y a b) → G.weight₂ y a b = 0 →
      G.M₂ y + 2 ≤ 2 * G.r y + G.P₂ y →
      (let s₀ := y + b - a
       let M₀ := (∑ c ∈ (G.H s₀ a).erase b, G.weight₂ (s₀ + a - c) a c) + 1
       M₀ ≤ 2 * G.m s₀ a ∧ M₀ ≤ 2 * G.h s₀ a ∧
       (G.distinguished s₀ a → G.edge s₀ G.z a → G.m s₀ a = 1 → M₀ = 2 →
         Steps.IsEligible G.K a G.z) ∧
       (¬ G.distinguished s₀ a → 0 < G.m s₀ a → M₀ + 2 ≤ 2 * G.m s₀ a)) →
      LocalMod G x i y := by
    intro a b hab hw0 hbal himg
    let w_y : E → E → ℕ := fun u v => G.weight₂ y u v + Seven.Board.ticket a b u v
    have hwy_ab : w_y a b = 1 := by simp [w_y, hw0, Seven.Board.ticket]
    refine mk_single_mod g hy hab w_y ?_ ?_ ?_ ?_ ?_
    · intro u v hn
      have h1 := g.weight₂_zero hy hn
      have h2 : Seven.Board.ticket a b u v = 0 := by
        unfold Seven.Board.ticket
        split_ifs with h1' h2'
        · subst u; subst v; exact (hn hab).elim
        · rfl
        · rfl
      simp [w_y, h1, h2]
    · intro u v
      by_cases hp : (u, v) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; omega
      · have ht0 : Seven.Board.ticket a b u v = 0 := by
          unfold Seven.Board.ticket
          split_ifs with h1 h2
          · exact (hp (Prod.ext h1 h2)).elim
          · rfl
          · rfl
        have hle : G.weight₂ y u v ≤ 2 := by
          by_cases he : G.edge y u v
          · exact g.weight₂_le hy he.1 he.2.1
          · rw [g.weight₂_zero hy he]; omega
        simp [w_y, ht0, hle]
    · intro u v hp
      have ht0 : Seven.Board.ticket a b u v = 0 := by
        unfold Seven.Board.ticket
        split_ifs with h1 h2
        · exact (hp (Prod.ext h1 h2)).elim
        · rfl
        · rfl
      simp [w_y, ht0]
    · have hsum : ∑ u ∈ T, ∑ v ∈ T, w_y u v = G.P₂ y + 1 := by
        dsimp [w_y]
        simp_rw [Finset.sum_add_distrib]
        rw [manyTicket_sum T hab.1 hab.2.1]
        rfl
      rw [hsum]; omega
    · simpa [hwy_ab] using himg
  -- Helper: build a replacement unit (`2 * ticket a b`) at `y`!
  have mk_repl_unit : ∀ {a b}, (hab : G.edge y a b) →
      (let s₀ := y + b - a
       let M₀ := (∑ c ∈ (G.H s₀ a).erase b, G.weight₂ (s₀ + a - c) a c) + 2
       M₀ ≤ 2 * G.m s₀ a ∧ M₀ ≤ 2 * G.h s₀ a ∧
       (G.distinguished s₀ a → G.edge s₀ G.z a → G.m s₀ a = 1 → M₀ = 2 →
         Steps.IsEligible G.K a G.z) ∧
       (¬ G.distinguished s₀ a → 0 < G.m s₀ a → M₀ + 2 ≤ 2 * G.m s₀ a)) →
      LocalMod G x i y := by
    intro a b hab himg
    let w_y : E → E → ℕ := fun u v => 2 * Seven.Board.ticket a b u v
    have hwy_ab : w_y a b = 2 := by simp [w_y, Seven.Board.ticket]
    refine mk_single_mod g hy hab w_y ?_ ?_ ?_ ?_ ?_
    · intro u v hn
      have h2 : Seven.Board.ticket a b u v = 0 := by
        unfold Seven.Board.ticket
        split_ifs with h1 h2
        · subst u; subst v; exact (hn hab).elim
        · rfl
        · rfl
      simp [w_y, h2]
    · intro u v; unfold w_y Seven.Board.ticket; split_ifs <;> omega
    · intro u v hp
      have ht0 : Seven.Board.ticket a b u v = 0 := by
        unfold Seven.Board.ticket
        split_ifs with h1 h2
        · exact (hp (Prod.ext h1 h2)).elim
        · rfl
        · rfl
      simp [w_y, ht0]
    · have hsum : ∑ u ∈ T, ∑ v ∈ T, w_y u v = 2 := by
        dsimp [w_y]; simp_rw [← Finset.mul_sum]; rw [manyTicket_sum T hab.1 hab.2.1]; norm_num
      rw [hsum]; omega
    · simpa [hwy_ab] using himg
  -- Helper: upper bound on `∑ c ∈ (H s a).erase b, G.weight₂ ...`!
  have hsum_erase_le : ∀ {s a b}, s ∈ G.W → a ∈ T → b ∈ G.H s a →
      (∑ c ∈ (G.H s a).erase b, G.weight₂ (s + a - c) a c) ≤ 2 * (G.h s a - 1) := by
    intro s a b hs ha hb
    calc
      _ ≤ ∑ _c ∈ (G.H s a).erase b, (2 : ℕ) := by
        apply Finset.sum_le_sum; intro c hc
        have hcH := Finset.mem_of_mem_erase hc
        exact g.weight₂_le (Seven.Board.src_mem_W hcH) ha (Seven.Board.mem_H.mp hcH).1
      _ = 2 * ((G.H s a).erase b).card := by simp [Nat.mul_comm]
      _ = 2 * (G.h s a - 1) := by rw [Finset.card_erase_of_mem hb]; rfl
  -- Now split on `G.M₂ y = 1` (Case 1: chain half arrives) vs `G.M₂ y = 0` (Case 2: no receipt)!
  by_cases hM1 : G.M₂ y = 1
  · -- **CASE 1: A chain half arrives at `y` (`M₂ y = 1, P₂ y = 1`)**
    have hP1 : G.P₂ y = 1 := by have := g.balance₂ hy; omega
    -- Extract the unique chain middle `a` with `B y a = {x}`, `p → a → q`!
    have hex_ch : ∃ a ∈ T, a ≠ i ∧ G.m y a = 1 ∧ G.B y a = {x} ∧
        ∃ p, G.chain y a x p ∧ ¬ G.edge y z p ∧ ¬ G.edge y z a := by
      have hex_pos : ∃ a ∈ T, 0 < G.M₂a y a := by
        by_contra hn
        have hz0 : G.M₂ y = 0 := by
          unfold Seven.Board.M₂; apply Finset.sum_eq_zero; intro a ha; by_contra h0
          exact hn ⟨a, ha, Nat.pos_of_ne_zero h0⟩
        omega
      obtain ⟨a, ha, hMa⟩ := hex_pos
      have hai : a ≠ i := fun h => by subst a; omega
      have hnd : ¬ G.distinguished y a := fun hd => hai (g.distinguished_unique hy hd hd_i)
      have hma_pos : 0 < G.m y a := by
        have := (g.receipt hy ha).le_m; omega
      have hma1 : G.m y a = 1 := by have := g.m_le_r hy ha; omega
      have hMa1 : G.M₂a y a = 1 := by
        have := (g.receipt hy ha).outside hnd hma_pos; omega
      have hBa : G.B y a = {x} := (g.B_eq_missing hy ha (by omega)).trans hmiss_y
      rcases (g.receipt hy ha).exception hnd hma_pos (by omega) with
        ⟨_, x', p, hch, hnzp, hnza⟩ | ⟨hmix, _⟩
      · have hch' := hch
        obtain ⟨_, _, _, _, _, _, hBa'⟩ := hch'
        have hx' : x' = x := by
          have : x' ∈ ({x} : Finset E) := by rw [← hBa, hBa']; simp
          exact Finset.mem_singleton.mp this
        subst x'
        exact ⟨a, ha, hai, hma1, hBa, p, hch, hnzp, hnza⟩
      · have := hmix.2; omega
    obtain ⟨a, haT, hai, hma1, hBa, p, hch, hnzp, hnza⟩ := hex_ch
    have hch' := hch
    obtain ⟨t₀, l, hl, hs₀, ht₀, hpa, _⟩ := hch'
    have hpT : p ∈ T := hpa.1
    have hsp_ap : IsShortPair K a p :=
      g.reciprocal_short hs₀.2.2.2.2.2.2.1.1 hs₀.2.2.2.2.2.2.1.2
    have hax : a ≠ x := fun h => G.self_notMem_B y a (by rw [hBa, h]; simp)
    obtain ⟨q, haq⟩ := hdef_out a haT hax
    have hqT : q ∈ T := haq.2.1
    have hqa : q ≠ a := (Seven.Board.edge_ne haq).symm
    have hqp : q ≠ p := fun h => hno_rec a haT p hpT (h ▸ haq) hpa
    have hqx : q ≠ x := fun h => g.chain_exclusion hy hch (h ▸ g.edge_light hy haq)
    have hqz : q ≠ z := fun h => by have := Seven.Board.edge_pos (h ▸ haq); omega
    have hip : i ≠ p := fun h => hnzp (h ▸ hzi)
    -- Subcase 1a: any step `u → v` with `2 ≤ h y u` and `h y v = 1`!
    by_cases h1a : ∃ u v, G.edge y u v ∧ 2 ≤ G.h y u ∧ G.h y v = 1
    · obtain ⟨u, v, huv, hhu2, hhv1⟩ := h1a
      have hs_h : G.h (y + v - u) u = 1 := by rw [g.h_exchange hy huv]; exact hhv1
      have hs_m : 2 ≤ G.m (y + v - u) u := le_trans hhu2 (hm_ge_h huv)
      have hvH : v ∈ G.H (y + v - u) u := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy huv)
      have hse := hsum_erase_le (Seven.Board.edge_target huv) huv.1 hvH
      exact ⟨mk_repl_unit huv ⟨by omega, by omega, fun _ _ hm1 => by omega, fun _ _ => by omega⟩⟩
    -- Subcase 1b: `h y q = 1` (use `a → q`!)
    by_cases h1b : G.h y q = 1
    · have hs_h : G.h (y + q - a) a = 1 := by rw [g.h_exchange hy haq]; exact h1b
      have hpB : p ∈ G.B (y + q - a) a :=
        g.persist_B hy haq (g.H_subset_A hy a (Seven.Board.edge_mem_H hpa)) hqp.symm
      have hxB : x ∈ G.B (y + q - a) a :=
        g.persist_B hy haq (Seven.Board.mem_B.mp (by rw [hBa]; simp)).1 hqx.symm
      have hpx : p ≠ x := fun h =>
        (Seven.Board.mem_B.mp (by rw [hBa]; simp)).2 (h ▸ Seven.Board.edge_mem_H hpa)
      have hs_m : 2 ≤ G.m (y + q - a) a := by
        have hsub : ({p, x} : Finset E) ⊆ G.B (y + q - a) a := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hpx] at hc; exact hc
      have hqH : q ∈ G.H (y + q - a) a := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy haq)
      have hse := hsum_erase_le (Seven.Board.edge_target haq) haT hqH
      exact ⟨mk_repl_unit haq ⟨by omega, by omega, fun _ _ hm1 => by omega, fun _ _ => by omega⟩⟩
    -- Subcase 1c: `3 ≤ h y q` (`q ≠ x` is defined, send `2` via `q → q'`!)
    by_cases h1c : 3 ≤ G.h y q
    · obtain ⟨q', hqq'⟩ := hdef_out q hqT hqx
      have hq'q : q' ≠ q := (Seven.Board.edge_ne hqq').symm
      have hq'a : q' ≠ a := fun h => hno_rec a haT q hqT haq (h ▸ hqq')
      have hha1 : 1 ≤ G.h y a := Seven.Board.edge_pos hpa
      have hhq'2 : G.h y q' ≤ 2 := by
        have h3 := Seven.Board.three_terms_le T (G.h y) hqT haT hqq'.2.1 hqa hq'q.symm hq'a.symm
        omega
      have hs_h : G.h (y + q' - q) q ≤ 2 := by rw [g.h_exchange hy hqq']; exact hhq'2
      have hs_m : 3 ≤ G.m (y + q' - q) q := le_trans h1c (hm_ge_h hqq')
      have hq'H : q' ∈ G.H (y + q' - q) q := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hqq')
      have hs_h_pos : 1 ≤ G.h (y + q' - q) q := Finset.card_pos.mpr ⟨q', hq'H⟩
      have hse := hsum_erase_le (Seven.Board.edge_target hqq') hqT hq'H
      exact ⟨mk_repl_unit hqq' ⟨by omega, by omega, fun _ _ hm1 => by omega, fun _ _ => by omega⟩⟩
    -- Subcase 1d: `h y q = 2` and `2 ≤ h y a` (send `2` via `a → q`, `h = 2, m ≥ 3`!)
    have hhq2 : G.h y q = 2 := by have := Seven.Board.edge_pos haq; omega
    by_cases h1d : 2 ≤ G.h y a
    · have hs_h : G.h (y + q - a) a = 2 := by rw [g.h_exchange hy haq]; exact hhq2
      have hsrc_eq : y + q - a + a - q = y := by abel
      have hnf : ¬ G.flagged (y + q - a) a q := by
        intro hfl
        have hqA : q ∈ G.A y a := by have := hfl.2; rwa [hsrc_eq] at this
        by_cases hqH : q ∈ G.H y a
        · exact hno_rec a haT q hqT haq ⟨hqT, haT, (Seven.Board.mem_H.mp hqH).2⟩
        · have hqB : q ∈ G.B y a := Seven.Board.mem_B.mpr ⟨hqA, hqH⟩
          rw [hBa, Finset.mem_singleton] at hqB; exact hqx hqB
      have hna : q ∉ G.A y a := fun h =>
        hnf ⟨Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy haq), by rwa [hsrc_eq]⟩
      have hlow := g.m_image_lower_unflagged hy haq hna
      have hs_m : 3 ≤ G.m (y + q - a) a := by omega
      have hqH : q ∈ G.H (y + q - a) a := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy haq)
      have hse := hsum_erase_le (Seven.Board.edge_target haq) haT hqH
      exact ⟨mk_repl_unit haq ⟨by omega, by omega, fun _ _ hm1 => by omega, fun _ _ => by omega⟩⟩
    -- Subcase 1e: `h y a = 1, h y q = 2`, no descent `≥ 2 → 1`!
    -- Show `q → x` with `2 ≤ h y x` and `T.card = 7`!
    have hha1 : G.h y a = 1 := by have := Seven.Board.edge_pos hpa; omega
    obtain ⟨q', hqq'⟩ := hdef_out q hqT hqx
    have hhq'2 : 2 ≤ G.h y q' := by
      have hp := Seven.Board.edge_pos hqq'
      by_contra hlt
      exact h1a ⟨q, q', hqq', by omega, by omega⟩
    have hq'x : q' = x := by
      by_contra hne
      obtain ⟨q'', hq'q''⟩ := hdef_out q' hqq'.2.1 hne
      have hhq''2 : 2 ≤ G.h y q'' := by
        have hp := Seven.Board.edge_pos hq'q''
        by_contra hlt; exact h1a ⟨q', q'', hq'q'', hhq'2, by omega⟩
      have hq'q : q' ≠ q := (Seven.Board.edge_ne hqq').symm
      have hq'a : q' ≠ a := fun h => hno_rec a haT q hqT haq (h ▸ hqq')
      have hq''q' : q'' ≠ q' := (Seven.Board.edge_ne hq'q'').symm
      have hq''q : q'' ≠ q := by
        intro h; subst q''
        have h1 := hacyc q hqT q' hqq'.2.1 hqq'
        have h2 := hacyc q' hqq'.2.1 q hqT hq'q''; linarith
      have hq''a : q'' ≠ a := by
        intro h; subst q''
        have h1 := hacyc a haT q hqT haq
        have h2 := hacyc q hqT q' hqq'.2.1 hqq'
        have h3 := hacyc q' hqq'.2.1 a haT hq'q''; linarith
      have h4 := Seven.Board.four_terms_le T (G.h y) haT hqT hqq'.2.1 hq'q''.2.1
        hqa.symm hq'a.symm hq''a.symm hq'q.symm hq''q.symm hq''q'.symm
      omega
    subst q'
    have hhx2 : 2 ≤ G.h y x := hhq'2
    have hcard7 : T.card = 7 := by
      have h3 := Seven.Board.three_terms_le T (G.h y) haT hqT hxT hqa.symm hax hqx
      omega
    by_cases hiq : i = q
    · -- Subcase 1e(i): `i = q` (`H y i = {a, z}`, `h y x ∈ {2, 3}`)!
      subst q
      have hhi2 : G.h y i = 2 := hhq2
      have h3 := Seven.Board.three_terms_le T (G.h y) haT hi hxT hai hax hix
      have hhx_le3 : G.h y x ≤ 3 := by omega
      have hix_edge : G.edge y i x := hqq'
      have ⟨hzB, hd_s, hno_zi_s, _⟩ := hz_in_Bi hix_edge
      have haB : a ∈ G.B (y + x - i) i :=
        g.persist_B hy hix_edge (g.H_subset_A hy i (Seven.Board.edge_mem_H haq)) hax
      have hza : z ≠ a := fun h => g.unpaired p hpT (by change IsShortPair K z p; rw [h]; exact hsp_ap)
      have hs_m2 : 2 ≤ G.m (y + x - i) i := by
        have hsub : ({z, a} : Finset E) ⊆ G.B (y + x - i) i := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hza] at hc; exact hc
      have hxH : x ∈ G.H (y + x - i) i := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hix_edge)
      by_cases hhx2_eq : G.h y x = 2
      · have hs_h : G.h (y + x - i) i = 2 := by rw [g.h_exchange hy hix_edge]; exact hhx2_eq
        have hse := hsum_erase_le (Seven.Board.edge_target hix_edge) hi hxH
        exact ⟨mk_repl_unit hix_edge
          ⟨by omega, by omega, fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
      · have hhx3 : G.h y x = 3 := by omega
        have hs_h : G.h (y + x - i) i = 3 := by rw [g.h_exchange hy hix_edge]; exact hhx3
        -- Show `G.weight₂ y i x = 0`! (Since `P₂ y = 1` comes from `halfPlan`, and at `y`:
        -- `required y` is false since `m y i = 0 ≠ 1`, `firstHalf` false since `h y a = 1`,
        -- `distinguishedHalf` false since `m y i = 0`, `nonrec` false since `¬ h1a`,
        -- `highHalf` false since `h y i = 2`, `diversion` false since `H y i = {a, z}` and `z` unpaired,
        -- so `halfPlan` MUST choose `a → i`, NOT `i → x`!)
        have hw_ix0 : G.weight₂ y i x = 0 := by
          have hsp := g.weight₂_spec hy
          have hnot_req : ¬ G.required y := by
            rintro (hr0 | ⟨d', hd', hmd', _⟩)
            · omega
            · have hdi : d' = i := g.distinguished_unique hy hd' hd_i
              subst d'
              have hmi0 : G.m y i = 0 := by
                by_contra h0; obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
                have hkx : k = x := by
                  have := g.B_subset_missing hy hi hk
                  rw [hmiss_y, Finset.mem_singleton] at this; exact this
                subst k
                exact Finset.disjoint_left.mp (g.B_disjoint hy hi haT hai.symm) hk (by rw [hBa]; simp)
              omega
          rw [Seven.Board.paymentSpec, if_neg hnot_req] at hsp
          split_ifs at hsp with hhp
          · obtain ⟨u, v, ⟨_, y', hcom', hconf', hpref⟩, hweq⟩ := hsp
            -- `y'` has `0 < m y y'` (since `mixed` or `chain`), so `y' = a`!
            have hy'a : y' = a := by
              have hmy' : 0 < G.m y y' := by
                rcases hconf' with hmix | ⟨x', _, ⟨_, _, _, _, _, _, hBy'⟩, _⟩
                · have := hmix.2; omega
                · simp [Seven.Board.m, hBy']
              obtain ⟨k, hk⟩ := Finset.card_pos.mp hmy'
              have hkx : k = x := by
                have := g.B_subset_missing hy hcom'.1 hk
                rw [hmiss_y, Finset.mem_singleton] at this; exact this
              subst k
              by_contra hne
              exact Finset.disjoint_left.mp (g.B_disjoint hy hcom'.1 haT hne) hk (by rw [hBa]; simp)
            subst y'
            rcases hpref with hfh | ⟨_, hdh | ⟨_, hchH⟩⟩
            · have := hfh.1; omega
            · have hdi : u = i := g.distinguished_unique hy hdh.1 hd_i
              subst u
              have hmi0 : G.m y i = 0 := by
                by_contra h0; obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
                have hkx : k = x := by
                  have := g.B_subset_missing hy hi hk
                  rw [hmiss_y, Finset.mem_singleton] at this; exact this
                subst k
                exact Finset.disjoint_left.mp (g.B_disjoint hy hi haT hai.symm) hk (by rw [hBa]; simp)
              have := hdh.2.1; omega
            · obtain ⟨x', p', q'', hch'', _, _, hqa'', hlast⟩ := hchH
              have hq''i : q'' = i := g.edge_unique hy hqa'' haq
              subst q''
              rcases hlast with hnr | ⟨_, hhh | ⟨_, hdiv | ⟨_, rfl, rfl, _⟩⟩⟩
              · exact (h1a ⟨u, v, hnr.1, hnr.2.2.1, hnr.2.2.2⟩).elim
              · have := hhh.1; omega
              · obtain ⟨_, _, _, _, ⟨w, hwT, hHi, hsp_iw⟩, _⟩ := hdiv
                have hzH : z ∈ G.H y i := Seven.Board.edge_mem_H hzi
                have hz_in : z ∈ ({a, w} : Finset E) := by rw [← hHi]; exact hzH
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
                rcases hz_in with hza' | hzw
                · exact (hza hza').elim
                · subst w; exact (g.unpaired i hi (Steps.isShortPair_symm hsp_iw)).elim
              · rw [hweq]; unfold Seven.Board.ticket; simp [hai.symm]
          · rw [hsp]
        have hM_le : (∑ c ∈ (G.H (y + x - i) i).erase x,
            G.weight₂ ((y + x - i) + i - c) i c) + 1 ≤ 2 * G.m (y + x - i) i := by
          by_cases hm2 : G.m (y + x - i) i = 2
          · have h3 := base_sum_erase_le_three g (Seven.Board.edge_target hix_edge) hi hxH hs_h (Or.inl hm2)
            omega
          · have hse := hsum_erase_le (Seven.Board.edge_target hix_edge) hi hxH
            omega
        have hM_h : (∑ c ∈ (G.H (y + x - i) i).erase x,
            G.weight₂ ((y + x - i) + i - c) i c) + 1 ≤ 2 * G.h (y + x - i) i := by
          have hse := hsum_erase_le (Seven.Board.edge_target hix_edge) hi hxH; omega
        exact ⟨mk_add_half hix_edge hw_ix0 (g.balance₂ hy)
          ⟨hM_le, hM_h, fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
    · -- Subcase 1e(ii): `i ≠ q`!
      -- `h y i + h y a + h y q + h y x ≤ 6` with `≥ 1 + 1 + 2 + 2 = 6` forces `h y i = 1, h y x = 2`,
      -- and ALL other vertices have `h = 0`, so `i → j` with `j ∈ {q, x}`!
      have hhi_pos : 1 ≤ G.h y i := Seven.Board.edge_pos hzi
      have h4 := Seven.Board.four_terms_le T (G.h y) hi haT hqT hxT
        hai.symm hiq hix hqa.symm hax hqx
      have hhi1 : G.h y i = 1 := by omega
      have hhx2_eq : G.h y x = 2 := by omega
      obtain ⟨j, hij⟩ := hdef_out i hi hix
      have hji : j ≠ i := (Seven.Board.edge_ne hij).symm
      have hj_in : j = q ∨ j = x := by
        by_contra hne; push_neg at hne
        have hja : j ≠ a := by
          intro h; subst j
          have hHa_eq : G.H y a = {p} := by
            symm; apply Finset.eq_of_subset_of_card_le
            · intro w hw; simp at hw; subst w; exact Seven.Board.edge_mem_H hpa
            · simp [Seven.Board.h] at hha1 ⊢; omega
          have hiH : i ∈ G.H y a := Seven.Board.edge_mem_H hij
          rw [hHa_eq, Finset.mem_singleton] at hiH
          exact hip hiH
        have h5 : G.h y i + G.h y a + G.h y q + G.h y x + G.h y j ≤ ∑ w ∈ T, G.h y w := by
          have hsub : ({i, a, q, x, j} : Finset E) ⊆ T := by
            intro w hw; simp at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl
            · exact hi
            · exact haT
            · exact hqT
            · exact hxT
            · exact hij.2.1
          have hsum_s := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := G.h y) (fun _ _ _ => Nat.zero_le _)
          have h5eq : ∑ w ∈ ({i, a, q, x, j} : Finset E), G.h y w =
              G.h y i + G.h y a + G.h y q + G.h y x + G.h y j := by
            rw [Finset.sum_insert (by simp [hai.symm, hiq, hix, hji.symm]),
                Finset.sum_insert (by simp [hqa.symm, hax, hja.symm]),
                Finset.sum_insert (by simp [hqx, hne.1.symm]),
                Finset.sum_insert (by simp [hne.2.symm]),
                Finset.sum_singleton]
            omega
          omega
        have hhj1 : 1 ≤ G.h y j := Seven.Board.edge_pos hij
        omega
      -- Show `G.weight₂ y i j = 0`! (Since `halfPlan` at `y` only sends from `a` or `q`, neither equals `i`!)
      have hw_ij0 : G.weight₂ y i j = 0 := by
        have hsp := g.weight₂_spec hy
        have hnot_req : ¬ G.required y := by
          rintro (hr0 | ⟨d', hd', hmd', _⟩)
          · omega
          · have hdi : d' = i := g.distinguished_unique hy hd' hd_i
            subst d'
            have hmi0 : G.m y i = 0 := by
              by_contra h0; obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
              have hkx : k = x := by
                have := g.B_subset_missing hy hi hk
                rw [hmiss_y, Finset.mem_singleton] at this; exact this
              subst k
              exact Finset.disjoint_left.mp (g.B_disjoint hy hi haT hai.symm) hk (by rw [hBa]; simp)
            omega
        rw [Seven.Board.paymentSpec, if_neg hnot_req] at hsp
        split_ifs at hsp with hhp
        · obtain ⟨u, v, ⟨_, y', hcom', hconf', hpref⟩, hweq⟩ := hsp
          have hy'a : y' = a := by
            have hmy' : 0 < G.m y y' := by
              rcases hconf' with hmix | ⟨x', _, ⟨_, _, _, _, _, _, hBy'⟩, _⟩
              · have := hmix.2; omega
              · simp [Seven.Board.m, hBy']
            obtain ⟨k, hk⟩ := Finset.card_pos.mp hmy'
            have hkx : k = x := by
              have := g.B_subset_missing hy hcom'.1 hk
              rw [hmiss_y, Finset.mem_singleton] at this; exact this
            subst k
            by_contra hne
            exact Finset.disjoint_left.mp (g.B_disjoint hy hcom'.1 haT hne) hk (by rw [hBa]; simp)
          subst y'
          rcases hpref with hfh | ⟨_, hdh | ⟨_, hchH⟩⟩
          · have := hfh.1; omega
          · have hdi : u = i := g.distinguished_unique hy hdh.1 hd_i
            subst u
            have hmi0 : G.m y i = 0 := by
              by_contra h0; obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
              have hkx : k = x := by
                have := g.B_subset_missing hy hi hk
                rw [hmiss_y, Finset.mem_singleton] at this; exact this
              subst k
              exact Finset.disjoint_left.mp (g.B_disjoint hy hi haT hai.symm) hk (by rw [hBa]; simp)
            have := hdh.2.1; omega
          · obtain ⟨x', p', q'', hch'', _, _, hqa'', hlast⟩ := hchH
            have hq''q : q'' = q := g.edge_unique hy hqa'' haq
            subst q''
            rcases hlast with hnr | ⟨_, hhh | ⟨_, hdiv | ⟨_, rfl, rfl, _⟩⟩⟩
            · exact (h1a ⟨u, v, hnr.1, hnr.2.2.1, hnr.2.2.2⟩).elim
            · have := hhh.1; omega
            · obtain ⟨rfl, _, _⟩ := hdiv
              rw [hweq]; unfold Seven.Board.ticket; simp [hiq]
            · rw [hweq]; unfold Seven.Board.ticket; simp [hai.symm]
        · rw [hsp]
      -- At `s = y + j - i`, `h s i = 2`, `H s i = {j, k}` where `k` (`a` or `q`) has a predecessor!
      have ⟨hzB, hd_s, hno_zi_s, hms_pos⟩ := hz_in_Bi hij
      have hhj2 : G.h y j = 2 := by rcases hj_in with rfl | rfl <;> assumption
      have hs_h : G.h (y + j - i) i = 2 := by rw [g.h_exchange hy hij]; exact hhj2
      have hjH : j ∈ G.H (y + j - i) i := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hij)
      have hpred_k : ∃ k ∈ (G.H (y + j - i) i).erase j,
          0 < G.m ((y + j - i) + i - k) k := by
        rcases hj_in with hjq | hjx
        · subst j
          have haH_s : a ∈ G.H (y + q - i) i := by
            rw [g.H_exchange hy hij]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hai, Seven.Board.edge_mem_H haq⟩)
          refine ⟨a, Finset.mem_erase.mpr ⟨hqa.symm, haH_s⟩, ?_⟩
          have heq_src : (y + q - i) + i - a = y + q - a := by abel
          rw [heq_src]
          have hpB : p ∈ G.B (y + q - a) a :=
            g.persist_B hy haq (g.H_subset_A hy a (Seven.Board.edge_mem_H hpa)) hqp.symm
          exact Finset.card_pos.mpr ⟨p, hpB⟩
        · subst j
          have hqH_s : q ∈ G.H (y + x - i) i := by
            rw [g.H_exchange hy hij]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hiq h.symm, Seven.Board.edge_mem_H hqq'⟩)
          refine ⟨q, Finset.mem_erase.mpr ⟨hqx, hqH_s⟩, ?_⟩
          have heq_src : (y + x - i) + i - q = y + x - q := by abel
          rw [heq_src]
          have haB : a ∈ G.B (y + x - q) q :=
            g.persist_B hy hqq' (g.H_subset_A hy q (Seven.Board.edge_mem_H haq)) hax
          exact Finset.card_pos.mpr ⟨a, haB⟩
      obtain ⟨k, hk_er, hmk⟩ := hpred_k
      have her_eq : (G.H (y + j - i) i).erase j = {k} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; subst w; exact hk_er
        · rw [Finset.card_singleton, Finset.card_erase_of_mem hjH]
          unfold Seven.Board.h at hs_h; omega
      have hM_le : (∑ c ∈ (G.H (y + j - i) i).erase j,
          G.weight₂ ((y + j - i) + i - c) i c) + 1 ≤ 2 * G.m (y + j - i) i := by
        rw [her_eq, Finset.sum_singleton]
        by_cases hm1 : G.m (y + j - i) i = 1
        · have hw1 := base_weight_le1_of_pred_missing g (Seven.Board.edge_target hij) hi hs_h
            (Finset.mem_of_mem_erase hk_er) hmk (Or.inl hm1)
          omega
        · have := g.weight₂_le (Seven.Board.src_mem_W (Finset.mem_of_mem_erase hk_er)) hi
            (Seven.Board.mem_H.mp (Finset.mem_of_mem_erase hk_er)).1
          omega
      have hM_h : (∑ c ∈ (G.H (y + j - i) i).erase j,
          G.weight₂ ((y + j - i) + i - c) i c) + 1 ≤ 2 * G.h (y + j - i) i := by
        have := hsum_erase_le (Seven.Board.edge_target hij) hi hjH; omega
      exact ⟨mk_add_half hij hw_ij0 (g.balance₂ hy)
        ⟨hM_le, hM_h, fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
  · -- **CASE 2: No chain half arrives at `y` (`M₂ y = 0, P₂ y = 0`)!**
    have hM0 : G.M₂ y = 0 := by omega
    have hP0 : G.P₂ y = 0 := by omega
    have hw0_all : ∀ a b, G.weight₂ y a b = 0 := by
      intro a b
      by_cases he : G.edge y a b
      · have h1 : G.weight₂ y a b ≤ ∑ v ∈ T, G.weight₂ y a v :=
          Finset.single_le_sum (f := G.weight₂ y a) (fun _ _ => Nat.zero_le _) he.2.1
        have h2 : (∑ v ∈ T, G.weight₂ y a v) ≤ G.P₂ y :=
          Finset.single_le_sum (f := fun u => ∑ v ∈ T, G.weight₂ y u v) (fun _ _ => Nat.zero_le _) he.1
        omega
      · exact g.weight₂_zero hy he
    -- Option 2a: any step `a → b` with `3 ≤ h y a`!
    by_cases h2a : ∃ a b, G.edge y a b ∧ 3 ≤ G.h y a
    · obtain ⟨a, b, hab, hha3⟩ := h2a
      have hs : y + b - a ∈ G.W := Seven.Board.edge_target hab
      have hs_m : 3 ≤ G.m (y + b - a) a := le_trans hha3 (hm_ge_h hab)
      have hbH : b ∈ G.H (y + b - a) a := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hab)
      have hsix := g.six hs hab.1
      have hse := hsum_erase_le hs hab.1 hbH
      have hhb_pos : 1 ≤ G.h (y + b - a) a := Finset.card_pos.mpr ⟨b, hbH⟩
      refine ⟨mk_add_half hab (hw0_all a b) (by omega) ⟨?_, by omega, fun _ _ hm1 => by omega, ?_⟩⟩
      · omega
      · intro hnd _
        by_cases hh3 : G.h (y + b - a) a = 3
        · have hm3 : G.m (y + b - a) a = 3 := by omega
          have h3 := base_sum_erase_le_three g hs hab.1 hbH hh3 (Or.inr ⟨hnd, hm3⟩)
          omega
        · omega
    -- Option 2b: any step `a → b` with `h y a = 2` and `h y b = 1 ∨ h y b = 3`!
    by_cases h2b : ∃ a b, G.edge y a b ∧ G.h y a = 2 ∧ (G.h y b = 1 ∨ G.h y b = 3)
    · obtain ⟨a, b, hab, hha2, hhb⟩ := h2b
      have hs : y + b - a ∈ G.W := Seven.Board.edge_target hab
      have hs_m : 2 ≤ G.m (y + b - a) a := le_trans (by omega) (hm_ge_h hab)
      have hbH : b ∈ G.H (y + b - a) a := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hab)
      have hsix := g.six hs hab.1
      have hse := hsum_erase_le hs hab.1 hbH
      have hs_h : G.h (y + b - a) a = 1 ∨ G.h (y + b - a) a = 3 := by
        rw [g.h_exchange hy hab]; exact hhb
      refine ⟨mk_add_half hab (hw0_all a b) (by omega) ⟨?_, ?_, fun _ _ hm1 => by omega, ?_⟩⟩
      · rcases hs_h with h1 | h3
        · omega
        · by_cases hm2 : G.m (y + b - a) a = 2
          · have hle3 := base_sum_erase_le_three g hs hab.1 hbH h3 (Or.inl hm2)
            omega
          · omega
      · rcases hs_h with h1 | h3 <;> omega
      · intro hnd _
        rcases hs_h with h1 | h3
        · omega
        · by_cases hm2 : G.m (y + b - a) a = 2
          · have hle1 := base_M₂a_h3_m2_outside g hs hab.1 hnd h3 hm2
            have hle_M : (∑ c ∈ (G.H (y + b - a) a).erase b, G.weight₂ (y + b - a + a - c) a c) ≤
                G.M₂a (y + b - a) a := by
              rw [Seven.Board.M₂a_eq_sum_H hab.1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
            omega
          · have hm3 : G.m (y + b - a) a = 3 := by omega
            have hle3 := base_sum_erase_le_three g hs hab.1 hbH h3 (Or.inr ⟨hnd, hm3⟩)
            omega
    -- Option 2c: `i → j` with `h y j = 1 ∨ 2 ≤ h y i`!
    obtain ⟨j, hij⟩ := hdef_out i hi hix
    by_cases h2c : G.h y j = 1 ∨ 2 ≤ G.h y i
    · have hs : y + j - i ∈ G.W := Seven.Board.edge_target hij
      have ⟨hzB, hd_s, hno_zi_s, hms_pos⟩ := hz_in_Bi hij
      have hjH : j ∈ G.H (y + j - i) i := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hij)
      have hse := hsum_erase_le hs hi hjH
      have hsix := g.six hs hi
      have hhs_pos : 1 ≤ G.h (y + j - i) i := Finset.card_pos.mpr ⟨j, hjH⟩
      refine ⟨mk_add_half hij (hw0_all i j) (by omega)
        ⟨?_, by omega, fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
      rcases h2c with h1 | hi2
      · have hs_h : G.h (y + j - i) i = 1 := by rw [g.h_exchange hy hij]; exact h1
        omega
      · have hs_m2 : 2 ≤ G.m (y + j - i) i := le_trans hi2 (hm_ge_h hij)
        by_cases hh4 : G.h (y + j - i) i = 4
        · have hm2 : G.m (y + j - i) i = 2 := by omega
          have hle2 := base_M₂a_h4_m2 g hs hi hh4 hm2
          have hle_M : (∑ c ∈ (G.H (y + j - i) i).erase j, G.weight₂ (y + j - i + i - c) i c) ≤
              G.M₂a (y + j - i) i := by
            rw [Seven.Board.M₂a_eq_sum_H hi]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
          omega
        · by_cases hh3 : G.h (y + j - i) i = 3
          · by_cases hm2 : G.m (y + j - i) i = 2
            · have hle3 := base_sum_erase_le_three g hs hi hjH hh3 (Or.inl hm2)
              omega
            · omega
          · omega
    -- Option 2d: `a → b` with `(a = i ∨ 2 ≤ h y a)`, `h y b = 2`, and `∃ c ∈ (H y b).erase a, 1 ≤ h y c`!
    by_cases h2d : ∃ a b, G.edge y a b ∧ (a = i ∨ 2 ≤ G.h y a) ∧ G.h y b = 2 ∧
        ∃ c ∈ (G.H y b).erase a, 1 ≤ G.h y c
    · obtain ⟨a, b, hab, hai_or, hhb2, c, hc_er, hhc1⟩ := h2d
      have hs : y + b - a ∈ G.W := Seven.Board.edge_target hab
      have hs_h : G.h (y + b - a) a = 2 := by rw [g.h_exchange hy hab]; exact hhb2
      have hbH : b ∈ G.H (y + b - a) a := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hab)
      have hcH_s : c ∈ G.H (y + b - a) a := by
        rw [g.H_exchange hy hab]; exact Finset.mem_insert_of_mem hc_er
      have hcb : c ≠ b := by
        intro h; subst c
        exact Seven.Board.edge_ne ⟨hab.2.1, hab.2.1, (Seven.Board.mem_H.mp (Finset.mem_of_mem_erase hc_er)).2⟩ rfl
      have hmc_pos : 0 < G.m ((y + b - a) + a - c) c := by
        have heq_src : (y + b - a) + a - c = y + b - c := by abel
        rw [heq_src]
        have hcH_y := Finset.mem_of_mem_erase hc_er
        have e_cb : G.edge y c b := ⟨(Seven.Board.mem_H.mp hcH_y).1, hab.2.1, (Seven.Board.mem_H.mp hcH_y).2⟩
        obtain ⟨d', hd'⟩ := Finset.card_pos.mp hhc1
        have hd'b : d' ≠ b := fun h => by
          subst d'
          exact hno_rec c e_cb.1 b hab.2.1 e_cb ⟨hab.2.1, e_cb.1, (Seven.Board.mem_H.mp hd').2⟩
        have hd'B := g.persist_B hy e_cb (g.H_subset_A hy c hd') hd'b
        exact Finset.card_pos.mpr ⟨d', hd'B⟩
      have her_eq : (G.H (y + b - a) a).erase b = {c} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; subst w; exact Finset.mem_erase.mpr ⟨hcb, hcH_s⟩
        · rw [Finset.card_singleton, Finset.card_erase_of_mem hbH]
          unfold Seven.Board.h at hs_h; omega
      have hwc_le2 : G.weight₂ ((y + b - a) + a - c) a c ≤ 2 :=
        g.weight₂_le (Seven.Board.src_mem_W hcH_s) hab.1 (Seven.Board.mem_H.mp hcH_s).1
      rcases hai_or with hai_eq | hha2
      · subst a
        have ⟨_, hd_s, hno_zi_s, hms_pos⟩ := hz_in_Bi hab
        refine ⟨mk_add_half hab (hw0_all i b) (by omega)
          ⟨?_, by rw [her_eq, Finset.sum_singleton]; omega,
           fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
        rw [her_eq, Finset.sum_singleton]
        by_cases hm1 : G.m (y + b - i) i = 1
        · have hw1 := base_weight_le1_of_pred_missing g hs hi hs_h hcH_s hmc_pos (Or.inl hm1); omega
        · omega
      · have hs_m2 : 2 ≤ G.m (y + b - a) a := le_trans hha2 (hm_ge_h hab)
        refine ⟨mk_add_half hab (hw0_all a b) (by omega)
          ⟨by rw [her_eq, Finset.sum_singleton]; omega,
           by rw [her_eq, Finset.sum_singleton]; omega,
           fun _ _ hm1 => by omega, ?_⟩⟩
        intro hnd _
        rw [her_eq, Finset.sum_singleton]
        by_cases hm2 : G.m (y + b - a) a = 2
        · have hw1 := base_weight_le1_of_pred_missing g hs hab.1 hs_h hcH_s hmc_pos (Or.inr ⟨hnd, hm2⟩)
          omega
        · omega
    -- Remaining case 2e: `h y i = 1`, `j = x`, `3 ≤ h y x`!
    push_neg at h2c
    have hhi1 : G.h y i = 1 := by have := Seven.Board.edge_pos hzi'; omega
    have hhj2_ge : 2 ≤ G.h y j := by have := Seven.Board.edge_pos hij; omega
    have hjx : j = x := by
      by_contra hne
      have hhj_le2 : G.h y j ≤ 2 := by
        by_contra h3
        obtain ⟨j', hjj'⟩ := hdef_out j hij.2.1 hne
        exact h2a ⟨j, j', hjj', by omega⟩
      have hhj2 : G.h y j = 2 := by omega
      obtain ⟨j', hjj'⟩ := hdef_out j hij.2.1 hne
      have hhj'2_ge : 2 ≤ G.h y j' := by
        have hp := Seven.Board.edge_pos hjj'
        by_contra hlt; exact h2b ⟨j, j', hjj', hhj2, Or.inl (by omega)⟩
      have hj'x : j' = x := by
        by_contra hne'
        obtain ⟨j'', hj'j''⟩ := hdef_out j' hjj'.2.1 hne'
        have hhj'2 : G.h y j' = 2 := by
          by_contra hgt; exact h2a ⟨j', j'', hj'j'', by omega⟩
        have hhj''2 : 2 ≤ G.h y j'' := by
          have hp := Seven.Board.edge_pos hj'j''
          by_contra hlt; exact h2b ⟨j', j'', hj'j'', hhj'2, Or.inl (by omega)⟩
        have hji : j ≠ i := (Seven.Board.edge_ne hij).symm
        have hj'j : j' ≠ j := (Seven.Board.edge_ne hjj').symm
        have hj'i : j' ≠ i := fun h => hno_rec i hi j hij.2.1 hij (h ▸ hjj')
        have hj''j' : j'' ≠ j' := (Seven.Board.edge_ne hj'j'').symm
        have hj''j : j'' ≠ j := by
          intro h; subst j''
          have h1 := hacyc j hij.2.1 j' hjj'.2.1 hjj'
          have h2 := hacyc j' hjj'.2.1 j hij.2.1 hj'j''; linarith
        have hj''i : j'' ≠ i := by
          intro h; subst j''
          have h1 := hacyc i hi j hij.2.1 hij
          have h2 := hacyc j hij.2.1 j' hjj'.2.1 hjj'
          have h3 := hacyc j' hjj'.2.1 i hi hj'j''; linarith
        have h4 := Seven.Board.four_terms_le T (G.h y) hi hij.2.1 hjj'.2.1 hj'j''.2.1
          hji.symm hj'i.symm hj''i.symm hj'j.symm hj''j.symm hj''j'.symm
        omega
      subst j'
      have hhx_eq2 : G.h y x = 2 := by
        by_contra hgt
        have h3 : G.h y x = 3 := by
          have h3' := Seven.Board.three_terms_le T (G.h y) hi hij.2.1 hxT
            (Seven.Board.edge_ne hij) hix hne
          omega
        exact h2b ⟨j, x, hjj', hhj2, Or.inr h3⟩
      -- `T.card = 7`, `h i + h j + h x = 5`, so the 6th arrow enters some `c ∉ {i, j, x}`!
      have hcard7 : T.card = 7 := by
        have h3' := Seven.Board.three_terms_le T (G.h y) hi hij.2.1 hxT
          (Seven.Board.edge_ne hij) hix hne
        omega
      -- Every vertex `w ∉ {i, j, x}` with `h y w ≥ 1` has `w → j` or `w → x` or reaches them;
      -- pick `c` with `h y c ≥ 1` of MAXIMAL `f c` among `T \ {i, j, x}`!
      have hex_c : ∃ c ∈ T, c ≠ i ∧ c ≠ j ∧ c ≠ x ∧ 1 ≤ G.h y c := by
        by_contra hno; push_neg at hno
        have hsum5 : ∑ w ∈ T, G.h y w = G.h y i + G.h y j + G.h y x := by
          have hsub : ({i, j, x} : Finset E) ⊆ T := by
            intro w hw; simp at hw
            rcases hw with rfl | rfl | rfl
            · exact hi
            · exact hij.2.1
            · exact hxT
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp [Seven.Board.edge_ne hij, hix]),
                Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; omega
          · intro w hw hwn
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            have := hno w hw hwn.1 hwn.2.1 hwn.2.2; omega
        omega
      obtain ⟨c, hcT, hci, hcj, hcx, hhc1⟩ := hex_c
      have h4 := Seven.Board.four_terms_le T (G.h y) hi hij.2.1 hxT hcT
        (Seven.Board.edge_ne hij) hix hci.symm hne hcj.symm hcx.symm
      have hhc_eq1 : G.h y c = 1 := by omega
      have hother0 : ∀ w ∈ T, w ≠ i → w ≠ j → w ≠ x → w ≠ c → G.h y w = 0 := by
        intro w hw hwi hwj hwx hwc
        by_contra hpos
        have h5 : G.h y i + G.h y j + G.h y x + G.h y c + G.h y w ≤ ∑ u ∈ T, G.h y u := by
          have hsub : ({i, j, x, c, w} : Finset E) ⊆ T := by
            intro u hu; simp at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl
            · exact hi
            · exact hij.2.1
            · exact hxT
            · exact hcT
            · exact hw
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := G.h y) (fun _ _ _ => Nat.zero_le _)
          have h5eq : ∑ u ∈ ({i, j, x, c, w} : Finset E), G.h y u =
              G.h y i + G.h y j + G.h y x + G.h y c + G.h y w := by
            rw [Finset.sum_insert (by simp [Seven.Board.edge_ne hij, hix, hci.symm, hwi.symm]),
                Finset.sum_insert (by simp [hne, hcj.symm, hwj.symm]),
                Finset.sum_insert (by simp [hcx.symm, hwx.symm]),
                Finset.sum_insert (by simp [hwc.symm]),
                Finset.sum_singleton]
            omega
          omega
        omega
      obtain ⟨v, hcv⟩ := hdef_out c hcT hcx
      have hv_in : v = i ∨ v = j ∨ v = x := by
        have hhv1 : 1 ≤ G.h y v := Seven.Board.edge_pos hcv
        have hvc : v ≠ c := (Seven.Board.edge_ne hcv).symm
        by_contra hn; push_neg at hn
        have := hother0 v hcv.2.1 hn.1 hn.2.1 hn.2.2 hvc; omega
      rcases hv_in with hvi | hvj | hvx
      · subst v
        have hHi_eq : G.H y i = {z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp at hw; subst w; exact Seven.Board.edge_mem_H hzi
          · simp [Seven.Board.h] at hhi1 ⊢; omega
        have hcH : c ∈ G.H y i := Seven.Board.edge_mem_H hcv
        rw [hHi_eq, Finset.mem_singleton] at hcH; subst c; omega
      · subst v
        exact h2d ⟨i, j, hij, Or.inl rfl, hhj2, c,
          Finset.mem_erase.mpr ⟨hci, Seven.Board.edge_mem_H hcv⟩, hhc1⟩
      · subst v
        exact h2d ⟨j, x, hjj', Or.inr (by omega), hhx_eq2, c,
          Finset.mem_erase.mpr ⟨hcj, Seven.Board.edge_mem_H hcv⟩, hhc1⟩
    subst j
    have hhx3 : 3 ≤ G.h y x := by
      by_contra hlt
      have hhx2 : G.h y x = 2 := by omega
      -- Since `T.card ≥ 5`, `sum_h ≥ 4` while `h i + h x = 3`, so some `c ∉ {i, x}` has `1 ≤ h y c`,
      -- and its maximal-`f` vertex sends to `x`, giving Option 2d!
      let S := T.filter fun w => w ≠ i ∧ w ≠ x ∧ 1 ≤ G.h y w
      have hSne : S.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsum3 : ∑ w ∈ T, G.h y w = G.h y i + G.h y x := by
          have hsub : ({i, x} : Finset E) ⊆ T := by
            intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · simp [Finset.sum_insert, hix]
          · intro w hw hwn
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            by_contra h0
            have : w ∈ S := Finset.mem_filter.mpr ⟨hw, hwn.1, hwn.2, Nat.pos_of_ne_zero h0⟩
            rw [hemp] at this; exact Finset.notMem_empty w this
        omega
      obtain ⟨c, hcS, hc_max⟩ := Finset.exists_max_image S f hSne
      obtain ⟨hcT, hci, hcx, hhc1⟩ := Finset.mem_filter.mp hcS
      obtain ⟨v, hcv⟩ := hdef_out c hcT hcx
      have hhv1 : 1 ≤ G.h y v := Seven.Board.edge_pos hcv
      have hvi : v ≠ i := by
        intro h; subst v
        have hHi_eq : G.H y i = {z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp at hw; subst w; exact Seven.Board.edge_mem_H hzi
          · simp [Seven.Board.h] at hhi1 ⊢; omega
        have hcH : c ∈ G.H y i := Seven.Board.edge_mem_H hcv
        rw [hHi_eq, Finset.mem_singleton] at hcH; subst c; omega
      have hvx : v = x := by
        by_contra hne
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hcv.2.1, hvi, hne, hhv1⟩
        have hle := hc_max v hvS
        have hlt_f := hacyc c hcT v hcv.2.1 hcv
        linarith
      subst v
      exact h2d ⟨i, x, hij, Or.inl rfl, hhx2, c,
        Finset.mem_erase.mpr ⟨hci, Seven.Board.edge_mem_H hcv⟩, hhc1⟩
    -- **NOW ONLY `i → x` WITH `3 ≤ h y x` REMAINS (Removing a competing ordinary unit)!**
    have hs : y + x - i ∈ G.W := Seven.Board.edge_target hij
    have ⟨hzB, hd_s, hno_zi_s, hms_pos⟩ := hz_in_Bi hij
    have hxH_s : x ∈ G.H (y + x - i) i := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hy hij)
    have hs_h3 : 3 ≤ G.h (y + x - i) i := by rw [g.h_exchange hy hij]; exact hhx3
    have hsix_s := g.six hs hi
    -- Subcase 2e(i): `2 ≤ m s i` OR no position `p ∈ H s i` has base weight 2!
    by_cases h2e_easy : 2 ≤ G.m (y + x - i) i ∨ ∀ p ∈ G.H (y + x - i) i, G.weight₂ ((y + x - i) + i - p) i p ≤ 1
    · refine ⟨mk_add_half hij (hw0_all i x) (by omega)
        ⟨?_, ?_, fun _ hze => (hno_zi_s hze).elim, fun hnd => (hnd hd_s).elim⟩⟩
      · rcases h2e_easy with hm2 | hle1
        · by_cases hh4 : G.h (y + x - i) i = 4
          · have hm2_eq : G.m (y + x - i) i = 2 := by omega
            have hle2 := base_M₂a_h4_m2 g hs hi hh4 hm2_eq
            have hle_M : (∑ c ∈ (G.H (y + x - i) i).erase x, G.weight₂ ((y + x - i) + i - c) i c) ≤ G.M₂a (y + x - i) i := by
              rw [Seven.Board.M₂a_eq_sum_H hi]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
            omega
          · have hh3 : G.h (y + x - i) i = 3 := by omega
            by_cases hm2_eq : G.m (y + x - i) i = 2
            · have h3 := base_sum_erase_le_three g hs hi hxH_s hh3 (Or.inl hm2_eq); omega
            · have hse := hsum_erase_le hs hi hxH_s; omega
        · by_cases hm1 : G.m (y + x - i) i = 1
          · have hle_sum1 : (∑ c ∈ (G.H (y + x - i) i).erase x, G.weight₂ ((y + x - i) + i - c) i c) ≤ 1 := by
              apply Seven.Board.sum_le_of_atMostOne_pos ((G.H (y + x - i) i).erase x) _ 1
              · intro c hc; exact hle1 c (Finset.mem_of_mem_erase hc)
              · intro c₁ hc₁ c₂ hc₂ hp₁ hp₂
                have hfl_of : ∀ c ∈ (G.H (y + x - i) i).erase x,
                    0 < G.weight₂ ((y + x - i) + i - c) i c → G.flagged (y + x - i) i c := by
                  intro c hc hp
                  have hcH := Finset.mem_of_mem_erase hc
                  cases Seven.Board.arrival_classify g hs hi hcH hp with
                  | ord _ _ _ hfl => exact hfl (by omega)
                  | addit _ hh => omega
                  | distHalf _ _ _ hunfl => by_contra h; have := (hunfl h).1; omega
                  | descHigh _ hm2 => omega
                  | recHigh _ _ hm2 => omega
                  | sep _ hm2 => omega
                  | chainArr _ _ hfl => exact hfl
                  | firstH _ hc' => rcases hc' with h | ⟨h, _⟩ <;> omega
                  | nonrecH _ _ hm2 => omega
                  | highH _ _ hm2 => omega
                  | turnDiv _ _ hm2 => omega
                exact g.flag_unique hi (hfl_of c₁ hc₁ hp₁) (hfl_of c₂ hc₂ hp₂)
            omega
          · have hm2 : 2 ≤ G.m (y + x - i) i := by omega
            by_cases hh4 : G.h (y + x - i) i = 4
            · have hm2_eq : G.m (y + x - i) i = 2 := by omega
              have hle2 := base_M₂a_h4_m2 g hs hi hh4 hm2_eq
              have hle_M : (∑ c ∈ (G.H (y + x - i) i).erase x, G.weight₂ ((y + x - i) + i - c) i c) ≤ G.M₂a (y + x - i) i := by
                rw [Seven.Board.M₂a_eq_sum_H hi]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
              omega
            · have hh3 : G.h (y + x - i) i = 3 := by omega
              by_cases hm2_eq : G.m (y + x - i) i = 2
              · have h3 := base_sum_erase_le_three g hs hi hxH_s hh3 (Or.inl hm2_eq); omega
              · have hse := hsum_erase_le hs hi hxH_s; omega
      · have hse := hsum_erase_le hs hi hxH_s; omega
    -- Subcase 2e(ii): `m s i = 1` (`B s i = {z}`) AND some `p ∈ H s i` has `G.weight₂ (s + i - p) i p = 2`!
    push_neg at h2e_easy
    obtain ⟨hm1_lt, p, hpH_s, hwp_gt1⟩ := h2e_easy
    set s := y + x - i with hs_def
    have hms_pos' : 1 ≤ G.m s i := by rw [hs_def]; exact hms_pos
    have hm1_lt' : G.m s i < 2 := by rw [hs_def]; exact hm1_lt
    have hms1 : G.m s i = 1 := by omega
    have hs_h3' : 3 ≤ G.h s i := by rw [hs_def]; exact hs_h3
    have hzB' : z ∈ G.B s i := by rw [hs_def]; exact hzB
    have hBsi : G.B s i = {z} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp at hw; subst w; exact hzB'
      · rw [Finset.card_singleton]; exact hms1.le
    set u := s + i - p with hu_def
    have hu : u ∈ G.W := Seven.Board.src_mem_W hpH_s
    have e_ip_u : G.edge u i p := Seven.Board.edge_of_mem_H hs hi hpH_s
    have hpT : p ∈ T := e_ip_u.2.1
    have hpi : p ≠ i := (Seven.Board.edge_ne e_ip_u).symm
    have hwp_gt1' : 1 < G.weight₂ u i p := by rw [hu_def, hs_def]; exact hwp_gt1
    have hpx : p ≠ x := by
      intro h; subst p
      have hu_eq : u = y := by rw [hu_def, hs_def]; abel
      have := hw0_all i x; rw [hu_eq] at hwp_gt1'; omega
    have hpz : p ≠ z := by
      intro h
      have hzH_s : z ∈ G.H s i := h ▸ hpH_s
      exact (Seven.Board.mem_B.mp hzB').2 hzH_s
    have hwp2 : G.weight₂ u i p = 2 := by have := g.weight₂_le hu hi hpT; omega
    have hu_eq_y : u = y + (x - p) := by rw [hu_def, hs_def]; abel
    have hs_eq_y : s = y + (x - i) := by rw [hs_def]; abel
    have hord_u : G.flagged s i p ∧ G.required u ∧ G.distinguished u i := by
      have hpos_p : 0 < G.weight₂ (s + i - p) i p := by rw [← hu_def]; omega
      cases Seven.Board.arrival_classify g hs hi hpH_s hpos_p with
      | ord _ _ _ hfl _ hreq_src hd_src => exact ⟨hfl (by omega), hreq_src, hd_src⟩
      | addit _ hh => omega
      | distHalf _ hw => rw [← hu_def] at hw; omega
      | descHigh _ hm2 => omega
      | recHigh hw => rw [← hu_def] at hw; omega
      | sep _ hm2 => omega
      | chainArr hw => rw [← hu_def] at hw; omega
      | firstH hw => rw [← hu_def] at hw; omega
      | nonrecH hw => rw [← hu_def] at hw; omega
      | highH hw => rw [← hu_def] at hw; omega
      | turnDiv hw => rw [← hu_def] at hw; omega
    obtain ⟨hfl_p, hreq_u, hd_u⟩ := hord_u
    have hup3 : 3 ≤ G.h u p := by
      have h1 := g.h_exchange hu e_ip_u
      have h2 : u + p - i = s := Seven.Board.src_add_eq s i p
      rw [h2] at h1; omega
    have hAui_sub : G.A u i ⊆ {z, p} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hwp : w = p
      · exact Or.inr hwp
      · left
        have hwB := g.persist_B hu e_ip_u hw hwp
        have h2 : u + p - i = s := Seven.Board.src_add_eq s i p
        rw [h2, hBsi, Finset.mem_singleton] at hwB
        exact hwB
    have hhui_le2 : G.h u i ≤ 2 := by
      have h1 := Finset.card_le_card ((g.H_subset_A hu i).trans hAui_sub)
      rw [Finset.card_pair hpz.symm] at h1
      exact h1
    have hu_ne_y : u ≠ y := by
      intro h
      have : x - p = 0 := by
        have := congrArg (fun v => v - y) (hu_eq_y.symm.trans h)
        rwa [add_sub_cancel_left, sub_self] at this
      exact hpx (sub_eq_zero.mp this).symm
    have hs_ne_y : s ≠ y := by
      intro h
      have : x - i = 0 := by
        have := congrArg (fun v => v - y) (hs_eq_y.symm.trans h)
        rwa [add_sub_cancel_left, sub_self] at this
      exact hix (sub_eq_zero.mp this).symm
    have hs_ne_u : s ≠ u := by
      intro h
      have h1 : i - p = 0 := by
        have := congrArg (fun v => v - s) h.symm
        dsimp only [u] at this; rwa [add_sub_assoc, add_sub_cancel_left, sub_self] at this
      exact hpi (sub_eq_zero.mp h1).symm
    -- `G.weight₂ u` is purely `2 * ticket i p` (since `G.P₂ u = 2` and `G.weight₂ u i p = 2`)!
    have hwu_eq : ∀ a b, G.weight₂ u a b = 2 * Seven.Board.ticket i p a b := by
      intro a b
      by_cases hp : (a, b) = (i, p)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; simp [hwp2, Seven.Board.ticket]
      · have ht0 : Seven.Board.ticket i p a b = 0 := by
          unfold Seven.Board.ticket; split_ifs with h1 h2
          · exact (hp (Prod.ext h1 h2)).elim
          · rfl
          · rfl
        rw [ht0, Nat.mul_zero]
        by_cases he : G.edge u a b
        · have hP2 := g.P₂_le hu
          by_contra hne
          have hpos : 0 < G.weight₂ u a b := Nat.pos_of_ne_zero hne
          by_cases hai' : a = i
          · subst a
            have hbp : b ≠ p := fun h => hp (Prod.ext rfl h)
            have h2 := Seven.Board.two_terms_le T (G.weight₂ u i) he.2.1 hpT hbp
            have hle : (∑ v ∈ T, G.weight₂ u i v) ≤ G.P₂ u :=
              Finset.single_le_sum (f := fun v => ∑ w ∈ T, G.weight₂ u v w) (fun _ _ => Nat.zero_le _) hi
            omega
          · have h1 : G.weight₂ u a b ≤ ∑ v ∈ T, G.weight₂ u a v :=
              Finset.single_le_sum (f := G.weight₂ u a) (fun _ _ => Nat.zero_le _) he.2.1
            have h2 : G.weight₂ u i p ≤ ∑ v ∈ T, G.weight₂ u i v :=
              Finset.single_le_sum (f := G.weight₂ u i) (fun _ _ => Nat.zero_le _) hpT
            have h3 := Seven.Board.two_terms_le T (fun v => ∑ w ∈ T, G.weight₂ u v w) he.1 hi hai'
            change ∑ v ∈ T, ∑ w ∈ T, G.weight₂ u v w ≤ 2 at hP2
            omega
        · exact g.weight₂_zero hu he
    -- Now split on whether `p` is defined or missing at `u`!
    by_cases hp_def : ∃ q, G.edge u p q
    · -- **2e(ii)-A: `p` is defined at `u` (`p → i`!), replace `2` on `i → p` by `2` on `p → i`!**
      obtain ⟨q, hpq⟩ := hp_def
      have hpAu : p ∈ G.A u i := hfl_p.2
      have hqi : q = i :=
        g.light_unique hu (g.edge_light hu hpq) ⟨hpT, hi, (Seven.Board.mem_A.mp hpAu).2⟩
      subst q
      have e_pi_u : G.edge u p i := hpq
      have hsp_pi : IsShortPair K p i := g.reciprocal_short e_pi_u e_ip_u
      set s₂ := u + i - p with hs₂_def
      have hs₂ : s₂ ∈ G.W := Seven.Board.edge_target e_pi_u
      have hs₂_eq_y : s₂ = y + (x + i - (2 : ℝ) • p) := by
        rw [hs₂_def, hu_def, hs_def]; module
      have hdisp_ne0 : x + i - (2 : ℝ) • p ≠ 0 := by
        intro h0
        have hp_mid : p = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • i := by
          have h1 : (2 : ℝ) • p = x + i := (sub_eq_zero.mp h0).symm
          calc
            p = (1 / 2 : ℝ) • ((2 : ℝ) • p) := by rw [smul_smul]; norm_num
            _ = (1 / 2 : ℝ) • (x + i) := by rw [h1]
            _ = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • i := smul_add _ _ _
        have hmem_seg : p ∈ openSegment ℝ x i := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hp_mid.symm⟩
        have hp_ext := hExt hpT
        have hxi := hp_ext.2 (hK.frontier_subset (hT hxT)) (hK.frontier_subset (hT hi)) hmem_seg
        exact hpx hxi.symm
      have hs₂_ne_y : s₂ ≠ y := by
        intro h
        have : x + i - (2 : ℝ) • p = 0 := by
          have := congrArg (fun v => v - y) (hs₂_eq_y.symm.trans h)
          rwa [add_sub_cancel_left, sub_self] at this
        exact hdisp_ne0 this
      have hs₂_ne_u : s₂ ≠ u := by
        intro h
        have h1 : i - p = 0 := by
          have := congrArg (fun v => v - u) h
          rw [hs₂_def] at this; rwa [add_sub_assoc, add_sub_cancel_left, sub_self] at this
        exact hpi (sub_eq_zero.mp h1).symm
      have hs₂_ne_s : s₂ ≠ s := by
        intro h
        have : (2 : ℝ) • (i - p) = 0 := by
          have h1 : y + (x + i - (2 : ℝ) • p) = y + (x - i) := hs₂_eq_y.symm.trans (h.trans hs_eq_y)
          have h2 : x + i - (2 : ℝ) • p = x - i := add_left_cancel h1
          have h3 : (x + i - (2 : ℝ) • p) - (x - i) = 0 := sub_eq_zero.mpr h2
          convert h3 using 1; module
        have h4 : i - p = 0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
        exact hpi (sub_eq_zero.mp h4).symm
      -- Build the 2-source `LocalMod` (`src = {y, u}`)!
      refine ⟨{
        src := {y, u}
        w := fun t a b => if t = y then Seven.Board.ticket i x a b else 2 * Seven.Board.ticket p i a b
        src_sub_W := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        src_disp := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ⟨0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0)), by abel⟩
          · exact ⟨x - p, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p, x), Finset.mem_product.mpr ⟨hpT, hxT⟩, rfl⟩)), hu_eq_y⟩
        w_zero_of_not_edge := by
          intro t ht a b hn
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [if_pos rfl]; unfold Seven.Board.ticket; split_ifs with h1 h2
            · subst a; subst b; exact (hn hij).elim
            · rfl
            · rfl
          · rw [if_neg hu_ne_y]; unfold Seven.Board.ticket; split_ifs with h1 h2
            · subst a; subst b; exact (hn e_pi_u).elim
            · rfl
            · rfl
        w_le_two := by
          intro t _ a b; split_ifs <;> unfold Seven.Board.ticket <;> split_ifs <;> omega
        img_disp := by
          intro t ht a ha b hb hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [if_pos rfl, hw0_all] at hne
            have hpos : 0 < Seven.Board.ticket i x a b := Nat.pos_of_ne_zero hne
            obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
            subst a; subst b
            exact ⟨x - i, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨hi, hxT⟩, rfl⟩)),
              sub_ne_zero.mpr hix.symm, hs_eq_y⟩
          · rw [if_neg hu_ne_y, hwu_eq] at hne
            by_cases h1 : (a, b) = (i, p)
            · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj h1
              subst a; subst b
              exact ⟨x - i, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨hi, hxT⟩, rfl⟩)),
                sub_ne_zero.mpr hix.symm, by rw [hu_def, hs_def]; abel⟩
            · have ht0 : Seven.Board.ticket i p a b = 0 := by
                unfold Seven.Board.ticket; split_ifs with ha1 hb1
                · exact (h1 (Prod.ext ha1 hb1)).elim
                · rfl
                · rfl
              rw [ht0, Nat.mul_zero] at hne
              have hpos : 0 < Seven.Board.ticket p i a b := by omega
              obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
              subst a; subst b
              exact ⟨x + i - (2 : ℝ) • p, Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨p, hpT, rfl⟩), hdisp_ne0, hs₂_eq_y⟩
        y_surplus := by
          have hmem : y ∈ ({y, u} : Finset E) := by simp
          simp only [G, if_pos hmem, if_pos rfl, ↓reduceIte, manyTicket_sum T hi hxT]
          change G.M₂ y + 3 ≤ 2 * G.r y + 1; omega
        other_src_ok := by
          intro t ht hty
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          have htu : t = u := ht.resolve_left hty
          subst t
          have hsum2 : ∑ a ∈ T, ∑ b ∈ T,
              (if u = y then Seven.Board.ticket i x a b else 2 * Seven.Board.ticket p i a b) = 2 := by
            simp only [if_neg hu_ne_y]; simp_rw [← Finset.mul_sum]; rw [manyTicket_sum T hpT hi]; norm_num
          change G.M₂ u + 2 ≤ 2 * G.r u + ∑ a ∈ T, ∑ b ∈ T,
            (if u = y then Seven.Board.ticket i x a b else 2 * Seven.Board.ticket p i a b)
          rw [hsum2]
          have hbal := g.balance₂ hu
          have hP2 := g.P₂_le hu
          omega
        img_ok := by
          intro s' hs' ⟨t, ht, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩
          have hs'_in : s' = s ∨ s' = s₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with hty | htu
            · rw [hty] at hne hsrc
              rw [if_pos rfl, hw0_all] at hne
              have hpos : 0 < Seven.Board.ticket i x a₁ b₁ := Nat.pos_of_ne_zero hne
              obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
              subst a₁; subst b₁
              left
              have h1 : s' = (s' + i - x) + x - i := by abel
              rw [h1, hsrc, hs_def]
            · rw [htu] at hne hsrc
              rw [if_neg hu_ne_y, hwu_eq] at hne
              by_cases h1 : (a₁, b₁) = (i, p)
              · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj h1
                subst a₁; subst b₁
                left
                have h2 : s' = (s' + i - p) + p - i := by abel
                rw [h2, hsrc, hu_def]; abel
              · have ht0 : Seven.Board.ticket i p a₁ b₁ = 0 := by
                  unfold Seven.Board.ticket; split_ifs with ha1 hb1
                  · exact (h1 (Prod.ext ha1 hb1)).elim
                  · rfl
                  · rfl
                rw [ht0, Nat.mul_zero] at hne
                have hpos : 0 < Seven.Board.ticket p i a₁ b₁ := by omega
                obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
                subst a₁; subst b₁
                right
                have h2 : s' = (s' + p - i) + i - p := by abel
                rw [h2, hsrc, hs₂_def]
          let w' : E → E → E → ℕ := fun t a b =>
            if t ∈ ({y, u} : Finset E) then
              (if t = y then Seven.Board.ticket i x a b else 2 * Seven.Board.ticket p i a b)
            else G.weight₂ t a b
          let M' : E → E → ℕ := fun s₀ a =>
            ∑ b ∈ T, if G.edge s₀ b a then w' (s₀ + a - b) a b else 0
          rcases hs'_in with rfl | rfl
          · -- `s' = s`: net receipts at `i` DECREASED (`-2 + 1 = -1`), other middles unchanged!
            refine ⟨by simp [hs_ne_y, hs_ne_u], ?_⟩
            have hle_sum : ∑ a ∈ T, M' s a ≤ G.M₂ s := by
              unfold Seven.Board.M₂ Seven.Board.M₂a
              apply Finset.sum_le_sum; intro a ha
              by_cases hai' : a = i
              · subst a
                have hsum_new : M' s i = ∑ b ∈ G.H s i, w' (s + i - b) i b := by
                  dsimp only [M']; unfold Seven.Board.H; rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl; intro b hb; simp [G, Seven.Board.edge, hb, hi]
                have hsum_old : (∑ b ∈ T, if G.edge s b i then G.weight₂ (s + i - b) i b else 0) =
                    ∑ b ∈ G.H s i, G.weight₂ (s + i - b) i b := Seven.Board.M₂a_eq_sum_H (G := G) hi
                rw [hsum_new, hsum_old]
                -- Split off `x` and `p` from `G.H s i`!
                have hp_er : p ∈ (G.H s i).erase x := Finset.mem_erase.mpr ⟨hpx, hpH_s⟩
                rw [← Finset.add_sum_erase _ _ hxH_s, ← Finset.add_sum_erase _ _ hp_er,
                    ← Finset.add_sum_erase (G.H s i) _ hxH_s, ← Finset.add_sum_erase _ _ hp_er]
                have hwx_new : w' (s + i - x) i x = 1 := by
                  have heq : s + i - x = y := by dsimp [s]; abel
                  simp [w', heq, Seven.Board.ticket]
                have hwp_new : w' (s + i - p) i p = 0 := by
                  have heq : s + i - p = u := rfl
                  simp [w', heq, hu_ne_y, Seven.Board.ticket, hpi.symm]
                have hrest : ∑ b ∈ ((G.H s i).erase x).erase p, w' (s + i - b) i b =
                    ∑ b ∈ ((G.H s i).erase x).erase p, G.weight₂ (s + i - b) i b := by
                  apply Finset.sum_congr rfl; intro b hb
                  have h1 := Finset.mem_erase.mp hb
                  have h2 := Finset.mem_erase.mp h1.2
                  have hbp := h1.1
                  have hbx := h2.1
                  have hne_y : s + i - b ≠ y := by
                    intro h; apply hbx
                    have hx_b : (s + i - b) - y = 0 := sub_eq_zero.mpr h
                    have hx_b' : x - b = 0 := by rw [hs_def] at hx_b; convert hx_b using 1; abel
                    exact (sub_eq_zero.mp hx_b').symm
                  have hne_u : s + i - b ≠ u := by
                    intro h; apply hbp
                    have hp_b : (s + i - b) - u = 0 := sub_eq_zero.mpr h
                    have hp_b' : p - b = 0 := by rw [hu_def] at hp_b; convert hp_b using 1; abel
                    exact (sub_eq_zero.mp hp_b').symm
                  simp [w', hne_y, hne_u]
                rw [hwx_new, hwp_new, hrest]
                have hwp_old : G.weight₂ (s + i - p) i p = 2 := hwp2
                omega
              · apply Finset.sum_le_sum; intro b hb
                split_ifs with hed'
                · dsimp [w']
                  split_ifs with hmem hy'
                  · unfold Seven.Board.ticket; simp [hai']
                  · by_cases hap : a = p
                    · subst a
                      have htu : s + p - b = u := (Finset.mem_insert.mp hmem).resolve_left hy' |> Finset.mem_singleton.mp
                      -- `s + p - b = u = s + i - p` ⇒ `b = 2•p - i`? Wait: `b = i` would give `p = i`, impossible!
                      unfold Seven.Board.ticket; split_ifs with _ hbi
                      · subst b
                        have h3 : (2 : ℝ) • (p - i) = 0 := by
                          have h1 : (s + p - i) - (s + i - p) = 0 := sub_eq_zero.mpr (htu.trans hu_def)
                          convert h1 using 1; module
                        exact (hpi (sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num)))).elim
                      · omega
                      · omega
                    · unfold Seven.Board.ticket; simp [hap]
                  · exact le_rfl
                · exact le_rfl
            have hbal := g.balance₂ hs
            exact (by omega : (∑ a ∈ T, M' s a) + 2 ≤ 2 * G.r s + G.P₂ s)
          · -- `s' = s₂`: middle `p` receives mate-flagged `2` from `i` (Pattern G!), all other middles unchanged!
            refine ⟨by simp [hs₂_ne_y, hs₂_ne_u], ?_⟩
            have hiH_s₂ : i ∈ G.H s₂ p := Seven.Board.edge_mem_H (Seven.Board.edge_reverse hu e_pi_u)
            have hs₂_src : s₂ + p - i = u := by rw [hs₂_def]; abel
            have hfl_i_s₂ : G.flagged s₂ p i :=
              ⟨hiH_s₂, by rw [hs₂_src]; exact g.H_subset_A hu p (Seven.Board.edge_mem_H e_ip_u)⟩
            have hs₂_h : G.h s₂ p ≤ 2 := by rw [hs₂_def, g.h_exchange hu e_pi_u]; exact hhui_le2
            have hs₂_m : 2 ≤ G.m s₂ p := by
              have hlow := g.m_image_lower hu e_pi_u; rw [← hs₂_def] at hlow; omega
            have hM_eq : M' s₂ p = (∑ c ∈ (G.H s₂ p).erase i, G.weight₂ (s₂ + p - c) p c) + 2 := by
              have hsum_H : M' s₂ p = ∑ c ∈ G.H s₂ p, w' (s₂ + p - c) p c := by
                dsimp only [M']; unfold Seven.Board.H; rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro c hc; simp [G, Seven.Board.edge, hc, hpT]
              rw [hsum_H, ← Finset.add_sum_erase _ _ hiH_s₂, add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro c hc
                obtain ⟨hci, _⟩ := Finset.mem_erase.mp hc
                have hne_u : s₂ + p - c ≠ u := by
                  intro h; apply hci
                  have h1 : (s₂ + p - c) - u = 0 := sub_eq_zero.mpr h
                  have h2 : i - c = 0 := by rw [hs₂_def] at h1; convert h1 using 1; abel
                  exact (sub_eq_zero.mp h2).symm
                dsimp only [w']
                split_ifs with hmem hy'
                · rw [hy', hw0_all]; unfold Seven.Board.ticket; simp [hpi]
                · exact (hne_u ((Finset.mem_insert.mp hmem).resolve_left hy' |> Finset.mem_singleton.mp)).elim
                · rfl
              · simp [w', hs₂_src, hu_ne_y, Seven.Board.ticket]
            apply balance₂_of_one_middle_mod g hs₂ hpT (M' s₂)
            · intro a ha hap
              dsimp only [M']; unfold Seven.Board.M₂a
              apply Finset.sum_le_sum; intro b hb
              split_ifs with hed'
              · dsimp only [w']
                split_ifs with hmem hy'
                · unfold Seven.Board.ticket; split_ifs with hai' hbx'
                  · subst a; subst b
                    have h1 : s₂ = (s₂ + i - x) + x - i := by abel
                    exact (hs₂_ne_s (by rw [h1, hy', hs_def])).elim
                  · omega
                  · omega
                · unfold Seven.Board.ticket; simp [hap]
                · exact le_rfl
              · exact le_rfl
            · rw [hM_eq]
              have hse := hsum_erase_le hs₂ hpT hiH_s₂; omega
            · rw [hM_eq]
              have hse := hsum_erase_le hs₂ hpT hiH_s₂
              have hh_pos : 1 ≤ G.h s₂ p := Finset.card_pos.mpr ⟨i, hiH_s₂⟩
              omega
            · intro _ _ hm1; omega
            · intro hnd _
              rw [hM_eq]
              by_cases hm2 : G.m s₂ p = 2
              · rw [base_sum_erase_eq_zero_of_mate_flag g hs₂ hpT hnd hm2 hiH_s₂ hfl_i_s₂ hsp_pi]; omega
              · have hse := hsum_erase_le hs₂ hpT hiH_s₂; omega
      }⟩
    · -- **2e(ii)-B: `p` is missing at `u`! Delete the ordinary unit at `u`, show `G.M₂ u = 0, G.r u = 1`!**
      have hp_miss : p ∈ G.missing u := Seven.Board.mem_missing.mpr ⟨hpT, hp_def⟩
      have hpB_u : p ∈ G.B u i := Seven.Board.mem_B.mpr ⟨hfl_p.2, fun h =>
        hp_def ⟨i, hpT, hi, (Seven.Board.mem_H.mp h).2⟩⟩
      have hmu_pos : 0 < G.m u i := Finset.card_pos.mpr ⟨p, hpB_u⟩
      have hru_pos : 1 ≤ G.r u := by have := g.m_le_r hu hi; omega
      have ⟨hmu_eq, hhui_pos⟩ : G.m u i = G.r u ∧ 1 ≤ G.h u i := by
        rcases hreq_u with hr0 | ⟨d', hd', hmd', hhd'⟩
        · omega
        · have hdi : d' = i := g.distinguished_unique hu hd' hd_u
          subst d'; exact ⟨hmd', hhd'⟩
      have hcardA := g.card_A hu i
      have hAui_card : (G.A u i).card ≤ 2 := by
        have := Finset.card_le_card hAui_sub; rw [Finset.card_pair hpz.symm] at this; exact this
      have hhui1 : G.h u i = 1 := by omega
      have hmui1 : G.m u i = 1 := by omega
      have hru1 : G.r u = 1 := by omega
      have hBui : G.B u i = {p} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; subst w; exact hpB_u
        · rw [Finset.card_singleton]; exact hmui1.le
      have hHui : G.H u i = {z} := by
        have hzH_u : z ∈ G.H u i := by
          by_contra hnh
          have hzB_u : z ∈ G.B u i := Seven.Board.mem_B.mpr ⟨hd_u.2, hnh⟩
          rw [hBui, Finset.mem_singleton] at hzB_u; exact hpz hzB_u.symm
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw; subst w; exact hzH_u
        · rw [Finset.card_singleton]; exact hhui1.le
      have hzi_u : G.edge u z i := ⟨hz, hi, (Seven.Board.mem_H.mp (by rw [hHui]; simp)).2⟩
      -- Prove `G.M₂ u = 0`!
      have hMu0 : G.M₂ u = 0 := by
        unfold Seven.Board.M₂
        apply Finset.sum_eq_zero; intro a ha
        by_cases hai' : a = i
        · subst a
          rw [Seven.Board.M₂a_eq_sum_H hi, hHui, Finset.sum_singleton]
          by_contra hne
          have hzH : z ∈ G.H u i := by rw [hHui]; simp
          cases Seven.Board.arrival_classify g hu hi hzH (Nat.pos_of_ne_zero hne) with
          | ord _ _ _ _ hz' =>
            obtain ⟨_, hfl⟩ := hz' hzi_u
            exact hnel (Seven.Board.flagged_eligible g hu hfl)
          | addit _ hh => omega
          | distHalf _ _ _ _ hz' =>
            obtain ⟨_, hfl⟩ := hz' hzi_u
            exact hnel (Seven.Board.flagged_eligible g hu hfl)
          | descHigh _ hm2 => omega
          | recHigh _ _ hm2 => omega
          | sep _ hm2 => omega
          | chainArr _ _ _ _ _ hno_zi => exact hno_zi hzi_u
          | firstH _ hc => rcases hc with h | ⟨h, _⟩ <;> omega
          | nonrecH _ _ hm2 => omega
          | highH _ _ hm2 => omega
          | turnDiv _ _ hm2 => omega
        · have hmua0 : G.m u a = 0 := by
            by_contra h0
            obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
            have hkm : k ∈ G.missing u := g.B_subset_missing hu ha hk
            rw [← g.B_eq_missing hu hi hmu_eq] at hkm
            exact Finset.disjoint_left.mp (g.B_disjoint hu hi ha (fun h => hai' h.symm)) hkm hk
          have := (g.receipt hu ha).le_m; omega
      -- Build the 2-source `LocalMod` (`src = {y, u}`, `w u = 0`)!
      refine ⟨{
        src := {y, u}
        w := fun t a b => if t = y then Seven.Board.ticket i x a b else 0
        src_sub_W := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        src_disp := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact ⟨0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0)), by abel⟩
          · exact ⟨x - p, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(p, x), Finset.mem_product.mpr ⟨hpT, hxT⟩, rfl⟩)), hu_eq_y⟩
        w_zero_of_not_edge := by
          intro t ht a b hn
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [if_pos rfl]; unfold Seven.Board.ticket; split_ifs with h1 h2
            · subst a; subst b; exact (hn hij).elim
            · rfl
            · rfl
          · rw [if_neg hu_ne_y]
        w_le_two := by
          intro t _ a b; split_ifs
          · unfold Seven.Board.ticket; split_ifs <;> omega
          · omega
        img_disp := by
          intro t ht a ha b hb hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · rw [if_pos rfl, hw0_all] at hne
            have hpos : 0 < Seven.Board.ticket i x a b := Nat.pos_of_ne_zero hne
            obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
            subst a; subst b
            exact ⟨x - i, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨hi, hxT⟩, rfl⟩)),
              sub_ne_zero.mpr hix.symm, hs_eq_y⟩
          · rw [if_neg hu_ne_y, hwu_eq] at hne
            have hpos : 0 < Seven.Board.ticket i p a b := by omega
            obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
            subst a; subst b
            exact ⟨x - i, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨hi, hxT⟩, rfl⟩)),
              sub_ne_zero.mpr hix.symm, by rw [hu_def, hs_def]; abel⟩
        y_surplus := by
          have hmem : y ∈ ({y, u} : Finset E) := by simp
          simp only [G, if_pos hmem, if_pos rfl, ↓reduceIte, manyTicket_sum T hi hxT]
          change G.M₂ y + 3 ≤ 2 * G.r y + 1; omega
        other_src_ok := by
          intro t ht hty
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          have htu : t = u := ht.resolve_left hty
          subst t
          change G.M₂ u + 2 ≤ 2 * G.r u + ∑ a ∈ T, ∑ b ∈ T,
            (if u = y then Seven.Board.ticket i x a b else 0)
          simp only [if_neg hu_ne_y, Finset.sum_const_zero]
          omega
        img_ok := by
          intro s' hs' ⟨t, ht, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩
          have hs'_eq : s' = s := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with hty | htu
            · rw [hty] at hne hsrc
              rw [if_pos rfl, hw0_all] at hne
              have hpos : 0 < Seven.Board.ticket i x a₁ b₁ := Nat.pos_of_ne_zero hne
              obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
              subst a₁; subst b₁
              have h1 : s' = (s' + i - x) + x - i := by abel
              rw [h1, hsrc, hs_def]
            · rw [htu] at hne hsrc
              rw [if_neg hu_ne_y, hwu_eq] at hne
              have hpos : 0 < Seven.Board.ticket i p a₁ b₁ := by omega
              obtain ⟨ha_eq, hb_eq, _⟩ := Seven.Board.ticket_eq_one_of_pos hpos
              subst a₁; subst b₁
              have h2 : s' = (s' + i - p) + p - i := by abel
              rw [h2, hsrc, hu_def]; abel
          subst s'
          refine ⟨by simp [hs_ne_y, hs_ne_u], ?_⟩
          let w' : E → E → E → ℕ := fun t a b =>
            if t ∈ ({y, u} : Finset E) then
              (if t = y then Seven.Board.ticket i x a b else 0)
            else G.weight₂ t a b
          have hle_sum : (∑ a ∈ T, ∑ b ∈ T, if G.edge s b a then w' (s + a - b) a b else 0) ≤ G.M₂ s := by
            unfold Seven.Board.M₂ Seven.Board.M₂a
            apply Finset.sum_le_sum; intro a ha
            by_cases hai' : a = i
            · subst a
              have hsum_new : (∑ b ∈ T, if G.edge s b i then w' (s + i - b) i b else 0) =
                  ∑ b ∈ G.H s i, w' (s + i - b) i b := by
                unfold Seven.Board.H; rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro b hb; simp [G, Seven.Board.edge, hb, hi]
              have hsum_old : (∑ b ∈ T, if G.edge s b i then G.weight₂ (s + i - b) i b else 0) =
                  ∑ b ∈ G.H s i, G.weight₂ (s + i - b) i b := Seven.Board.M₂a_eq_sum_H (G := G) hi
              rw [hsum_new, hsum_old]
              have hp_er : p ∈ (G.H s i).erase x := Finset.mem_erase.mpr ⟨hpx, hpH_s⟩
              rw [← Finset.add_sum_erase _ _ hxH_s, ← Finset.add_sum_erase _ _ hp_er,
                  ← Finset.add_sum_erase (G.H s i) _ hxH_s, ← Finset.add_sum_erase _ _ hp_er]
              have hwx_new : w' (s + i - x) i x = 1 := by
                have heq : s + i - x = y := by dsimp [s]; abel
                simp [w', heq, Seven.Board.ticket]
              have hwp_new : w' (s + i - p) i p = 0 := by
                have heq : s + i - p = u := rfl
                simp [w', heq, hu_ne_y]
              have hrest : ∑ b ∈ ((G.H s i).erase x).erase p, w' (s + i - b) i b =
                  ∑ b ∈ ((G.H s i).erase x).erase p, G.weight₂ (s + i - b) i b := by
                apply Finset.sum_congr rfl; intro b hb
                have h1 := Finset.mem_erase.mp hb
                have h2 := Finset.mem_erase.mp h1.2
                have hne_y : s + i - b ≠ y := by
                  intro h; apply h2.1
                  have : x - b = 0 := by
                    have := congrArg (fun v => v - y) h; dsimp [s] at this; abel_nf at this ⊢; exact this
                  exact (sub_eq_zero.mp this).symm
                have hne_u : s + i - b ≠ u := by
                  intro h; apply h1.1
                  have h' : -b = -p := by
                    have := congrArg (fun v => v - s - i) h; dsimp [u] at this; abel_nf at this ⊢; exact this
                  exact neg_inj.mp h'
                simp [w', hne_y, hne_u]
              rw [hwx_new, hwp_new, hrest]
              have hwp_old : G.weight₂ (s + i - p) i p = 2 := hwp2
              omega
            · apply Finset.sum_le_sum; intro b hb
              split_ifs with hed'
              · dsimp [w']
                split_ifs with hmem hy'
                · unfold Seven.Board.ticket; simp [hai']
                · omega
                · exact le_rfl
              · exact le_rfl
          have hbal := g.balance₂ hs
          change (∑ a ∈ T, ∑ b ∈ T, if G.edge s b a then w' (s + a - b) a b else 0) + 2 ≤
            2 * G.r s + G.P₂ s
          omega
      }⟩

private theorem finite_strict_one [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T : Finset E}
    (hT : (T : Set E) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set E))
    (hsize : T.card = 5 ∨ T.card = 7)
    (hExt : (T : Set E) ⊆ K.extremePoints ℝ)
    {z x i : E} (hz : z ∈ T) (hfree : ∀ a ∈ T, ¬ IsShortPair K z a)
    (hxT : x ∈ T) (hxz : x ≠ z) (hi : i ∈ T) (hix : i ≠ x)
    (hnel : ¬ Steps.IsEligible K i z)
    {f : E →L[ℝ] ℝ} {Ω B : Set E}
    (hΩ_sub : Ω ⊆ interior K)
    (hpatch_zi : ∀ t ∈ Ω, Steps.hasArrow (interior K) t z i)
    (hpatch_acyc : ∀ t ∈ Ω, ∀ a ∈ T, ∀ b ∈ T, Steps.hasArrow (interior K) t a b → f a < f b)
    (hpatch_hz0 : ∀ t ∈ Ω, ∀ a ∈ T, ¬ Steps.hasArrow (interior K) t a z)
    (hpatch_sink : ∀ t ∈ Ω, ∀ b ∈ T, ¬ Steps.hasArrow (interior K) t x b)
    (hB_sub : B ⊆ Ω)
    (hB_sep : ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ v₁ ∈ dispSet T x i, ∀ v₂ ∈ dispSet T x i,
      y₁ + v₁ = y₂ + v₂ → y₁ = y₂ ∧ v₁ = v₂)
    (hone : ∀ t ∈ Ω, ∀ a ∈ T, a ≠ x → ∃ b ∈ T, Steps.hasArrow (interior K) t a b)
    (Y Y₀ : Finset E) (hY : (Y : Set E) ⊆ interior K) (hY₀_sub : Y₀ ⊆ Y)
    (hY₀_spec : ∀ y ∈ Y₀, y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y) :
    2 * Y.card + Y₀.card ≤ 2 * ∑ y ∈ Y, (Seven.Board.mk K (Y : Set E) T z).r y := by
  let G : Seven.Board E := ⟨K, (Y : Set E), T, z⟩
  have hLe7 : T.card ≤ 7 := by omega
  have g : G.Good := ⟨hK, hY, hT, hNo, hLe7, hz, hfree⟩
  have hmod_ex : ∀ y ∈ Y₀, Nonempty (LocalMod G x i y) := by
    intro y hy0
    have hyY : y ∈ Y := hY₀_sub hy0
    obtain ⟨hyB, hfull_y⟩ := hY₀_spec y hy0
    have hyΩ : y ∈ Ω := hB_sub hyB
    have hmiss_y : G.missing y = {x} := by
      ext a; simp only [Seven.Board.mem_missing, Finset.mem_singleton]
      constructor
      · rintro ⟨haT, hno⟩
        by_contra hax
        obtain ⟨b, hbT, har⟩ := hone y hyΩ a haT hax
        exact hno ⟨b, haT, hbT, har.1, hfull_y a haT b hbT har.2⟩
      · rintro rfl
        refine ⟨hxT, ?_⟩
        rintro ⟨b, hb⟩
        exact hpatch_sink y hyΩ b hb.2.1 ⟨hb.2.2.1, hY hb.2.2.2⟩
    have hzi_int := hpatch_zi y hyΩ
    have hzi_Y : G.edge y z i := ⟨hz, hi, hzi_int.1, hfull_y z hz i hi hzi_int.2⟩
    have hhz0 : G.h y z = 0 := by
      unfold Seven.Board.h
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨haT, har⟩ := Seven.Board.mem_H.mp ha
      exact hpatch_hz0 y hyΩ a haT ⟨har.1, hY har.2⟩
    have hacyc : ∀ a ∈ T, ∀ b ∈ T, G.edge y a b → f a < f b := fun a ha b hb hed =>
      hpatch_acyc y hyΩ a ha b hb ⟨hed.2.2.1, hY hed.2.2.2⟩
    exact exists_localMod hK hT hNo hsize hExt hz hfree hxT hxz hi hix hnel hY hyY
      hmiss_y hzi_Y hhz0 hacyc
  let mod : (y : E) → y ∈ Y₀ → LocalMod G x i y := fun y hy => Classical.choice (hmod_ex y hy)
  have hsrc_uniq : ∀ y₁ (h₁ : y₁ ∈ Y₀) y₂ (h₂ : y₂ ∈ Y₀) t,
      t ∈ (mod y₁ h₁).src → t ∈ (mod y₂ h₂).src → y₁ = y₂ := by
    intro y₁ h₁ y₂ h₂ t ht₁ ht₂
    obtain ⟨v₁, hv₁, heq₁⟩ := (mod y₁ h₁).src_disp t ht₁
    obtain ⟨v₂, hv₂, heq₂⟩ := (mod y₂ h₂).src_disp t ht₂
    have hy₁B : y₁ ∈ B := (hY₀_spec y₁ h₁).1
    have hy₂B : y₂ ∈ B := (hY₀_spec y₂ h₂).1
    exact (hB_sep y₁ hy₁B y₂ hy₂B v₁ hv₁ v₂ hv₂ (heq₁.symm.trans heq₂)).1
  let W' : E → E → E → ℕ := fun t a b =>
    if h : ∃ y, ∃ hy : y ∈ Y₀, t ∈ (mod y hy).src then
      (mod h.choose h.choose_spec.choose).w t a b
    else G.weight₂ t a b
  have hW'_src : ∀ y (hy : y ∈ Y₀) t (ht : t ∈ (mod y hy).src) a b,
      W' t a b = (mod y hy).w t a b := by
    intro y hy t ht a b
    have hex : ∃ y', ∃ hy' : y' ∈ Y₀, t ∈ (mod y' hy').src := ⟨y, hy, ht⟩
    dsimp [W']; rw [dif_pos hex]
    have heq : hex.choose = y := hsrc_uniq _ hex.choose_spec.choose y hy t hex.choose_spec.choose_spec ht
    subst heq; rfl
  have hW'_zero : ∀ t ∈ Y, ∀ a b, ¬ G.edge t a b → W' t a b = 0 := by
    intro t ht a b hn
    dsimp [W']
    split_ifs with h
    · exact (mod h.choose h.choose_spec.choose).w_zero_of_not_edge t h.choose_spec.choose_spec a b hn
    · exact g.weight₂_zero ht hn
  let P' : E → ℕ := fun t => ∑ a ∈ T, ∑ b ∈ T, W' t a b
  let M' : E → ℕ := fun s => ∑ a ∈ T, ∑ b ∈ T, if G.edge s b a then W' (s + a - b) a b else 0
  have hcons : ∑ t ∈ Y, P' t = ∑ s ∈ Y, M' s := by
    dsimp [P', M']
    rw [Finset.sum_comm, Finset.sum_comm (s := Y) (t := T)]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm, Finset.sum_comm (s := Y) (t := T)]
    apply Finset.sum_congr rfl; intro b _
    have he : (∑ t ∈ Y, W' t a b) = ∑ t ∈ Y.filter (fun t => G.edge t a b), W' t a b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t ht
      by_cases h : G.edge t a b
      · simp [h]
      · simp [h, hW'_zero t ht a b h]
    rw [he, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t + b - a) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htY, hed⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Seven.Board.edge_target hed, Seven.Board.edge_reverse htY hed⟩
    · intro t₁ _ t₂ _ h; exact add_right_cancel (sub_left_injective h)
    · intro s hs
      obtain ⟨hsY, hed⟩ := Finset.mem_filter.mp hs
      exact ⟨s + a - b, Finset.mem_filter.mpr ⟨Seven.Board.edge_target hed, Seven.Board.edge_reverse hsY hed⟩, by abel⟩
    · intro t _; abel
  have himg_disj : ∀ s ∈ Y, ∀ y₁ (h₁ : y₁ ∈ Y₀) (t₁ : E) (_ht₁ : t₁ ∈ (mod y₁ h₁).src),
      ∀ a₁ ∈ T, ∀ b₁ ∈ T, G.edge s b₁ a₁ → s + a₁ - b₁ = t₁ →
      (mod y₁ h₁).w t₁ a₁ b₁ ≠ G.weight₂ t₁ a₁ b₁ →
      s ∉ Y₀ ∧ (∀ y₂ (h₂ : y₂ ∈ Y₀), s ∉ (mod y₂ h₂).src) ∧
      M' s = ∑ a ∈ T, ∑ b ∈ T, if G.edge s b a then
        (if s + a - b ∈ (mod y₁ h₁).src then (mod y₁ h₁).w (s + a - b) a b else G.weight₂ (s + a - b) a b)
      else 0 := by
    intro s hs y₁ h₁ t₁ ht₁ a₁ ha₁ b₁ hb₁ hed hsrc hne
    have hs_eq1 : t₁ + b₁ - a₁ = s := by rw [← hsrc]; abel
    obtain ⟨v₁, hv₁, hv₁0, hs_disp1⟩ := (mod y₁ h₁).img_disp t₁ ht₁ a₁ ha₁ b₁ hb₁ hne
    rw [hs_eq1] at hs_disp1
    have hy₁B : y₁ ∈ B := (hY₀_spec y₁ h₁).1
    have hs_not_Y₀ : s ∉ Y₀ := by
      intro hs0
      have hsB : s ∈ B := (hY₀_spec s hs0).1
      have h0mem : (0 : E) ∈ dispSet T x i :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
      have heq := (hB_sep s hsB y₁ hy₁B 0 h0mem v₁ hv₁ (by rw [add_zero, hs_disp1])).2
      exact hv₁0 heq.symm
    have hs_not_src : ∀ y₂ (h₂ : y₂ ∈ Y₀), s ∉ (mod y₂ h₂).src := by
      intro y₂ h₂ hs2
      obtain ⟨v₂, hv₂, hs_disp2⟩ := (mod y₂ h₂).src_disp s hs2
      have hy₂B : y₂ ∈ B := (hY₀_spec y₂ h₂).1
      have hy_eq := (hB_sep y₁ hy₁B y₂ hy₂B v₁ hv₁ v₂ hv₂ (hs_disp1.symm.trans hs_disp2)).1
      subst hy_eq
      exact ((mod y₁ h₁).img_ok s hs ⟨t₁, ht₁, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩).1 hs2
    refine ⟨hs_not_Y₀, hs_not_src, ?_⟩
    dsimp [M']
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    split_ifs with hed' hmem1
    · exact hW'_src y₁ h₁ (s + a - b) hmem1 a b
    · dsimp [W']
      split_ifs with hex
      · set y₂ := hex.choose
        have h₂ : y₂ ∈ Y₀ := hex.choose_spec.choose
        have ht₂ : s + a - b ∈ (mod y₂ h₂).src := hex.choose_spec.choose_spec
        by_cases hne2 : (mod y₂ h₂).w (s + a - b) a b = G.weight₂ (s + a - b) a b
        · exact hne2
        · obtain ⟨v₂, hv₂, _, hs_disp2⟩ := (mod y₂ h₂).img_disp (s + a - b) ht₂ a ha b hb hne2
          have hs_eq2 : (s + a - b) + b - a = s := by abel
          rw [hs_eq2] at hs_disp2
          have hy₂B : y₂ ∈ B := (hY₀_spec y₂ h₂).1
          have hy_eq := (hB_sep y₁ hy₁B y₂ hy₂B v₁ hv₁ v₂ hv₂ (hs_disp1.symm.trans hs_disp2)).1
          subst hy_eq
          exact (hmem1 ht₂).elim
      · rfl
    · rfl
  -- Verify pointwise balance + surplus on every `s ∈ Y`!
  have hpoint : ∀ s ∈ Y, M' s + 2 + (if s ∈ Y₀ then 1 else 0) ≤ 2 * G.r s + P' s := by
    intro s hs
    by_cases himg : ∃ y₁, ∃ h₁ : y₁ ∈ Y₀, ∃ t₁ ∈ (mod y₁ h₁).src,
        ∃ a₁ ∈ T, ∃ b₁ ∈ T, G.edge s b₁ a₁ ∧ s + a₁ - b₁ = t₁ ∧
        (mod y₁ h₁).w t₁ a₁ b₁ ≠ G.weight₂ t₁ a₁ b₁
    · obtain ⟨y₁, h₁, t₁, ht₁, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩ := himg
      obtain ⟨hs_not_Y₀, hs_not_src, hM_eq⟩ := himg_disj s hs y₁ h₁ t₁ ht₁ a₁ ha₁ b₁ hb₁ hed hsrc hne
      rw [if_neg hs_not_Y₀, add_zero, hM_eq]
      have hP_eq : P' s = G.P₂ s := by
        dsimp [P']; unfold Seven.Board.P₂
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        dsimp [W']
        rw [dif_neg (by rintro ⟨y₂, h₂, hs2⟩; exact hs_not_src y₂ h₂ hs2)]
      rw [hP_eq]
      exact ((mod y₁ h₁).img_ok s hs ⟨t₁, ht₁, a₁, ha₁, b₁, hb₁, hed, hsrc, hne⟩).2
    · -- No modified incoming edge enters `s`, so `M' s = G.M₂ s`!
      have hM_eq : M' s = G.M₂ s := by
        dsimp [M']; unfold Seven.Board.M₂ Seven.Board.M₂a
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        split_ifs with hed
        · dsimp [W']
          split_ifs with hex
          · by_contra hne
            exact himg ⟨hex.choose, hex.choose_spec.choose, s + a - b, hex.choose_spec.choose_spec,
              a, ha, b, hb, hed, rfl, hne⟩
          · rfl
        · rfl
      rw [hM_eq]
      by_cases hs0 : s ∈ Y₀
      · rw [if_pos hs0]
        have hP_eq : P' s = ∑ a ∈ T, ∑ b ∈ T,
            if s ∈ (mod s hs0).src then (mod s hs0).w s a b else G.weight₂ s a b := by
          dsimp [P']
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          by_cases hmem : s ∈ (mod s hs0).src
          · rw [if_pos hmem]; exact hW'_src s hs0 s hmem a b
          · rw [if_neg hmem]
            dsimp [W']
            rw [dif_neg]
            rintro ⟨y₂, h₂, hs2⟩
            obtain ⟨v₂, hv₂, hs_disp2⟩ := (mod y₂ h₂).src_disp s hs2
            have hsB : s ∈ B := (hY₀_spec s hs0).1
            have hy₂B : y₂ ∈ B := (hY₀_spec y₂ h₂).1
            have h0mem : (0 : E) ∈ dispSet T x i :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
            have hy_eq := (hB_sep s hsB y₂ hy₂B 0 h0mem v₂ hv₂ (by rw [add_zero]; exact hs_disp2)).1
            subst hy_eq
            exact hmem hs2
        rw [hP_eq]
        exact (mod s hs0).y_surplus
      · rw [if_neg hs0, add_zero]
        by_cases hsrc : ∃ y₁, ∃ h₁ : y₁ ∈ Y₀, s ∈ (mod y₁ h₁).src
        · obtain ⟨y₁, h₁, hs1⟩ := hsrc
          have hP_eq : P' s = ∑ a ∈ T, ∑ b ∈ T, (mod y₁ h₁).w s a b := by
            dsimp [P']
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            exact hW'_src y₁ h₁ s hs1 a b
          rw [hP_eq]
          have hsy : s ≠ y₁ := fun h => hs0 (h ▸ h₁)
          exact (mod y₁ h₁).other_src_ok s hs1 hsy
        · have hP_eq : P' s = G.P₂ s := by
            dsimp [P']; unfold Seven.Board.P₂
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            dsimp [W']; rw [dif_neg hsrc]
          rw [hP_eq]
          exact g.balance₂ hs
  have hsum := Finset.sum_le_sum hpoint
  have hY0_sum : (∑ s ∈ Y, if s ∈ Y₀ then (1 : ℕ) else 0) = Y₀.card := by
    rw [← Finset.sum_filter]
    have heq : Y.filter (fun s => s ∈ Y₀) = Y₀ := by
      ext s; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hY₀_sub h
    rw [heq]; simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcons, hY0_sum] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  change 2 * Y.card + Y₀.card ≤ 2 * ∑ y ∈ Y, G.r y
  omega

end One

/-! ### Part 3: Measure pass from finite strict surplus to `pairOverlapSum < (n-1)/2` -/

section MeasurePassStrict

private noncomputable def sShiftBox {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Point d) (n : ℕ) : Finset (Point d) :=
  (Finset.univ : Finset (ι → Fin (n + 1))).image
    (fun f => ∑ i, (f i).val • v i)

private theorem sShiftBox_nonempty {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Point d) (n : ℕ) : (sShiftBox v n).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩⟩

private theorem sShiftBox_card {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Point d) (n : ℕ) :
    (sShiftBox v n).card ≤ (n + 1) ^ Fintype.card ι := by
  unfold sShiftBox
  exact Finset.card_image_le.trans (by simp)

private theorem sShiftBox_mono {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Point d) (n : ℕ) : sShiftBox v n ⊆ sShiftBox v (n + 1) := by
  intro x hx
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨fun i => (f i).castSucc, Finset.mem_univ _, by simp⟩

private theorem sShiftBox_step {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Point d) (n : ℕ) (i : ι) (x : Point d) (hx : x ∈ sShiftBox v n) :
    x + v i ∈ sShiftBox v (n + 1) := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  let g : ι → Fin (n + 1 + 1) := fun j =>
    ⟨(f j).val + if j = i then 1 else 0, by have h := (f j).isLt; split <;> omega⟩
  refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
  dsimp [g]; simp only [add_smul, Finset.sum_add_distrib]; simp

private theorem sPoly_growth (f : ℕ → ℕ) (k : ℕ)
    (hp : ∀ n, 0 < f n) (hb : ∀ n, f n ≤ (n + 1) ^ k)
    (C : ℝ) (hC : 1 < C) :
    ∃ n, (f (n + 1) : ℝ) ≤ C * (f n : ℝ) := by
  by_contra hn
  push_neg at hn
  have hC0 : 0 < C := by linarith
  have hpow : ∀ n : ℕ, C ^ n ≤ (f n : ℝ) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact_mod_cast hp 0
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hC0.le).trans (hn n).le
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / C ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k hC
  obtain ⟨n, hn0, hn'⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds (inv_pos.mpr hC0)))).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 := hpow m
  have h2 : (f m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hb m
  have h3 : ((m + 1 : ℕ) : ℝ) ^ k < C ^ m := by
    change ((m + 1 : ℕ) : ℝ) ^ k / C ^ (m + 1) < C⁻¹ at hn'
    rw [div_lt_iff₀ (pow_pos hC0 _), pow_succ'] at hn'
    simpa [← mul_assoc, hC0.ne'] using hn'
  linarith

private theorem sFinite_shift_sets {d : ℕ} (T : Finset (Point d)) (C : ℝ) (hC : 1 < C) :
    ∃ F G : Finset (Point d), F.Nonempty ∧ F ⊆ G ∧
      (∀ x ∈ F, ∀ a ∈ T, ∀ b ∈ T, x + b - a ∈ G) ∧
      (G.card : ℝ) ≤ C * (F.card : ℝ) := by
  let I := ↥T × ↥T
  let v : I → Point d := fun p => p.2.val - p.1.val
  obtain ⟨n, hn⟩ := sPoly_growth
    (fun n => (sShiftBox v n).card) (Fintype.card I)
    (fun n => Finset.card_pos.mpr (sShiftBox_nonempty v n))
    (sShiftBox_card v) C hC
  refine ⟨sShiftBox v n, sShiftBox v (n + 1), sShiftBox_nonempty v n,
    sShiftBox_mono v n, ?_, hn⟩
  intro x hx a ha b hb
  have h := sShiftBox_step v n (⟨a, ha⟩, ⟨b, hb⟩) x hx
  change x + (b - a) ∈ sShiftBox v (n + 1) at h
  rwa [← add_sub_assoc] at h

private theorem sIntegral_shift_meas {d : ℕ} {A : Set (Point d)}
    (hm : MeasurableSet A) (hf : volume A < ⊤) (x : Point d) :
    Integrable (fun t => if t + x ∈ A then (1 : ℝ) else 0) volume ∧
      (∫ t, if t + x ∈ A then (1 : ℝ) else 0) = (volume A).toReal := by
  let U := (fun t => t + x) ⁻¹' A
  have hmU : MeasurableSet U :=
    hm.preimage (continuous_id.add continuous_const).measurable
  have hv : volume U = volume A :=
    (measurePreserving_add_right volume x).measure_preimage hm.nullMeasurableSet
  have hfU : volume U < ⊤ := by rw [hv]; exact hf
  have he : (fun t => if t + x ∈ A then (1 : ℝ) else 0) = U.indicator (fun _ => (1 : ℝ)) := by
    ext t; simp [Set.indicator, U]
  rw [he]
  exact ⟨(integrable_indicator_iff hmU).mpr (integrableOn_const hfU.ne),
    by rw [MeasureTheory.integral_indicator hmU, setIntegral_const]; simp [Measure.real, hv]⟩

private theorem sTranslate_compact {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    (i : Point d) : IsCompact (K + {i}) := by
  have he : K + {i} = (fun x => x + i) '' K := by
    ext y; constructor
    · rintro ⟨x, hx, z, hz, rfl⟩; have : z = i := hz; subst this; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, i, rfl, rfl⟩
  rw [he]
  exact hK.isCompact.image (continuous_id.add continuous_const)

private theorem sFinite_count_lower {d : ℕ} (F G T X : Finset (Point d)) (K : Set (Point d))
    (t : Point d) (hFG : F ⊆ G)
    (hshift : ∀ x ∈ F, ∀ a ∈ T, ∀ b ∈ T, x + b - a ∈ G)
    (hX : ∀ x ∈ G, t + x ∈ K → x ∈ X)
    {i j : Point d} (hi : i ∈ T) (hj : j ∈ T) :
    (∑ x ∈ F, if t + (x + i) ∈ ((K + {i}) ∩ (K + {j})) then (1 : ℝ) else 0) ≤
      (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ) := by
  let A := F.filter fun x => t + (x + i) ∈ ((K + {i}) ∩ (K + {j}))
  have hs : A.image (· + i) ⊆ (X.image (· + i)) ∩ (X.image (· + j)) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hxF, hxi, hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, hu, i', hi', hui⟩ := Set.mem_add.mp hxi
    obtain ⟨v, hv, j', hj', hvj⟩ := Set.mem_add.mp hxj
    have hi'' : i' = i := hi'; have hj'' : j' = j := hj'; subst i'; subst j'
    have he1 : t + x = u := add_right_cancel (b := i) (by rw [hui, add_assoc])
    have he2 : t + (x + i - j) = v := by
      calc t + (x + i - j) = t + (x + i) - j := by abel
      _ = v := by rw [← hvj, add_sub_cancel_right]
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hX x (hFG hxF) (he1.symm ▸ hu), rfl⟩,
        Finset.mem_image.mpr ⟨x + i - j, hX _ (hshift x hxF j hj i hi) (he2.symm ▸ hv),
          sub_add_cancel _ _⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (add_left_injective i)] at hc
  rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

private theorem sAe_avoid_frontier {d : ℕ} {K : Set (Point d)} (hK : IsConvexBody K)
    (G : Finset (Point d)) :
    ∀ᵐ t ∂volume, ∀ x ∈ G, t + x ∈ K → t + x ∈ interior K := by
  have h : ∀ᵐ t ∂volume, ∀ x : ↥G, t + x.val ∉ frontier K := by
    rw [ae_all_iff]; intro x; rw [ae_iff]
    have hm : MeasurableSet (frontier K) := isClosed_frontier.measurableSet
    have hv := (measurePreserving_add_right volume x.val).measure_preimage hm.nullMeasurableSet
    simpa only [not_not, Set.preimage, hK.volume_frontier_zero] using hv
  filter_upwards [h] with t ht
  intro x hx hKx
  have hn := ht ⟨x, hx⟩
  rw [hK.frontier_eq_sdiff] at hn
  by_contra hni; exact hn ⟨hKx, hni⟩

private theorem nat_surplus_comb (S Yc Y0c nB Tc sumR : ℕ)
    (h1 : S + sumR = Tc * Yc) (h2 : 2 * Yc + Y0c ≤ 2 * sumR) (h3 : nB ≤ Y0c) :
    2 * S + 2 * Yc + nB ≤ 2 * (Tc * Yc) := by omega

private theorem real_of_nat_surplus (S X nB T : ℕ)
    (h : 2 * S + 2 * X + nB ≤ 2 * (T * X)) :
    (1 / 2 : ℝ) * (S : ℝ) + (1 / 4 : ℝ) * (nB : ℝ) ≤ (((T : ℝ) - 1) / 2) * (X : ℝ) := by
  have hr : (2 : ℝ) * (S : ℝ) + 2 * (X : ℝ) + (nB : ℝ) ≤ 2 * ((T : ℝ) * (X : ℝ)) := by
    exact_mod_cast h
  linarith

private theorem finite_pair_surplus_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {T : Finset E} (hT : (T : Set E) ⊆ frontier K) (hNo : NoLitTriple K (T : Set E))
    (hLe7 : T.card ≤ 7) {z : E} (hz : z ∈ T) (hfree : ∀ a ∈ T, ¬ IsShortPair K z a)
    {Y : Finset E} (hY : (Y : Set E) ⊆ interior K) {nB : ℕ}
    (hsurp : 2 * Y.card + nB ≤ 2 * ∑ y ∈ Y, (Seven.Board.mk K (Y : Set E) T z).r y) :
    (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i,
        (((Y.image (· + i)) ∩ (Y.image (· + j))).card : ℝ)) +
      (1 / 4 : ℝ) * (nB : ℝ) ≤
    (((T.card : ℝ) - 1) / 2) * (Y.card : ℝ) := by
  let Bd : Seven.Board E := ⟨K, (Y : Set E), T, z⟩
  have hgood : Bd.Good := ⟨hK, hY, hT, hNo, hLe7, hz, hfree⟩
  have hcount := Seven.finite_count_identity Bd hgood Y rfl
  have hnat : 2 * (∑ i ∈ T, ∑ j ∈ T.erase i, ((Y.image (· + i)) ∩ (Y.image (· + j))).card) +
      2 * Y.card + nB ≤ 2 * (T.card * Y.card) := by
    change (∑ i ∈ T, ∑ j ∈ T.erase i, ((Y.image (· + i)) ∩ (Y.image (· + j))).card) +
      (∑ y ∈ Y, Bd.r y) = T.card * Y.card at hcount
    change 2 * Y.card + nB ≤ 2 * ∑ y ∈ Y, Bd.r y at hsurp
    omega
  have hr := real_of_nat_surplus
    (∑ i ∈ T, ∑ j ∈ T.erase i, ((Y.image (· + i)) ∩ (Y.image (· + j))).card)
    Y.card nB T.card hnat
  simpa only [Nat.cast_sum] using hr

private theorem strict_of_finite_surplus {d : ℕ}
    {K : Set (Point d)} (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hLe7 : T.card ≤ 7) (hGe5 : 5 ≤ T.card)
    {z : Point d} (hz : z ∈ T) (hfree : ∀ a ∈ T, ¬ IsShortPair K z a)
    {B : Set (Point d)} (hB : IsOpen B) (hBne : B.Nonempty) (hBsub : B ⊆ interior K)
    (hfin : ∀ Y : Finset (Point d), (Y : Set (Point d)) ⊆ interior K →
      let G : Seven.Board (Point d) := ⟨K, (Y : Set (Point d)), T, z⟩
      let Y₀ := Y.filter fun y => y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y
      2 * Y.card + Y₀.card ≤ 2 * ∑ y ∈ Y, G.r y) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  classical
  have hfB : volume B < ⊤ :=
    lt_of_le_of_lt (measure_mono (hBsub.trans interior_subset)) hK.volume_lt_top
  have hpB : 0 < volume B := hB.measure_pos volume hBne
  have hBpos : 0 < (volume B).toReal := ENNReal.toReal_pos hpB.ne' hfB.ne
  have hvK : 0 < (volume K).toReal := hK.volume_toReal_pos
  let M : ℝ := ((T.card : ℝ) - 1) / 2
  have hMpos : 0 < M := by
    dsimp [M]
    have h5 : (5 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hGe5
    linarith
  let ε : ℝ := (1 / 4 : ℝ) * (volume B).toReal / (volume K).toReal
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  let C : ℝ := 1 + ε / (2 * M)
  have hC : 1 < C := by
    dsimp [C]
    have hpos : 0 < ε / (2 * M) := by positivity
    linarith
  obtain ⟨F, G, hFne, hFG, hshift, hcard⟩ := sFinite_shift_sets T C hC
  let A := fun i j : Point d => (K + {i}) ∩ (K + {j})
  let f := fun i j x t : Point d => if t + (x + i) ∈ A i j then (1 : ℝ) else 0
  let v := fun i j : Point d => (volume (A i j)).toReal
  have hp (i j : Point d) :
      Integrable (fun t => ∑ x ∈ F, f i j x t) volume ∧
      (∫ t, ∑ x ∈ F, f i j x t) = (F.card : ℝ) * v i j := by
    have hc : IsCompact (A i j) := (sTranslate_compact hK i).inter (sTranslate_compact hK j)
    have h := finite_integrals F (f i j) (fun _ => v i j)
      (fun x _ => by dsimp only [f, v]; convert sIntegral_shift_meas hc.measurableSet hc.measure_lt_top (x + i))
    simpa using h
  have hq (i : Point d) :
      Integrable (fun t => ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) volume ∧
      (∫ t, ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) = ∑ j ∈ T.erase i, (F.card : ℝ) * v i j :=
    finite_integrals (T.erase i) (fun j t => ∑ x ∈ F, f i j x t)
      (fun j => (F.card : ℝ) * v i j) (fun j _ => hp i j)
  have hleft := finite_integrals T (fun i t => ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t)
    (fun i => ∑ j ∈ T.erase i, (F.card : ℝ) * v i j) (fun i _ => hq i)
  have hBint := finite_integrals F (fun x t => if t + x ∈ B then (1 : ℝ) else 0)
    (fun _ => (volume B).toReal)
    (fun x _ => sIntegral_shift_meas hB.measurableSet hfB x)
  have hright := finite_integrals G (fun x t => if t + x ∈ K then (1 : ℝ) else 0)
    (fun _ => (volume K).toReal)
    (fun x _ => sIntegral_shift_meas hK.isCompact.measurableSet hK.volume_lt_top x)
  have hpoint : ∀ᵐ t ∂volume,
      (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) +
        (1 / 4 : ℝ) * (∑ x ∈ F, if t + x ∈ B then (1 : ℝ) else 0) ≤
      M * (∑ x ∈ G, if t + x ∈ K then (1 : ℝ) else 0) := by
    filter_upwards [sAe_avoid_frontier hK G] with t ht
    let X := G.filter fun x => t + x ∈ K
    let Y := X.image (fun x => t + x)
    have hY : (Y : Set (Point d)) ⊆ interior K := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxG, hxK⟩ := Finset.mem_filter.mp hx
      exact ht x hxG hxK
    let Bd : Seven.Board (Point d) := ⟨K, (Y : Set (Point d)), T, z⟩
    have hgood : Bd.Good := ⟨hK, hY, hT, hNo, hLe7, hz, hfree⟩
    have hcount := Seven.finite_count_identity Bd hgood Y rfl
    have hsurp : 2 * Y.card + (Y.filter fun y => y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y).card ≤
        2 * ∑ y ∈ Y, Bd.r y := by
      convert hfin Y hY using 2
    have hcardY : Y.card = X.card := Finset.card_image_of_injective _ (add_right_injective t)
    have hpair (i j : Point d) :
        ((Y.image (· + i)) ∩ (Y.image (· + j))).card =
          ((X.image (· + i)) ∩ (X.image (· + j))).card := by
      have he (i : Point d) : Y.image (· + i) = (X.image (· + i)).image (fun x => t + x) := by
        unfold Y; simp only [Finset.image_image, Function.comp_def, add_assoc]
      have hinter : ((X.image (· + i)).image (fun x => t + x)) ∩
          ((X.image (· + j)).image (fun x => t + x)) =
          ((X.image (· + i)) ∩ (X.image (· + j))).image (fun x => t + x) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          have hab : b = a := add_right_injective t hba; subst b; exact ⟨a, ⟨ha, hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [he, he, hinter, Finset.card_image_of_injective _ (add_right_injective t)]
    let nB : ℕ := (F.filter fun x => t + x ∈ B).card
    have hFB_le : nB ≤ (Y.filter fun y => y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y).card := by
      have hsub : (F.filter fun x => t + x ∈ B).image (fun x => t + x) ⊆
          Y.filter fun y => y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxF, hxB⟩ := Finset.mem_filter.mp hx
        have hxK : t + x ∈ K := interior_subset (hBsub hxB)
        have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hFG hxF, hxK⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxX, rfl⟩, hxB, ?_⟩
        intro a ha b hb hint
        have hmemG : x + b - a ∈ G := hshift x hxF a ha b hb
        have heq : t + (x + b - a) = t + x + b - a := by abel
        have hmemX : x + b - a ∈ X :=
          Finset.mem_filter.mpr ⟨hmemG, heq.symm ▸ interior_subset hint⟩
        exact Finset.mem_image.mpr ⟨x + b - a, hmemX, heq⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (add_right_injective t)] at hc
    have hsurp_nB : 2 * Y.card + nB ≤ 2 * ∑ y ∈ Y, Bd.r y := le_trans (by omega) hsurp
    have hY_bound := finite_pair_surplus_bound hK hT hNo hLe7 hz hfree hY hsurp_nB
    have hX_bound :
        (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i,
            (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)) +
          (1 / 4 : ℝ) * (nB : ℝ) ≤
        M * (X.card : ℝ) := by
      have heq_sum :
          (∑ i ∈ T, ∑ j ∈ T.erase i, (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)) =
          ∑ i ∈ T, ∑ j ∈ T.erase i, (((Y.image (· + i)) ∩ (Y.image (· + j))).card : ℝ) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact_mod_cast (hpair i j).symm
      calc
        (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i,
            (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)) + (1 / 4 : ℝ) * (nB : ℝ)
          = (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i,
            (((Y.image (· + i)) ∩ (Y.image (· + j))).card : ℝ)) + (1 / 4 : ℝ) * (nB : ℝ) := by
              rw [heq_sum]
        _ ≤ M * (Y.card : ℝ) := by convert hY_bound
        _ = M * (X.card : ℝ) := by rw [hcardY]
    have hsum :
        (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) ≤
        ∑ i ∈ T, ∑ j ∈ T.erase i, (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ) := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum; intro j hj
      exact sFinite_count_lower F G T X K t hFG hshift
        (fun x hx hk => Finset.mem_filter.mpr ⟨hx, hk⟩) hi (Finset.mem_of_mem_erase hj)
    have hBsum : (∑ x ∈ F, if t + x ∈ B then (1 : ℝ) else 0) = (nB : ℝ) := by
      dsimp [nB]; rw [← Finset.sum_filter]; simp
    have hKsum : (∑ x ∈ G, if t + x ∈ K then (1 : ℝ) else 0) = (X.card : ℝ) := by
      rw [← Finset.sum_filter]; simp [X]
    rw [hBsum, hKsum]
    have hmul : (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ x ∈ F, f i j x t) ≤
        (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i,
            (((X.image (· + i)) ∩ (X.image (· + j))).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    linarith
  have hint := integral_mono_ae
    ((hleft.1.const_mul (1 / 2 : ℝ)).add (hBint.1.const_mul (1 / 4 : ℝ)))
    (hright.1.const_mul M) hpoint
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hleft.1.const_mul (1 / 2 : ℝ)) (hBint.1.const_mul (1 / 4 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hleft.2, hBint.2, hright.2] at hint
  simp only [Finset.sum_const, nsmul_eq_mul] at hint
  simp_rw [← Finset.mul_sum] at hint
  have hsum_w :
      pairOverlapSum K T =
        (1 / 2 : ℝ) * (∑ i ∈ T, ∑ j ∈ T.erase i, v i j) / (volume K).toReal := by
    unfold pairOverlapSum pairOverlap
    simp only [v, A, ← Finset.sum_div, mul_div_assoc]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hFne
  have hdiv : pairOverlapSum K T + ε ≤ M * C := by
    have h1 : (F.card : ℝ) * (pairOverlapSum K T * (volume K).toReal) +
        (1 / 4 : ℝ) * ((F.card : ℝ) * (volume B).toReal) ≤
        M * ((G.card : ℝ) * (volume K).toReal) := by
      rw [hsum_w, div_mul_cancel₀ _ hvK.ne']
      linarith
    have h2 : M * ((G.card : ℝ) * (volume K).toReal) ≤
        M * ((C * (F.card : ℝ)) * (volume K).toReal) := by
      have h3 : (G.card : ℝ) * (volume K).toReal ≤ (C * (F.card : ℝ)) * (volume K).toReal :=
        mul_le_mul_of_nonneg_right hcard hvK.le
      exact mul_le_mul_of_nonneg_left h3 hMpos.le
    have h4 : (F.card : ℝ) * (volume K).toReal * (pairOverlapSum K T + ε) ≤
        (F.card : ℝ) * (volume K).toReal * (M * C) := by
      have hε_eq : (volume K).toReal * ε = (1 / 4 : ℝ) * (volume B).toReal := by
        dsimp [ε]; field_simp
      nlinarith
    exact le_of_mul_le_mul_left h4 (mul_pos hFpos hvK)
  have hMC : M * C = M + ε / 2 := by dsimp [C]; field_simp
  change pairOverlapSum K T < M
  linarith

end MeasurePassStrict

private theorem wide_strict {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Point d)} (hK : IsConvexBody K) {T : Finset (Point d)}
    (hT : (T : Set (Point d)) ⊆ frontier K)
    (hNo : NoLitTriple K (T : Set (Point d)))
    (hOdd : Odd T.card) (hsize : T.card = 5 ∨ T.card = 7)
    (hExt : (T : Set (Point d)) ⊆ K.extremePoints ℝ)
    (hwide : Wide K T)
    (hmany : ¬ AtMostOneShortPair K (T : Set (Point d))) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  have hcard : 5 ≤ T.card := by omega
  have hLe7 : T.card ≤ 7 := by omega
  obtain ⟨z, hz, hfree⟩ := exists_unpaired hK hT hNo T (fun _ h => h) hOdd
  obtain ⟨x, hx, i, hi, hix, hzi, hel, f, Ω, hpatch⟩ :=
    make_patch hK hT hNo hcard hExt hwide hz
  obtain ⟨B, hB, hBne, hBΩ, hBsep⟩ := make_small_ball hpatch.1 hpatch.2.1 T x i
  have hBsub : B ⊆ interior K := hBΩ.trans hpatch.2.2.1
  apply strict_of_finite_surplus hK hT hNo hLe7 hcard hz hfree hB hBne hBsub
  intro Y hY
  let G : Seven.Board (Point d) := ⟨K, (Y : Set (Point d)), T, z⟩
  have g : G.Good := ⟨hK, hY, hT, hNo, hLe7, hz, hfree⟩
  let Y₀ := Y.filter fun y => y ∈ B ∧ ∀ a ∈ T, ∀ b ∈ T, y + b - a ∈ interior K → y + b - a ∈ Y
  have hY₀_sub : Y₀ ⊆ Y := Finset.filter_subset _ _
  -- Check whether `r_{int K} = 1` on `Ω` or `2 ≤ r_{int K}` on `Ω` (constant on `Ω`!).
  by_cases hone : ∀ t ∈ Ω, ∀ a ∈ T, a ≠ x → ∃ b ∈ T, Steps.hasArrow (interior K) t a b
  · exact finite_strict_one hK hT hNo hsize hExt hz hfree
      (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1 hi hix hel
      hpatch.2.2.1 hpatch.2.2.2.1 hpatch.2.2.2.2.1 hpatch.2.2.2.2.2.1 hpatch.2.2.2.2.2.2.1
      hBΩ hBsep hone Y Y₀ hY hY₀_sub (fun y hy => (Finset.mem_filter.mp hy).2)
  · push_neg at hone
    obtain ⟨t₀, ht₀, w, hwT, hwx, hwno⟩ := hone
    have hlocal : ∀ y ∈ Y₀, 2 ≤ G.r y ∧ G.edge y G.z i ∧ G.h y G.z = 0 ∧
        (∀ a ∈ G.T, ∀ b ∈ G.T, G.edge y a b → f a < f b) := by
      intro y hy0
      obtain ⟨hyY, hyB, hfull_y⟩ := Finset.mem_filter.mp hy0
      have hyΩ : y ∈ Ω := hBΩ hyB
      have hzi_int := hpatch.2.2.2.1 y hyΩ
      have hzi_Y : G.edge y z i := ⟨hz, hi, hzi_int.1, hfull_y z hz i hi hzi_int.2⟩
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have hxm : x ∈ G.missing y := by
        refine Seven.Board.mem_missing.mpr ⟨hxT, ?_⟩
        rintro ⟨b, hb⟩
        exact hpatch.2.2.2.2.2.2.1 y hyΩ b hb.2.1 ⟨hb.2.2.1, hY hb.2.2.2⟩
      have hwm : w ∈ G.missing y := by
        refine Seven.Board.mem_missing.mpr ⟨hwT, ?_⟩
        rintro ⟨b, hb⟩
        have har_y : Steps.hasArrow (interior K) y w b := ⟨hb.2.2.1, hY hb.2.2.2⟩
        have har_t₀ : Steps.hasArrow (interior K) t₀ w b :=
          (hpatch.2.2.2.2.2.2.2.2 w hwT b hb.2.1 y hyΩ t₀ ht₀).mp har_y
        exact hwno b hb.2.1 har_t₀
      have hr2 : 2 ≤ G.r y := by
        have hsub : ({x, w} : Finset (Point d)) ⊆ G.missing y := by
          intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hwx.symm] at hc
        exact hc
      have hhz0 : G.h y z = 0 := by
        unfold Seven.Board.h
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha
        obtain ⟨haT, har⟩ := Seven.Board.mem_H.mp ha
        exact hpatch.2.2.2.2.2.1 y hyΩ a haT ⟨har.1, hY har.2⟩
      have hacyc : ∀ a ∈ G.T, ∀ b ∈ G.T, G.edge y a b → f a < f b := by
        intro a ha b hb hed
        exact hpatch.2.2.2.2.1 y hyΩ a ha b hb ⟨hed.2.2.1, hY hed.2.2.2⟩
      exact ⟨hr2, hzi_Y, hhz0, hacyc⟩
    exact finite_strict_many g Y Y₀ rfl hY₀_sub f hi hsize hel hlocal

theorem theorem_1_2_part1_strict {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S)
    (hOdd : Odd T.card) (hLe7 : T.card ≤ 7) (hGe3 : 3 ≤ T.card)
    (hExt : (T : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  have hT : (T : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hS (hTS hx)
  have hNo : NoLitTriple K (T : Set (Fin d → ℝ)) := by
    intro u x hx y hy z hz
    exact hNoT u x (hTS hx) y (hTS hy) z (hTS hz)
  by_cases hshort : AtMostOneShortPair K (T : Set (Fin d → ℝ))
  · exact (ShortPair.theorem_1_2_part2 hd hK hS hNoT hTS
      (Or.inl hOdd) hshort).2 hGe3 hExt
  have hne3 : T.card ≠ 3 := by
    intro hc
    exact hshort (short_pair_card_three hK hT hNo hc)
  have hsize : T.card = 5 ∨ T.card = 7 := by
    obtain ⟨k, hk⟩ := hOdd
    omega
  by_cases hwide : Wide K T
  · exact wide_strict hd hK hT hNo hOdd hsize hExt hwide hshort
  · unfold Wide at hwide
    push_neg at hwide
    obtain ⟨v, hv, u, hu, hiso⟩ := hwide
    exact low_degree_strict hd hK hT hNo hOdd hLe7 hGe3 hExt hv hu hiso

end PairOverlaps.Strict
