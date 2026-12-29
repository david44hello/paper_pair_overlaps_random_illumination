-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import Mathlib.Tactic

/-!
# Section 2: Three Translates (Lemmas 2.1, 2.2, and Theorem 1.3)

Proves Lemma 2.1 (`\label{H-area}`), Lemma 2.2 (`\label{H-torus}`), and Theorem 1.3
(`\label{H-triple}`): sharp pair-plus-triple overlap inequality `w₁₂ + w₁₃ + w₂₃ + a ≤ 1`,
strict pair sum for noncollinear centers, and exact affine equality classification.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Triple

private abbrev V (d : ℕ) := Fin d → ℝ

private noncomputable def pairs {d : ℕ} (K : Set (V d)) (a b c : V d) : ℝ :=
  pairOverlap K a b + pairOverlap K a c + pairOverlap K b c

private noncomputable def total {d : ℕ} (K : Set (V d)) (a b c : V d) : ℝ :=
  pairs K a b c + tripleOverlap K a b c

private def NoTrans {d : ℕ} (K : Set (V d)) (a b c : V d) : Prop :=
  ∀ t : V d, ¬ (a + t ∈ interior K ∧ b + t ∈ interior K ∧ c + t ∈ interior K)

private def Gap {d : ℕ} (K : Set (V d)) (a c : V d) : Prop :=
  Disjoint (interior K + {a}) (interior K + {c})

private def Rod {d : ℕ} (K X : Set (V d)) : Prop :=
  ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × (Fin (d - 1) → ℝ))
    (D : Set (Fin (d - 1) → ℝ)) (α : ℝ) (z₀ : Fin (d - 1) → ℝ)
    (v : ℝ × (Fin (d - 1) → ℝ)),
    IsConvexBody D ∧ 0 < α ∧ α < 1 ∧ z₀ ∈ D ∧
    Φ '' K = Set.Icc (0 : ℝ) 1 ×ˢ D ∧
    (fun x => Φ x + v) '' X = {(0, z₀), (α, z₀), (1, z₀)}

private def Tri {d : ℕ} (K X : Set (V d)) : Prop :=
  ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) × (Fin (d - 2) → ℝ))
    (D : Set (Fin (d - 2) → ℝ)) (z₀ : Fin (d - 2) → ℝ)
    (v : (Fin 2 → ℝ) × (Fin (d - 2) → ℝ)),
    IsConvexBody D ∧ z₀ ∈ D ∧ Φ '' K = stdTriangle2D ×ˢ D ∧
    (fun x => Φ x + v) '' X =
      {(triangleEdgeMidpoint2D 0, z₀), (triangleEdgeMidpoint2D 1, z₀),
       (triangleEdgeMidpoint2D 2, z₀)}

section Elementary

variable {d : ℕ} {K : Set (Fin d → ℝ)} {a b c : Fin d → ℝ}

private theorem mem_shift {S : Set (V d)} {x y : V d} :
    y ∈ S + {x} ↔ y - x ∈ S := by
  constructor
  · rintro ⟨z, hz, w, hw, rfl⟩
    have hw' : w = x := hw
    subst w
    simpa using hz
  · intro h
    exact ⟨y - x, h, x, rfl, sub_add_cancel y x⟩

private theorem shift_compact (hK : IsConvexBody K) (x : V d) :
    IsCompact (K + ({x} : Set (V d))) := by
  have he : K + ({x} : Set (V d)) = (fun y : V d => y + x) '' K := by
    ext y
    rw [mem_shift]
    constructor
    · intro h
      exact ⟨y - x, h, sub_add_cancel y x⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  rw [he]
  exact hK.isCompact.image (continuous_id.add continuous_const)

private theorem shift_open (S : Set (V d)) (hS : IsOpen S) (x : V d) :
    IsOpen (S + {x}) := by
  have he : S + {x} = (fun y : V d => y - x) ⁻¹' S := by
    ext y
    exact mem_shift
  rw [he]
  exact hS.preimage (continuous_id.sub continuous_const)

private theorem shift_volume (S : Set (V d)) (x : V d) :
    volume (S + {x}) = volume S := by
  have he : S + {x} = (fun y : V d => y + (-x)) ⁻¹' S := by
    ext y
    rw [mem_shift]
    simp only [Set.mem_preimage, sub_eq_add_neg]
  rw [he]
  exact measure_preimage_add_right volume (-x) S

private theorem gap_null (hK : IsConvexBody K) (h : Gap K a c) :
    volume ((K + {a}) ∩ (K + {c})) = 0 := by
  have hs :
      (K + {a}) ∩ (K + {c}) ⊆ (frontier K + {a}) ∪ (frontier K + {c}) := by
    intro y hy
    have ha := mem_shift.mp hy.1
    have hc := mem_shift.mp hy.2
    by_cases hya : y - a ∈ interior K
    · have hyc : y - c ∉ interior K := by
        intro h'
        exact Set.disjoint_left.mp h (mem_shift.mpr hya) (mem_shift.mpr h')
      exact Or.inr (mem_shift.mpr (by
        rw [hK.frontier_eq_sdiff]
        exact ⟨hc, hyc⟩))
    · exact Or.inl (mem_shift.mpr (by
        rw [hK.frontier_eq_sdiff]
        exact ⟨ha, hya⟩))
  apply measure_mono_null hs
  apply measure_union_null
  · rw [shift_volume, hK.volume_frontier_zero]
  · rw [shift_volume, hK.volume_frontier_zero]

private theorem gap_pair_zero (hK : IsConvexBody K) (h : Gap K a c) :
    pairOverlap K a c = 0 := by
  unfold pairOverlap
  rw [gap_null hK h]
  simp

private theorem gap_triple_zero (hK : IsConvexBody K) (h : Gap K a c) (b : V d) :
    tripleOverlap K a b c = 0 := by
  have hs : (K + {a}) ∩ (K + {b}) ∩ (K + {c}) ⊆ (K + {a}) ∩ (K + {c}) :=
    fun _ hx => ⟨hx.1.1, hx.2⟩
  unfold tripleOverlap
  rw [measure_mono_null hs (gap_null hK h)]
  simp

private theorem pair_comm (K : Set (V d)) (a b : V d) :
    pairOverlap K a b = pairOverlap K b a := by
  unfold pairOverlap
  rw [Set.inter_comm]

private theorem triple_nonneg (K : Set (V d)) (a b c : V d) :
    0 ≤ tripleOverlap K a b c :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem pairs_swap12 (K : Set (V d)) (a b c : V d) :
    pairs K b a c = pairs K a b c := by
  unfold pairs
  rw [pair_comm K b a]
  ring

private theorem pairs_swap23 (K : Set (V d)) (a b c : V d) :
    pairs K a c b = pairs K a b c := by
  unfold pairs
  rw [pair_comm K c b]
  ring

private theorem total_swap12 (K : Set (V d)) (a b c : V d) :
    total K b a c = total K a b c := by
  unfold total
  rw [pairs_swap12]
  unfold tripleOverlap
  rw [Set.inter_comm (K + ({b} : Set (V d))) (K + ({a} : Set (V d)))]

private theorem total_swap23 (K : Set (V d)) (a b c : V d) :
    total K a c b = total K a b c := by
  have he : (K + {a}) ∩ (K + {c}) ∩ (K + {b}) =
      (K + {a}) ∩ (K + {b}) ∩ (K + {c}) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  unfold total
  rw [pairs_swap23]
  unfold tripleOverlap
  rw [he]

private theorem noTrans_swap12 (h : NoTrans K a b c) : NoTrans K b a c := by
  intro t ht
  exact h t ⟨ht.2.1, ht.1, ht.2.2⟩

private theorem noTrans_swap23 (h : NoTrans K a b c) : NoTrans K a c b := by
  intro t ht
  exact h t ⟨ht.1, ht.2.2, ht.2.1⟩

private theorem set_swap12 {E : Type*} (a b c : E) :
    ({b, a, c} : Set E) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem set_swap23 {E : Type*} (a b c : E) :
    ({a, c, b} : Set E) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem three_permutations {E : Type*} {x y z u v w : E}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : ({x, y, z} : Set E) = {u, v, w}) :
    (u = x ∧ v = y ∧ w = z) ∨
    (u = x ∧ v = z ∧ w = y) ∨
    (u = y ∧ v = x ∧ w = z) ∨
    (u = y ∧ v = z ∧ w = x) ∨
    (u = z ∧ v = x ∧ w = y) ∨
    (u = z ∧ v = y ∧ w = x) := by
  have hx : x ∈ ({u, v, w} : Set E) := by rw [← he]; simp
  have hy : y ∈ ({u, v, w} : Set E) := by rw [← he]; simp
  have hz : z ∈ ({u, v, w} : Set E) := by rw [← he]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  grind

private theorem total_congr {x y z : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : ({a, b, c} : Set (V d)) = {x, y, z}) :
    total K a b c = total K x y z := by
  rcases three_permutations hab hac hbc he with
    ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
    ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  all_goals subst x; subst y; subst z
  · rfl
  · exact (total_swap23 K _ _ _).symm
  · exact (total_swap12 K _ _ _).symm
  · rw [total_swap23 K b a c, total_swap12]
  · rw [total_swap12 K a c b, total_swap23]
  · rw [total_swap12 K b c a, total_swap23 K b a c, total_swap12]

private theorem noTrans_congr {x y z : V d}
    (h : NoTrans K a b c)
    (he : ({a, b, c} : Set (V d)) = {x, y, z}) :
    NoTrans K x y z := by
  intro t ht
  have hmem : ∀ u ∈ ({a, b, c} : Set (V d)), u + t ∈ interior K := by
    rw [he]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  exact h t ⟨hmem a (by simp), hmem b (by simp), hmem c (by simp)⟩

private theorem order_image {E F : Type*} {f : E → F} (hf : Function.Injective f)
    {a b c : E} {x y z : F}
    (he : f '' ({a, b, c} : Set E) = {x, y, z}) :
    ∃ u v w : E, ({a, b, c} : Set E) = {u, v, w} ∧
      f u = x ∧ f v = y ∧ f w = z := by
  have hx : x ∈ f '' ({a, b, c} : Set E) := by rw [he]; simp
  have hy : y ∈ f '' ({a, b, c} : Set E) := by rw [he]; simp
  have hz : z ∈ f '' ({a, b, c} : Set E) := by rw [he]; simp
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨u, v, w, ?_, rfl, rfl, rfl⟩
  ext q
  constructor
  · intro hq
    have hq' : f q ∈ ({f u, f v, f w} : Set F) := by
      rw [← he]
      exact ⟨q, hq, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq' ⊢
    rcases hq' with h | h | h
    · exact Or.inl (hf h)
    · exact Or.inr (Or.inl (hf h))
    · exact Or.inr (Or.inr (hf h))
  · intro hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw

end Elementary

section ZeroPair

variable {d : ℕ} {K : Set (Fin d → ℝ)} {a b c : Fin d → ℝ}

private def Covered (K : Set (V d)) (a b c : V d) : Prop :=
  K + {b} ⊆ (K + {a}) ∪ (K + {c})

private theorem gap_union_volume (hK : IsConvexBody K) (h : Gap K a c) (b : V d) :
    (volume (((K + {a}) ∩ (K + {b})) ∪ ((K + {b}) ∩ (K + {c})))).toReal =
      (volume ((K + {a}) ∩ (K + {b}))).toReal +
      (volume ((K + {b}) ∩ (K + {c}))).toReal := by
  let A := (K + {a}) ∩ (K + {b})
  let B := (K + {b}) ∩ (K + {c})
  have hA : volume A ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (shift_compact hK a).measure_lt_top
  have hB : volume B ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (shift_compact hK b).measure_lt_top
  have hBm : MeasurableSet B :=
    (shift_compact hK b).isClosed.measurableSet.inter
      (shift_compact hK c).isClosed.measurableSet
  have hAB : volume (A ∩ B) = 0 := by
    apply measure_mono_null _ (gap_null hK h)
    intro x hx
    exact ⟨hx.1.1, hx.2.2⟩
  have he : volume (A ∪ B) = volume A + volume B := by
    have hh := measure_union_add_inter A hBm (μ := volume)
    rw [hAB, add_zero] at hh
    exact hh
  change (volume (A ∪ B)).toReal = (volume A).toReal + (volume B).toReal
  rw [he, ENNReal.toReal_add hA hB]

private theorem gap_total_formula (hK : IsConvexBody K) (h : Gap K a c) (b : V d) :
    total K a b c =
      (volume (((K + {a}) ∩ (K + {b})) ∪ ((K + {b}) ∩ (K + {c})))).toReal /
        (volume K).toReal := by
  unfold total pairs
  rw [gap_pair_zero hK h, gap_triple_zero hK h, gap_union_volume hK h]
  unfold pairOverlap
  ring

private theorem gap_total_le (hK : IsConvexBody K) (h : Gap K a c) (b : V d) :
    total K a b c ≤ 1 := by
  rw [gap_total_formula hK h]
  apply (div_le_iff₀ hK.volume_toReal_pos).mpr
  rw [one_mul]
  have hs : ((K + {a}) ∩ (K + {b})) ∪ ((K + {b}) ∩ (K + {c})) ⊆ K + {b} := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.1
  have hv := measure_mono hs (μ := volume)
  rw [shift_volume] at hv
  exact ENNReal.toReal_mono hK.volume_lt_top.ne hv

private theorem total_eq_of_covered (hK : IsConvexBody K) (h : Gap K a c)
    (hc : Covered K a b c) : total K a b c = 1 := by
  have he : ((K + {a}) ∩ (K + {b})) ∪ ((K + {b}) ∩ (K + {c})) = K + {b} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.2
      · exact hx.1
    · intro hx
      rcases hc hx with ha | hc'
      · exact Or.inl ⟨ha, hx⟩
      · exact Or.inr ⟨hx, hc'⟩
  rw [gap_total_formula hK h, he, shift_volume]
  exact div_self hK.volume_toReal_pos.ne'

private theorem body_dense (hK : IsConvexBody K) : closure (interior K) = K := by
  rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior
    hK.interior_nonempty, hK.isClosed.closure_eq]

private theorem body_extend (hK : IsConvexBody K) {F : Set (V d)}
    (hF : IsClosed F) (hi : interior K ⊆ F) : K ⊆ F := by
  rw [← body_dense hK]
  exact closure_minimal hi hF

private theorem closed_cover_of_volume (hK : IsConvexBody K)
    {F : Set (V d)} (hF : IsClosed F)
    (he : volume (K ∩ F) = volume K) : K ⊆ F := by
  have hi : interior K ⊆ F := by
    intro x hx
    by_contra hxf
    have hop : IsOpen (interior K \ F) := isOpen_interior.sdiff hF
    have hp : 0 < volume (interior K \ F) :=
      hop.measure_pos volume ⟨x, hx, hxf⟩
    have hs : interior K \ F ⊆ K \ (K ∩ F) := by
      intro y hy
      exact ⟨interior_subset hy.1, fun hy' => hy.2 hy'.2⟩
    have hm : MeasurableSet (K ∩ F) :=
      hK.isClosed.measurableSet.inter hF.measurableSet
    have hf : (volume (K ∩ F) : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by
      rw [he]
      exact hK.volume_lt_top.ne
    have hz : volume (K \ (K ∩ F)) = 0 := by
      rw [measure_sdiff Set.inter_subset_left hm.nullMeasurableSet hf, he, tsub_self]
    exact hp.ne' (measure_mono_null hs hz)
  rw [← body_dense hK]
  exact closure_minimal hi hF

private theorem covered_of_total_eq (hK : IsConvexBody K) (h : Gap K a c)
    (he : total K a b c = 1) : Covered K a b c := by
  let F := (K + {a}) ∪ (K + {c})
  let G := (fun x : V d => x + b) ⁻¹' F
  have hF : IsClosed F :=
    (shift_compact hK a).isClosed.union (shift_compact hK c).isClosed
  have hG : IsClosed G := hF.preimage (continuous_id.add continuous_const)
  have hs : (K ∩ G) + {b} =
      ((K + {a}) ∩ (K + {b})) ∪ ((K + {b}) ∩ (K + {c})) := by
    ext y
    rw [mem_shift]
    have hg : y - b ∈ G ↔ y ∈ F := by
      change (y - b) + b ∈ F ↔ y ∈ F
      rw [sub_add_cancel]
    rw [mem_inter_iff, hg, ← mem_shift]
    change (y ∈ K + {b} ∧ y ∈ (K + {a}) ∪ (K + {c})) ↔ _
    simp only [mem_union, mem_inter_iff]
    tauto
  rw [gap_total_formula hK h, ← hs, shift_volume] at he
  have hr : (volume (K ∩ G)).toReal = (volume K).toReal := by
    have hh := (div_eq_iff hK.volume_toReal_pos.ne').mp he
    simpa using hh
  have hfin : volume (K ∩ G) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK.volume_lt_top)
  have hv : volume (K ∩ G) = volume K := by
    calc
      volume (K ∩ G) = ENNReal.ofReal (volume (K ∩ G)).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ = ENNReal.ofReal (volume K).toReal := by rw [hr]
      _ = volume K := ENNReal.ofReal_toReal hK.volume_lt_top.ne
  have hsub := closed_cover_of_volume hK hG hv
  intro x hx
  have hh := hsub (mem_shift.mp hx)
  change (x - b) + b ∈ F at hh
  rw [sub_add_cancel] at hh
  exact hh

private theorem cover_functional_bound (hK : IsConvexBody K) (hc : Covered K a b c)
    (f : V d →ₗ[ℝ] ℝ) : f b ≤ max (f a) (f c) := by
  obtain ⟨y, hy, hmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty f.continuous_of_finiteDimensional.continuousOn
  have hyb : y + b ∈ K + {b} := ⟨y, hy, b, rfl, rfl⟩
  rcases hc hyb with ha | hc'
  · have hh : f (y + b - a) ≤ f y := hmax (mem_shift.mp ha)
    rw [map_sub, map_add] at hh
    exact le_trans (by linarith : f b ≤ f a) (le_max_left _ _)
  · have hh : f (y + b - c) ≤ f y := hmax (mem_shift.mp hc')
    rw [map_sub, map_add] at hh
    exact le_trans (by linarith : f b ≤ f c) (le_max_right _ _)

private theorem cover_functional_lower (hK : IsConvexBody K) (hc : Covered K a b c)
    (f : V d →ₗ[ℝ] ℝ) : min (f a) (f c) ≤ f b := by
  have hh := cover_functional_bound hK hc (-f)
  change -f b ≤ max (-f a) (-f c) at hh
  rcases le_max_iff.mp hh with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

private theorem cover_between (hK : IsConvexBody K) (hc : Covered K a b c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ b = a + α • (c - a) := by
  have hex : ∃ i : Fin d, c i ≠ a i := by
    by_contra! h
    exact hac (funext fun i => (h i).symm)
  obtain ⟨i, hi⟩ := hex
  let f : V d →ₗ[ℝ] ℝ := LinearMap.proj i
  have hne : f c - f a ≠ 0 := sub_ne_zero.mpr hi
  let α := (f b - f a) / (f c - f a)
  have hα : α * (f c - f a) = f b - f a := div_mul_cancel₀ _ hne
  have he : b = a + α • (c - a) := by
    funext j
    let g : V d →ₗ[ℝ] ℝ := LinearMap.proj j
    let L : V d →ₗ[ℝ] ℝ := (f c - f a) • g - (g c - g a) • f
    have hL : L a = L c := by
      change (f c - f a) * g a - (g c - g a) * f a =
        (f c - f a) * g c - (g c - g a) * f c
      ring
    have hu := cover_functional_bound hK hc L
    have hl := cover_functional_lower hK hc L
    rw [← hL, max_self] at hu
    rw [← hL, min_self] at hl
    have hh := le_antisymm hu hl
    change (f c - f a) * g b - (g c - g a) * f b =
      (f c - f a) * g a - (g c - g a) * f a at hh
    change g b = g a + α * (g c - g a)
    apply mul_left_cancel₀ hne
    linear_combination hh - (g c - g a) * hα
  have h0 : α ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at he
    exact hab he.symm
  have h1 : α ≠ 1 := by
    intro h
    rw [h, one_smul, show a + (c - a) = c by abel] at he
    exact hbc he
  have hu := cover_functional_bound hK hc f
  have hl := cover_functional_lower hK hc f
  have hbounds : 0 ≤ α ∧ α ≤ 1 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hca : f c ≤ f a := by linarith
      rw [max_eq_left hca] at hu
      rw [min_eq_right hca] at hl
      constructor
      · exact (div_nonneg_of_nonpos (by linarith : f b - f a ≤ 0) hneg.le)
      · exact (div_le_iff_of_neg hneg).mpr (by linarith)
    · have hac' : f a ≤ f c := by linarith
      rw [max_eq_right hac'] at hu
      rw [min_eq_left hac'] at hl
      constructor
      · exact div_nonneg (by linarith : 0 ≤ f b - f a) hpos.le
      · exact (div_le_iff₀ hpos).mpr (by linarith)
  exact ⟨α, lt_of_le_of_ne hbounds.1 (Ne.symm h0),
    lt_of_le_of_ne hbounds.2 h1, he⟩

private theorem between_collinear {α : ℝ} (he : b = a + α • (c - a)) :
    Collinear ℝ ({a, b, c} : Set (V d)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, c - a, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp [vadd_eq_add]⟩
  · refine ⟨α, ?_⟩
    rw [vadd_eq_add, add_comm]
    exact he
  · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩

private theorem affine_line_between {p v : V d} {x y z : ℝ}
    (hxz : x < z) (hxy : x ≤ y) (hyz : y ≤ z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      y • v + p = (x • v + p) + t • ((z • v + p) - (x • v + p)) := by
  let t := (y - x) / (z - x)
  have hp : 0 < z - x := sub_pos.mpr hxz
  have ht : t * (z - x) = y - x := div_mul_cancel₀ _ hp.ne'
  refine ⟨t, div_nonneg (sub_nonneg.mpr hxy) hp.le,
    (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  rw [add_sub_add_right_eq_sub, ← sub_smul, smul_smul, ht, sub_smul]
  abel

private theorem between_gap (hK : IsConvexBody K) (hn : NoTrans K a b c)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (he : b = a + α • (c - a)) :
    Gap K a c := by
  rw [Gap, Set.disjoint_left]
  intro y ha hc
  have hya := mem_shift.mp ha
  have hyc := mem_shift.mp hc
  let t := y - a - c
  have ha' : a + t ∈ interior K := by
    have hh : a + t = y - c := by dsimp [t]; abel
    rw [hh]
    exact hyc
  have hc' : c + t ∈ interior K := by
    have hh : c + t = y - a := by dsimp [t]; abel
    rw [hh]
    exact hya
  have hb' : b + t ∈ interior K := by
    have hm := hK.convex.interior ha' hc' (sub_nonneg.mpr h1) h0
      (show 1 - α + α = 1 by ring)
    have hh : b + t = (1 - α) • (a + t) + α • (c + t) := by
      rw [he]
      module
    rw [hh]
    exact hm
  exact hn t ⟨ha', hb', hc'⟩

private theorem collinear_has_gap (hK : IsConvexBody K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : NoTrans K a b c)
    (hcol : Collinear ℝ ({a, b, c} : Set (V d))) :
    Gap K a c ∨ Gap K a b ∨ Gap K b c := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  obtain ⟨x, hx⟩ := hv a (by simp)
  obtain ⟨y, hy⟩ := hv b (by simp)
  obtain ⟨z, hz⟩ := hv c (by simp)
  simp only [vadd_eq_add] at hx hy hz
  subst a
  subst b
  subst c
  have hxy : x ≠ y := by
    intro h
    exact hab (by rw [h])
  have hxz : x ≠ z := by
    intro h
    exact hac (by rw [h])
  have hyz : y ≠ z := by
    intro h
    exact hbc (by rw [h])
  have ordered : ∀ {i j k : ℝ}, i < j → j < k →
      NoTrans K (i • v + p) (j • v + p) (k • v + p) →
      Gap K (i • v + p) (k • v + p) := by
    intro i j k hij hjk h
    obtain ⟨t, ht, ht', he⟩ :=
      affine_line_between (p := p) (v := v) (hij.trans hjk) hij.le hjk.le
    exact between_gap hK h ht ht' he
  rcases lt_or_gt_of_ne hxy with hxy' | hyx'
  · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · exact Or.inl (ordered hxy' hyz' hn)
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
      · exact Or.inr (Or.inl (ordered hxz' hzy' (noTrans_swap23 hn)))
      · have h := ordered hzx' hxy' (noTrans_swap12 (noTrans_swap23 hn))
        exact Or.inr (Or.inr (Disjoint.symm h))
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
    · exact Or.inr (Or.inr (ordered hyx' hxz' (noTrans_swap12 hn)))
    · rcases lt_or_gt_of_ne hyz with hyz' | hzy'
      · have h := ordered hyz' hzx' (noTrans_swap23 (noTrans_swap12 hn))
        exact Or.inr (Or.inl (Disjoint.symm h))
      · have h := ordered hzy' hyx'
          (noTrans_swap12 (noTrans_swap23 (noTrans_swap12 hn)))
        exact Or.inl (Disjoint.symm h)

end ZeroPair

section Chords

private theorem chord_inequality {α l : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    max 0 (l - α) + max 0 (l - (1 - α)) ≤ l ∧
    (max 0 (l - α) + max 0 (l - (1 - α)) = l ↔ l = 0 ∨ l = 1) := by
  rcases le_total 0 (l - α) with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (l - (1 - α)) with h' | h'
    · rw [max_eq_right h']
      constructor
      · linarith
      · constructor
        · intro he
          exact Or.inr (by linarith)
        · rintro (he | he) <;> linarith
    · rw [max_eq_left h']
      constructor
      · linarith
      · constructor
        · intro he
          exfalso
          linarith
        · rintro (he | he) <;> linarith
  · rw [max_eq_left h]
    rcases le_total 0 (l - (1 - α)) with h' | h'
    · rw [max_eq_right h']
      constructor
      · linarith
      · constructor
        · intro he
          exfalso
          linarith
        · rintro (he | he) <;> linarith
    · rw [max_eq_left h']
      constructor
      · linarith
      · constructor
        · intro he
          exact Or.inl (by linarith)
        · rintro (he | he) <;> linarith

private theorem full_chord {S : Set ℝ} {α : ℝ}
    (hα : 0 < α) (hα' : α < 1)
    (hS : IsCompact S) (hne : S.Nonempty) (hconv : Convex ℝ S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ x ∈ S, x + α ∈ S ∨ x + α - 1 ∈ S) :
    S = Set.Icc (0 : ℝ) 1 := by
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hp0 := (hsub hp).1
  have hq1 := (hsub hq).2
  have hpa : p + α ≤ q := by
    rcases hcov p hp with h | h
    · exact hmax h
    · have hh : p ≤ p + α - 1 := hmin h
      linarith
  have hqa : p ≤ q + α - 1 := by
    rcases hcov q hq with h | h
    · have hh : q + α ≤ q := hmax h
      linarith
    · exact hmin h
  have hinter : Set.Icc p q ⊆ S := by
    intro x hx
    have hpq : 0 < q - p := by linarith
    let t := (x - p) / (q - p)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpq.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hpq).mpr (by linarith [hx.2])
    have hmul : t * (q - p) = x - p := div_mul_cancel₀ _ hpq.ne'
    have hm := hconv hp hq (sub_nonneg.mpr ht1) ht0
      (show 1 - t + t = 1 by ring)
    have he : (1 - t) • p + t • q = x := by
      simp only [smul_eq_mul]
      linarith
    rw [he] at hm
    exact hm
  have hlen : 1 ≤ q - p := by
    by_contra! hlt
    let x := (p + q + 1) / 2 - α
    have hx : x ∈ S := by
      apply hinter
      constructor <;> dsimp [x] <;> linarith
    rcases hcov x hx with h | h
    · have hh : x + α ≤ q := hmax h
      dsimp [x] at hh
      linarith
    · have hh : p ≤ x + α - 1 := hmin h
      dsimp [x] at hh
      linarith
  have hp' : p = 0 := by linarith
  have hq' : q = 1 := by linarith
  rw [hp', hq'] at hinter
  exact Set.Subset.antisymm hsub hinter

private theorem product_of_full_chords {n : ℕ} {S : Set (ℝ × V n)} {α : ℝ}
    (hS : IsConvexBody S) (hα : 0 < α) (hα' : α < 1)
    (hslab : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ p ∈ S, (p.1 + α, p.2) ∈ S ∨ (p.1 + α - 1, p.2) ∈ S) :
    S = Set.Icc (0 : ℝ) 1 ×ˢ (Prod.snd '' S) := by
  ext p
  constructor
  · intro hp
    exact ⟨hslab p hp, p, hp, rfl⟩
  · rintro ⟨hp, q, hq, hqp⟩
    let R := {s : ℝ | (s, p.2) ∈ S}
    have hRclosed : IsClosed R :=
      hS.isClosed.preimage (continuous_id.prodMk continuous_const)
    have hRsub : R ⊆ Set.Icc (0 : ℝ) 1 := by
      intro s hs
      exact hslab (s, p.2) hs
    have hRcompact : IsCompact R :=
      isCompact_Icc.of_isClosed_subset hRclosed hRsub
    have hRne : R.Nonempty := by
      refine ⟨q.1, ?_⟩
      change (q.1, p.2) ∈ S
      rw [← hqp]
      exact hq
    have hRconv : Convex ℝ R := by
      intro x hx y hy u v hu hv huv
      have hh := hS.convex (show (x, p.2) ∈ S from hx)
        (show (y, p.2) ∈ S from hy) hu hv huv
      have he : u • (x, p.2) + v • (y, p.2) =
          (u • x + v • y, p.2) := by
        apply Prod.ext
        · rfl
        · change u • p.2 + v • p.2 = p.2
          rw [← add_smul, huv, one_smul]
      rw [he] at hh
      exact hh
    have hRcov : ∀ x ∈ R, x + α ∈ R ∨ x + α - 1 ∈ R := by
      intro x hx
      exact hcov (x, p.2) hx
    have he := full_chord hα hα' hRcompact hRne hRconv hRsub hRcov
    have hh : p.1 ∈ R := by rw [he]; exact hp
    exact hh

private theorem affine_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃ᵃ[ℝ] F) : Continuous Φ := by
  have he : (fun x => Φ x) = fun x => Φ.linear x + Φ 0 := by
    funext x
    have hh := Φ.map_vadd (0 : E) x
    simpa only [vadd_eq_add, add_zero] using hh
  rw [show (Φ : E → F) = _ from he]
  exact Φ.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

private theorem affine_combo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃ᵃ[ℝ] F) (x y : E) {u v : ℝ} (h : u + v = 1) :
    Φ (u • x + v • y) = u • Φ x + v • Φ y := by
  have he : ∀ z : E, Φ z = Φ.linear z + Φ 0 := by
    intro z
    have hh := Φ.map_vadd (0 : E) z
    simpa only [vadd_eq_add, add_zero] using hh
  rw [he (u • x + v • y), map_add, map_smul, map_smul, he x, he y]
  rw [smul_add, smul_add]
  calc
    _ = u • Φ.linear x + v • Φ.linear y + (u + v) • Φ 0 := by
      rw [h, one_smul]
    _ = _ := by rw [add_smul]; abel

private theorem affine_body {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K) (Φ : E ≃ᵃ[ℝ] F) :
    IsConvexBody (Φ '' K) := by
  refine ⟨?_, hK.isCompact.image (affine_continuous Φ), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    exact ⟨u • x + v • y, hK.convex hx hy hu hv huv,
      affine_combo Φ x y huv⟩
  · obtain ⟨x, hx⟩ := hK.interior_nonempty
    have ho : IsOpen (Φ.symm ⁻¹' interior K) :=
      isOpen_interior.preimage (affine_continuous Φ.symm)
    have hs : Φ.symm ⁻¹' interior K ⊆ Φ '' K := by
      intro y hy
      exact ⟨Φ.symm y, interior_subset hy, Φ.apply_symm_apply y⟩
    refine ⟨Φ x, interior_maximal hs ho ?_⟩
    change Φ.symm (Φ x) ∈ interior K
    simpa using hx

private theorem snd_body {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (E × F)} (hS : IsConvexBody S) :
    IsConvexBody (Prod.snd '' S) := by
  refine ⟨?_, hS.isCompact.image continuous_snd, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    exact ⟨u • x + v • y, hS.convex hx hy hu hv huv, rfl⟩
  · obtain ⟨x, hx⟩ := hS.interior_nonempty
    have ho : IsOpen (Prod.snd '' interior S) :=
      isOpenMap_snd _ isOpen_interior
    have hs : Prod.snd '' interior S ⊆ Prod.snd '' S :=
      Set.image_mono interior_subset
    exact ⟨x.2, interior_maximal hs ho ⟨x, hx, rfl⟩⟩

private theorem split_coordinates {d n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = n)
    (q : V d →ₗ[ℝ] E) (j : E →ₗ[ℝ] V d)
    (hj : ∀ y, q (j y) = y) (o : E) :
    ∃ Φ : V d ≃ᵃ[ℝ] E × V (d - n),
      (∀ x, (Φ x).1 = q x + o) ∧
      ∀ x y, Φ (x + j y) = ((Φ x).1 + y, (Φ x).2) := by
  have hsur : Function.Surjective q := fun y => ⟨j y, hj y⟩
  have hdim : Module.finrank ℝ q.ker = Module.finrank ℝ (V (d - n)) := by
    have h := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, hn] at h
    simp only [V, Module.finrank_pi, Fintype.card_fin] at h ⊢
    omega
  let e : q.ker ≃ₗ[ℝ] V (d - n) := by
    apply LinearEquiv.ofFinrankEq
    exact hdim
  let R : V d →ₗ[ℝ] q.ker :=
    (LinearMap.id - j.comp q).codRestrict q.ker (by
      intro x
      change q (x - j (q x)) = 0
      rw [map_sub, hj, sub_self])
  have hR : ∀ x, (R x : V d) = x - j (q x) := fun _ => rfl
  let L := q.prod (e.toLinearMap.comp R)
  have hinj : Function.Injective L := by
    intro x y h
    have hq : q x = q y := congrArg Prod.fst h
    have hr : R x = R y := e.injective (congrArg Prod.snd h)
    have hh := congrArg (fun z : q.ker => (z : V d)) hr
    change (R x : V d) = (R y : V d) at hh
    rw [hR, hR, hq] at hh
    simpa only [sub_add_cancel] using congrArg (fun z => z + j (q y)) hh
  have hsurL : Function.Surjective L := by
    rintro ⟨y, z⟩
    let k := e.symm z
    have hk : q (k : V d) = 0 := k.property
    have hq : q (j y + (k : V d)) = y := by
      rw [map_add, hj, hk, add_zero]
    have hr : R (j y + (k : V d)) = k := by
      apply Subtype.ext
      rw [hR, hq]
      abel
    refine ⟨j y + (k : V d), Prod.ext hq ?_⟩
    change e (R (j y + (k : V d))) = z
    rw [hr]
    exact e.apply_symm_apply z
  let A := LinearEquiv.ofBijective L ⟨hinj, hsurL⟩
  let Φ := A.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (E × V (d - n)) (o, (0 : V (d - n))))
  have hfst : ∀ x, (Φ x).1 = q x + o := by
    intro x
    change o + q x = q x + o
    exact add_comm _ _
  have hsnd : ∀ x, (Φ x).2 = e (R x) := by
    intro x
    change 0 + e (R x) = e (R x)
    exact zero_add _
  refine ⟨Φ, hfst, ?_⟩
  intro x y
  have hr : R (x + j y) = R x := by
    apply Subtype.ext
    rw [hR, hR, map_add, hj, map_add]
    abel
  apply Prod.ext
  · change (Φ (x + j y)).1 = (Φ x).1 + y
    rw [hfst, hfst, map_add, hj]
    abel
  · change (Φ (x + j y)).2 = (Φ x).2
    rw [hsnd, hsnd, hr]

private theorem shift_convex {d : ℕ} {S : Set (V d)} (hS : Convex ℝ S)
    (a : V d) : Convex ℝ (S + {a}) := by
  intro x hx y hy u v hu hv huv
  rw [mem_shift] at hx hy ⊢
  have hm := hS hx hy hu hv huv
  have he : u • (x - a) + v • (y - a) = u • x + v • y - a := by
    rw [smul_sub, smul_sub]
    calc
      _ = u • x + v • y - (u + v) • a := by rw [add_smul]; abel
      _ = _ := by rw [huv, one_smul]
  rwa [he] at hm

private theorem slab_coordinates {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a c : V d} (hac : a ≠ c)
    (hgap : Gap K a c) :
    ∃ Φ : V d ≃ᵃ[ℝ] ℝ × V (d - 1),
      IsConvexBody (Φ '' K) ∧
      IsConvexBody (Prod.snd '' (Φ '' K)) ∧
      (∀ p ∈ Φ '' K, p.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (x : V d) (t : ℝ), Φ (x + t • (c - a)) = ((Φ x).1 + t, (Φ x).2) := by
  obtain ⟨f, m, hleft, hright⟩ :=
    geometric_hahn_banach_open (shift_convex hK.convex.interior a)
      (shift_open _ isOpen_interior a) (shift_convex hK.convex.interior c) hgap
  have hupper : ∀ x ∈ interior K, f x + f a < m := by
    intro x hx
    rw [← map_add]
    exact hleft _ ⟨x, hx, a, rfl, rfl⟩
  have hlower : ∀ x ∈ interior K, m ≤ f x + f c := by
    intro x hx
    rw [← map_add]
    exact hright _ ⟨x, hx, c, rfl, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hK.interior_nonempty
  let δ := f c - f a
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith [hupper x₀ hx₀, hlower x₀ hx₀]
  have hu : K ⊆ {x | f x + f a ≤ m} :=
    body_extend hK (isClosed_le (f.continuous.add continuous_const) continuous_const)
      (fun x hx => (hupper x hx).le)
  have hl : K ⊆ {x | m ≤ f x + f c} :=
    body_extend hK (isClosed_le continuous_const (f.continuous.add continuous_const))
      (fun x hx => hlower x hx)
  let q : V d →ₗ[ℝ] ℝ := δ⁻¹ • f.toLinearMap
  let j : ℝ →ₗ[ℝ] V d := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (c - a)
  have hj : ∀ t, q (j t) = t := by
    intro t
    change δ⁻¹ * f (t • (c - a)) = t
    rw [map_smul, map_sub, smul_eq_mul]
    change δ⁻¹ * (t * δ) = t
    field_simp
  obtain ⟨Φ, hfst, hdir⟩ :=
    split_coordinates (n := 1) (Module.finrank_self ℝ) q j hj
      ((f c - m) / δ)
  have hS := affine_body hK Φ
  refine ⟨Φ, hS, snd_body hS, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx1 : f x + f a ≤ m := hu hx
    have hx2 : m ≤ f x + f c := hl hx
    rw [hfst]
    change δ⁻¹ * f x + (f c - m) / δ ∈ Set.Icc (0 : ℝ) 1
    rw [← div_eq_inv_mul, ← add_div]
    constructor
    · exact div_nonneg (by linarith) hδ.le
    · apply (div_le_iff₀ hδ).mpr
      dsimp [δ]
      linarith
  · intro x t
    exact hdir x t

private theorem rod_of_cover {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a b c : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgap : Gap K a c) (hc : Covered K a b c) :
    Rod K {a, b, c} := by
  obtain ⟨α, hα, hα', he⟩ := cover_between hK hc hab hac hbc
  obtain ⟨Φ, hS, hD, hslab, hΦ⟩ := slab_coordinates hd hK hac hgap
  let D := Prod.snd '' (Φ '' K)
  obtain ⟨z, hz⟩ := hD.nonempty
  have hcov : ∀ p ∈ Φ '' K,
      (p.1 + α, p.2) ∈ Φ '' K ∨ (p.1 + α - 1, p.2) ∈ Φ '' K := by
    rintro _ ⟨x, hx, rfl⟩
    have hxb : x + b ∈ K + {b} := ⟨x, hx, b, rfl, rfl⟩
    rcases hc hxb with h | h
    · left
      refine ⟨x + b - a, mem_shift.mp h, ?_⟩
      have he' : x + b - a = x + α • (c - a) := by rw [he]; abel
      rw [he', hΦ]
    · right
      refine ⟨x + b - c, mem_shift.mp h, ?_⟩
      have he' : x + b - c = x + (α - 1) • (c - a) := by
        rw [he]
        module
      rw [he', hΦ]
      apply Prod.ext
      · change (Φ x).1 + (α - 1) = (Φ x).1 + α - 1
        ring
      · rfl
  have hprod : Φ '' K = Set.Icc (0 : ℝ) 1 ×ˢ D :=
    product_of_full_chords hS hα hα' hslab hcov
  let v : ℝ × V (d - 1) := (0, z) - Φ a
  have ha : Φ a + v = (0, z) := by dsimp [v]; abel
  have hb : Φ b + v = (α, z) := by
    rw [he, hΦ]
    apply Prod.ext
    · change (Φ a).1 + α + (0 - (Φ a).1) = α
      ring
    · change (Φ a).2 + (z - (Φ a).2) = z
      abel
  have hc' : Φ c + v = (1, z) := by
    have hh := hΦ a 1
    rw [one_smul, show a + (c - a) = c by abel] at hh
    rw [hh]
    apply Prod.ext
    · change (Φ a).1 + 1 + (0 - (Φ a).1) = 1
      ring
    · change (Φ a).2 + (z - (Φ a).2) = z
      abel
  refine ⟨Φ, D, α, z, v, hD, hα, hα', hz, hprod, ?_⟩
  simp only [Set.image_insert_eq, Set.image_singleton, ha, hb, hc']

end Chords

section AffineTransport

private theorem affine_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃ᵃ[ℝ] F) (x y : E) :
    Φ (x - y) = Φ x - Φ y + Φ 0 := by
  have h : ∀ z : E, Φ z = Φ.linear z + Φ 0 := by
    intro z
    have hh := Φ.map_vadd (0 : E) z
    simpa only [vadd_eq_add, add_zero] using hh
  calc
    Φ (x - y) = Φ.linear (x - y) + Φ 0 := h _
    _ = Φ x - Φ y + Φ 0 := by
      rw [map_sub, h x, h y]
      abel

private theorem affine_shift_mem {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : V d ≃ᵃ[ℝ] F) (v : F) (K : Set (V d)) (y x : V d) :
    y ∈ K + {x} ↔ Φ y + (Φ 0 + v) - (Φ x + v) ∈ Φ '' K := by
  have he : Φ y + (Φ 0 + v) - (Φ x + v) = Φ (y - x) := by
    rw [affine_sub]
    abel
  rw [he, mem_shift]
  constructor
  · intro h
    exact ⟨y - x, h, rfl⟩
  · rintro ⟨z, hz, he'⟩
    exact Φ.injective he' ▸ hz

private theorem rod_ordered_eq {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {a b c : V d} (hn : NoTrans K a b c)
    (Φ : V d ≃ᵃ[ℝ] ℝ × V (d - 1)) (D : Set (V (d - 1)))
    (α : ℝ) (z : V (d - 1)) (v : ℝ × V (d - 1))
    (hα : 0 < α) (hα' : α < 1)
    (hprod : Φ '' K = Set.Icc (0 : ℝ) 1 ×ˢ D)
    (ha : Φ a + v = (0, z)) (hb : Φ b + v = (α, z))
    (hc : Φ c + v = (1, z)) :
    total K a b c = 1 := by
  have hdiff : Φ.linear (c - a) = ((1 : ℝ), (0 : V (d - 1))) := by
    have hh : Φ.linear (c - a) = Φ c - Φ a := by
      have ht := Φ.map_vadd a (c - a)
      simp only [vadd_eq_add, sub_add_cancel] at ht
      rw [ht, add_sub_cancel_right]
    rw [hh]
    calc
      Φ c - Φ a = (Φ c + v) - (Φ a + v) := by abel
      _ = _ := by rw [ha, hc]; simp
  have hbetween : b = a + α • (c - a) := by
    apply Φ.injective
    have hh := Φ.map_vadd a (α • (c - a))
    simp only [vadd_eq_add, map_smul, hdiff] at hh
    rw [add_comm a, hh]
    suffices Φ b + v =
        (α • ((1 : ℝ), (0 : V (d - 1))) + Φ a) + v from
      add_right_cancel this
    rw [hb, add_assoc, ha]
    simp
  have hgap := between_gap hK hn hα.le hα'.le hbetween
  apply total_eq_of_covered hK hgap
  intro y hy
  rw [affine_shift_mem Φ v, hb, hprod] at hy
  rw [Set.mem_union, affine_shift_mem Φ v, affine_shift_mem Φ v, ha, hc, hprod]
  let p := Φ y + (Φ 0 + v)
  change (p.1 - α ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 - z ∈ D) at hy
  change (p.1 - 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 - z ∈ D) ∨
    (p.1 - 1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 - z ∈ D)
  rcases le_total p.1 1 with h | h
  · exact Or.inl ⟨⟨by linarith [hy.1.1], by linarith⟩, hy.2⟩
  · exact Or.inr ⟨⟨by linarith, by linarith [hy.1.2]⟩, hy.2⟩

private theorem rod_eq {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {a b c : V d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : NoTrans K a b c) (hr : Rod K {a, b, c}) :
    total K a b c = 1 := by
  obtain ⟨Φ, D, α, z, v, _, hα, hα', _, hprod, him⟩ := hr
  have hi : Function.Injective (fun x => Φ x + v) := by
    intro x y h
    exact Φ.injective (add_right_cancel h)
  obtain ⟨x, y, z', he, hx, hy, hz⟩ := order_image hi him
  rw [total_congr hab hac hbc he]
  exact rod_ordered_eq hK (noTrans_congr hn he) Φ D α z v hα hα' hprod hx hy hz

end AffineTransport

section AreaAlgebra

private noncomputable def determinant (u v w : ℝ) : ℝ :=
  u * v * w + (1 - u) * (1 - v) * (1 - w)

private noncomputable def maxSum (u v w : ℝ) : ℝ :=
  max (1 - v) w + max u (1 - w) + max (1 - u) v

private noncomputable def slack (u v w r : ℝ) : ℝ :=
  max 0 (1 / r + 1 - maxSum u v w)

private theorem determinant_pos {u v w : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) :
    0 < determinant u v w := by
  unfold determinant
  exact add_pos (mul_pos (mul_pos hu hv) hw)
    (mul_pos (mul_pos (sub_pos.mpr hu') (sub_pos.mpr hv')) (sub_pos.mpr hw'))

private theorem slack_bounds {u v w r : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r) :
    0 ≤ slack u v w r ∧
    slack u v w r ≤ u ∧ slack u v w r ≤ 1 - u ∧
    slack u v w r ≤ v ∧ slack u v w r ≤ 1 - v ∧
    slack u v w r ≤ w ∧ slack u v w r ≤ 1 - w := by
  have hr0 : 0 < r := by linarith
  have hr' : 1 / r ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
  have h1 := le_max_left (1 - v) w
  have h2 := le_max_right (1 - v) w
  have h3 := le_max_left u (1 - w)
  have h4 := le_max_right u (1 - w)
  have h5 := le_max_left (1 - u) v
  have h6 := le_max_right (1 - u) v
  unfold slack maxSum
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact max_le hu.le (by linarith)
  · exact max_le (by linarith) (by linarith)
  · exact max_le hv.le (by linarith)
  · exact max_le (by linarith) (by linarith)
  · exact max_le hw.le (by linarith)
  · exact max_le (by linarith) (by linarith)

private theorem weighted_product_bound {x u v w : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ u) (hu' : x ≤ 1 - u)
    (hv : x ≤ v) (hv' : x ≤ 1 - v) (hw : 0 < w) (hw' : w < 1) :
    x ^ 2 ≤ determinant u v w := by
  have h1 : x ^ 2 ≤ u * v := by
    rw [sq]
    exact mul_le_mul hu hv hx (hx.trans hu)
  have h2 : x ^ 2 ≤ (1 - u) * (1 - v) := by
    rw [sq]
    exact mul_le_mul hu' hv' hx (hx.trans hu')
  unfold determinant
  nlinarith [mul_le_mul_of_nonneg_right h1 hw.le,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hw'.le)]

private theorem area_bound {u v w r : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r) :
    slack u v w r ^ 2 ≤ determinant u v w := by
  obtain ⟨hx, hxu, hxu', hxv, hxv', _, _⟩ :=
    slack_bounds hu hu' hv hv' hw hw' hr
  exact weighted_product_bound hx hxu hxu' hxv hxv' hw hw'

private theorem product_rigid {x u v : ℝ} (hx : 0 < x)
    (hu : x ≤ u) (hv : x ≤ v) (he : u * v = x ^ 2) :
    u = x ∧ v = x := by
  constructor
  · apply le_antisymm _ hu
    by_contra! h
    have hh : x * x < u * v :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right h hx)
        (mul_le_mul_of_nonneg_left hv (hx.le.trans hu))
    nlinarith
  · apply le_antisymm _ hv
    by_contra! h
    have hh : x * x < u * v :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left h hx)
        (mul_le_mul_of_nonneg_right hu (hx.le.trans hv))
    nlinarith

private theorem area_rigid {u v w r : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r)
    (he : slack u v w r ^ 2 = determinant u v w) :
    u = 1 / 2 ∧ v = 1 / 2 ∧ w = 1 / 2 ∧ r = 1 := by
  let x := slack u v w r
  obtain ⟨hx, hxu, hxu', hxv, hxv', hxw, hxw'⟩ :=
    slack_bounds hu hu' hv hv' hw hw' hr
  have hxpos : 0 < x := by
    have hd := determinant_pos hu hu' hv hv' hw hw'
    change 0 < slack u v w r
    by_contra! hh
    have hz := le_antisymm hh hx
    rw [hz] at he
    nlinarith
  have h1 : x ^ 2 ≤ u * v := by
    rw [sq]
    exact mul_le_mul hxu hxv hx (hx.trans hxu)
  have h2 : x ^ 2 ≤ (1 - u) * (1 - v) := by
    rw [sq]
    exact mul_le_mul hxu' hxv' hx (hx.trans hxu')
  have he' : x ^ 2 = u * v * w + (1 - u) * (1 - v) * (1 - w) := he
  have he1 : u * v = x ^ 2 := by
    apply le_antisymm _ h1
    by_contra! hh
    have hp := mul_lt_mul_of_pos_right hh hw
    have hq := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hw'.le)
    nlinarith
  have he2 : (1 - u) * (1 - v) = x ^ 2 := by
    apply le_antisymm _ h2
    by_contra! hh
    have hp := mul_lt_mul_of_pos_right hh (sub_pos.mpr hw')
    have hq := mul_le_mul_of_nonneg_right h1 hw.le
    nlinarith
  obtain ⟨hux, hvx⟩ := product_rigid hxpos hxu hxv he1
  obtain ⟨hux', _⟩ := product_rigid hxpos hxu' hxv' he2
  have hxhalf : x = 1 / 2 := by linarith
  have huh : u = 1 / 2 := by linarith
  have hvh : v = 1 / 2 := by linarith
  have hwh : w = 1 / 2 := by
    change x ≤ w at hxw
    change x ≤ 1 - w at hxw'
    linarith
  have hs : maxSum u v w = 3 / 2 := by
    rw [huh, hvh, hwh]
    norm_num [maxSum]
  have hxx : max 0 (1 / r + 1 - maxSum u v w) = 1 / 2 := hxhalf
  rw [hs] at hxx
  have hr0 : 0 < r := by linarith
  have hinv : 1 / r = 1 := by
    rcases le_total 0 (1 / r + 1 - 3 / 2) with h | h
    · rw [max_eq_right h] at hxx
      linarith
    · rw [max_eq_left h] at hxx
      norm_num at hxx
  have hr1 := (div_eq_iff hr0.ne').mp hinv
  exact ⟨huh, hvh, hwh, by linarith⟩

end AreaAlgebra

section Planar

private abbrev PlaneSpace (d : ℕ) := V 2 × V (d - 2)
private abbrev Frame (d : ℕ) := V d ≃ᵃ[ℝ] PlaneSpace d

private noncomputable def centerA (u r : ℝ) : V 2 := ![0, r * u]
private noncomputable def centerB (v r : ℝ) : V 2 := ![r * (1 - v), 0]
private noncomputable def centerC (w r : ℝ) : V 2 := ![r * w, r * (1 - w)]

private def InFrame {d : ℕ} (K : Set (V d)) (a b c : V d)
    (Φ : Frame d) (t : PlaneSpace d) (u v w r : ℝ) : Prop :=
  (∀ x ∈ K, (Φ x).1 ∈ stdTriangle2D) ∧
  Φ a + t = (centerA u r, 0) ∧
  Φ b + t = (centerB v r, 0) ∧
  Φ c + t = (centerC w r, 0)

private def commonSet {d : ℕ} (K : Set (V d)) (a b c : V d) : Set (V d) :=
  (K + {a}) ∩ (K + {b}) ∩ (K + {c})

private noncomputable def coord {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    (x : V d) : PlaneSpace d :=
  Φ x + (Φ 0 + t)

private def projection {d : ℕ} (Φ : Frame d) (K : Set (V d)) :
    Set (V (d - 2)) :=
  Prod.snd '' (Φ '' K)

private noncomputable def commonProjection {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    (K : Set (V d)) (a b c : V d) : Set (V (d - 2)) :=
  Prod.snd '' (coord Φ t '' commonSet K a b c)

private def cylinder {d : ℕ} (Φ : Frame d) (D : Set (V (d - 2))) : Set (V d) :=
  Φ ⁻¹' (stdTriangle2D ×ˢ D)

private noncomputable def cylRatio {d : ℕ} (K : Set (V d))
    (Φ : Frame d) (D : Set (V (d - 2))) : ℝ :=
  (volume (cylinder Φ D)).toReal / (volume K).toReal

private noncomputable def cap {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    (D : Set (V (d - 2))) (h k l : ℝ) : Set (V d) :=
  {x | h ≤ (coord Φ t x).1 0 ∧
       k ≤ (coord Φ t x).1 1 ∧
       (coord Φ t x).1 0 + (coord Φ t x).1 1 ≤ h + k + l ∧
       (coord Φ t x).2 ∈ D}

private theorem triangle_compact : IsCompact stdTriangle2D := by
  have hc : IsClosed stdTriangle2D := by
    have h0 : Continuous (fun x : V 2 => x 0) := continuous_apply _
    have h1 : Continuous (fun x : V 2 => x 1) := continuous_apply _
    exact (isClosed_le continuous_const h0).inter
      ((isClosed_le continuous_const h1).inter
        (isClosed_le (h0.add h1) continuous_const))
  apply (isCompact_Icc (a := (0 : V 2)) (b := (fun _ => (1 : ℝ)))).of_isClosed_subset hc
  intro x hx
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
  constructor
  · intro i
    fin_cases i
    · exact hx.1
    · exact hx.2.1
  · intro i
    fin_cases i
    · change x 0 ≤ 1
      linarith [hx.2.1, hx.2.2]
    · change x 1 ≤ 1
      linarith [hx.1, hx.2.2]

private theorem cylinder_compact {d : ℕ} (Φ : Frame d)
    {D : Set (V (d - 2))} (hD : IsCompact D) :
    IsCompact (cylinder Φ D) := by
  have he : cylinder Φ D = Φ.symm '' (stdTriangle2D ×ˢ D) := by
    ext x
    constructor
    · intro hx
      exact ⟨Φ x, hx, Φ.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change Φ (Φ.symm y) ∈ stdTriangle2D ×ˢ D
      rwa [Φ.apply_symm_apply]
  rw [he]
  exact (triangle_compact.prod hD).image (affine_continuous Φ.symm)

private noncomputable def planeScale (d : ℕ) (l : ℝ) :
    PlaneSpace d →ₗ[ℝ] PlaneSpace d :=
  LinearMap.prodMap (l • (LinearMap.id : V 2 →ₗ[ℝ] V 2))
    (LinearMap.id : V (d - 2) →ₗ[ℝ] V (d - 2))

private theorem planeScale_det (d : ℕ) (l : ℝ) :
    LinearMap.det (planeScale d l) = l ^ 2 := by
  rw [planeScale, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id]
  simp [V]

private theorem triangle_dilate (p : V 2) (h k l : ℝ) (hl : 0 ≤ l) :
    (h ≤ p 0 ∧ k ≤ p 1 ∧ p 0 + p 1 ≤ h + k + l) ↔
      ∃ q ∈ stdTriangle2D, ![h, k] + l • q = p := by
  constructor
  · rintro ⟨h0, h1, hs⟩
    rcases hl.eq_or_lt with he | hp
    · subst l
      refine ⟨0, ?_, ?_⟩
      · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) + 0 ≤ 1
        norm_num
      · rw [zero_smul, add_zero]
        funext i
        fin_cases i
        · change h = p 0
          linarith
        · change k = p 1
          linarith
    · let q : V 2 := ![(p 0 - h) / l, (p 1 - k) / l]
      refine ⟨q, ?_, ?_⟩
      · change 0 ≤ (p 0 - h) / l ∧ 0 ≤ (p 1 - k) / l ∧
          (p 0 - h) / l + (p 1 - k) / l ≤ 1
        refine ⟨div_nonneg (sub_nonneg.mpr h0) hp.le,
          div_nonneg (sub_nonneg.mpr h1) hp.le, ?_⟩
        rw [← add_div]
        exact (div_le_iff₀ hp).mpr (by linarith)
      · funext i
        fin_cases i
        · change h + l * ((p 0 - h) / l) = p 0
          field_simp
          <;> ring
        · change k + l * ((p 1 - k) / l) = p 1
          field_simp
          <;> ring
  · rintro ⟨q, hq, rfl⟩
    change 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 at hq
    change h ≤ h + l * q 0 ∧ k ≤ k + l * q 1 ∧
      h + l * q 0 + (k + l * q 1) ≤ h + k + l
    exact ⟨by linarith [mul_nonneg hl hq.1],
      by linarith [mul_nonneg hl hq.2.1],
      by linarith [mul_le_mul_of_nonneg_left hq.2.2 hl]⟩

private theorem cap_image {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    (D : Set (V (d - 2))) (h k l : ℝ) (hl : 0 ≤ l) :
    ∃ z : V d, cap Φ t D h k l =
      (Φ.linear.symm.conj (planeScale d l) '' cylinder Φ D) + {z} := by
  let S := planeScale d l
  let M := Φ.linear.symm.conj S
  let B : PlaneSpace d := (![h, k], 0)
  let z := Φ.symm (B + S (Φ 0) - (Φ 0 + t))
  have hz : Φ z = B + S (Φ 0) - (Φ 0 + t) :=
    Φ.apply_symm_apply _
  have hmap : ∀ x, coord Φ t (M x + z) = B + S (Φ x) := by
    intro x
    have hx : Φ.linear (M x) = S (Φ.linear x) := by
      change Φ.linear (Φ.linear.symm (S (Φ.linear x))) = _
      rw [Φ.linear.apply_symm_apply]
    have hy := Φ.map_vadd z (M x)
    simp only [vadd_eq_add] at hy
    have he := Φ.map_vadd (0 : V d) x
    simp only [vadd_eq_add, add_zero] at he
    unfold coord
    rw [hy, hx, hz, he, map_add]
    abel
  refine ⟨z, ?_⟩
  ext y
  constructor
  · rintro ⟨h0, h1, hs, hD⟩
    obtain ⟨q, hq, he⟩ :=
      (triangle_dilate (coord Φ t y).1 h k l hl).mp ⟨h0, h1, hs⟩
    let x := Φ.symm (q, (coord Φ t y).2)
    have hx : Φ x = (q, (coord Φ t y).2) := Φ.apply_symm_apply _
    have hxc : x ∈ cylinder Φ D := by
      change Φ x ∈ stdTriangle2D ×ˢ D
      rw [hx]
      exact ⟨hq, hD⟩
    have hm : coord Φ t (M x + z) = coord Φ t y := by
      rw [hmap, hx]
      apply Prod.ext
      · exact he
      · change 0 + (coord Φ t y).2 = (coord Φ t y).2
        exact zero_add _
    have hxy : M x + z = y :=
      Φ.injective (add_right_cancel hm)
    exact ⟨M x, ⟨x, hxc, rfl⟩, z, rfl, hxy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, z', hz', rfl⟩
    have he : z' = z := hz'
    subst z'
    change Φ x ∈ stdTriangle2D ×ˢ D at hx
    have hh := (triangle_dilate (coord Φ t (M x + z)).1 h k l hl).mpr
      ⟨(Φ x).1, hx.1, by rw [hmap]; rfl⟩
    refine ⟨hh.1, hh.2.1, hh.2.2, ?_⟩
    change (coord Φ t (M x + z)).2 ∈ D
    rw [hmap]
    change 0 + (Φ x).2 ∈ D
    rw [zero_add]
    exact hx.2

private theorem cap_volume {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    {D : Set (V (d - 2))} (hD : IsCompact D) (h k l : ℝ) (hl : 0 ≤ l) :
    (volume (cap Φ t D h k l)).toReal =
      l ^ 2 * (volume (cylinder Φ D)).toReal ∧
    volume (cap Φ t D h k l) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := cap_image Φ t D h k l hl
  have hfin := (cylinder_compact Φ hD).measure_lt_top (μ := volume)
  have hd : LinearMap.det (Φ.linear.symm.conj (planeScale d l)) = l ^ 2 := by
    exact (LinearMap.det_conj (planeScale d l) Φ.linear.symm).trans
      (planeScale_det d l)
  have hm : volume (cap Φ t D h k l) =
      ENNReal.ofReal (l ^ 2) * volume (cylinder Φ D) := by
    rw [hz, shift_volume, Measure.addHaar_image_linearMap, hd,
      abs_of_nonneg (sq_nonneg l)]
  rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg l)]
  exact ⟨rfl, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne⟩

private theorem pair_translate {d : ℕ} {K : Set (V d)} {a b : V d}
    (h : ¬ Gap K a b) :
    ∃ t : V d, a + t ∈ interior K ∧ b + t ∈ interior K := by
  by_contra hn
  apply h
  rw [Gap, Set.disjoint_left]
  intro y ha hb
  apply hn
  refine ⟨y - a - b, ?_, ?_⟩
  · rw [show a + (y - a - b) = y - b by abel]
    exact mem_shift.mp hb
  · rw [show b + (y - a - b) = y - a by abel]
    exact mem_shift.mp ha

private theorem separating_forms {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {a b c : V d} (hn : NoTrans K a b c) :
    ∃ A B C : V d →ₗ[ℝ] ℝ,
      (∀ x, A x + B x + C x = 0) ∧
      ∀ x ∈ interior K, ∀ y ∈ interior K, ∀ z ∈ interior K,
        A a + B b + C c < A x + B y + C z := by
  let S : Set (V d × V d) :=
    {p | ∃ z ∈ interior K, p.1 + z ∈ interior K ∧ p.2 + z ∈ interior K}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨z, hz, hx, hy⟩
    let U : Set (V d × V d) :=
      {q | q.1 + z ∈ interior K ∧ q.2 + z ∈ interior K}
    have hU : IsOpen U :=
      (isOpen_interior.preimage (continuous_fst.add continuous_const)).inter
        (isOpen_interior.preimage (continuous_snd.add continuous_const))
    exact Filter.mem_of_superset (hU.mem_nhds (show p ∈ U from ⟨hx, hy⟩))
      (fun q hq => ⟨z, hz, hq.1, hq.2⟩)
  have hc : Convex ℝ S := by
    rintro p ⟨z, hz, hx, hy⟩ q ⟨w, hw, hx', hy'⟩ u v hu hv huv
    refine ⟨u • z + v • w, hK.convex.interior hz hw hu hv huv, ?_, ?_⟩
    · change (u • p.1 + v • q.1) + (u • z + v • w) ∈ interior K
      rw [show (u • p.1 + v • q.1) + (u • z + v • w) =
        u • (p.1 + z) + v • (q.1 + w) by rw [smul_add, smul_add]; abel]
      exact hK.convex.interior hx hx' hu hv huv
    · change (u • p.2 + v • q.2) + (u • z + v • w) ∈ interior K
      rw [show (u • p.2 + v • q.2) + (u • z + v • w) =
        u • (p.2 + z) + v • (q.2 + w) by rw [smul_add, smul_add]; abel]
      exact hK.convex.interior hy hy' hu hv huv
  have hnot : (a - c, b - c) ∉ S := by
    rintro ⟨z, hz, ha, hb⟩
    apply hn (z - c)
    refine ⟨?_, ?_, ?_⟩
    · rw [show a + (z - c) = a - c + z by abel]
      exact ha
    · rw [show b + (z - c) = b - c + z by abel]
      exact hb
    · rwa [show c + (z - c) = z by abel]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hc ho hnot
  let A : V d →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp ((LinearMap.id : V d →ₗ[ℝ] V d).prod
      (0 : V d →ₗ[ℝ] V d))
  let B : V d →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp ((0 : V d →ₗ[ℝ] V d).prod
      (LinearMap.id : V d →ₗ[ℝ] V d))
  let C : V d →ₗ[ℝ] ℝ := -(A + B)
  have hrep : ∀ x y z : V d, A x + B y + C z = f (x - z, y - z) := by
    intro x y z
    change f (x, 0) + f (0, y) + -(f (z, 0) + f (0, z)) = _
    rw [← sub_eq_add_neg, ← map_add, ← map_add, ← map_sub]
    simp
  refine ⟨A, B, C, ?_, ?_⟩
  · intro x
    change A x + B x + -(A x + B x) = 0
    exact add_neg_cancel _
  · intro x hx y hy z hz
    rw [hrep, hrep]
    apply hf
    exact ⟨z, hz, by simpa using hx, by simpa using hy⟩

private theorem separating_minima {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {a b c : V d} {A B C : V d →ₗ[ℝ] ℝ}
    (hsep : ∀ x ∈ interior K, ∀ y ∈ interior K, ∀ z ∈ interior K,
      A a + B b + C c < A x + B y + C z) :
    ∃ m n l : ℝ,
      (∀ x ∈ K, m ≤ A x) ∧ (∀ x ∈ K, n ≤ B x) ∧
      (∀ x ∈ K, l ≤ C x) ∧ A a + B b + C c ≤ m + n + l := by
  have hA := A.continuous_of_finiteDimensional
  have hB := B.continuous_of_finiteDimensional
  have hC := C.continuous_of_finiteDimensional
  obtain ⟨x, hx, hxmin⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hA.continuousOn
  obtain ⟨y, hy, hymin⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hB.continuousOn
  obtain ⟨z, hz, hzmin⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hC.continuousOn
  refine ⟨A x, B y, C z, fun _ h => hxmin h, fun _ h => hymin h,
    fun _ h => hzmin h, ?_⟩
  let s := A a + B b + C c
  have hext : ∀ f : V d → ℝ, Continuous f →
      (∀ w ∈ interior K, s ≤ f w) → ∀ w ∈ K, s ≤ f w := by
    intro f hf h w hw
    have hs : K ⊆ {v | s ≤ f v} :=
      body_extend hK (isClosed_le continuous_const hf) (fun v hv => h v hv)
    exact hs hw
  have h1 : ∀ v ∈ interior K, ∀ w ∈ interior K, s ≤ A x + B v + C w := by
    intro v hv w hw
    exact hext (fun u => A u + B v + C w)
      ((hA.add continuous_const).add continuous_const)
      (fun u hu => (hsep u hu v hv w hw).le) x hx
  have h2 : ∀ w ∈ interior K, s ≤ A x + B y + C w := by
    intro w hw
    exact hext (fun v => A x + B v + C w)
      ((continuous_const.add hB).add continuous_const)
      (fun v hv => h1 v hv w hw) y hy
  exact hext (fun w => A x + B y + C w) (continuous_const.add hC) h2 z hz

private theorem center_differences {d : ℕ} {K : Set (V d)}
    {a b c : V d} {A B C : V d →ₗ[ℝ] ℝ}
    (hs : ∀ x, A x + B x + C x = 0)
    (hsep : ∀ x ∈ interior K, ∀ y ∈ interior K, ∀ z ∈ interior K,
      A a + B b + C c < A x + B y + C z)
    (hab : ¬ Gap K a b) (hac : ¬ Gap K a c) (hbc : ¬ Gap K b c) :
    A a < A b ∧ A a < A c ∧ B b < B a ∧ B b < B c ∧
      C c < C a ∧ C c < C b := by
  obtain ⟨x, hax, hbx⟩ := pair_translate hab
  obtain ⟨y, hay, hcy⟩ := pair_translate hac
  obtain ⟨z, hbz, hcz⟩ := pair_translate hbc
  have h1 := hsep _ hbz _ hbz _ hcz
  have h2 := hsep _ hcz _ hbz _ hcz
  have h3 := hsep _ hay _ hay _ hcy
  have h4 := hsep _ hay _ hcy _ hcy
  have h5 := hsep _ hax _ hbx _ hax
  have h6 := hsep _ hax _ hbx _ hbx
  simp only [map_add] at h1 h2 h3 h4 h5 h6
  exact ⟨by linarith only [h1, hs z], by linarith only [h2, hs z],
    by linarith only [h3, hs y], by linarith only [h4, hs y],
    by linarith only [h5, hs x], by linarith only [h6, hs x]⟩

private theorem split_plane {d : ℕ} (q : V d →ₗ[ℝ] V 2) (o : V 2)
    (a b c : V d) (P Q R : V 2)
    (hb : q (b - a) = Q - P) (hc : q (c - a) = R - P)
    (hdet : (Q - P) 0 * (R - P) 1 - (R - P) 0 * (Q - P) 1 ≠ 0) :
    ∃ (Φ : Frame d) (t : PlaneSpace d),
      (∀ x, (Φ x).1 = q x + o) ∧
      Φ a + t = (P, 0) ∧ Φ b + t = (Q, 0) ∧ Φ c + t = (R, 0) := by
  let U := Q - P
  let W := R - P
  let δ := U 0 * W 1 - W 0 * U 1
  have hδ : δ ≠ 0 := hdet
  let e₀ : V 2 →ₗ[ℝ] ℝ := LinearMap.proj 0
  let e₁ : V 2 →ₗ[ℝ] ℝ := LinearMap.proj 1
  let f : V 2 →ₗ[ℝ] ℝ := δ⁻¹ • (W 1 • e₀ - W 0 • e₁)
  let g : V 2 →ₗ[ℝ] ℝ := δ⁻¹ • (U 0 • e₁ - U 1 • e₀)
  have hf : ∀ y, f y = (W 1 * y 0 - W 0 * y 1) / δ := by
    intro y
    rw [div_eq_inv_mul]
    rfl
  have hg : ∀ y, g y = (U 0 * y 1 - U 1 * y 0) / δ := by
    intro y
    rw [div_eq_inv_mul]
    rfl
  let j : V 2 →ₗ[ℝ] V d := f.smulRight (b - a) + g.smulRight (c - a)
  have hj' : ∀ y, j y = f y • (b - a) + g y • (c - a) := fun _ => rfl
  have hj : ∀ y, q (j y) = y := by
    intro y
    rw [hj', map_add, map_smul, map_smul, hb, hc]
    change f y • U + g y • W = y
    rw [hf, hg]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hδ).mpr
    dsimp [δ]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> ring
  have hju : j U = b - a := by
    have hfu : f U = 1 := by
      rw [hf]
      apply (div_eq_iff hδ).mpr
      dsimp [δ]
      ring
    have hgu : g U = 0 := by
      rw [hg, show U 0 * U 1 - U 1 * U 0 = 0 by ring, zero_div]
    rw [hj', hfu, hgu, one_smul, zero_smul, add_zero]
  have hjw : j W = c - a := by
    have hfw : f W = 0 := by
      rw [hf, show W 1 * W 0 - W 0 * W 1 = 0 by ring, zero_div]
    have hgw : g W = 1 := by
      rw [hg]
      apply (div_eq_iff hδ).mpr
      dsimp [δ]
      ring
    rw [hj', hfw, hgw, zero_smul, one_smul, zero_add]
  obtain ⟨Φ, hfst, hdir⟩ :=
    split_coordinates (n := 2) (by simp [V]) q j hj o
  let t : PlaneSpace d := (P, 0) - Φ a
  have hbase : Φ a + t = (P, 0) := by dsimp [t]; abel
  have hshift : ∀ y : V 2, Φ (a + j y) + t = (P + y, 0) := by
    intro y
    rw [hdir]
    apply Prod.ext
    · change (Φ a).1 + y + (P - (Φ a).1) = P + y
      abel
    · change (Φ a).2 + (0 - (Φ a).2) = 0
      abel
  refine ⟨Φ, t, hfst, hbase, ?_, ?_⟩
  · have h := hshift U
    rw [hju, show a + (b - a) = b by abel,
      show P + U = Q by dsimp [U]; abel] at h
    exact h
  · have h := hshift W
    rw [hjw, show a + (c - a) = c by abel,
      show P + W = R by dsimp [W]; abel] at h
    exact h

private theorem center_det (u v w r : ℝ) :
    (centerB v r - centerA u r) 0 * (centerC w r - centerA u r) 1 -
      (centerC w r - centerA u r) 0 * (centerB v r - centerA u r) 1 =
      r ^ 2 * determinant u v w := by
  change (r * (1 - v) - 0) * (r * (1 - w) - r * u) -
    (r * w - 0) * (0 - r * u) = _
  unfold determinant
  ring

set_option maxHeartbeats 1000000 in
private theorem frame_exists {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a b c : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : NoTrans K a b c)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (V d)))
    (hab' : ¬ Gap K a b) (hac' : ¬ Gap K a c) (hbc' : ¬ Gap K b c) :
    ∃ (Φ : Frame d) (t : PlaneSpace d) (u v w r : ℝ),
      0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ 0 < w ∧ w < 1 ∧ 1 ≤ r ∧
      InFrame K a b c Φ t u v w r := by
  obtain ⟨A, B, C, hs, hsep⟩ := separating_forms hK hn
  obtain ⟨m, n, l, hm, hn', hl, hmin⟩ := separating_minima hK hsep
  obtain ⟨hAb, hAc, hBa, hBc, hCa, hCb⟩ :=
    center_differences hs hsep hab' hac' hbc'
  let N := -(m + n + l)
  let R := -(A a + B b + C c)
  have hN : 0 < N := by
    obtain ⟨x, hax, hbx⟩ := pair_translate hab'
    have h1 := hm _ (interior_subset hax)
    have h2 := hn' _ (interior_subset hbx)
    have h3 := hl _ (interior_subset hbx)
    rw [map_add] at h1 h2 h3
    dsimp [N]
    linarith only [h1, h2, h3, hAb, hs b, hs x]
  have hNR : N ≤ R := neg_le_neg hmin
  have hR : 0 < R := lt_of_lt_of_le hN hNR
  let r := R / N
  let u := (B a - B b) / R
  let v := (C b - C c) / R
  let w := (A c - A a) / R
  have hr : 1 ≤ r := (le_div_iff₀ hN).mpr (by simpa using hNR)
  have hu : 0 < u := div_pos (sub_pos.mpr hBa) hR
  have hv : 0 < v := div_pos (sub_pos.mpr hCb) hR
  have hw : 0 < w := div_pos (sub_pos.mpr hAc) hR
  have hu' : u < 1 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    linarith only [hCa, hs a]
  have hv' : v < 1 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    linarith only [hAb, hs b]
  have hw' : w < 1 := by
    apply (div_lt_iff₀ hR).mpr
    dsimp [R]
    linarith only [hBc, hs c]
  have hru : r * u = (B a - B b) / N := by
    dsimp only [r, u]
    field_simp
  have hrv : r * (1 - v) = (A b - A a) / N := by
    have he : R - (C b - C c) = A b - A a := by
      dsimp [R]
      linarith only [hs b]
    rw [← he]
    dsimp only [r, v]
    field_simp
    <;> ring
  have hrw : r * w = (A c - A a) / N := by
    dsimp only [r, w]
    field_simp
  have hrw' : r * (1 - w) = (B c - B b) / N := by
    have he : R - (A c - A a) = B c - B b := by
      dsimp [R]
      linarith only [hs c]
    rw [← he]
    dsimp only [r, w]
    field_simp
    <;> ring
  let q : V d →ₗ[ℝ] V 2 :=
    LinearMap.pi ![N⁻¹ • A, N⁻¹ • B]
  let o : V 2 := ![-m / N, -n / N]
  have hq0 : ∀ x, q x 0 = A x / N := by
    intro x
    rw [div_eq_inv_mul]
    rfl
  have hq1 : ∀ x, q x 1 = B x / N := by
    intro x
    rw [div_eq_inv_mul]
    rfl
  have hqb : q (b - a) = centerB v r - centerA u r := by
    funext i
    fin_cases i
    · change q (b - a) 0 = r * (1 - v) - 0
      rw [hq0, map_sub, hrv, sub_zero]
    · change q (b - a) 1 = 0 - r * u
      rw [hq1, map_sub, hru]
      ring
  have hqc : q (c - a) = centerC w r - centerA u r := by
    funext i
    fin_cases i
    · change q (c - a) 0 = r * w - 0
      rw [hq0, map_sub, hrw, sub_zero]
    · change q (c - a) 1 = r * (1 - w) - r * u
      rw [hq1, map_sub, hrw', hru]
      ring
  have hd' : (centerB v r - centerA u r) 0 *
        (centerC w r - centerA u r) 1 -
      (centerC w r - centerA u r) 0 *
        (centerB v r - centerA u r) 1 ≠ 0 := by
    rw [center_det]
    exact (mul_pos (pow_pos (by linarith : 0 < r) 2)
      (determinant_pos hu hu' hv hv' hw hw')).ne'
  obtain ⟨Φ, t, hfst, ha, hb, hc⟩ :=
    split_plane q o a b c (centerA u r) (centerB v r) (centerC w r)
      hqb hqc hd'
  refine ⟨Φ, t, u, v, w, r, hu, hu', hv, hv', hw, hw', hr,
    ?_, ha, hb, hc⟩
  intro x hx
  rw [hfst]
  change 0 ≤ q x 0 + -m / N ∧ 0 ≤ q x 1 + -n / N ∧
    q x 0 + -m / N + (q x 1 + -n / N) ≤ 1
  rw [hq0, hq1, ← add_div, ← add_div, ← add_div]
  refine ⟨div_nonneg (by linarith [hm x hx]) hN.le,
    div_nonneg (by linarith [hn' x hx]) hN.le, ?_⟩
  apply (div_le_iff₀ hN).mpr
  dsimp [N]
  linarith only [hl x hx, hs x]

private theorem common_projection_compact {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) (a b c : V d) (Φ : Frame d) (t : PlaneSpace d) :
    IsCompact (commonProjection Φ t K a b c) := by
  have hC : IsCompact (commonSet K a b c) :=
    ((shift_compact hK a).inter_right (shift_compact hK b).isClosed).inter_right
      (shift_compact hK c).isClosed
  have hΦ : Continuous Φ := affine_continuous Φ
  have ht : Continuous (coord Φ t) := hΦ.add continuous_const
  exact (hC.image ht).image continuous_snd

private theorem frame_point {d : ℕ} {K : Set (V d)}
    {Φ : Frame d} {t : PlaneSpace d} {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    {x y : V d} {p : V 2} (hx : Φ x + t = (p, 0))
    (hy : y ∈ K + {x}) :
    p 0 ≤ (coord Φ t y).1 0 ∧ p 1 ≤ (coord Φ t y).1 1 ∧
    (coord Φ t y).1 0 + (coord Φ t y).1 1 ≤ 1 + p 0 + p 1 := by
  rw [affine_shift_mem Φ t, hx] at hy
  obtain ⟨z, hz, he⟩ := hy
  have hh := hf.1 z hz
  rw [he] at hh
  change 0 ≤ (coord Φ t y).1 0 - p 0 ∧
    0 ≤ (coord Φ t y).1 1 - p 1 ∧
    (coord Φ t y).1 0 - p 0 + ((coord Φ t y).1 1 - p 1) ≤ 1 at hh
  exact ⟨by linarith [hh.1], by linarith [hh.2.1], by linarith [hh.2.2]⟩

private theorem common_subset_cap {d : ℕ} {K : Set (V d)}
    {Φ : Frame d} {t : PlaneSpace d} {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r) (hr : 1 ≤ r) :
    commonSet K a b c ⊆
      cap Φ t (commonProjection Φ t K a b c)
        (r * max (1 - v) w) (r * max u (1 - w)) (r * slack u v w r) := by
  intro y hy
  have hA := frame_point hf hf.2.1 hy.1.1
  have hB := frame_point hf hf.2.2.1 hy.1.2
  have hC := frame_point hf hf.2.2.2 hy.2
  simp only [centerA, centerB, centerC, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hA hB hC
  have hr0 : 0 < r := by linarith
  have hfirst : r * max (1 - v) w ≤ (coord Φ t y).1 0 := by
    rcases le_total (1 - v) w with h | h
    · rw [max_eq_right h]
      exact hC.1
    · rw [max_eq_left h]
      exact hB.1
  have hsecond : r * max u (1 - w) ≤ (coord Φ t y).1 1 := by
    rcases le_total u (1 - w) with h | h
    · rw [max_eq_right h]
      exact hC.2.1
    · rw [max_eq_left h]
      exact hA.2.1
  have hsum : (coord Φ t y).1 0 + (coord Φ t y).1 1 ≤
      1 + r - r * max (1 - u) v := by
    rcases le_total (1 - u) v with h | h
    · rw [max_eq_right h]
      nlinarith [hB.2.2]
    · rw [max_eq_left h]
      nlinarith [hA.2.2]
  have hsl : 1 / r + 1 - maxSum u v w ≤ slack u v w r := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left hsl hr0.le
  have hi : r * (1 / r) = 1 := by field_simp
  unfold maxSum at hm
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · nlinarith
  · exact ⟨coord Φ t y, ⟨y, hy, rfl⟩, rfl⟩

private theorem common_area_le {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r) (hr : 1 ≤ r) :
    tripleOverlap K a b c ≤
      (r * slack u v w r) ^ 2 *
        cylRatio K Φ (commonProjection Φ t K a b c) := by
  have hD := common_projection_compact hK a b c Φ t
  have hl : 0 ≤ r * slack u v w r :=
    mul_nonneg (by linarith) (le_max_left _ _)
  obtain ⟨hvol, hfin⟩ :=
    cap_volume Φ t hD (r * max (1 - v) w) (r * max u (1 - w))
      (r * slack u v w r) hl
  have hm := ENNReal.toReal_mono hfin
    (measure_mono (common_subset_cap hf hr) (μ := volume))
  rw [hvol] at hm
  unfold tripleOverlap cylRatio
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hm hK.volume_toReal_pos.le

private def rowLinks {d : ℕ} (S : Set (V d)) (p q : V d) : Set (V d) :=
  {x | x ∈ S ∧ (x + q ∈ S ∨ x + q - p ∈ S)}

private def rowTips {d : ℕ} (K : Set (V d)) (p : V d) : Set (V d) :=
  {x | x ∈ K ∧ x + p ∉ K}

private theorem rowLinks_shift {d : ℕ} (S : Set (V d)) (a b c : V d) :
    rowLinks S (b - a) (c - a) + {c} =
      ((S + {a}) ∩ (S + {c})) ∪ ((S + {b}) ∩ (S + {c})) := by
  ext x
  simp only [mem_shift, rowLinks, Set.mem_setOf_eq, Set.mem_union,
    Set.mem_inter_iff]
  rw [show x - c + (c - a) = x - a by abel,
    show x - a - (b - a) = x - b by abel]
  tauto

private theorem rowLinks_open {d : ℕ} {S : Set (V d)} (hS : IsOpen S)
    (p q : V d) : IsOpen (rowLinks S p q) := by
  have h1 : Continuous (fun x : V d => x + q) :=
    continuous_id.add continuous_const
  have h2 : Continuous (fun x : V d => x + q - p) :=
    h1.sub continuous_const
  exact hS.inter ((hS.preimage h1).union (hS.preimage h2))

private theorem real_nsmul {d : ℕ} (n : ℕ) (p : V d) :
    n • p = (n : ℝ) • p := by
  induction n with
  | zero => rw [zero_smul, Nat.cast_zero, zero_smul]
  | succ n ih =>
    rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]

private theorem convex_first_step {d : ℕ} {S : Set (V d)}
    (hS : Convex ℝ S) {x p : V d} {n : ℕ} (hn : 0 < n)
    (hx : x ∈ S) (hy : x + n • p ∈ S) : x + p ∈ S := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let t := 1 / (n : ℝ)
  have ht : 0 ≤ t := div_nonneg zero_le_one hn0.le
  have ht' : t ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
  have hmul : t * (n : ℝ) = 1 := div_mul_cancel₀ _ hn0.ne'
  have hsum : 1 - t + t = 1 := by ring
  have h := hS hx hy (sub_nonneg.mpr ht') ht hsum
  have he : (1 - t) • x + t • (x + n • p) = x + p := by
    rw [smul_add, ← add_assoc, ← add_smul, hsum, one_smul,
      real_nsmul n p, smul_smul, hmul, one_smul]
  rwa [he] at h

private theorem rowLinks_unique {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {a b c : V d} (hn : NoTrans K a b c)
    {x : V d} {n : ℕ} (hn' : 0 < n)
    (hx : x ∈ rowLinks (interior K) (b - a) (c - a)) :
    x + n • (b - a) ∉ rowLinks (interior K) (b - a) (c - a) := by
  intro hy
  let p := b - a
  let q := c - a
  change x ∈ interior K ∧
    (x + q ∈ interior K ∨ x + q - p ∈ interior K) at hx
  change x + n • p ∈ interior K ∧
    (x + n • p + q ∈ interior K ∨ x + n • p + q - p ∈ interior K) at hy
  have hp : x + p ∈ interior K :=
    convex_first_step hK.convex.interior hn' hx.1 hy.1
  have hq : x + q ∈ interior K := by
    rcases hx.2 with h | h
    · exact h
    · have hu : x + q - p + p ∈ interior K := by
        rcases hy.2 with h' | h'
        · apply convex_first_step hK.convex.interior (Nat.succ_pos n) h
          rw [succ_nsmul]
          rwa [show x + q - p + (n • p + p) = x + n • p + q by abel]
        · apply convex_first_step hK.convex.interior hn' h
          rwa [show x + q - p + n • p = x + n • p + q - p by abel]
      rwa [sub_add_cancel] at hu
  apply hn (x - a)
  refine ⟨?_, ?_, ?_⟩
  · rw [show a + (x - a) = x by abel]
    exact hx.1
  · rw [show b + (x - a) = x + p by dsimp [p]; abel]
    exact hp
  · rw [show c + (x - a) = x + q by dsimp [q]; abel]
    exact hq

private theorem last_nat_step (P : ℕ → Prop) (h0 : P 0)
    (hex : ∃ n, ¬ P n) : ∃ n, P n ∧ ¬ P (n + 1) := by
  by_contra h
  have hall : ∀ n, P n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      by_contra h'
      exact h ⟨n, ih, h'⟩
  obtain ⟨n, hn⟩ := hex
  exact hn (hall n)

private theorem reach_row_tip {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {p : V d} (hp : p ≠ 0)
    {x : V d} (hx : x ∈ K) :
    ∃ n : ℕ, x + n • p ∈ rowTips K p := by
  obtain ⟨y, hy, hmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty continuous_norm.continuousOn
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  obtain ⟨m, hm⟩ := exists_nat_gt ((‖y‖ + ‖x‖) / ‖p‖)
  have hout : x + m • p ∉ K := by
    intro h
    have hu : ‖x + m • p‖ ≤ ‖y‖ := hmax h
    have ht := norm_sub_le (x + m • p) x
    have he : ‖m • p‖ = (m : ℝ) * ‖p‖ := by
      rw [real_nsmul m p, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
    rw [show x + m • p - x = m • p by abel, he] at ht
    have hgt := (div_lt_iff₀ hpn).mp hm
    linarith
  obtain ⟨n, hn, hn'⟩ :=
    last_nat_step (fun i => x + i • p ∈ K) (by simpa using hx) ⟨m, hout⟩
  refine ⟨n, hn, ?_⟩
  intro h
  apply hn'
  rw [succ_nsmul, ← add_assoc]
  exact h

private theorem real_measure_split {d : ℕ} {A B : Set (V d)}
    (hA : volume A ≠ ⊤) (hB : MeasurableSet B) (hs : B ⊆ A) :
    (volume (A \ B)).toReal + (volume B).toReal = (volume A).toReal := by
  have hd : Disjoint (A \ B) B := Set.disjoint_left.mpr fun _ h h' => h.2 h'
  have he : (A \ B) ∪ B = A := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hs h
    · intro h
      by_cases h' : x ∈ B
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
  have h1 : volume (A \ B) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hA))
  have h2 : volume B ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hs) (lt_top_iff_ne_top.mpr hA))
  rw [← ENNReal.toReal_add h1 h2, ← measure_union hd hB, he]

private theorem shifted_interior_ae {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) (a : V d) :
    ∀ᵐ x ∂volume, x ∈ interior K + {a} ↔ x ∈ K + {a} := by
  apply ae_iff.mpr
  apply measure_mono_null (t := frontier K + {a})
  · intro x hx
    rw [mem_shift, hK.frontier_eq_sdiff]
    have h : ¬ (x ∈ interior K + {a} ↔ x ∈ K + {a}) := hx
    rw [mem_shift, mem_shift] at h
    constructor
    · by_contra h'
      exact h ⟨fun hi => interior_subset hi, fun hk => (h' hk).elim⟩
    · intro hi
      exact h ⟨fun _ => interior_subset hi, fun _ => hi⟩
  · rw [shift_volume, hK.volume_frontier_zero]

private theorem rowLinks_mass {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) (a b c : V d) :
    (volume (rowLinks (interior K) (b - a) (c - a))).toReal +
      (volume (commonSet K a b c)).toReal =
      (volume ((K + {a}) ∩ (K + {c}))).toReal +
      (volume ((K + {b}) ∩ (K + {c}))).toReal := by
  let A := (K + {a}) ∩ (K + {c})
  let B := (K + {b}) ∩ (K + {c})
  let J := rowLinks (interior K) (b - a) (c - a)
  have he : volume (J + {c}) = volume (A ∪ B) := by
    unfold J
    rw [rowLinks_shift]
    apply measure_congr
    filter_upwards [shifted_interior_ae hK a, shifted_interior_ae hK b,
      shifted_interior_ae hK c] with x ha hb hc
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, ha, hb, hc]
  rw [shift_volume] at he
  have hi : A ∩ B = commonSet K a b c := by
    ext x
    simp only [A, B, commonSet, Set.mem_inter_iff]
    tauto
  have hBm : MeasurableSet B :=
    (shift_compact hK b).isClosed.measurableSet.inter
      (shift_compact hK c).isClosed.measurableSet
  have hfin : volume (K + {c}) < ⊤ := (shift_compact hK c).measure_lt_top
  have hA : volume A ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (show A ⊆ K + {c} from fun _ h => h.2)) hfin).ne
  have hB : volume B ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (show B ⊆ K + {c} from fun _ h => h.2)) hfin).ne
  have hJ : volume J ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (show J ⊆ K from fun _ h => interior_subset h.1))
    hK.volume_lt_top).ne
  have hC : volume (commonSet K a b c) ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (show commonSet K a b c ⊆ K + {c} from fun _ h => h.2))
    hfin).ne
  have h := measure_union_add_inter A hBm (μ := volume)
  rw [← he, hi] at h
  change (volume J).toReal + (volume (commonSet K a b c)).toReal =
    (volume A).toReal + (volume B).toReal
  rw [← ENNReal.toReal_add hJ hC, ← ENNReal.toReal_add hA hB, h]

private theorem rowTips_mass {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) (a b : V d) :
    (volume (rowTips K (b - a))).toReal +
      (volume ((K + {a}) ∩ (K + {b}))).toReal = (volume K).toReal := by
  let H := K ∩ (K + {a - b})
  have hm : MeasurableSet H :=
    hK.isClosed.measurableSet.inter (shift_compact hK (a - b)).isClosed.measurableSet
  have he : rowTips K (b - a) = K \ H := by
    ext x
    simp only [rowTips, H, Set.mem_setOf_eq, Set.mem_sdiff,
      Set.mem_inter_iff, mem_shift]
    rw [show x - (a - b) = x + (b - a) by abel]
    tauto
  have hshift : H + {b} = (K + {a}) ∩ (K + {b}) := by
    ext x
    simp only [H, mem_shift, Set.mem_inter_iff]
    rw [show x - b - (a - b) = x - a by abel]
    tauto
  rw [he, ← hshift, shift_volume]
  exact real_measure_split hK.volume_lt_top.ne hm Set.inter_subset_left

private theorem pack_row_links {d : ℕ} {K J : Set (V d)}
    (hK : IsConvexBody K) (hJ : IsOpen J) (hs : J ⊆ K)
    {p : V d} (hp : p ≠ 0)
    (hu : ∀ {x : V d} {n : ℕ}, 0 < n → x ∈ J → x + n • p ∉ J) :
    ∃ W : Set (V d), MeasurableSet W ∧ W ⊆ rowTips K p ∧
      volume J ≤ volume W ∧ ∀ x ∈ W, ∃ n : ℕ, x - n • p ∈ J := by
  let R := rowTips K p
  let F : ℕ → Set (V d) := fun i => R ∩ (J + {i • p})
  let W := ⋃ i : ℕ, F i
  have hR : MeasurableSet R :=
    hK.isClosed.measurableSet.inter
      (hK.isClosed.preimage
        (show Continuous (fun x : V d => x + p) from
          continuous_id.add continuous_const)).measurableSet.compl
  have hm : ∀ i, MeasurableSet (F i) :=
    fun i => hR.inter (shift_open J hJ (i • p)).measurableSet
  have hdlt : ∀ i j : ℕ, i < j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hi hj
    have hi' : y - i • p ∈ J := mem_shift.mp hi.2
    have hj' : y - j • p ∈ J := mem_shift.mp hj.2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij.le
    have hk' : 0 < k := by omega
    apply hu hk' hj'
    rw [hk, add_smul]
    rwa [show y - (i • p + k • p) + k • p = y - i • p by abel]
  have hd : Pairwise (fun i j : ℕ => Disjoint (F i) (F j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdlt i j h
    · exact (hdlt j i h).symm
  refine ⟨W, MeasurableSet.iUnion hm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.1
  · have hsub : J ⊆ ⋃ i : ℕ, (F i + {-(i • p)}) := by
      intro x hx
      obtain ⟨i, hi⟩ := reach_row_tip hK hp (hs hx)
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [mem_shift, sub_neg_eq_add]
      exact ⟨hi, x, hx, i • p, rfl, rfl⟩
    calc
      volume J ≤ volume (⋃ i : ℕ, (F i + {-(i • p)})) := measure_mono hsub
      _ ≤ ∑' i : ℕ, volume (F i + {-(i • p)}) := measure_iUnion_le _
      _ = ∑' i : ℕ, volume (F i) := by simp only [shift_volume]
      _ = volume W := (measure_iUnion hd hm).symm
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, mem_shift.mp hi.2⟩

private theorem euler_remainder {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {a b c : V d} (hab : a ≠ b)
    (hn : NoTrans K a b c) :
    ∃ E : Set (V d), MeasurableSet E ∧ E ⊆ K ∧
      (∀ x ∈ K, (∀ i : ℤ, x + i • (b - a) + (c - a) ∉ K) →
        ∃ n : ℕ, x + n • (b - a) ∈ E) ∧
      pairs K a b c + (volume E).toReal / (volume K).toReal ≤
        1 + tripleOverlap K a b c := by
  let p := b - a
  let q := c - a
  let J := rowLinks (interior K) p q
  let R := rowTips K p
  have hp : p ≠ 0 := sub_ne_zero.mpr hab.symm
  have hJ : IsOpen J := rowLinks_open isOpen_interior p q
  have hJK : J ⊆ K := fun _ h => interior_subset h.1
  have hRK : R ⊆ K := fun _ h => h.1
  have hR : MeasurableSet R :=
    hK.isClosed.measurableSet.inter
      (hK.isClosed.preimage
        (show Continuous (fun x : V d => x + p) from
          continuous_id.add continuous_const)).measurableSet.compl
  obtain ⟨W, hW, hWR, hJW, hw⟩ :=
    pack_row_links hK hJ hJK hp (fun h hx => rowLinks_unique hK hn h hx)
  let E := R \ W
  refine ⟨E, hR.inter hW.compl, fun _ h => hRK h.1, ?_, ?_⟩
  · intro x hx htop
    obtain ⟨n, hn'⟩ := reach_row_tip hK hp hx
    refine ⟨n, hn', ?_⟩
    intro hxW
    obtain ⟨m, hm⟩ := hw _ hxW
    change x + n • p - m • p ∈ interior K ∧
      (x + n • p - m • p + q ∈ interior K ∨
        x + n • p - m • p + q - p ∈ interior K) at hm
    rcases hm.2 with h | h
    · apply htop ((n : ℤ) - m)
      change x + ((n : ℤ) - m) • p + q ∈ K
      rw [sub_smul]
      simp only [natCast_zsmul]
      rw [show x + (n • p - m • p) + q = x + n • p - m • p + q by abel]
      exact interior_subset h
    · apply htop ((n : ℤ) - m - 1)
      change x + ((n : ℤ) - m - 1) • p + q ∈ K
      rw [sub_smul, sub_smul, one_smul]
      simp only [natCast_zsmul]
      rw [show x + (n • p - m • p - p) + q =
        x + n • p - m • p + q - p by abel]
      exact interior_subset h
  · have hRf : volume R ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hRK) hK.volume_lt_top).ne
    have hWf : volume W ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.Subset.trans hWR hRK))
        hK.volume_lt_top).ne
    have hsplit : (volume E).toReal + (volume W).toReal = (volume R).toReal :=
      real_measure_split hRf hW hWR
    have hle : (volume J).toReal ≤ (volume W).toReal :=
      ENNReal.toReal_mono hWf hJW
    have hrow : (volume R).toReal +
        (volume ((K + {a}) ∩ (K + {b}))).toReal = (volume K).toReal :=
      rowTips_mass hK a b
    have hband : (volume J).toReal +
        (volume (commonSet K a b c)).toReal =
        (volume ((K + {a}) ∩ (K + {c}))).toReal +
        (volume ((K + {b}) ∩ (K + {c}))).toReal :=
      rowLinks_mass hK a b c
    have hraw : (volume ((K + {a}) ∩ (K + {b}))).toReal +
        (volume ((K + {a}) ∩ (K + {c}))).toReal +
        (volume ((K + {b}) ∩ (K + {c}))).toReal + (volume E).toReal ≤
        (volume K).toReal + (volume (commonSet K a b c)).toReal := by
      linarith only [hsplit, hle, hrow, hband]
    have hdiv := div_le_div_of_nonneg_right hraw hK.volume_toReal_pos.le
    rw [add_div, add_div, add_div, add_div, div_self hK.volume_toReal_pos.ne'] at hdiv
    exact hdiv

private theorem frame_direction {d : ℕ} {Φ : Frame d} {t : PlaneSpace d}
    {a b : V d} {P Q : V 2}
    (ha : Φ a + t = (P, 0)) (hb : Φ b + t = (Q, 0)) :
    (Φ.linear (b - a)).1 = Q - P := by
  have h := Φ.map_vadd a (b - a)
  simp only [vadd_eq_add, sub_add_cancel] at h
  have he : Φ.linear (b - a) = (Q, 0) - (P, 0) := by
    rw [← hb, ← ha, h]
    abel
  rw [he]
  rfl

private theorem frame_height {d : ℕ} {K : Set (V d)}
    {Φ : Frame d} {t : PlaneSpace d} {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r) :
    ∃ f : V d →ₗ[ℝ] ℝ, f (b - a) = 0 ∧ 0 < f (c - a) := by
  let U := centerB v r - centerA u r
  let W := centerC w r - centerA u r
  let L : V d →ₗ[ℝ] V 2 :=
    (LinearMap.fst ℝ (V 2) (V (d - 2))).comp Φ.linear.toLinearMap
  let f : V d →ₗ[ℝ] ℝ :=
    U 0 • ((LinearMap.proj 1 : V 2 →ₗ[ℝ] ℝ).comp L) -
    U 1 • ((LinearMap.proj 0 : V 2 →ₗ[ℝ] ℝ).comp L)
  have hL : L (b - a) = U := frame_direction hf.2.1 hf.2.2.1
  have hL' : L (c - a) = W := frame_direction hf.2.1 hf.2.2.2
  refine ⟨f, ?_, ?_⟩
  · change U 0 * L (b - a) 1 - U 1 * L (b - a) 0 = 0
    rw [hL]
    ring
  · change 0 < U 0 * L (c - a) 1 - U 1 * L (c - a) 0
    rw [hL', mul_comm (U 1) (W 0)]
    dsimp only [U, W]
    rw [center_det]
    exact mul_pos (pow_pos (by linarith : 0 < r) 2)
      (determinant_pos hu hu' hv hv' hw hw')

private theorem top_row_cover {d : ℕ} {K E : Set (V d)}
    (hK : IsConvexBody K) {p q : V d}
    (f : V d →ₗ[ℝ] ℝ) (hp : f p = 0) (hq : 0 < f q)
    (he : ∀ x ∈ K, (∀ i : ℤ, x + i • p + q ∉ K) →
      ∃ n : ℕ, x + n • p ∈ E) :
    ∀ x ∈ K, ∃ i j : ℤ, x + i • p + j • q ∈ E := by
  obtain ⟨y, hy, hmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty f.continuous_of_finiteDimensional.continuousOn
  intro x hx
  let P : ℕ → Prop := fun n => ∃ i : ℤ, x + i • p + n • q ∈ K
  have h0 : P 0 := ⟨0, by simpa using hx⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((f y - f x) / f q)
  have hout : ¬ P m := by
    rintro ⟨i, hi⟩
    have h : f (x + i • p + m • q) ≤ f y := hmax hi
    rw [map_add, map_add, map_zsmul, map_nsmul, hp, smul_zero,
      add_zero, nsmul_eq_mul] at h
    have hm' := (div_lt_iff₀ hq).mp hm
    linarith
  obtain ⟨n, ⟨i, hi⟩, hnext⟩ := last_nat_step P h0 ⟨m, hout⟩
  have htop : ∀ j : ℤ, x + i • p + n • q + j • p + q ∉ K := by
    intro j hj
    apply hnext
    refine ⟨i + j, ?_⟩
    rw [add_smul, succ_nsmul]
    rwa [show x + (i • p + j • p) + (n • q + q) =
      x + i • p + n • q + j • p + q by abel]
  obtain ⟨k, hk⟩ := he _ hi htop
  refine ⟨i + k, n, ?_⟩
  rw [add_smul]
  simp only [natCast_zsmul]
  rwa [show x + (i • p + k • p) + n • q =
    x + i • p + n • q + k • p by abel]

private abbrev Grid := Fin 2 → ℤ

private noncomputable def gridVec (k : Grid) : V 2 :=
  fun i => (k i : ℝ)

private def openCell : Set (V 2) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

private theorem openCell_open : IsOpen openCell := by
  have h0 : Continuous (fun x : V 2 => x 0) := continuous_apply _
  have h1 : Continuous (fun x : V 2 => x 1) := continuous_apply _
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter
        (isOpen_lt h1 continuous_const)))

private theorem openCell_unique {x : V 2} {i j : Grid}
    (hi : x - gridVec i ∈ openCell) (hj : x - gridVec j ∈ openCell) :
    i = j := by
  have hcoord : ∀ k : Fin 2, 0 < x k - (i k : ℝ) ∧
      x k - (i k : ℝ) < 1 ∧ 0 < x k - (j k : ℝ) ∧
      x k - (j k : ℝ) < 1 := by
    intro k
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · exact ⟨hi.1, hi.2.1, hj.1, hj.2.1⟩
    · exact ⟨hi.2.2.1, hi.2.2.2, hj.2.2.1, hj.2.2.2⟩
  funext k
  obtain ⟨h1, h2, h3, h4⟩ := hcoord k
  have ha : i k < j k + 1 := by
    have hh : (i k : ℝ) < (j k : ℝ) + 1 := by linarith
    exact_mod_cast hh
  have hb : j k < i k + 1 := by
    have hh : (j k : ℝ) < (i k : ℝ) + 1 := by linarith
    exact_mod_cast hh
  omega

private theorem cell_cover_volume {S : Set (V 2)} (hS : MeasurableSet S)
    (hcover : ∀ x ∈ openCell, ∃ k : Grid, x + gridVec k ∈ S) :
    volume openCell ≤ volume S := by
  let F : Grid → Set (V 2) := fun k => S ∩ (openCell + {gridVec k})
  have hm : ∀ k, MeasurableSet (F k) :=
    fun k => hS.inter (shift_open _ openCell_open (gridVec k)).measurableSet
  have hd : Pairwise (fun i j : Grid => Disjoint (F i) (F j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (openCell_unique (mem_shift.mp hi.2) (mem_shift.mp hj.2))
  have hs : openCell ⊆ ⋃ k : Grid, F k + {-gridVec k} := by
    intro x hx
    obtain ⟨k, hk⟩ := hcover x hx
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [mem_shift, sub_neg_eq_add]
    exact ⟨hk, x, hx, gridVec k, rfl, rfl⟩
  calc
    volume openCell ≤ volume (⋃ k : Grid, F k + {-gridVec k}) :=
      measure_mono hs
    _ ≤ ∑' k : Grid, volume (F k + {-gridVec k}) := measure_iUnion_le _
    _ = ∑' k : Grid, volume (F k) := by simp only [shift_volume]
    _ = volume (⋃ k : Grid, F k) := (measure_iUnion hd hm).symm
    _ ≤ volume S := by
      apply measure_mono
      intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact hk.1

private theorem triangle_body : IsConvexBody stdTriangle2D := by
  refine ⟨?_, triangle_compact, ?_⟩
  · intro x hx y hy u v hu hv huv
    change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
    change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 at hy
    change 0 ≤ u * x 0 + v * y 0 ∧ 0 ≤ u * x 1 + v * y 1 ∧
      u * x 0 + v * y 0 + (u * x 1 + v * y 1) ≤ 1
    exact ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),
      add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1),
      by linarith [mul_le_mul_of_nonneg_left hx.2.2 hu,
        mul_le_mul_of_nonneg_left hy.2.2 hv]⟩
  · let U := {x : V 2 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
    have h0 : Continuous (fun x : V 2 => x 0) := continuous_apply _
    have h1 : Continuous (fun x : V 2 => x 1) := continuous_apply _
    have ho : IsOpen U := (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter
        (isOpen_lt (h0.add h1) continuous_const))
    have hs : U ⊆ stdTriangle2D :=
      fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
    refine ⟨![1 / 4, 1 / 4], interior_maximal hs ho ?_⟩
    change (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) + 1 / 4 < 1
    norm_num

private theorem triangle_interior_strict {x : V 2}
    (hx : x ∈ interior stdTriangle2D) :
    0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  let f : ℝ → V 2 := fun t => x + t • (![1, 1] : V 2)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen (f ⁻¹' interior stdTriangle2D) :=
    isOpen_interior.preimage hf
  have hzero : (0 : ℝ) ∈ f ⁻¹' interior stdTriangle2D := by
    change x + (0 : ℝ) • (![1, 1] : V 2) ∈ interior stdTriangle2D
    simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hzero
  have hp : f (ε / 2) ∈ stdTriangle2D := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith : 0 < ε / 2)]
    linarith
  have hn : f (-(ε / 2)) ∈ stdTriangle2D := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (by linarith : 0 < ε / 2)]
    linarith
  have h0 : 0 ≤ x 0 + -(ε / 2) * 1 := hn.1
  have h1 : 0 ≤ x 1 + -(ε / 2) * 1 := hn.2.1
  have h2 : x 0 + ε / 2 * 1 + (x 1 + ε / 2 * 1) ≤ 1 := hp.2.2
  exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def scalarPlane (l : ℝ) : V 2 →ₗ[ℝ] V 2 :=
  l • (LinearMap.id : V 2 →ₗ[ℝ] V 2)

private theorem scalarPlane_volume (S : Set (V 2)) (l : ℝ) :
    volume (scalarPlane l '' S) = ENNReal.ofReal (l ^ 2) * volume S := by
  have hd : LinearMap.det (scalarPlane l) = l ^ 2 := by
    rw [scalarPlane, LinearMap.det_smul, LinearMap.det_id]
    simp [V]
  rw [Measure.addHaar_image_linearMap, hd, abs_of_nonneg (sq_nonneg l)]

private theorem cell_triangle_bound :
    volume stdTriangle2D + volume stdTriangle2D ≤ volume openCell := by
  let I := interior stdTriangle2D
  let J := (scalarPlane (-1) '' I) + {(![1, 1] : V 2)}
  have hI : volume I = volume stdTriangle2D := triangle_body.volume_interior_eq
  have hJ : volume J = volume stdTriangle2D := by
    unfold J
    rw [shift_volume, scalarPlane_volume, hI]
    norm_num
  have hrefl : ∀ x ∈ J, 0 < x 0 ∧ x 0 < 1 ∧
      0 < x 1 ∧ x 1 < 1 ∧ 1 < x 0 + x 1 := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    have he : z = (![1, 1] : V 2) := hz
    subst z
    obtain ⟨h0, h1, hs⟩ := triangle_interior_strict hy
    change 0 < -1 * y 0 + 1 ∧ -1 * y 0 + 1 < 1 ∧
      0 < -1 * y 1 + 1 ∧ -1 * y 1 + 1 < 1 ∧
      1 < -1 * y 0 + 1 + (-1 * y 1 + 1)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hd : Disjoint J I := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (hrefl x hx).2.2.2.2.not_ge (triangle_interior_strict hy).2.2.le
  have hs : J ∪ I ⊆ openCell := by
    rintro x (hx | hx)
    · obtain ⟨h0, h1, h2, h3, _⟩ := hrefl x hx
      exact ⟨h0, h1, h2, h3⟩
    · obtain ⟨h0, h1, h2⟩ := triangle_interior_strict hx
      exact ⟨h0, by linarith, h1, by linarith⟩
  have hm := measure_mono hs (μ := volume)
  rw [measure_union hd isOpen_interior.measurableSet, hJ, hI] at hm
  exact hm

private noncomputable def planarTriangle (o : V 2) (l : ℝ) : Set (V 2) :=
  (scalarPlane l '' stdTriangle2D) + {o}

private theorem planarTriangle_compact (o : V 2) (l : ℝ) :
    IsCompact (planarTriangle o l) := by
  have he : planarTriangle o l =
      (fun x : V 2 => scalarPlane l x + o) '' stdTriangle2D := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
      have he : z = o := hz
      subst z
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, o, rfl, rfl⟩
  rw [he]
  exact triangle_compact.image
    ((scalarPlane l).continuous_of_finiteDimensional.add continuous_const)

private theorem planarTriangle_volume (o : V 2) (l : ℝ) :
    (volume (planarTriangle o l)).toReal =
      l ^ 2 * (volume stdTriangle2D).toReal := by
  rw [planarTriangle, shift_volume, scalarPlane_volume, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg l)]

private theorem planarTriangle_mem {x o : V 2} {l : ℝ} (hl : 0 ≤ l)
    (h0 : o 0 ≤ x 0) (h1 : o 1 ≤ x 1)
    (hs : x 0 + x 1 ≤ o 0 + o 1 + l) :
    x ∈ planarTriangle o l := by
  obtain ⟨q, hq, he⟩ := (triangle_dilate x (o 0) (o 1) l hl).mp ⟨h0, h1, hs⟩
  have ho : (![o 0, o 1] : V 2) = o := by
    funext i
    fin_cases i <;> rfl
  rw [ho, add_comm] at he
  exact ⟨_, ⟨q, hq, rfl⟩, o, rfl, he⟩

private theorem planarTriangle_neg_mem {x o : V 2} {l : ℝ} (hl : 0 ≤ l)
    (h0 : x 0 ≤ o 0) (h1 : x 1 ≤ o 1)
    (hs : o 0 + o 1 - l ≤ x 0 + x 1) :
    x ∈ planarTriangle o (-l) := by
  have hm : o - x ∈ planarTriangle (0 : V 2) l := by
    apply planarTriangle_mem hl
    · change 0 ≤ o 0 - x 0
      linarith
    · change 0 ≤ o 1 - x 1
      linarith
    · change o 0 - x 0 + (o 1 - x 1) ≤ 0 + 0 + l
      linarith
  rw [planarTriangle, mem_shift, sub_zero] at hm
  obtain ⟨q, hq, he⟩ := hm
  change l • q = o - x at he
  refine ⟨_, ⟨q, hq, rfl⟩, o, rfl, ?_⟩
  change (-l) • q + o = x
  rw [neg_smul, he]
  abel

private theorem convex_wall {C : Set (V 2)} (hC : Convex ℝ C)
    {i : Fin 2} {z : ℝ} (havoid : ∀ x ∈ C, x i ≠ z)
    {p : V 2} (hp : p ∈ C) (hp' : z < p i) :
    ∀ x ∈ C, z < x i := by
  intro x hx
  by_contra! h
  have hd : 0 < p i - x i := by linarith
  let t := (z - x i) / (p i - x i)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : t * (p i - x i) = z - x i := div_mul_cancel₀ _ hd.ne'
  have hm := hC hx hp (sub_nonneg.mpr ht') ht (show 1 - t + t = 1 by ring)
  apply havoid _ hm
  change (1 - t) * x i + t * p i = z
  linarith

private theorem missing_wall {x y : V 2}
    (h : ∀ k : Grid, y - (x + gridVec k) ∉ stdTriangle2D)
    (i : Fin 2) (m : ℤ) : y i ≠ x i + (m : ℝ) := by
  intro he
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · let n := ⌊y 1 - x 1⌋
    have hn : (n : ℝ) ≤ y 1 - x 1 := Int.floor_le _
    have hn' : y 1 - x 1 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    apply h ![m, n]
    change 0 ≤ y 0 - (x 0 + (m : ℝ)) ∧
      0 ≤ y 1 - (x 1 + (n : ℝ)) ∧
      y 0 - (x 0 + (m : ℝ)) + (y 1 - (x 1 + (n : ℝ))) ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩
  · let n := ⌊y 0 - x 0⌋
    have hn : (n : ℝ) ≤ y 0 - x 0 := Int.floor_le _
    have hn' : y 0 - x 0 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    apply h ![n, m]
    change 0 ≤ y 0 - (x 0 + (n : ℝ)) ∧
      0 ≤ y 1 - (x 1 + (m : ℝ)) ∧
      y 0 - (x 0 + (n : ℝ)) + (y 1 - (x 1 + (m : ℝ))) ≤ 1
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem missing_representative {C : Set (V 2)}
    (hC : Convex ℝ C) {p q z : V 2} (hp : p ∈ C) (hq : q ∈ C) (hz : z ∈ C)
    {x : V 2}
    (h : ∀ y ∈ C, ∀ k : Grid, y - (x + gridVec k) ∉ stdTriangle2D) :
    ∃ k : Grid, p 0 ≤ (x + gridVec k) 0 ∧ q 1 ≤ (x + gridVec k) 1 ∧
      (x + gridVec k) 0 + (x + gridVec k) 1 ≤ 1 + (z 0 + z 1) := by
  let m := ⌊p 0 - x 0⌋
  let n := ⌊q 1 - x 1⌋
  have hm : (m : ℝ) ≤ p 0 - x 0 := Int.floor_le _
  have hn : (n : ℝ) ≤ q 1 - x 1 := Int.floor_le _
  have hm' : p 0 - x 0 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hn' : q 1 - x 1 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have h0 : x 0 + (m : ℝ) < p 0 :=
    lt_of_le_of_ne (by linarith) (missing_wall (h p hp) 0 m).symm
  have h1 : x 1 + (n : ℝ) < q 1 :=
    lt_of_le_of_ne (by linarith) (missing_wall (h q hq) 1 n).symm
  have hz0 := convex_wall hC (i := 0) (z := x 0 + (m : ℝ))
    (fun y hy => missing_wall (h y hy) 0 m) hp h0 z hz
  have hz1 := convex_wall hC (i := 1) (z := x 1 + (n : ℝ))
    (fun y hy => missing_wall (h y hy) 1 n) hq h1 z hz
  have hs : 1 < z 0 - (x 0 + (m : ℝ)) + (z 1 - (x 1 + (n : ℝ))) := by
    by_contra! hh
    apply h z hz ![m, n]
    exact ⟨sub_nonneg.mpr hz0.le, sub_nonneg.mpr hz1.le, hh⟩
  refine ⟨![m + 1, n + 1], ?_, ?_, ?_⟩
  · change p 0 ≤ x 0 + ((m + 1 : ℤ) : ℝ)
    push_cast
    linarith
  · change q 1 ≤ x 1 + ((n + 1 : ℤ) : ℝ)
    push_cast
    linarith
  · change x 0 + ((m + 1 : ℤ) : ℝ) +
      (x 1 + ((n + 1 : ℤ) : ℝ)) ≤ 1 + (z 0 + z 1)
    push_cast
    linarith

private theorem planar_torus_bound {C E : Set (V 2)}
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (hE : MeasurableSet E)
    (harea : (volume C).toReal ≤ (volume stdTriangle2D).toReal)
    (hcov : ∀ y ∈ C, ∀ p ∈ stdTriangle2D,
      ∃ k : Grid, y - p + gridVec k ∈ E) :
    volume stdTriangle2D + volume C ≤ volume E := by
  by_cases hfin : volume E = ⊤
  · rw [hfin]
    exact le_top
  have hTfin := triangle_body.volume_lt_top.ne
  have hCfin := (hC.measure_lt_top (μ := volume)).ne
  have hreal : (volume stdTriangle2D).toReal + (volume C).toReal ≤
      (volume E).toReal → volume stdTriangle2D + volume C ≤ volume E := by
    intro h
    have hh := ENNReal.ofReal_le_ofReal h
    rw [← ENNReal.toReal_add hTfin hCfin,
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hTfin, hCfin⟩),
      ENNReal.ofReal_toReal hfin] at hh
    exact hh
  apply hreal
  by_cases hall : ∀ x ∈ openCell, ∃ k : Grid, x + gridVec k ∈ E
  · have hm := cell_triangle_bound.trans (cell_cover_volume hE hall)
    have hh := ENNReal.toReal_mono hfin hm
    rw [ENNReal.toReal_add hTfin hTfin] at hh
    linarith
  obtain ⟨p, hp, hmax₀⟩ :=
    hC.exists_isMaxOn hne (continuous_apply (0 : Fin 2)).continuousOn
  obtain ⟨q, hq, hmax₁⟩ :=
    hC.exists_isMaxOn hne (continuous_apply (1 : Fin 2)).continuousOn
  have hsum : Continuous (fun y : V 2 => y 0 + y 1) :=
    (continuous_apply _).add (continuous_apply _)
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hsum.continuousOn
  let o : V 2 := ![p 0, q 1]
  let L := p 0 + q 1 - (z 0 + z 1)
  have hL : 0 ≤ L := by
    have h0 : z 0 ≤ p 0 := hmax₀ hz
    have h1 : z 1 ≤ q 1 := hmax₁ hz
    dsimp [L]
    linarith
  have hmiss : ∀ x : V 2, (¬ ∃ k : Grid, x + gridVec k ∈ E) →
      ∃ k : Grid, p 0 ≤ (x + gridVec k) 0 ∧ q 1 ≤ (x + gridVec k) 1 ∧
      (x + gridVec k) 0 + (x + gridVec k) 1 ≤ 1 + (z 0 + z 1) := by
    intro x hx
    apply missing_representative hconv hp hq hz
    intro y hy k hk
    obtain ⟨i, hi⟩ := hcov y hy _ hk
    apply hx
    refine ⟨k + i, ?_⟩
    have hadd : gridVec (k + i) = gridVec k + gridVec i := by
      funext j
      simp [gridVec]
    rw [hadd]
    rwa [show x + (gridVec k + gridVec i) =
      y - (y - (x + gridVec k)) + gridVec i by abel]
  have hL' : L ≤ 1 := by
    by_contra! h
    apply hall
    intro x _
    by_contra hx
    obtain ⟨k, h0, h1, hs⟩ := hmiss x hx
    dsimp [L] at h
    linarith
  let H := planarTriangle o (1 - L)
  have hH : IsCompact H := planarTriangle_compact _ _
  have hcover : ∀ x ∈ openCell, ∃ k : Grid, x + gridVec k ∈ E ∪ H := by
    intro x _
    by_cases hx : ∃ k : Grid, x + gridVec k ∈ E
    · obtain ⟨k, hk⟩ := hx
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, h0, h1, hs⟩ := hmiss x hx
      refine ⟨k, Or.inr ?_⟩
      apply planarTriangle_mem (o := o) (sub_nonneg.mpr hL') h0 h1
      change (x + gridVec k) 0 + (x + gridVec k) 1 ≤
        p 0 + q 1 + (1 - L)
      calc
        _ ≤ 1 + (z 0 + z 1) := hs
        _ = _ := by
          dsimp only [L]
          ring
  have hsub : C ⊆ planarTriangle o (-L) := by
    intro y hy
    have h0 : y 0 ≤ p 0 := hmax₀ hy
    have h1 : y 1 ≤ q 1 := hmax₁ hy
    have hs : z 0 + z 1 ≤ y 0 + y 1 := hmin hy
    apply planarTriangle_neg_mem (o := o) hL h0 h1
    change p 0 + q 1 - L ≤ y 0 + y 1
    dsimp [L]
    linarith
  have hbound := ENNReal.toReal_mono
    ((planarTriangle_compact o (-L)).measure_lt_top (μ := volume)).ne
    (measure_mono hsub)
  rw [planarTriangle_volume] at hbound
  have hHfin := (hH.measure_lt_top (μ := volume)).ne
  have hm : volume stdTriangle2D + volume stdTriangle2D ≤ volume E + volume H :=
    cell_triangle_bound.trans
      ((cell_cover_volume (hE.union hH.isClosed.measurableSet) hcover).trans
        (measure_union_le _ _))
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hHfin⟩) hm
  rw [ENNReal.toReal_add hTfin hTfin, ENNReal.toReal_add hfin hHfin] at hh
  have hv : (volume H).toReal =
      (1 - L) ^ 2 * (volume stdTriangle2D).toReal :=
    planarTriangle_volume _ _
  have hpoly : (-L) ^ 2 + (1 - L) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hL')]
  have hmul := mul_le_mul_of_nonneg_right hpoly
    (show 0 ≤ (volume stdTriangle2D).toReal from ENNReal.toReal_nonneg)
  linarith

private def shearSet {d : ℕ} (j : V 2 →ₗ[ℝ] V d)
    (W A : Set (V d)) : Set (V d × V 2) :=
  {z | z.1 ∈ W ∧ z.1 + j z.2 ∈ A}

private theorem shear_measurable {d : ℕ} (j : V 2 →ₗ[ℝ] V d)
    {W A : Set (V d)} (hW : MeasurableSet W) (hA : MeasurableSet A) :
    MeasurableSet (shearSet j W A) := by
  have hc : Continuous (fun z : V d × V 2 => z.1 + j z.2) :=
    continuous_fst.add (j.continuous_of_finiteDimensional.comp continuous_snd)
  exact (hW.preimage measurable_fst).inter (hA.preimage hc.measurable)

private theorem shear_mass {d : ℕ} (j : V 2 →ₗ[ℝ] V d)
    {W A : Set (V d)} {R : Set (V 2)}
    (hW : MeasurableSet W) (hA : MeasurableSet A) (hR : MeasurableSet R)
    (hback : ∀ x ∈ A, ∃ s₀ : V 2, ∀ s : V 2,
      x - j s ∈ W ↔ s - s₀ ∈ R) :
    (volume : Measure (V d)).prod (volume : Measure (V 2))
      (shearSet j W A) = volume A * volume R := by
  have hF := shear_measurable j hW hA
  have hG := shear_measurable (-j) hA hW
  let μ := (volume : Measure (V d)).prod (volume : Measure (V 2))
  have he : μ (shearSet j W A) = μ (shearSet (-j) A W) := by
    unfold μ
    rw [Measure.prod_apply_symm hF, Measure.prod_apply_symm hG]
    apply lintegral_congr
    intro s
    have hs :
        (fun x => (x, s)) ⁻¹' shearSet j W A =
        (fun x => x + j s) ⁻¹' ((fun x => (x, s)) ⁻¹' shearSet (-j) A W) := by
      ext x
      change (x ∈ W ∧ x + j s ∈ A) ↔
        (x + j s ∈ A ∧ x + j s + (-j) s ∈ W)
      rw [LinearMap.neg_apply, add_neg_cancel_right]
      exact and_comm
    rw [hs, measure_preimage_add_right]
  change μ (shearSet j W A) = _
  rw [he]
  unfold μ
  rw [← Measure.prod_prod (μ := (volume : Measure (V d)))
    (ν := (volume : Measure (V 2))) A R,
    Measure.prod_apply hG, Measure.prod_apply (hA.prod hR)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · obtain ⟨s₀, hs₀⟩ := hback x hx
    have he₁ : Prod.mk x ⁻¹' shearSet (-j) A W = R + {s₀} := by
      ext s
      change (x ∈ A ∧ x + (-j) s ∈ W) ↔ s ∈ R + {s₀}
      rw [LinearMap.neg_apply, ← sub_eq_add_neg, mem_shift, hs₀]
      exact and_iff_right hx
    have he₂ : Prod.mk x ⁻¹' (A ×ˢ R) = R := by
      ext s
      exact and_iff_right hx
    rw [he₁, he₂, shift_volume]
  · have he₁ : Prod.mk x ⁻¹' shearSet (-j) A W = ∅ := by
      ext s
      change (x ∈ A ∧ x + (-j) s ∈ W) ↔ s ∈ (∅ : Set (V 2))
      simp [hx]
    have he₂ : Prod.mk x ⁻¹' (A ×ˢ R) = ∅ := by
      ext s
      simp [hx]
    rw [he₁, he₂]

open MeasureTheory.Measure in
private theorem shear_integral_bound {d : ℕ} (j : V 2 →ₗ[ℝ] V d)
    {W S A : Set (V d)} {R : Set (V 2)}
    (hW : MeasurableSet W) (hS : MeasurableSet S)
    (hA : MeasurableSet A) (hR : MeasurableSet R)
    (hSW : S ⊆ W) (hAW : A ⊆ W)
    (hback : ∀ x ∈ W, ∃ s₀ : V 2, ∀ s : V 2,
      x - j s ∈ W ↔ s - s₀ ∈ R)
    (hline : ∀ y ∈ W,
      volume stdTriangle2D + volume {s : V 2 | y + j s ∈ S} ≤
        volume {s : V 2 | y + j s ∈ A}) :
    volume W * volume stdTriangle2D + volume S * volume R ≤
      volume A * volume R := by
  have hF := shear_measurable j hW hS
  have hG := shear_measurable j hW hA
  have hT := triangle_compact.isClosed.measurableSet
  have hprod := hW.prod hT
  have hm : Measurable (fun y : V d =>
      volume (Prod.mk y ⁻¹' (W ×ˢ stdTriangle2D))) :=
    measurable_measure_prodMk_left hprod
  have hs := shear_mass j hW hS hR (fun x hx => hback x (hSW hx))
  have ha := shear_mass j hW hA hR (fun x hx => hback x (hAW hx))
  rw [← hs, ← ha, ← Measure.prod_prod (μ := (volume : Measure (V d)))
    (ν := (volume : Measure (V 2))) W stdTriangle2D,
    Measure.prod_apply hprod, Measure.prod_apply hF, Measure.prod_apply hG,
    ← lintegral_add_left hm]
  apply lintegral_mono
  intro y
  change volume (Prod.mk y ⁻¹' (W ×ˢ stdTriangle2D)) +
    volume (Prod.mk y ⁻¹' shearSet j W S) ≤
    volume (Prod.mk y ⁻¹' shearSet j W A)
  by_cases hy : y ∈ W
  · have ht : Prod.mk y ⁻¹' (W ×ˢ stdTriangle2D) = stdTriangle2D := by
      ext s
      exact and_iff_right hy
    have hs' : Prod.mk y ⁻¹' shearSet j W S =
        {s : V 2 | y + j s ∈ S} := by
      ext s
      exact and_iff_right hy
    have ha' : Prod.mk y ⁻¹' shearSet j W A =
        {s : V 2 | y + j s ∈ A} := by
      ext s
      exact and_iff_right hy
    rw [ht, hs', ha']
    exact hline y hy
  · have ht : Prod.mk y ⁻¹' (W ×ˢ stdTriangle2D) = ∅ := by
      ext s
      simp [hy]
    have hs' : Prod.mk y ⁻¹' shearSet j W S = ∅ := by
      ext s
      simp [shearSet, hy]
    rw [ht, hs', measure_empty, zero_add]
    exact bot_le

private theorem plane_preimage_volume (L : V 2 →ₗ[ℝ] V 2)
    (hsur : Function.Surjective L) (hd : 0 < LinearMap.det L) :
    let R := {s : V 2 | -(L s) ∈ stdTriangle2D}
    volume stdTriangle2D = ENNReal.ofReal (LinearMap.det L) * volume R ∧
    volume R ≠ ⊤ ∧ 0 < (volume R).toReal := by
  let R := {s : V 2 | -(L s) ∈ stdTriangle2D}
  have him : L '' R = scalarPlane (-1) '' stdTriangle2D := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨-(L s), hs, ?_⟩
      change (-1 : ℝ) • -(L s) = L s
      rw [neg_one_smul, neg_neg]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := hsur (-y)
      refine ⟨s, ?_, ?_⟩
      · change -(L s) ∈ stdTriangle2D
        rwa [hs, neg_neg]
      · change L s = (-1 : ℝ) • y
        rw [hs, neg_one_smul]
  have hv : volume stdTriangle2D =
      ENNReal.ofReal (LinearMap.det L) * volume R := by
    calc
      volume stdTriangle2D = volume (scalarPlane (-1) '' stdTriangle2D) := by
        rw [scalarPlane_volume]
        norm_num
      _ = volume (L '' R) := by rw [him]
      _ = _ := by
        rw [Measure.addHaar_image_linearMap, abs_of_pos hd]
  have hfin : volume R ≠ ⊤ := by
    intro he
    have h := triangle_body.volume_lt_top
    rw [hv, he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne'] at h
    exact (lt_irrefl _) h
  have hpos : 0 < (volume R).toReal := by
    have hp := triangle_body.volume_toReal_pos
    rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le] at hp
    by_contra! h
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hd.le h)
  exact ⟨hv, hfin, hpos⟩

private theorem integrate_plane_bound {d : ℕ}
    (Φ : Frame d) (j : V 2 →ₗ[ℝ] V d) (L : V 2 →ₗ[ℝ] V 2)
    (hsur : Function.Surjective L) (hd : 0 < LinearMap.det L)
    (hdir : ∀ x s, Φ (x + j s) = ((Φ x).1 + L s, (Φ x).2))
    {D : Set (V (d - 2))} (hD : IsCompact D)
    {S A : Set (V d)} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hSW : S ⊆ cylinder Φ D) (hAW : A ⊆ cylinder Φ D)
    (hline : ∀ y ∈ cylinder Φ D,
      volume stdTriangle2D + volume {s : V 2 | y + j s ∈ S} ≤
        volume {s : V 2 | y + j s ∈ A}) :
    (volume S).toReal + LinearMap.det L * (volume (cylinder Φ D)).toReal ≤
      (volume A).toReal := by
  let W := cylinder Φ D
  let R := {s : V 2 | -(L s) ∈ stdTriangle2D}
  have hW : IsCompact W := cylinder_compact Φ hD
  have hR : MeasurableSet R :=
    triangle_compact.isClosed.measurableSet.preimage
      L.continuous_of_finiteDimensional.neg.measurable
  have hback : ∀ x ∈ W, ∃ s₀ : V 2, ∀ s : V 2,
      x - j s ∈ W ↔ s - s₀ ∈ R := by
    intro x hx
    have hxD : (Φ x).2 ∈ D := hx.2
    obtain ⟨s₀, hs₀⟩ := hsur (Φ x).1
    refine ⟨s₀, ?_⟩
    intro s
    have he : Φ (x - j s) = ((Φ x).1 - L s, (Φ x).2) := by
      simpa only [map_neg, sub_eq_add_neg] using hdir x (-s)
    change ((Φ (x - j s)).1 ∈ stdTriangle2D ∧
      (Φ (x - j s)).2 ∈ D) ↔ -(L (s - s₀)) ∈ stdTriangle2D
    rw [he, map_sub, hs₀, neg_sub]
    exact and_iff_left hxD
  have hi := shear_integral_bound j hW.isClosed.measurableSet hS hA hR
    hSW hAW hback hline
  obtain ⟨hvol, hRf, hRp⟩ := plane_preimage_volume L hsur hd
  have hWf : volume W ≠ ⊤ := (hW.measure_lt_top (μ := volume)).ne
  have hSf : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hSW)
      (hW.measure_lt_top (μ := volume))).ne
  have hAf : volume A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hAW)
      (hW.measure_lt_top (μ := volume))).ne
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hAf hRf) hi
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top hWf triangle_body.volume_lt_top.ne)
    (ENNReal.mul_ne_top hSf hRf)] at hh
  simp only [ENNReal.toReal_mul] at hh
  have ht : (volume stdTriangle2D).toReal =
      LinearMap.det L * (volume R).toReal := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le]
  rw [ht] at hh
  change (volume S).toReal + LinearMap.det L * (volume W).toReal ≤
    (volume A).toReal
  apply le_of_mul_le_mul_right _ hRp
  linarith only [hh]

set_option maxHeartbeats 800000 in
private theorem frame_plane_maps {d : ℕ} {K : Set (V d)}
    {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    (hpos : 0 < r ^ 2 * determinant u v w) :
    ∃ (j : V 2 →ₗ[ℝ] V d) (L : V 2 →ₗ[ℝ] V 2),
      (∀ s, j s = s 0 • (b - a) + s 1 • (c - a)) ∧
      Function.Bijective L ∧
      LinearMap.det L = r ^ 2 * determinant u v w ∧
      ∀ x s, Φ (x + j s) = ((Φ x).1 + L s, (Φ x).2) := by
  let U := centerB v r - centerA u r
  let Z := centerC w r - centerA u r
  let f : V 2 →ₗ[ℝ] ℝ := LinearMap.proj 0
  let g : V 2 →ₗ[ℝ] ℝ := LinearMap.proj 1
  let j := f.smulRight (b - a) + g.smulRight (c - a)
  let L := f.smulRight U + g.smulRight Z
  have hj : ∀ s, j s = s 0 • (b - a) + s 1 • (c - a) := fun _ => rfl
  have hL : ∀ s, L s = s 0 • U + s 1 • Z := fun _ => rfl
  have hδ : U 0 * Z 1 - Z 0 * U 1 = r ^ 2 * determinant u v w :=
    center_det u v w r
  have hδ' : U 0 * Z 1 - Z 0 * U 1 ≠ 0 := by
    rw [hδ]
    exact hpos.ne'
  have hdet : LinearMap.det L = r ^ 2 * determinant u v w := by
    have h0 : L (Pi.single (0 : Fin 2) 1) = U := by
      rw [hL]
      simp [Pi.single_apply]
    have h1 : L (Pi.single (1 : Fin 2) 1) = Z := by
      rw [hL]
      simp [Pi.single_apply]
    have hm : ∀ i k : Fin 2,
        LinearMap.toMatrix' L i k = L (Pi.single k 1) i := by
      intro i k
      rfl
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
    simp only [hm, h0, h1]
    exact hδ
  have hinj : Function.Injective L := by
    intro x y he
    rw [hL, hL] at he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    change x 0 * U 0 + x 1 * Z 0 = y 0 * U 0 + y 1 * Z 0 at h0
    change x 0 * U 1 + x 1 * Z 1 = y 0 * U 1 + y 1 * Z 1 at h1
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ hδ'
      linear_combination Z 1 * h0 - Z 0 * h1
    · change x 1 = y 1
      apply mul_left_cancel₀ hδ'
      linear_combination U 0 * h1 - U 1 * h0
  have hsur : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hinj
  have hmove : ∀ (x y : V d) (P Q : V 2),
      Φ x + t = (P, 0) → Φ y + t = (Q, 0) →
      Φ.linear (y - x) = (Q - P, 0) := by
    intro x y P Q hx hy
    have h := Φ.map_vadd x (y - x)
    simp only [vadd_eq_add, sub_add_cancel] at h
    calc
      Φ.linear (y - x) = (Φ y + t) - (Φ x + t) := by rw [h]; abel
      _ = (Q - P, 0) := by rw [hx, hy]; simp
  have hb : Φ.linear (b - a) = (U, 0) :=
    hmove a b _ _ hf.2.1 hf.2.2.1
  have hc : Φ.linear (c - a) = (Z, 0) :=
    hmove a c _ _ hf.2.1 hf.2.2.2
  refine ⟨j, L, hj, ⟨hinj, hsur⟩, hdet, ?_⟩
  intro x s
  have he := Φ.map_vadd x (j s)
  simp only [vadd_eq_add] at he
  rw [add_comm x, he, hj, map_add, map_smul, map_smul, hb, hc, hL]
  apply Prod.ext
  · change s 0 • U + s 1 • Z + (Φ x).1 = (Φ x).1 + (s 0 • U + s 1 • Z)
    exact add_comm _ _
  · change s 0 • (0 : V (d - 2)) + s 1 • (0 : V (d - 2)) +
      (Φ x).2 = (Φ x).2
    simp

private theorem frame_anchor_coord {d : ℕ} {Φ : Frame d}
    {t : PlaneSpace d} {a : V d} {P : V 2}
    (ha : Φ a + t = (P, 0)) (x : V d) :
    coord Φ t (x + a) = Φ x + (P, 0) := by
  have h₁ := Φ.map_vadd a x
  have h₂ := Φ.map_vadd (0 : V d) x
  simp only [vadd_eq_add, add_zero] at h₁ h₂
  unfold coord
  rw [h₁, h₂, ← ha]
  abel

private theorem anchored_triangle {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {a b c x : V d}
    (hx : x + a ∈ commonSet K a b c)
    {p : V 2} (hp : p ∈ stdTriangle2D) :
    x - (p 0 • (b - a) + p 1 • (c - a)) ∈ K := by
  have hx₀ : x ∈ K := by
    have h := mem_shift.mp hx.1.1
    simpa using h
  have hx₁ : x - (b - a) ∈ K := by
    rw [show x - (b - a) = x + a - b by abel]
    exact mem_shift.mp hx.1.2
  have hx₂ : x - (c - a) ∈ K := by
    rw [show x - (c - a) = x + a - c by abel]
    exact mem_shift.mp hx.2
  change 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 at hp
  let f : Fin 3 → V d := ![x, x - (b - a), x - (c - a)]
  let w : Fin 3 → ℝ := ![1 - (p 0 + p 1), p 0, p 1]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr hp.2.2
    · exact hp.1
    · exact hp.2.1
  have hs : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - (p 0 + p 1) + p 0 + p 1 = 1
    ring
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), f i ∈ K := by
    intro i _
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
  have hm : (∑ i : Fin 3, w i • f i) ∈ K :=
    hK.convex.sum_mem hw hs hmem
  rw [Fin.sum_univ_three] at hm
  change (1 - (p 0 + p 1)) • x + p 0 • (x - (b - a)) +
    p 1 • (x - (c - a)) ∈ K at hm
  have he : (1 - (p 0 + p 1)) • x + p 0 • (x - (b - a)) +
      p 1 • (x - (c - a)) =
      x - (p 0 • (b - a) + p 1 • (c - a)) := by module
  rwa [he] at hm

private theorem linear_triangle_area {C : Set (V 2)}
    (L : V 2 →ₗ[ℝ] V 2) (hbij : Function.Bijective L)
    (hd : 0 < LinearMap.det L) (hC : IsClosed C)
    {o : V 2} {l : ℝ} (hl : l ^ 2 ≤ LinearMap.det L)
    (hsub : L '' C ⊆ planarTriangle o l) :
    IsCompact C ∧ (volume C).toReal ≤ (volume stdTriangle2D).toReal := by
  let e := LinearEquiv.ofBijective L hbij
  have hH := planarTriangle_compact o l
  have hc : IsCompact C := by
    apply (hH.image e.symm.toLinearMap.continuous_of_finiteDimensional).of_isClosed_subset hC
    intro x hx
    refine ⟨L x, hsub ⟨x, hx, rfl⟩, ?_⟩
    exact e.symm_apply_apply x
  have hm := ENNReal.toReal_mono (hH.measure_lt_top (μ := volume)).ne
    (measure_mono hsub)
  rw [Measure.addHaar_image_linearMap, abs_of_pos hd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd.le, planarTriangle_volume] at hm
  refine ⟨hc, ?_⟩
  apply le_of_mul_le_mul_left _ hd
  exact hm.trans (mul_le_mul_of_nonneg_right hl ENNReal.toReal_nonneg)

private theorem frame_slice_area {d : ℕ} {K : Set (V d)}
    {Φ : Frame d} {t : PlaneSpace d} {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r) (hr : 1 ≤ r)
    (j : V 2 →ₗ[ℝ] V d) (L : V 2 →ₗ[ℝ] V 2)
    (hbij : Function.Bijective L) (hd : 0 < LinearMap.det L)
    (hdir : ∀ x s, Φ (x + j s) = ((Φ x).1 + L s, (Φ x).2))
    (hl : (r * slack u v w r) ^ 2 ≤ LinearMap.det L)
    {S : Set (V d)} (hS : IsClosed S)
    (hanchor : ∀ x ∈ S, x + a ∈ commonSet K a b c) (y : V d) :
    IsCompact {s : V 2 | y + j s ∈ S} ∧
    (volume {s : V 2 | y + j s ∈ S}).toReal ≤
      (volume stdTriangle2D).toReal := by
  let h := r * max (1 - v) w
  let k := r * max u (1 - w)
  let l := r * slack u v w r
  let B := (Φ y).1 + centerA u r
  let o : V 2 := ![h - B 0, k - B 1]
  have hclosed : IsClosed {s : V 2 | y + j s ∈ S} :=
    hS.preimage (continuous_const.add j.continuous_of_finiteDimensional)
  apply linear_triangle_area L hbij hd hclosed (o := o) hl
  rintro _ ⟨s, hs, rfl⟩
  have hm := common_subset_cap hf hr (hanchor _ hs)
  have he : (coord Φ t (y + j s + a)).1 = B + L s := by
    rw [frame_anchor_coord hf.2.1, hdir]
    change (Φ y).1 + L s + centerA u r = (Φ y).1 + centerA u r + L s
    abel
  have h0 : h ≤ (coord Φ t (y + j s + a)).1 0 := hm.1
  have h1 : k ≤ (coord Φ t (y + j s + a)).1 1 := hm.2.1
  have h2 : (coord Φ t (y + j s + a)).1 0 +
      (coord Φ t (y + j s + a)).1 1 ≤ h + k + l := hm.2.2.1
  rw [he] at h0 h1 h2
  simp only [Pi.add_apply] at h0 h1 h2
  have hl' : 0 ≤ l := mul_nonneg (by linarith) (le_max_left _ _)
  apply planarTriangle_mem (o := o) hl'
  · change h - B 0 ≤ L s 0
    linarith
  · change k - B 1 ≤ L s 1
    linarith
  · change L s 0 + L s 1 ≤ h - B 0 + (k - B 1) + l
    linarith

private theorem grid_action {d : ℕ} {p q : V d}
    (j : V 2 →ₗ[ℝ] V d)
    (hj : ∀ s, j s = s 0 • p + s 1 • q) (i k : ℤ) :
    j (gridVec ![i, k]) = i • p + k • q := by
  rw [hj]
  change (i : ℝ) • p + (k : ℝ) • q = i • p + k • q
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

private theorem frame_slice_cover {d : ℕ} {K E : Set (V d)}
    (hK : IsConvexBody K) {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    (j : V 2 →ₗ[ℝ] V d) (L : V 2 →ₗ[ℝ] V 2)
    (hj : ∀ s, j s = s 0 • (b - a) + s 1 • (c - a))
    (hdir : ∀ x s, Φ (x + j s) = ((Φ x).1 + L s, (Φ x).2))
    (hEK : E ⊆ K)
    (hcover : ∀ x ∈ K, ∃ i k : ℤ, x + i • (b - a) + k • (c - a) ∈ E)
    {D : Set (V (d - 2))} {y : V d} (hy : y ∈ cylinder Φ D)
    {s : V 2} (hs : y + j s + a ∈ commonSet K a b c)
    {p : V 2} (hp : p ∈ stdTriangle2D) :
    ∃ k : Grid, y + j (s - p + gridVec k) ∈ E ∩ cylinder Φ D := by
  have hx : y + j s - j p ∈ K := by
    rw [hj p]
    exact anchored_triangle hK hs hp
  obtain ⟨i, k, hk⟩ := hcover _ hx
  have he : y + j (s - p + gridVec ![i, k]) =
      y + j s - j p + i • (b - a) + k • (c - a) := by
    rw [map_add, map_sub, grid_action j hj]
    abel
  have hE : y + j (s - p + gridVec ![i, k]) ∈ E := by rwa [he]
  refine ⟨![i, k], hE, hf.1 _ (hEK hE), ?_⟩
  change (Φ (y + j (s - p + gridVec ![i, k]))).2 ∈ D
  rw [hdir]
  exact hy.2

private theorem cylinder_fill_of_null {d : ℕ} {K E : Set (V d)}
    (hK : IsConvexBody K) {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    (j : V 2 →ₗ[ℝ] V d) (L : V 2 →ₗ[ℝ] V 2)
    (hj : ∀ s, j s = s 0 • (b - a) + s 1 • (c - a))
    (hdir : ∀ x s, Φ (x + j s) = ((Φ x).1 + L s, (Φ x).2))
    (hcover : ∀ x ∈ K, ∃ i k : ℤ, x + i • (b - a) + k • (c - a) ∈ E)
    {D : Set (V (d - 2))} (hD : IsCompact D)
    (hz : volume (E \ cylinder Φ D) = 0) :
    K ⊆ cylinder Φ D := by
  let W := cylinder Φ D
  let F := E \ W
  have hW : IsClosed W := (cylinder_compact Φ hD).isClosed
  have hsub : K \ W ⊆ ⋃ k : Grid, F + {-(j (gridVec k))} := by
    intro x hx
    obtain ⟨i, k, hk⟩ := hcover x hx.1
    have hE : x + j (gridVec ![i, k]) ∈ E := by
      rw [grid_action j hj, ← add_assoc]
      exact hk
    have hout : x + j (gridVec ![i, k]) ∉ W := by
      intro h
      have h' : (Φ (x + j (gridVec ![i, k]))).2 ∈ D := h.2
      rw [hdir] at h'
      exact hx.2 ⟨hf.1 x hx.1, h'⟩
    apply Set.mem_iUnion.mpr
    refine ⟨![i, k], ?_⟩
    rw [mem_shift, sub_neg_eq_add]
    exact ⟨hE, hout⟩
  have hnull : volume (K \ W) = 0 := by
    apply measure_mono_null hsub
    apply measure_iUnion_null
    intro k
    rw [shift_volume]
    exact hz
  apply body_extend hK hW
  intro x hx
  by_contra hn
  have ho : IsOpen (interior K \ W) := isOpen_interior.sdiff hW
  have hp : 0 < volume (interior K \ W) :=
    ho.measure_pos volume ⟨x, hx, hn⟩
  exact hp.ne' (measure_mono_null
    (show interior K \ W ⊆ K \ W from
      fun _ h => ⟨interior_subset h.1, h.2⟩) hnull)

set_option maxHeartbeats 1600000 in
private theorem torus_volume_bound {d : ℕ} {K E : Set (V d)}
    (hK : IsConvexBody K) {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hf : InFrame K a b c Φ t u v w r)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r)
    (hE : MeasurableSet E) (hEK : E ⊆ K)
    (hcover : ∀ x ∈ K, ∃ i j : ℤ, x + i • (b - a) + j • (c - a) ∈ E) :
    tripleOverlap K a b c < (volume E).toReal / (volume K).toReal ∧
    tripleOverlap K a b c + r ^ 2 * determinant u v w *
      cylRatio K Φ (commonProjection Φ t K a b c) ≤
      (volume E).toReal / (volume K).toReal ∧
    (tripleOverlap K a b c + r ^ 2 * determinant u v w *
      cylRatio K Φ (commonProjection Φ t K a b c) =
      (volume E).toReal / (volume K).toReal →
      commonProjection Φ t K a b c = projection Φ K) := by
  let δ := r ^ 2 * determinant u v w
  have hδ : 0 < δ := mul_pos (pow_pos (by linarith : 0 < r) 2)
    (determinant_pos hu hu' hv hv' hw hw')
  obtain ⟨j, L, hj, hbij, hdet, hdir⟩ := frame_plane_maps hf hδ
  have hd : 0 < LinearMap.det L := by rw [hdet]; exact hδ
  have hl : (r * slack u v w r) ^ 2 ≤ LinearMap.det L := by
    rw [hdet, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (area_bound hu hu' hv hv' hw hw' hr) (sq_nonneg r)
  let S := (fun x : V d => x + a) ⁻¹' commonSet K a b c
  let D := commonProjection Φ t K a b c
  let W := cylinder Φ D
  let A := E ∩ W
  have hD : IsCompact D := common_projection_compact hK a b c Φ t
  have hW : IsCompact W := cylinder_compact Φ hD
  have hA : MeasurableSet A := hE.inter hW.isClosed.measurableSet
  have hAE : A ⊆ E := Set.inter_subset_left
  have hAW : A ⊆ W := Set.inter_subset_right
  have hS : IsClosed S := by
    have hc : IsClosed (commonSet K a b c) :=
      ((shift_compact hK a).isClosed.inter
        (shift_compact hK b).isClosed).inter (shift_compact hK c).isClosed
    exact hc.preimage (continuous_id.add continuous_const)
  have hanchor : ∀ x ∈ S, x + a ∈ commonSet K a b c := fun _ hx => hx
  have hSK : S ⊆ K := by
    intro x hx
    have hm := mem_shift.mp (hanchor x hx).1.1
    simpa using hm
  have hSc : Convex ℝ S := by
    have hc : Convex ℝ (commonSet K a b c) :=
      ((shift_convex hK.convex a).inter (shift_convex hK.convex b)).inter
        (shift_convex hK.convex c)
    intro x hx y hy m n hm hn hmn
    have hh := hc (hanchor x hx) (hanchor y hy) hm hn hmn
    have he : m • (x + a) + n • (y + a) = m • x + n • y + a := by
      rw [smul_add, smul_add]
      calc
        _ = m • x + n • y + (m + n) • a := by rw [add_smul]; abel
        _ = _ := by rw [hmn, one_smul]
    rw [he] at hh
    exact hh
  have hproj : D = projection Φ S := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      have hx' : x - a ∈ S := by
        change x - a + a ∈ commonSet K a b c
        rwa [sub_add_cancel]
      refine ⟨Φ (x - a), ⟨x - a, hx', rfl⟩, ?_⟩
      have hh := frame_anchor_coord hf.2.1 (x - a)
      rw [sub_add_cancel] at hh
      rw [hh] at he
      change (Φ (x - a)).2 + 0 = z at he
      simpa using he
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      refine ⟨coord Φ t (x + a), ⟨x + a, hanchor x hx, rfl⟩, ?_⟩
      rw [frame_anchor_coord hf.2.1]
      change (Φ x).2 + 0 = z
      simpa using he
  have hSW : S ⊆ W := by
    intro x hx
    refine ⟨hf.1 x (hSK hx), ?_⟩
    change (Φ x).2 ∈ D
    rw [hproj]
    exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
  have hline : ∀ y ∈ W,
      volume stdTriangle2D + volume {s : V 2 | y + j s ∈ S} ≤
        volume {s : V 2 | y + j s ∈ A} := by
    intro y hy
    let C := {s : V 2 | y + j s ∈ S}
    let B := {s : V 2 | y + j s ∈ A}
    obtain ⟨hCc, harea⟩ :=
      frame_slice_area hf hr j L hbij hd hdir hl hS hanchor y
    have hne : C.Nonempty := by
      have hyy : (Φ y).2 ∈ D := hy.2
      rw [hproj] at hyy
      obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hyy
      obtain ⟨s, hs⟩ := hbij.2 ((Φ x).1 - (Φ y).1)
      have heq : y + j s = x := by
        apply Φ.injective
        rw [hdir, hs]
        apply Prod.ext
        · change (Φ y).1 + ((Φ x).1 - (Φ y).1) = (Φ x).1
          abel
        · exact he.symm
      refine ⟨s, ?_⟩
      change y + j s ∈ S
      rwa [heq]
    have hconv : Convex ℝ C := by
      intro x hx z hz m n hm hn hmn
      have hh := hSc (show y + j x ∈ S from hx)
        (show y + j z ∈ S from hz) hm hn hmn
      have he : m • (y + j x) + n • (y + j z) =
          y + j (m • x + n • z) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        calc
          _ = (m + n) • y + (m • j x + n • j z) := by
            rw [add_smul]
            abel
          _ = _ := by rw [hmn, one_smul]
      rw [he] at hh
      exact hh
    have hBm : MeasurableSet B :=
      hA.preimage (continuous_const.add
        j.continuous_of_finiteDimensional).measurable
    apply planar_torus_bound hCc hne hconv hBm harea
    intro s hs p hp
    exact frame_slice_cover hK hf j L hj hdir hEK hcover hy
      (hanchor _ hs) hp
  have hraw : (volume S).toReal + δ * (volume W).toReal ≤
      (volume A).toReal := by
    have h := integrate_plane_bound Φ j L hbij.2 hd hdir hD
      hS.measurableSet hA hSW hAW hline
    rw [hdet] at h
    exact h
  have hEf : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hEK) hK.volume_lt_top).ne
  have hmono : (volume A).toReal ≤ (volume E).toReal :=
    ENNReal.toReal_mono hEf (measure_mono hAE)
  have hbound := hraw.trans hmono
  have hfill : (volume S).toReal + δ * (volume W).toReal =
      (volume E).toReal → K ⊆ W := by
    intro he
    have hsplit := real_measure_split hEf hA hAE
    have he' : (volume (E \ A)).toReal = 0 := by
      linarith only [hraw, hmono, he, hsplit]
    have hf' : volume (E \ A) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        (lt_top_iff_ne_top.mpr hEf)).ne
    have hz : volume (E \ A) = 0 := by
      rw [← ENNReal.ofReal_toReal hf', he', ENNReal.ofReal_zero]
    have hz' : volume (E \ W) = 0 := by
      apply measure_mono_null _ hz
      exact fun _ hx => ⟨hx.1, fun h => hx.2 h.2⟩
    exact cylinder_fill_of_null hK hf j L hj hdir hcover hD hz'
  have hstrict : (volume S).toReal < (volume E).toReal := by
    by_contra! h
    have hnonneg : 0 ≤ δ * (volume W).toReal :=
      mul_nonneg hδ.le ENNReal.toReal_nonneg
    have he : (volume S).toReal + δ * (volume W).toReal =
        (volume E).toReal := by linarith only [h, hbound, hnonneg]
    have hKW := hfill he
    have hWp : 0 < (volume W).toReal :=
      lt_of_lt_of_le hK.volume_toReal_pos
        (ENNReal.toReal_mono (hW.measure_lt_top (μ := volume)).ne
          (measure_mono hKW))
    linarith only [h, hbound, mul_pos hδ hWp]
  have hvol : volume S = volume (commonSet K a b c) :=
    measure_preimage_add_right volume a _
  have htr : tripleOverlap K a b c =
      (volume S).toReal / (volume K).toReal := by
    rw [hvol]
    rfl
  have hdiv := div_le_div_of_nonneg_right hbound hK.volume_toReal_pos.le
  rw [add_div, mul_div_assoc] at hdiv
  rw [htr]
  refine ⟨(div_lt_div_of_pos_right hstrict hK.volume_toReal_pos), hdiv, ?_⟩
  intro he
  have he' : (volume S).toReal + δ * (volume W).toReal =
      (volume E).toReal := by
    apply (div_left_inj' hK.volume_toReal_pos.ne').mp
    rw [add_div, mul_div_assoc]
    exact he
  have hKW := hfill he'
  change D = projection Φ K
  apply Set.Subset.antisymm
  · rw [hproj]
    exact Set.image_mono (Set.image_mono hSK)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hKW hx).2

private theorem lattice_integral_bound {d : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) {Φ : Frame d} {t : PlaneSpace d}
    {a b c : V d} {u v w r : ℝ}
    (hn : NoTrans K a b c)
    (hf : InFrame K a b c Φ t u v w r)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) (hr : 1 ≤ r) :
    pairs K a b c < 1 ∧
    pairs K a b c + r ^ 2 * determinant u v w *
      cylRatio K Φ (commonProjection Φ t K a b c) ≤ 1 ∧
    (pairs K a b c + r ^ 2 * determinant u v w *
      cylRatio K Φ (commonProjection Φ t K a b c) = 1 →
      commonProjection Φ t K a b c = projection Φ K) := by
  obtain ⟨f, hp, hq⟩ := frame_height hf hu hu' hv hv' hw hw' hr
  have hab : a ≠ b := by
    intro h
    have h' := frame_direction hf.2.1 hf.2.2.1
    rw [h, sub_self, map_zero] at h'
    have h0 := congrFun h' 0
    change (0 : ℝ) = r * (1 - v) - 0 at h0
    have hpos := mul_pos (by linarith : 0 < r) (sub_pos.mpr hv')
    linarith
  obtain ⟨E, hE, hEK, htop, heuler⟩ := euler_remainder hK hab hn
  have hcover := top_row_cover hK f hp hq htop
  obtain ⟨hstrict, hbound, heq⟩ :=
    torus_volume_bound hK hf hu hu' hv hv' hw hw' hr hE hEK hcover
  refine ⟨by linarith only [heuler, hstrict],
    by linarith only [heuler, hbound], ?_⟩
  intro h
  apply heq
  linarith only [heuler, hbound, h]

private theorem convex_closed_cover {d : ℕ} {S F : Set (V d)}
    (hS : Convex ℝ S) (hne : (interior S).Nonempty)
    (hF : IsClosed F) (hz : volume (S \ F) = 0) :
    S ⊆ F := by
  have hi : interior S ⊆ F := by
    intro x hx
    by_contra h
    have ho : IsOpen (interior S \ F) := isOpen_interior.sdiff hF
    have hp : 0 < volume (interior S \ F) := ho.measure_pos volume ⟨x, hx, h⟩
    have hs : interior S \ F ⊆ S \ F :=
      fun _ hy => ⟨interior_subset hy.1, hy.2⟩
    exact hp.ne' (measure_mono_null hs hz)
  have hc := closure_minimal hi hF
  rw [hS.closure_interior_eq_closure_of_nonempty_interior hne] at hc
  exact Set.Subset.trans subset_closure hc

private theorem midpoint_cap_convex {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    {D : Set (V (d - 2))} (hD : Convex ℝ D) :
    Convex ℝ (cap Φ t D (1 / 2) (1 / 2) (1 / 2)) := by
  intro x hx y hy u v hu hv huv
  have he : coord Φ t (u • x + v • y) =
      u • coord Φ t x + v • coord Φ t y := by
    unfold coord
    rw [affine_combo Φ x y huv, smul_add u (Φ x) (Φ 0 + t),
      smul_add v (Φ y) (Φ 0 + t)]
    calc
      _ = u • Φ x + v • Φ y + (u + v) • (Φ 0 + t) := by
        rw [huv, one_smul]
      _ = _ := by rw [add_smul]; abel
  rcases hx with ⟨hx0, hx1, hxs, hxD⟩
  rcases hy with ⟨hy0, hy1, hys, hyD⟩
  unfold cap
  simp only [Set.mem_setOf_eq, he]
  refine ⟨?_, ?_, ?_, hD hxD hyD hu hv huv⟩
  · change 1 / 2 ≤ u * (coord Φ t x).1 0 + v * (coord Φ t y).1 0
    linarith [mul_le_mul_of_nonneg_left hx0 hu, mul_le_mul_of_nonneg_left hy0 hv]
  · change 1 / 2 ≤ u * (coord Φ t x).1 1 + v * (coord Φ t y).1 1
    linarith [mul_le_mul_of_nonneg_left hx1 hu, mul_le_mul_of_nonneg_left hy1 hv]
  · change u * (coord Φ t x).1 0 + v * (coord Φ t y).1 0 +
        (u * (coord Φ t x).1 1 + v * (coord Φ t y).1 1) ≤
        1 / 2 + 1 / 2 + 1 / 2
    linarith [mul_le_mul_of_nonneg_left hxs hu, mul_le_mul_of_nonneg_left hys hv]

private theorem midpoint_cap_interior {d : ℕ} (Φ : Frame d) (t : PlaneSpace d)
    {D : Set (V (d - 2))} (hne : (interior D).Nonempty) :
    (interior (cap Φ t D (1 / 2) (1 / 2) (1 / 2))).Nonempty := by
  let U := {x : V d | 1 / 2 < (coord Φ t x).1 0 ∧
    1 / 2 < (coord Φ t x).1 1 ∧
    (coord Φ t x).1 0 + (coord Φ t x).1 1 < 1 / 2 + 1 / 2 + 1 / 2 ∧
    (coord Φ t x).2 ∈ interior D}
  have hc : Continuous (coord Φ t) := (affine_continuous Φ).add continuous_const
  have h0 : Continuous (fun x => (coord Φ t x).1 0) :=
    (continuous_apply 0).comp hc.fst
  have h1 : Continuous (fun x => (coord Φ t x).1 1) :=
    (continuous_apply 1).comp hc.fst
  have ho : IsOpen U :=
    (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter
        ((isOpen_lt (h0.add h1) continuous_const).inter
          (isOpen_interior.preimage hc.snd)))
  have hs : U ⊆ cap Φ t D (1 / 2) (1 / 2) (1 / 2) := by
    rintro x ⟨h, h', h'', hx⟩
    exact ⟨h.le, h'.le, h''.le, interior_subset hx⟩
  obtain ⟨z, hz⟩ := hne
  let p : PlaneSpace d := (![5 / 8, 5 / 8], z)
  let x := Φ.symm (p - (Φ 0 + t))
  have hx : coord Φ t x = p := by
    unfold coord x
    rw [Φ.apply_symm_apply, sub_add_cancel]
  refine ⟨x, interior_maximal hs ho ?_⟩
  unfold U
  simp only [Set.mem_setOf_eq, hx]
  change (1 / 2 : ℝ) < 5 / 8 ∧ (1 / 2 : ℝ) < 5 / 8 ∧
    (5 / 8 : ℝ) + 5 / 8 < 1 / 2 + 1 / 2 + 1 / 2 ∧ z ∈ interior D
  exact ⟨by norm_num, by norm_num, by norm_num, hz⟩

private theorem triangle_of_vertices {n : ℕ} {S : Set (V 2 × V n)}
    (hS : Convex ℝ S) (z : V n)
    (h0 : ((0 : V 2), z) ∈ S)
    (h1 : (![1, 0], z) ∈ S)
    (h2 : (![0, 1], z) ∈ S)
    {p : V 2} (hp : p ∈ stdTriangle2D) : (p, z) ∈ S := by
  change 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 at hp
  let s := p 0 + p 1
  have hs : 0 ≤ s := add_nonneg hp.1 hp.2.1
  rcases hs.eq_or_lt with hs0 | hs0
  · have he : p = 0 := by
      dsimp [s] at hs0
      funext i
      fin_cases i
      · change p 0 = 0
        linarith [hp.1, hp.2.1]
      · change p 1 = 0
        linarith [hp.1, hp.2.1]
    rwa [he]
  · let q : V 2 := ![p 0 / s, p 1 / s]
    have hsum : p 0 / s + p 1 / s = 1 := by
      rw [← add_div]
      exact div_self hs0.ne'
    have hq : (q, z) ∈ S := by
      have hm := hS h1 h2 (div_nonneg hp.1 hs0.le)
        (div_nonneg hp.2.1 hs0.le) hsum
      have he : (p 0 / s) • (![1, 0], z) + (p 1 / s) • (![0, 1], z) =
          (q, z) := by
        apply Prod.ext
        · funext i
          fin_cases i
          · change p 0 / s * 1 + p 1 / s * 0 = p 0 / s
            ring
          · change p 0 / s * 0 + p 1 / s * 1 = p 1 / s
            ring
        · change (p 0 / s) • z + (p 1 / s) • z = z
          rw [← add_smul, hsum, one_smul]
      rwa [he] at hm
    have hm := hS h0 hq (sub_nonneg.mpr hp.2.2) hs
      (show 1 - s + s = 1 by ring)
    have he : (1 - s) • ((0 : V 2), z) + s • (q, z) = (p, z) := by
      apply Prod.ext
      · funext i
        fin_cases i
        · change (1 - s) * 0 + s * (p 0 / s) = p 0
          field_simp
          <;> ring
        · change (1 - s) * 0 + s * (p 1 / s) = p 1
          field_simp
          <;> ring
      · change (1 - s) • z + s • z = z
        rw [← add_smul, sub_add_cancel, one_smul]
    rwa [he] at hm

private theorem saturated_midpoint_cylinder {d : ℕ}
    {K : Set (V d)} (hK : IsConvexBody K)
    {a b c : V d} {Φ : Frame d} {t : PlaneSpace d}
    (hf : InFrame K a b c Φ t (1 / 2) (1 / 2) (1 / 2) 1)
    (hp : commonProjection Φ t K a b c = projection Φ K)
    (he : tripleOverlap K a b c =
      (1 / 4) * cylRatio K Φ (commonProjection Φ t K a b c)) :
    IsConvexBody (projection Φ K) ∧ Φ '' K = stdTriangle2D ×ˢ projection Φ K := by
  let D := projection Φ K
  let H := cap Φ t D (1 / 2) (1 / 2) (1 / 2)
  let C := commonSet K a b c
  have hS := affine_body hK Φ
  have hD : IsConvexBody D := snd_body hS
  have hsub : C ⊆ H := by
    have h := common_subset_cap hf (by norm_num)
    rw [hp] at h
    norm_num [slack, maxSum] at h
    exact h
  have hCclosed : IsClosed C :=
    ((shift_compact hK a).isClosed.inter (shift_compact hK b).isClosed).inter
      (shift_compact hK c).isClosed
  have hCfin : volume C ≠ ⊤ := by
    have hs : C ⊆ K + {a} := fun _ hx => hx.1.1
    exact (lt_of_le_of_lt (measure_mono hs)
      (shift_compact hK a).measure_lt_top).ne
  obtain ⟨hvol, hHfin⟩ :=
    cap_volume Φ t hD.isCompact (1 / 2) (1 / 2) (1 / 2) (by norm_num)
  have hr : (volume C).toReal = (volume H).toReal := by
    rw [hp] at he
    change (volume C).toReal / (volume K).toReal =
      (1 / 4) * ((volume (cylinder Φ D)).toReal / (volume K).toReal) at he
    rw [← mul_div_assoc] at he
    have hh := (div_left_inj' hK.volume_toReal_pos.ne').mp he
    change (volume C).toReal =
      (volume (cap Φ t D (1 / 2) (1 / 2) (1 / 2))).toReal
    rw [hvol, hh]
    ring
  have hv : volume C = volume H := by
    calc
      volume C = ENNReal.ofReal (volume C).toReal :=
        (ENNReal.ofReal_toReal hCfin).symm
      _ = ENNReal.ofReal (volume H).toReal := by rw [hr]
      _ = volume H := ENNReal.ofReal_toReal hHfin
  have hz : volume (H \ C) = 0 := by
    rw [measure_sdiff hsub hCclosed.measurableSet.nullMeasurableSet hCfin,
      hv, tsub_self]
  have hfill : H ⊆ C :=
    convex_closed_cover (midpoint_cap_convex Φ t hD.convex)
      (midpoint_cap_interior Φ t hD.interior_nonempty) hCclosed hz
  refine ⟨hD, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hf.1 x hx, Φ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨p, z⟩ ⟨hp', hz'⟩
    have hget : ∀ (q : V 2), 1 / 2 ≤ q 0 → 1 / 2 ≤ q 1 →
        q 0 + q 1 ≤ 3 / 2 →
        ((q - centerA (1 / 2) 1, z) ∈ Φ '' K) ∧
        ((q - centerB (1 / 2) 1, z) ∈ Φ '' K) ∧
        ((q - centerC (1 / 2) 1, z) ∈ Φ '' K) := by
      intro q hq0 hq1 hqs
      let y := Φ.symm ((q, z) - (Φ 0 + t))
      have hy : coord Φ t y = (q, z) := by
        unfold coord y
        rw [Φ.apply_symm_apply, sub_add_cancel]
      have hyH : y ∈ H := by
        change 1 / 2 ≤ (coord Φ t y).1 0 ∧ 1 / 2 ≤ (coord Φ t y).1 1 ∧
          (coord Φ t y).1 0 + (coord Φ t y).1 1 ≤ 1 / 2 + 1 / 2 + 1 / 2 ∧
          (coord Φ t y).2 ∈ D
        rw [hy]
        refine ⟨hq0, hq1, ?_, hz'⟩
        change q 0 + q 1 ≤ 1 / 2 + 1 / 2 + 1 / 2
        linarith only [hqs]
      have hyC := hfill hyH
      have hmem : ∀ x : V d, ∀ r : V 2, Φ x + t = (r, 0) →
          y ∈ K + {x} → (q - r, z) ∈ Φ '' K := by
        intro x r hx hxy
        rw [affine_shift_mem Φ t, hx] at hxy
        change coord Φ t y - (r, 0) ∈ Φ '' K at hxy
        rw [hy] at hxy
        change (q - r, z - 0) ∈ Φ '' K at hxy
        rwa [sub_zero] at hxy
      exact ⟨hmem a _ hf.2.1 hyC.1.1, hmem b _ hf.2.2.1 hyC.1.2,
        hmem c _ hf.2.2.2 hyC.2⟩
    have h0 := (hget ![1 / 2, 1 / 2] (by norm_num) (by norm_num)
      (by norm_num)).2.2
    have h1 := (hget ![1, 1 / 2] (by norm_num) (by norm_num)
      (by norm_num)).1
    have h2 := (hget ![1 / 2, 1] (by norm_num) (by norm_num)
      (by norm_num)).2.1
    have he0 : (![1 / 2, 1 / 2] : V 2) - centerC (1 / 2) 1 = 0 := by
      funext i
      fin_cases i <;> norm_num [centerC]
    have he1 : (![1, 1 / 2] : V 2) - centerA (1 / 2) 1 = ![1, 0] := by
      funext i
      fin_cases i <;> norm_num [centerA]
    have he2 : (![1 / 2, 1] : V 2) - centerB (1 / 2) 1 = ![0, 1] := by
      funext i
      fin_cases i <;> norm_num [centerB]
    rw [he0] at h0
    rw [he1] at h1
    rw [he2] at h2
    exact triangle_of_vertices hS.convex z h0 h1 h2 hp'

private theorem positive_pair_case {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a b c : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : NoTrans K a b c)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (V d)))
    (hab' : ¬ Gap K a b) (hac' : ¬ Gap K a c) (hbc' : ¬ Gap K b c) :
    total K a b c ≤ 1 ∧ pairs K a b c < 1 ∧
      (total K a b c = 1 → Tri K {a, b, c}) := by
  obtain ⟨Φ, t, u, v, w, r, hu, hu', hv, hv', hw, hw', hr, hf⟩ :=
    frame_exists hd hK hab hac hbc hn hcol hab' hac' hbc'
  obtain ⟨hp, hlat, hproj⟩ :=
    lattice_integral_bound hK hn hf hu hu' hv hv' hw hw' hr
  let q := cylRatio K Φ (commonProjection Φ t K a b c)
  have hq : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have harea : tripleOverlap K a b c ≤ (r * slack u v w r) ^ 2 * q :=
    common_area_le hK hf hr
  have hdet := area_bound hu hu' hv hv' hw hw' hr
  have hcomp : (r * slack u v w r) ^ 2 * q ≤ r ^ 2 * determinant u v w * q := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdet (sq_nonneg r)) hq
  change pairs K a b c + r ^ 2 * determinant u v w * q ≤ 1 at hlat
  refine ⟨?_, hp, ?_⟩
  · unfold total
    linarith
  · intro he
    unfold total at he
    have heq : pairs K a b c + r ^ 2 * determinant u v w * q = 1 := by
      linarith
    have hpos : 0 < q := by
      by_contra! hh
      have hz := le_antisymm hh hq
      rw [hz, mul_zero, add_zero] at heq
      linarith
    have hecomp : (r * slack u v w r) ^ 2 * q =
        r ^ 2 * determinant u v w * q := by linarith
    have hr0 : 0 < r := by linarith
    have hedet : slack u v w r ^ 2 = determinant u v w := by
      rw [mul_pow] at hecomp
      exact mul_left_cancel₀ (pow_ne_zero 2 hr0.ne')
        (mul_right_cancel₀ hpos.ne' hecomp)
    obtain ⟨hue, hve, hwe, hre⟩ := area_rigid hu hu' hv hv' hw hw' hr hedet
    have hpr := hproj heq
    have htr : tripleOverlap K a b c = r ^ 2 * determinant u v w * q := by
      linarith
    subst u
    subst v
    subst w
    subst r
    have htr' : tripleOverlap K a b c =
        (1 / 4) * cylRatio K Φ (commonProjection Φ t K a b c) := by
      change tripleOverlap K a b c = (1 / 4) * q
      rw [htr]
      norm_num [determinant]
    obtain ⟨hD, hprod⟩ := saturated_midpoint_cylinder hK hf hpr htr'
    obtain ⟨z, hz⟩ := hD.nonempty
    let v' : PlaneSpace d := t + (0, z)
    have ha : Φ a + v' = (triangleEdgeMidpoint2D 0, z) := by
      dsimp [v']
      rw [← add_assoc, hf.2.1]
      simp [centerA, triangleEdgeMidpoint2D]
    have hb : Φ b + v' = (triangleEdgeMidpoint2D 1, z) := by
      dsimp [v']
      rw [← add_assoc, hf.2.2.1]
      norm_num [centerB, triangleEdgeMidpoint2D]
    have hc : Φ c + v' = (triangleEdgeMidpoint2D 2, z) := by
      dsimp [v']
      rw [← add_assoc, hf.2.2.2]
      norm_num [centerC, triangleEdgeMidpoint2D]
    refine ⟨Φ, projection Φ K, z, v', hD, hz, hprod, ?_⟩
    simp only [Set.image_insert_eq, Set.image_singleton, ha, hb, hc]

end Planar

section TriangleConverse

private theorem triangle_intersections (p : V 2) :
    let A := p - triangleEdgeMidpoint2D 0 ∈ stdTriangle2D
    let B := p - triangleEdgeMidpoint2D 1 ∈ stdTriangle2D
    let C := p - triangleEdgeMidpoint2D 2 ∈ stdTriangle2D
    let H := 1 / 2 ≤ p 0 ∧ 1 / 2 ≤ p 1 ∧ p 0 + p 1 ≤ 3 / 2
    (A ∧ B ↔ H) ∧ (A ∧ C ↔ H) ∧ (B ∧ C ↔ H) ∧ (A ∧ B ∧ C ↔ H) := by
  dsimp [triangleEdgeMidpoint2D, stdTriangle2D]
  try simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩
  constructor
  · constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩
  constructor
  · constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩
  · constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩

private theorem triangle_ordered_eq {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {a b c : V d} (Φ : Frame d) (D : Set (V (d - 2)))
    (t : PlaneSpace d) (hD : IsConvexBody D)
    (hprod : Φ '' K = stdTriangle2D ×ˢ D)
    (ha : Φ a + t = (triangleEdgeMidpoint2D 0, 0))
    (hb : Φ b + t = (triangleEdgeMidpoint2D 1, 0))
    (hc : Φ c + t = (triangleEdgeMidpoint2D 2, 0)) :
    total K a b c = 1 := by
  let H := cap Φ t D (1 / 2) (1 / 2) (1 / 2)
  have hm : ∀ (y x : V d) (i : Fin 3),
      Φ x + t = (triangleEdgeMidpoint2D i, 0) →
      (y ∈ K + {x} ↔
        (coord Φ t y).1 - triangleEdgeMidpoint2D i ∈ stdTriangle2D ∧
        (coord Φ t y).2 ∈ D) := by
    intro y x i hx
    rw [affine_shift_mem Φ t, hx, hprod]
    change ((coord Φ t y).1 - triangleEdgeMidpoint2D i ∈ stdTriangle2D ∧
      (coord Φ t y).2 - 0 ∈ D) ↔ _
    rw [sub_zero]
  have hH : ∀ y, y ∈ H ↔
      (1 / 2 ≤ (coord Φ t y).1 0 ∧ 1 / 2 ≤ (coord Φ t y).1 1 ∧
        (coord Φ t y).1 0 + (coord Φ t y).1 1 ≤ 3 / 2) ∧
        (coord Φ t y).2 ∈ D := by
    intro y
    dsimp [H, cap]
    rw [show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num]
    tauto
  have hAB : (K + {a}) ∩ (K + {b}) = H := by
    ext y
    rw [mem_inter_iff, hm y a 0 ha, hm y b 1 hb, hH]
    have hh := (triangle_intersections (coord Φ t y).1).1
    tauto
  have hAC : (K + {a}) ∩ (K + {c}) = H := by
    ext y
    rw [mem_inter_iff, hm y a 0 ha, hm y c 2 hc, hH]
    have hh := (triangle_intersections (coord Φ t y).1).2.1
    tauto
  have hBC : (K + {b}) ∩ (K + {c}) = H := by
    ext y
    rw [mem_inter_iff, hm y b 1 hb, hm y c 2 hc, hH]
    have hh := (triangle_intersections (coord Φ t y).1).2.2.1
    tauto
  have hABC : (K + {a}) ∩ (K + {b}) ∩ (K + {c}) = H := by
    ext y
    rw [mem_inter_iff, mem_inter_iff, hm y a 0 ha, hm y b 1 hb, hm y c 2 hc, hH]
    have hh := (triangle_intersections (coord Φ t y).1).2.2.2
    tauto
  have hcy : cylinder Φ D = K := by
    ext x
    change Φ x ∈ stdTriangle2D ×ˢ D ↔ x ∈ K
    rw [← hprod]
    constructor
    · rintro ⟨y, hy, he⟩
      exact Φ.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hv : (volume H).toReal = (1 / 2 : ℝ) ^ 2 * (volume K).toReal := by
    have hh := (cap_volume Φ t hD.isCompact (1 / 2) (1 / 2) (1 / 2)
      (by norm_num)).1
    rw [hcy] at hh
    exact hh
  unfold total pairs pairOverlap tripleOverlap
  rw [hABC, hAB, hAC, hBC, hv]
  field_simp [hK.volume_toReal_pos.ne']
  <;> ring

private theorem triangle_eq {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {a b c : V d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : Tri K {a, b, c}) : total K a b c = 1 := by
  obtain ⟨Φ, D, z, v, hD, _, hprod, him⟩ := ht
  have hi : Function.Injective (fun x => Φ x + v) := by
    intro x y h
    exact Φ.injective (add_right_cancel h)
  obtain ⟨x, y, w, he, hx, hy, hw⟩ := order_image hi him
  let t : PlaneSpace d := v - (0, z)
  have hx' : Φ x + t = (triangleEdgeMidpoint2D 0, 0) := by
    dsimp [t]
    rw [← add_sub_assoc, hx]
    simp
  have hy' : Φ y + t = (triangleEdgeMidpoint2D 1, 0) := by
    dsimp [t]
    rw [← add_sub_assoc, hy]
    simp
  have hw' : Φ w + t = (triangleEdgeMidpoint2D 2, 0) := by
    dsimp [t]
    rw [← add_sub_assoc, hw]
    simp
  rw [total_congr hab hac hbc he]
  exact triangle_ordered_eq hK Φ D t hD hprod hx' hy' hw'

end TriangleConverse

section Assembly

private def Forward {d : ℕ} (K : Set (V d)) (a b c : V d) : Prop :=
  total K a b c ≤ 1 ∧
  (¬ Collinear ℝ ({a, b, c} : Set (V d)) → pairs K a b c < 1) ∧
  (¬ Collinear ℝ ({a, b, c} : Set (V d)) →
    total K a b c = 1 → Tri K {a, b, c}) ∧
  (Collinear ℝ ({a, b, c} : Set (V d)) →
    total K a b c = 1 → Rod K {a, b, c})

private theorem forward_swap12 {d : ℕ} {K : Set (V d)} {a b c : V d}
    (h : Forward K b a c) : Forward K a b c := by
  unfold Forward at h ⊢
  rw [total_swap12, pairs_swap12, set_swap12] at h
  exact h

private theorem forward_swap23 {d : ℕ} {K : Set (V d)} {a b c : V d}
    (h : Forward K a c b) : Forward K a b c := by
  unfold Forward at h ⊢
  rw [total_swap23, pairs_swap23, set_swap23] at h
  exact h

private theorem gap_forward {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a b c : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgap : Gap K a c) : Forward K a b c := by
  have hle := gap_total_le hK hgap b
  have hzero := gap_triple_zero hK hgap b
  have hcol : total K a b c = 1 → Collinear ℝ ({a, b, c} : Set (V d)) := by
    intro he
    have hc := covered_of_total_eq hK hgap he
    obtain ⟨α, _, _, hα⟩ := cover_between hK hc hab hac hbc
    exact between_collinear hα
  refine ⟨hle, ?_, ?_, ?_⟩
  · intro hn
    have hlt : total K a b c < 1 :=
      lt_of_le_of_ne hle (fun he => hn (hcol he))
    unfold total at hlt
    rw [hzero, add_zero] at hlt
    exact hlt
  · intro hn he
    exact (hn (hcol he)).elim
  · intro _ he
    exact rod_of_cover hd hK hab hac hbc hgap (covered_of_total_eq hK hgap he)

private theorem all_forward {d : ℕ} (hd : 1 ≤ d)
    {K : Set (V d)} (hK : IsConvexBody K) {a b c : V d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hn : NoTrans K a b c) : Forward K a b c := by
  by_cases hac' : Gap K a c
  · exact gap_forward hd hK hab hac hbc hac'
  by_cases hab' : Gap K a b
  · exact forward_swap23 (gap_forward hd hK hac hab hbc.symm hab')
  by_cases hbc' : Gap K b c
  · exact forward_swap12 (gap_forward hd hK hab.symm hbc hac hbc')
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set (V d)) := by
    intro hc
    rcases collinear_has_gap hK hab hac hbc hn hc with h | h | h
    · exact hac' h
    · exact hab' h
    · exact hbc' h
  obtain ⟨hle, hstrict, heq⟩ :=
    positive_pair_case hd hK hab hac hbc hn hcol hab' hac' hbc'
  exact ⟨hle, fun _ => hstrict, fun _ => heq, fun hc => (hcol hc).elim⟩

end Assembly

theorem theorem_1_3_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K)) :
    pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃ +
      tripleOverlap K x₁ x₂ x₃ ≤ 1 ∧
    (¬ Collinear ℝ ({x₁, x₂, x₃} : Set (Fin d → ℝ)) →
      pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃ < 1) ∧
    (¬ Collinear ℝ ({x₁, x₂, x₃} : Set (Fin d → ℝ)) →
      (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃ +
          tripleOverlap K x₁ x₂ x₃ = 1 ↔
        ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) × (Fin (d - 2) → ℝ))
          (D : Set (Fin (d - 2) → ℝ)) (z₀ : Fin (d - 2) → ℝ)
          (v : (Fin 2 → ℝ) × (Fin (d - 2) → ℝ)),
          IsConvexBody D ∧ z₀ ∈ D ∧ Φ '' K = stdTriangle2D ×ˢ D ∧
          ({Φ x₁ + v, Φ x₂ + v, Φ x₃ + v} : Set ((Fin 2 → ℝ) × (Fin (d - 2) → ℝ))) =
            {(triangleEdgeMidpoint2D 0, z₀), (triangleEdgeMidpoint2D 1, z₀),
             (triangleEdgeMidpoint2D 2, z₀)})) ∧
    (Collinear ℝ ({x₁, x₂, x₃} : Set (Fin d → ℝ)) →
      (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃ +
          tripleOverlap K x₁ x₂ x₃ = 1 ↔
        ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × (Fin (d - 1) → ℝ))
          (D : Set (Fin (d - 1) → ℝ)) (α : ℝ) (z₀ : Fin (d - 1) → ℝ)
          (v : ℝ × (Fin (d - 1) → ℝ)),
          IsConvexBody D ∧ 0 < α ∧ α < 1 ∧ z₀ ∈ D ∧
          Φ '' K = Set.Icc (0 : ℝ) 1 ×ˢ D ∧
          ({Φ x₁ + v, Φ x₂ + v, Φ x₃ + v} : Set (ℝ × (Fin (d - 1) → ℝ))) =
            {(0, z₀), (α, z₀), (1, z₀)})) := by
  obtain ⟨hle, hstrict, htri, hrod⟩ := all_forward hd hK h12 h13 h23 hNoTrans
  refine ⟨hle, hstrict, ?_, ?_⟩
  · intro hcol
    constructor
    · intro he
      obtain ⟨Φ, D, z, v, hD, hz, hp, him⟩ := htri hcol he
      refine ⟨Φ, D, z, v, hD, hz, hp, ?_⟩
      simpa only [Set.image_insert_eq, Set.image_singleton] using him
    · rintro ⟨Φ, D, z, v, hD, hz, hp, him⟩
      apply triangle_eq hK h12 h13 h23
      refine ⟨Φ, D, z, v, hD, hz, hp, ?_⟩
      simpa only [Set.image_insert_eq, Set.image_singleton] using him
  · intro hcol
    constructor
    · intro he
      obtain ⟨Φ, D, α, z, v, hD, hα, hα', hz, hp, him⟩ := hrod hcol he
      refine ⟨Φ, D, α, z, v, hD, hα, hα', hz, hp, ?_⟩
      simpa only [Set.image_insert_eq, Set.image_singleton] using him
    · rintro ⟨Φ, D, α, z, v, hD, hα, hα', hz, hp, him⟩
      apply rod_eq hK h12 h13 h23 hNoTrans
      refine ⟨Φ, D, α, z, v, hD, hα, hα', hz, hp, ?_⟩
      simpa only [Set.image_insert_eq, Set.image_singleton] using him

end PairOverlaps.Triple
