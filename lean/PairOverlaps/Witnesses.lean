-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic

/-!
# Concrete Non-Vacuous Witnesses for `PairOverlaps.Defs`

Verifies that the core geometric predicates in `PairOverlaps.Defs` are non-vacuous and agree
with standard geometric objects on explicit examples:
- `stdTriangle2D` is a convex body in `ℝ²` (`stdTriangle2D_isConvexBody`).
- Its three edge midpoints `triangleEdgeMidpoint2D 0, 1, 2` have no translate inside
  `interior stdTriangle2D` and form a `IsMarkedTriple` (common point `(5/8, 5/8)`).
- The barycentric coordinates `baryCoords (triangleEdgeMidpoint2D j)` equal
  `triangleEdgeMidpoint j` for every `j : Fin 3`.
-/

open MeasureTheory Set Finset
open scoped Pointwise BigOperators

@[expose] public section

namespace PairOverlaps.Witnesses

/-- The interior of `stdTriangle2D` contains `(1/4, 1/4)`. -/
theorem mem_interior_stdTriangle2D : (![(1 / 4 : ℝ), 1 / 4] : Fin 2 → ℝ) ∈ interior stdTriangle2D := by
  have hopen : IsOpen {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} := by
    have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
    have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add h1) continuous_const))
  have hsub : {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} ⊆ stdTriangle2D := fun p hp =>
    ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  exact interior_maximal hsub hopen ⟨by norm_num, by norm_num, by norm_num⟩

/-- `stdTriangle2D` is a convex body in `ℝ²`. -/
theorem stdTriangle2D_isConvexBody : IsConvexBody stdTriangle2D := by
  refine ⟨?_, ?_, ⟨![1 / 4, 1 / 4], mem_interior_stdTriangle2D⟩⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2, hy.2.2]
  · have hclosed : IsClosed stdTriangle2D := by
      have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
      have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
      exact (isClosed_le continuous_const h0).inter
        ((isClosed_le continuous_const h1).inter (isClosed_le (h0.add h1) continuous_const))
    have hsub : stdTriangle2D ⊆ Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
      intro p hp i _
      fin_cases i
      · exact ⟨hp.1, by show p 0 ≤ 1; linarith [hp.2.1, hp.2.2]⟩
      · exact ⟨hp.2.1, by show p 1 ≤ 1; linarith [hp.1, hp.2.2]⟩
    exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub

/-- `baryCoords` maps each `triangleEdgeMidpoint2D j` to `triangleEdgeMidpoint j`. -/
theorem baryCoords_triangleEdgeMidpoint2D (j : Fin 3) :
    baryCoords (triangleEdgeMidpoint2D j) = triangleEdgeMidpoint j := by
  fin_cases j <;> ext k <;> fin_cases k <;> norm_num [baryCoords, triangleEdgeMidpoint2D, triangleEdgeMidpoint]

/-- No translate of the three edge midpoints of `stdTriangle2D` lies inside `interior stdTriangle2D`. -/
theorem stdTriangle2D_midpoints_no_translate (t : Fin 2 → ℝ) :
    ¬ (triangleEdgeMidpoint2D 0 + t ∈ interior stdTriangle2D ∧
       triangleEdgeMidpoint2D 1 + t ∈ interior stdTriangle2D ∧
       triangleEdgeMidpoint2D 2 + t ∈ interior stdTriangle2D) := by
  rintro ⟨h0, h1, h2⟩
  have hmem_int : ∀ p ∈ interior stdTriangle2D, 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 := by
    intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have h1' : p - ![ε / 2, 0] ∈ stdTriangle2D := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [abs_of_pos hε] <;> linarith)
    have h2' : p - ![0, ε / 2] ∈ stdTriangle2D := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [abs_of_pos hε] <;> linarith)
    have h3' : p + ![ε / 2, 0] ∈ stdTriangle2D := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [abs_of_pos hε] <;> linarith)
    have h1a := h1'.1; have h2a := h2'.2.1; have h3a := h3'.2.2
    simp at h1a h2a h3a
    exact ⟨by linarith, by linarith, by linarith⟩
  have ha := hmem_int _ h0
  have hb := hmem_int _ h1
  have hc := hmem_int _ h2
  simp [triangleEdgeMidpoint2D] at ha hb hc
  linarith

/-- The three edge midpoints of `stdTriangle2D` form a marked triple (`(5/8, 5/8)` lies in all
three translated interiors). -/
theorem stdTriangle2D_midpoints_marked :
    IsMarkedTriple stdTriangle2D
      (triangleEdgeMidpoint2D 0) (triangleEdgeMidpoint2D 1) (triangleEdgeMidpoint2D 2) := by
  refine ⟨?_, ?_, ?_, ⟨![5 / 8, 5 / 8], ?_⟩⟩
  · intro h; have := congrFun h 0; norm_num [triangleEdgeMidpoint2D] at this
  · intro h; have := congrFun h 0; norm_num [triangleEdgeMidpoint2D] at this
  · intro h; have := congrFun h 1; norm_num [triangleEdgeMidpoint2D] at this
  · have hopen : IsOpen {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} := by
      have h0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
      have h1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
      exact (isOpen_lt continuous_const h0).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add h1) continuous_const))
    have hsub : {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} ⊆ stdTriangle2D := fun p hp =>
      ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have mem_int : ∀ p : Fin 2 → ℝ, 0 < p 0 → 0 < p 1 → p 0 + p 1 < 1 →
        p ∈ interior stdTriangle2D := fun p h1 h2 h3 =>
      interior_maximal hsub hopen ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨![5 / 8, 1 / 8], mem_int _ (by norm_num) (by norm_num) (by norm_num),
        triangleEdgeMidpoint2D 0, rfl, ?_⟩
      ext i; fin_cases i <;> norm_num [triangleEdgeMidpoint2D]
    · refine ⟨![1 / 8, 5 / 8], mem_int _ (by norm_num) (by norm_num) (by norm_num),
        triangleEdgeMidpoint2D 1, rfl, ?_⟩
      ext i; fin_cases i <;> norm_num [triangleEdgeMidpoint2D]
    · refine ⟨![1 / 8, 1 / 8], mem_int _ (by norm_num) (by norm_num) (by norm_num),
        triangleEdgeMidpoint2D 2, rfl, ?_⟩
      ext i; fin_cases i <;> norm_num [triangleEdgeMidpoint2D]

end PairOverlaps.Witnesses
