-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.Triple
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Stability

private abbrev Plane := Fin 2 → ℝ

private theorem four_triple_le_one {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K)) :
    4 * tripleOverlap K x₁ x₂ x₃ ≤ 1 := by
  have hsum := (Triple.theorem_1_3_proof hd hK h12 h13 h23 hNoTrans).1
  have hfin (x y : Fin d → ℝ) :
      volume ((K + {x}) ∩ (K + {y})) ≠ ⊤ := by
    have hx : IsCompact (K + {x}) := hK.isCompact.add isCompact_singleton
    exact ne_top_of_le_ne_top hx.measure_lt_top.ne
      (measure_mono Set.inter_subset_left)
  have hle (x y : Fin d → ℝ)
      (hs : (K + {x₁}) ∩ (K + {x₂}) ∩ (K + {x₃}) ⊆
        (K + {x}) ∩ (K + {y})) :
      tripleOverlap K x₁ x₂ x₃ ≤ pairOverlap K x y := by
    unfold tripleOverlap pairOverlap
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hfin x y) (measure_mono hs)) ENNReal.toReal_nonneg
  have h₁ := hle x₁ x₂ (fun _ hz => hz.1)
  have h₂ := hle x₁ x₃ (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have h₃ := hle x₂ x₃ (fun _ hz => ⟨hz.1.2, hz.2⟩)
  linarith

private theorem final_scalar_bound {a ε : ℝ} (ha : 4 * a ≤ 1) (he : 0 ≤ ε) :
    (4 * ε + ε ^ 2) * a ≤ ε + ε ^ 2 / 4 := by
  have h := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ ε + ε ^ 2 / 4 by positivity)
  nlinarith only [h]

private noncomputable def det₀ (u v w : ℝ) : ℝ :=
  u * v * w + (1 - u) * (1 - v) * (1 - w)

private theorem determinant_lower {L u v w : ℝ}
    (hu : L ≤ u ∧ u ≤ 1 - L)
    (hv : L ≤ v ∧ v ≤ 1 - L)
    (hw : L ≤ w ∧ w ≤ 1 - L) :
    L * (1 - L) ≤ det₀ u v w := by
  have hL : L ≤ 1 / 2 := by linarith [hu.1, hu.2]
  rcases lt_or_eq_of_le hL with hlt | heq
  · have hp : 0 < 1 - 2 * L := by linarith
    have ha : 0 ≤ (u - L) * (v - L) * (w - L) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.1))
        (sub_nonneg.mpr hw.1)
    have hb : 0 ≤ (1 - L - u) * (1 - L - v) * (1 - L - w) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2))
        (sub_nonneg.mpr hw.2)
    apply le_of_mul_le_mul_left _ hp
    unfold det₀
    nlinarith only [ha, hb]
  · have hu' : u = 1 / 2 := by linarith [hu.1, hu.2]
    have hv' : v = 1 / 2 := by linarith [hv.1, hv.2]
    have hw' : w = 1 / 2 := by linarith [hw.1, hw.2]
    rw [heq, hu', hv', hw']
    norm_num [det₀]

private theorem stability_parameters {L δ D ε r : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hδ : 0 ≤ δ) (hδL : δ < L) (hL : L ≤ 1 / 2)
    (hD : L * (1 - L) ≤ D)
    (hsl : D ≤ (1 + ε) * (L - δ) ^ 2)
    (hr : 1 ≤ r) (hrδ : δ * r = r - 1) :
    1 / 3 ≤ L ∧
    1 / 2 - ε / 4 ≤ L ∧
    1 + ε ≤ D * (2 + ε) ^ 2 ∧
    δ ≤ ε / 4 ∧ r ≤ 4 / 3 ∧ r - 1 ≤ ε / 3 := by
  have hLp : 0 < L := lt_of_le_of_lt hδ hδL
  have hs : (L - δ) ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδL.le)]
  have hs' : D ≤ (1 + ε) * L ^ 2 :=
    hsl.trans (mul_le_mul_of_nonneg_left hs (by linarith))
  have hmain : 1 ≤ (2 + ε) * L := by
    apply le_of_mul_le_mul_right _ hLp
    nlinarith only [hD, hs']
  have hthird : 1 / 3 ≤ L := by
    nlinarith only [hmain, mul_le_mul_of_nonneg_right he' hLp.le]
  have hhalf : 1 / 2 - ε / 4 ≤ L := by
    nlinarith only [hmain, mul_le_mul_of_nonneg_left hL he]
  have hsecond : 1 ≤ (2 + ε) * (1 - L) := by
    nlinarith only [hL, he, mul_le_mul_of_nonneg_left hL he]
  have hprod := mul_nonneg (sub_nonneg.mpr hmain) (sub_nonneg.mpr hsecond)
  have hdet : 1 + ε ≤ D * (2 + ε) ^ 2 := by
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hD (sq_nonneg (2 + ε))]
  have hsq : L ^ 2 ≤ D := by
    nlinarith only [hD, mul_le_mul_of_nonneg_left hL hLp.le]
  have hδ' : 2 * δ ≤ ε * (L - δ) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hδL)
    nlinarith only [hsq, hsl, sq_nonneg δ]
  have hδ'' : δ ≤ ε / 4 := by
    nlinarith only [hδ', mul_nonneg he hδ, mul_le_mul_of_nonneg_left hL he]
  have hrp : 0 ≤ r := by linarith
  have hr' : r ≤ 4 / 3 := by
    have hx : δ ≤ 1 / 4 := by linarith
    nlinarith only [hrδ, mul_le_mul_of_nonneg_right hx hrp]
  have hr'' : r - 1 ≤ ε / 3 := by
    nlinarith only [hrδ, mul_le_mul_of_nonneg_right hδ'' hrp,
      mul_le_mul_of_nonneg_left hr' he]
  exact ⟨hthird, hhalf, hdet, hδ'', hr', hr''⟩

private theorem midpoint_value (j k : Fin 3) :
    triangleEdgeMidpoint j k = if j = k then 0 else 1 / 2 := by
  fin_cases j <;> fin_cases k <;> norm_num [triangleEdgeMidpoint]

private theorem center_scalar_bound {L ε r b : ℝ} {j k : Fin 3}
    (he : 0 ≤ ε) (hL : 1 / 2 - ε / 4 ≤ L)
    (hr : 1 ≤ r) (hr' : r ≤ 4 / 3) (hr'' : r - 1 ≤ ε / 3)
    (hb : (j = k → b = 0) ∧ (j ≠ k → L ≤ b ∧ b ≤ 1 - L)) :
    |r * b + (1 - r) / 3 - triangleEdgeMidpoint j k| ≤ ε / 2 := by
  rw [midpoint_value]
  by_cases hj : j = k
  · rw [if_pos hj, hb.1 hj]
    rw [abs_le]
    constructor <;> linarith
  · rw [if_neg hj]
    obtain ⟨hb₁, hb₂⟩ := hb.2 hj
    have hb₃ : 1 / 2 - ε / 4 ≤ b := hL.trans hb₁
    have hb₄ : b ≤ 1 / 2 + ε / 4 := by linarith
    have hrp : 0 ≤ r := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hb₃ hrp
    have h₂ := mul_le_mul_of_nonneg_left hb₄ hrp
    have h₃ := mul_le_mul_of_nonneg_left hr' he
    rw [abs_le]
    constructor <;> nlinarith only [h₁, h₂, h₃, hr, hr'', he]

private theorem volume_scalar_bound {D p m a V S ε : ℝ}
    (he : 0 ≤ ε) (hD : 0 < D) (hp : 0 < p) (hm : 0 ≤ m)
    (hV : 0 < V)
    (hdet : 1 + ε ≤ D * (2 + ε) ^ 2)
    (hbudget : p + m ≤ (1 + ε) * (a * V))
    (hmiss : D * (S + 4 * (a * V) - 4 * m) ≤ p) :
    S / V ≤ (4 * ε + ε ^ 2) * a := by
  have h₁ := mul_le_mul_of_nonneg_right hdet hp.le
  have h₂ := mul_le_mul_of_nonneg_left hmiss (show 0 ≤ 1 + ε by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hbudget (sq_nonneg (2 + ε))
  have h₄ := mul_nonneg (mul_nonneg hD.le hm) (sq_nonneg ε)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hD.le
  have h₆ : D * (1 + ε) * (S + 4 * (a * V)) ≤
      D * (2 + ε) ^ 2 * (p + m) := by
    nlinarith only [h₁, h₂, h₄]
  have h₇ : S + 4 * (a * V) ≤ (2 + ε) ^ 2 * (a * V) := by
    apply le_of_mul_le_mul_left _ (mul_pos hD (show 0 < 1 + ε by linarith))
    nlinarith only [h₅, h₆]
  apply (div_le_iff₀ hV).mpr
  nlinarith only [h₇]

private theorem body_subset_closure_interior {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    K ⊆ closure (interior K) := by
  intro x hx
  obtain ⟨z, hz⟩ := hK.interior_nonempty
  let f : ℝ → (Fin d → ℝ) := fun t => (1 - t) • x + t • z
  have hc : Continuous f := by
    unfold f
    fun_prop
  have hmem (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      f t ∈ interior K := by
    let g : (Fin d → ℝ) → (Fin d → ℝ) :=
      fun y => t⁻¹ • (y - (1 - t) • x)
    have hgc : Continuous g := by
      unfold g
      fun_prop
    have hsub : g ⁻¹' interior K ⊆ K := by
      intro y hy
      have hy' : g y ∈ K := interior_subset hy
      have h := hK.convex hx hy' (sub_nonneg.mpr ht') ht.le
        (show 1 - t + t = 1 by ring)
      have he : (1 - t) • x + t • g y = y := by
        unfold g
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        abel
      rwa [he] at h
    apply interior_maximal hsub (isOpen_interior.preimage hgc)
    change g (f t) ∈ interior K
    have he : g (f t) = z := by
      unfold g f
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rwa [he]
  by_contra hn
  have ho : IsOpen (f ⁻¹' (closure (interior K))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage hc
  have hzero : (0 : ℝ) ∈ f ⁻¹' (closure (interior K))ᶜ := by
    simpa [f] using hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hzero
  let t := min (r / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht' : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htin : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htr
  exact (hball htin) (subset_closure (hmem t ht ht'))

open MeasureTheory.Measure in
private theorem product_volume_haar (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)] :
    IsAddHaarMeasure (volume : Measure (E × F)) := by
  change IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure F))
  first
  | infer_instance
  | constructor <;> infer_instance

open MeasureTheory.Measure in
private theorem affine_volume_scale {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure F)]
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set (Fin d → ℝ), IsCompact A →
      (volume (Φ '' A)).toReal = c * (volume A).toReal := by
  let e := Φ.linear
  let μ : Measure (Fin d → ℝ) := (volume : Measure F).map e.symm
  haveI : IsAddHaarMeasure μ :=
    e.toContinuousLinearEquiv.symm.isAddHaarMeasure_map volume
  obtain ⟨c, hc, hc', he⟩ :
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (volume : Measure (Fin d → ℝ)) := by
    refine ⟨addHaarScalarFactor μ volume, ?_, ENNReal.coe_ne_top,
      isAddLeftInvariant_eq_smul _ _⟩
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
      (addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  have hΦ (x : Fin d → ℝ) : Φ x = e x + Φ 0 := by
    have h : Φ (x + 0) = e x + Φ 0 := Φ.map_vadd' 0 x
    simpa only [add_zero] using h
  have hm : Measurable e.symm :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨c.toReal, ENNReal.toReal_pos hc hc', ?_⟩
  intro A hA
  have hset : Φ '' A = (fun y => -Φ 0 + y) ⁻¹' (e.symm ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e.symm (-Φ 0 + Φ x) ∈ A
      rw [hΦ x, show -Φ 0 + (e x + Φ 0) = e x by abel,
        e.symm_apply_apply]
      exact hx
    · intro hy
      refine ⟨e.symm (-Φ 0 + y), hy, ?_⟩
      rw [hΦ, e.apply_symm_apply]
      abel
  have hvol : volume (Φ '' A) = μ A := by
    rw [hset, measure_preimage_add]
    exact (Measure.map_apply hm hA.measurableSet).symm
  rw [hvol, he, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]

private theorem extend_body_bound {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (f : (Fin d → ℝ) → ℝ) (hf : Continuous f)
    {c : ℝ} (h : ∀ x ∈ interior K, f x ≤ c) :
    ∀ x ∈ K, f x ≤ c := by
  have hs : interior K ⊆ {x | f x ≤ c} := fun x hx => h x hx
  have hc : IsClosed {x | f x ≤ c} := isClosed_le hf continuous_const
  exact fun x hx => closure_minimal hs hc (body_subset_closure_interior hK hx)

private theorem separating_triangle_map {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ}
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K)) :
    ∃ (F : (Fin d → ℝ) →ₗ[ℝ] Plane) (z : Plane),
      (∀ y ∈ K, F y + z ∈ stdTriangle2D) ∧
      1 ≤ F x₃ 0 - F x₁ 0 + (F x₃ 1 - F x₂ 1) := by
  let E := Fin d → ℝ
  let U : Set (E × E) :=
    {p | ∃ t ∈ interior K, p.1 + t ∈ interior K ∧ p.2 + t ∈ interior K}
  have ho : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨t, ht, h₁, h₂⟩
    refine ⟨(fun q : E × E => q.1 + t) ⁻¹' interior K ∩
      (fun q : E × E => q.2 + t) ⁻¹' interior K, ?_, ?_, ⟨h₁, h₂⟩⟩
    · exact fun q hq => ⟨t, ht, hq.1, hq.2⟩
    · exact (isOpen_interior.preimage (continuous_fst.add continuous_const)).inter
        (isOpen_interior.preimage (continuous_snd.add continuous_const))
  have hconv : Convex ℝ U := by
    rintro p ⟨t, ht, hp₁, hp₂⟩ q ⟨s, hs, hq₁, hq₂⟩ a b ha hb hab
    refine ⟨a • t + b • s, hK.convex.interior ht hs ha hb hab, ?_, ?_⟩
    · change a • p.1 + b • q.1 + (a • t + b • s) ∈ interior K
      rw [add_add_add_comm, ← smul_add, ← smul_add]
      exact hK.convex.interior hp₁ hq₁ ha hb hab
    · change a • p.2 + b • q.2 + (a • t + b • s) ∈ interior K
      rw [add_add_add_comm, ← smul_add, ← smul_add]
      exact hK.convex.interior hp₂ hq₂ ha hb hab
  let w : E × E := (x₁ - x₃, x₂ - x₃)
  have hw : w ∉ U := by
    rintro ⟨t, ht, h₁, h₂⟩
    apply hNoTrans (t - x₃)
    change x₁ - x₃ + t ∈ interior K at h₁
    change x₂ - x₃ + t ∈ interior K at h₂
    rw [show x₁ + (t - x₃) = x₁ - x₃ + t by abel,
      show x₂ + (t - x₃) = x₂ - x₃ + t by abel,
      show x₃ + (t - x₃) = t by abel]
    exact ⟨h₁, h₂, ht⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv ho hw
  let l : E →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ E E)
  let m : E →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inr ℝ E E)
  have hl : Continuous l := l.continuous_of_finiteDimensional
  have hm : Continuous m := m.continuous_of_finiteDimensional
  have hsplit (x y : E) : f (x, y) = l x + m y := by
    change f (x, y) = f (x, 0) + f (0, y)
    rw [← map_add]
    simp
  have hdiff (x y z : E) :
      f (x - z, y - z) = l x + m y - (l z + m z) := by
    rw [hsplit, map_sub, map_sub]
    ring
  have hinner (x : E) (hx : x ∈ interior K) (y : E) (hy : y ∈ interior K)
      (z : E) (hz : z ∈ interior K) :
      l x + m y - (l z + m z) ≤ f w := by
    rw [← hdiff]
    apply le_of_lt
    apply hf
    exact ⟨z, hz, by simpa using hx, by simpa using hy⟩
  have hall (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K)
      (z : E) (hz : z ∈ K) :
      l x + m y - (l z + m z) ≤ f w := by
    refine extend_body_bound hK (fun p => l p + m y - (l z + m z))
      ((hl.add continuous_const).sub continuous_const) ?_ x hx
    intro p hp
    refine extend_body_bound hK (fun q => l p + m q - (l z + m z))
      ((continuous_const.add hm).sub continuous_const) ?_ y hy
    intro q hq
    refine extend_body_bound hK (fun s => l p + m q - (l s + m s))
      (continuous_const.sub (hl.add hm)) ?_ z hz
    exact fun s hs => hinner p hp q hq s hs
  obtain ⟨a, ha, hmax₁⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hl.continuousOn
  obtain ⟨b, hb, hmax₂⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hm.continuousOn
  obtain ⟨q, hq, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty
    (hl.add hm).continuousOn
  let c := l a + m b - (l q + m q)
  have hcp : 0 < c := by
    obtain ⟨t, ht⟩ := hK.interior_nonempty
    have hzero : (0 : E × E) ∈ U :=
      ⟨t, ht, by simpa using ht, by simpa using ht⟩
    have hne : ∃ p ∈ U, 0 < f p := by
      have hfw : 0 < f w := by simpa using hf 0 hzero
      have hc : Continuous (fun s : ℝ => s • w) := by fun_prop
      have hopen := ho.preimage hc
      have hz : (0 : ℝ) ∈ (fun s : ℝ => s • w) ⁻¹' U := by
        simpa using hzero
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
      have hr' : 0 < r / 2 := by linarith
      refine ⟨(r / 2) • w, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
        linarith
      · rw [map_smul, smul_eq_mul]
        exact mul_pos hr' hfw
    obtain ⟨p, ⟨s, hs, hp₁, hp₂⟩, hfp⟩ := hne
    have h₁ : l (p.1 + s) ≤ l a := hmax₁ (interior_subset hp₁)
    have h₂ : m (p.2 + s) ≤ m b := hmax₂ (interior_subset hp₂)
    have h₃ : l q + m q ≤ l s + m s := hmin (interior_subset hs)
    rw [map_add] at h₁ h₂
    have h₄ : f p = l p.1 + m p.2 := hsplit p.1 p.2
    unfold c
    linarith
  let F : E →ₗ[ℝ] Plane :=
    { toFun := fun x => ![-l x / c, -m x / c]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp [map_add] <;> ring
      map_smul' := by
        intro s x
        funext i
        fin_cases i <;> simp [map_smul, smul_eq_mul] <;> ring }
  let z : Plane := ![l a / c, m b / c]
  refine ⟨F, z, ?_, ?_⟩
  · intro y hy
    have h₁ : l y ≤ l a := hmax₁ hy
    have h₂ : m y ≤ m b := hmax₂ hy
    have h₃ : l q + m q ≤ l y + m y := hmin hy
    change 0 ≤ -l y / c + l a / c ∧ 0 ≤ -m y / c + m b / c ∧
      -l y / c + l a / c + (-m y / c + m b / c) ≤ 1
    rw [← add_div, ← add_div, ← add_div]
    refine ⟨div_nonneg (by linarith) hcp.le,
      div_nonneg (by linarith) hcp.le, ?_⟩
    rw [div_le_iff₀ hcp]
    unfold c
    linarith
  · have hle := hall a ha b hb q hq
    have he : f w = l x₁ + m x₂ - (l x₃ + m x₃) := hdiff x₁ x₂ x₃
    change 1 ≤ -l x₃ / c - -l x₁ / c + (-m x₃ / c - -m x₂ / c)
    rw [← sub_div, ← sub_div, ← add_div, le_div_iff₀ hcp]
    unfold c
    linarith

private theorem common_dilated_translate {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (ha : 0 < tripleOverlap K x₁ x₂ x₃) :
    ∃ (y : Fin d → ℝ) (t : ℝ), 1 < t ∧
      y - t • x₁ ∈ K ∧ y - t • x₂ ∈ K ∧ y - t • x₃ ∈ K := by
  let A := (K + {x₁}) ∩ (K + {x₂}) ∩ (K + {x₃})
  have htr (x : Fin d → ℝ) : Convex ℝ (K + {x}) := by
    rintro _ ⟨p, hp, u, hu, rfl⟩ _ ⟨q, hq, v, hv, rfl⟩ a b ha hb hab
    have hu' : u = x := hu
    have hv' : v = x := hv
    subst u
    subst v
    refine ⟨a • p + b • q, hK.convex hp hq ha hb hab, x, rfl, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm (a • p) (a • x),
      ← add_smul, hab, one_smul]
  have hconv : Convex ℝ A := ((htr x₁).inter (htr x₂)).inter (htr x₃)
  have hne : (interior A).Nonempty := by
    rcases Set.eq_empty_or_nonempty (interior A) with he | h
    · have hfront : A ⊆ frontier A := by
        rw [frontier, he, Set.sdiff_empty]
        exact subset_closure
      have hz : volume (frontier A) = 0 := by
        first
        | exact hconv.addHaar_frontier volume
        | exact hconv.addHaar_frontier
      have hv := measure_mono_null hfront hz
      change 0 < (volume A).toReal / (volume K).toReal at ha
      rw [hv, ENNReal.toReal_zero, zero_div] at ha
      exact False.elim (lt_irrefl _ ha)
    · exact h
  obtain ⟨y, hy⟩ := hne
  let U (x : Fin d → ℝ) := (fun s : ℝ => y - s • x) ⁻¹' interior A
  have ho (x : Fin d → ℝ) : IsOpen (U x) := by
    exact isOpen_interior.preimage (by fun_prop)
  have hz (x : Fin d → ℝ) : (0 : ℝ) ∈ U x := by
    simpa [U] using hy
  have hop := ((ho x₁).inter (ho x₂)).inter (ho x₃)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 0
    ⟨⟨hz x₁, hz x₂⟩, hz x₃⟩
  have hr' : 0 < r / 2 := by linarith
  have hin : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr']
    linarith
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hball hin
  have hmem (x : Fin d → ℝ) (h : y - (r / 2) • x ∈ K + {x}) :
      y - (1 + r / 2) • x ∈ K := by
    obtain ⟨q, hq, v, hv, he⟩ := h
    have hv' : v = x := hv
    subst v
    have he' : y - (1 + r / 2) • x = q := by
      rw [add_smul, one_smul]
      calc
        y - (x + (r / 2) • x) = y - (r / 2) • x - x := by abel
        _ = q := by rw [← he, add_sub_cancel_right]
    rwa [he']
  have h₁' : y - (r / 2) • x₁ ∈ A := interior_subset h₁
  have h₂' : y - (r / 2) • x₂ ∈ A := interior_subset h₂
  have h₃' : y - (r / 2) • x₃ ∈ A := interior_subset h₃
  exact ⟨y, 1 + r / 2, by linarith, hmem x₁ h₁'.1.1,
    hmem x₂ h₂'.1.2, hmem x₃ h₃'.2⟩

private theorem column_bounds {r t u v w : ℝ} {X : Plane}
    (hr : 1 ≤ r) (ht : 1 < t)
    (hA : X ∈ stdTriangle2D)
    (hB : X - t • (![r * (1 - v), -(r * u)] : Plane) ∈ stdTriangle2D)
    (hC : X - t • (![r * w, r * (1 - w - u)] : Plane) ∈ stdTriangle2D) :
    let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
    (r - 1) / r < L ∧
      (L ≤ u ∧ u ≤ 1 - L) ∧ (L ≤ v ∧ v ≤ 1 - L) ∧
      (L ≤ w ∧ w ≤ 1 - L) := by
  intro L
  obtain ⟨hA₀, hA₁, hA₂⟩ := hA
  change 0 ≤ X 0 - t * (r * (1 - v)) ∧
    0 ≤ X 1 - t * (-(r * u)) ∧
    X 0 - t * (r * (1 - v)) + (X 1 - t * (-(r * u))) ≤ 1 at hB
  change 0 ≤ X 0 - t * (r * w) ∧
    0 ≤ X 1 - t * (r * (1 - w - u)) ∧
    X 0 - t * (r * w) + (X 1 - t * (r * (1 - w - u))) ≤ 1 at hC
  obtain ⟨hB₀, hB₁, hB₂⟩ := hB
  obtain ⟨hC₀, hC₁, hC₂⟩ := hC
  have h₀ : t * r * max (1 - v) w ≤ X 0 := by
    rcases max_choice (1 - v) w with h | h <;> rw [h] <;>
      nlinarith only [hB₀, hC₀]
  have h₁ : t * r * max u (1 - w) ≤ X 1 + t * r * u := by
    rcases max_choice u (1 - w) with h | h <;> rw [h] <;>
      nlinarith only [hA₁, hC₁]
  have h₂ : t * r * max (1 - u) v ≤ 1 - X 0 - X 1 + t * r * (1 - u) := by
    rcases max_choice (1 - u) v with h | h <;> rw [h] <;>
      nlinarith only [hA₂, hB₂]
  have hrp : 0 < r := by linarith
  have htp : 0 < t := by linarith
  have hsl : (r - 1) / r < L := by
    rw [div_lt_iff₀ hrp]
    apply lt_of_mul_lt_mul_left _ htp.le
    unfold L
    nlinarith only [h₀, h₁, h₂, ht]
  have ha := le_max_left (1 - v) w
  have hb := le_max_right (1 - v) w
  have hc := le_max_left u (1 - w)
  have hd := le_max_right u (1 - w)
  have he := le_max_left (1 - u) v
  have hf := le_max_right (1 - u) v
  refine ⟨hsl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    unfold L <;> linarith only [ha, hb, hc, hd, he, hf]

private theorem triangle_frame {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ}
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K))
    (ha : 0 < tripleOverlap K x₁ x₂ x₃) :
    ∃ (F : (Fin d → ℝ) →ₗ[ℝ] Plane) (z : Plane) (r u v w : ℝ),
      let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
      (∀ y ∈ K, F y + z ∈ stdTriangle2D) ∧
      1 ≤ r ∧ (r - 1) / r < L ∧
      (L ≤ u ∧ u ≤ 1 - L) ∧ (L ≤ v ∧ v ≤ 1 - L) ∧
      (L ≤ w ∧ w ≤ 1 - L) ∧
      F (x₂ - x₁) = ![r * (1 - v), -(r * u)] ∧
      F (x₃ - x₁) = ![r * w, r * (1 - w - u)] := by
  obtain ⟨F, z, hKz, hr⟩ := separating_triangle_map hK hNoTrans
  let r := F x₃ 0 - F x₁ 0 + (F x₃ 1 - F x₂ 1)
  change 1 ≤ r at hr
  have hrp : 0 < r := by linarith
  let u := (F x₁ 1 - F x₂ 1) / r
  let v := 1 - (F x₂ 0 - F x₁ 0) / r
  let w := (F x₃ 0 - F x₁ 0) / r
  have hu : r * u = F x₁ 1 - F x₂ 1 := by
    unfold u
    field_simp
  have hv : r * (1 - v) = F x₂ 0 - F x₁ 0 := by
    unfold v
    rw [sub_sub_cancel]
    field_simp
  have hw : r * w = F x₃ 0 - F x₁ 0 := by
    unfold w
    field_simp
  have hrdef : r = F x₃ 0 - F x₁ 0 + (F x₃ 1 - F x₂ 1) := rfl
  have h₂ : F (x₂ - x₁) = ![r * (1 - v), -(r * u)] := by
    rw [map_sub]
    funext i
    fin_cases i
    · exact hv.symm
    · change F x₂ 1 - F x₁ 1 = -(r * u)
      linarith
  have h₃ : F (x₃ - x₁) = ![r * w, r * (1 - w - u)] := by
    rw [map_sub]
    funext i
    fin_cases i
    · exact hw.symm
    · change F x₃ 1 - F x₁ 1 = r * (1 - w - u)
      nlinarith only [hrdef, hu, hw]
  obtain ⟨y, t, ht, h₁', h₂', h₃'⟩ := common_dilated_translate hK ha
  let X := F (y - t • x₁) + z
  have hmove (x : Fin d → ℝ) :
      X - t • F (x - x₁) = F (y - t • x) + z := by
    simp only [X, map_sub, map_smul, smul_sub]
    abel
  have hB : X - t • (![r * (1 - v), -(r * u)] : Plane) ∈ stdTriangle2D := by
    rw [← h₂, hmove]
    exact hKz _ h₂'
  have hC : X - t • (![r * w, r * (1 - w - u)] : Plane) ∈ stdTriangle2D := by
    rw [← h₃, hmove]
    exact hKz _ h₃'
  obtain ⟨hsl, hu', hv', hw'⟩ :=
    column_bounds hr ht (show X ∈ stdTriangle2D from hKz _ h₁') hB hC
  exact ⟨F, z, r, u, v, w, hKz, hr, hsl, hu', hv', hw', h₂, h₃⟩

private theorem split_plane {d : ℕ} (F : (Fin d → ℝ) →ₗ[ℝ] Plane)
    (p q : Fin d → ℝ)
    (hdet : F p 0 * F q 1 - F q 0 * F p 1 ≠ 0) :
    ∃ e : (Fin d → ℝ) ≃ₗ[ℝ] Plane × (Fin (d - 2) → ℝ),
      e p = (F p, 0) ∧ e q = (F q, 0) ∧ ∀ x, (e x).1 = F x := by
  let a := F p 0
  let b := F q 0
  let c := F p 1
  let g := F q 1
  let D := a * g - b * c
  have hD : D ≠ 0 := hdet
  let J : Plane →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun t =>
        ((g * t 0 - b * t 1) / D) • p + ((a * t 1 - c * t 0) / D) • q
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro s x
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hFJ (t : Plane) : F (J t) = t := by
    change F (((g * t 0 - b * t 1) / D) • p +
      ((a * t 1 - c * t 0) / D) • q) = t
    rw [map_add, map_smul, map_smul]
    funext i
    fin_cases i
    · change (g * t 0 - b * t 1) / D * a +
        (a * t 1 - c * t 0) / D * b = t 0
      field_simp
      <;> unfold D <;> ring
    · change (g * t 0 - b * t 1) / D * c +
        (a * t 1 - c * t 0) / D * g = t 1
      field_simp
      <;> unfold D <;> ring
  have hJp : J (F p) = p := by
    change ((g * a - b * c) / D) • p + ((a * c - c * a) / D) • q = p
    rw [show g * a - b * c = D by unfold D; ring,
      show a * c - c * a = 0 by ring, div_self hD, zero_div,
      one_smul, zero_smul, add_zero]
  have hJq : J (F q) = q := by
    change ((g * b - b * g) / D) • p + ((a * g - c * b) / D) • q = q
    rw [show g * b - b * g = 0 by ring,
      show a * g - c * b = D by unfold D; ring, div_self hD, zero_div,
      one_smul, zero_smul, zero_add]
  let Q : (Fin d → ℝ) ≃ₗ[ℝ] Plane × LinearMap.ker F :=
    { toFun := fun x => (F x, ⟨x - J (F x), by
        rw [LinearMap.mem_ker, map_sub, hFJ, sub_self]⟩)
      invFun := fun y => J y.1 + y.2.val
      left_inv := by
        intro x
        change J (F x) + (x - J (F x)) = x
        abel
      right_inv := by
        rintro ⟨t, x⟩
        have hx : F x.val = 0 := x.property
        have he : F (J t + x.val) = t := by
          rw [map_add, hFJ, hx, add_zero]
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          change J t + x.val - J (F (J t + x.val)) = x.val
          rw [he]
          abel
      map_add' := by
        intro x y
        apply Prod.ext
        · exact map_add F x y
        · apply Subtype.ext
          change x + y - J (F (x + y)) = (x - J (F x)) + (y - J (F y))
          rw [map_add, map_add]
          abel
      map_smul' := by
        intro s x
        apply Prod.ext
        · exact map_smul F s x
        · apply Subtype.ext
          change s • x - J (F (s • x)) = s • (x - J (F x))
          rw [map_smul, map_smul, smul_sub] }
  have hdim : Module.finrank ℝ (LinearMap.ker F) =
      Module.finrank ℝ (Fin (d - 2) → ℝ) := by
    have h := Q.finrank_eq
    simp [Plane, Module.finrank_prod, Module.finrank_pi] at h
    simp [Module.finrank_pi]
    omega
  let M : LinearMap.ker F ≃ₗ[ℝ] (Fin (d - 2) → ℝ) := by
    first
    | exact LinearEquiv.ofFinrankEq _ _ hdim
    | exact LinearEquiv.ofFinrankEq ℝ _ _ hdim
    | exact LinearEquiv.ofFinrankEq _ hdim
  let e := Q.trans ((LinearEquiv.refl ℝ Plane).prodCongr M)
  have he (x : Fin d → ℝ) (hx : J (F x) = x) : e x = (F x, 0) := by
    have hQ : Q x = (F x, 0) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change x - J (F x) = 0
        rw [hx, sub_self]
    change ((Q x).1, M (Q x).2) = (F x, 0)
    rw [hQ]
    simp
  exact ⟨e, he p hJp, he q hJq, fun _ => rfl⟩

private theorem plane_chart {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (F : (Fin d → ℝ) →ₗ[ℝ] Plane) (z : Plane)
    (hKz : ∀ y ∈ K, F y + z ∈ stdTriangle2D)
    (p q : Fin d → ℝ) (hdet : F p 0 * F q 1 - F q 0 * F p 1 ≠ 0) :
    ∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] Plane × (Fin (d - 2) → ℝ),
      Φ.linear p = (F p, 0) ∧ Φ.linear q = (F q, 0) ∧
      IsConvexBody (Φ '' K) ∧ (∀ y ∈ Φ '' K, y.1 ∈ stdTriangle2D) ∧
      ∀ x y, Φ (x + y) = Φ.linear x + Φ y := by
  obtain ⟨e, hep, heq, heF⟩ := split_plane F p q hdet
  let w : Plane × (Fin (d - 2) → ℝ) := (z, 0)
  let Φ : (Fin d → ℝ) ≃ᵃ[ℝ] Plane × (Fin (d - 2) → ℝ) :=
    { toFun := fun x => e x + w
      invFun := fun y => e.symm (y - w)
      left_inv := by
        intro x
        simp
      right_inv := by
        intro y
        simp
      linear := e
      map_vadd' := by
        intros
        simp [vadd_eq_add, add_assoc] }
  have hec : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hec' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous Φ := hec.add continuous_const
  have hc' : Continuous Φ.symm := hec'.comp (continuous_id.sub continuous_const)
  refine ⟨Φ, hep, heq, ⟨?_, hK.isCompact.image hc, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
    change e (a • x + b • y) + w = a • (e x + w) + b • (e y + w)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • e x) (a • w) (b • e y) (b • w),
      ← add_smul, hab, one_smul]
  · obtain ⟨x, hx⟩ := hK.interior_nonempty
    have hsub : Φ.symm ⁻¹' interior K ⊆ Φ '' K := by
      intro y hy
      exact ⟨Φ.symm y, interior_subset hy, Φ.apply_symm_apply y⟩
    refine ⟨Φ x, interior_maximal hsub (isOpen_interior.preimage hc') ?_⟩
    change Φ.symm (Φ x) ∈ interior K
    rwa [Φ.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    change (e x).1 + z ∈ stdTriangle2D
    rw [heF]
    exact hKz x hx
  · intro x y
    change e (x + y) + w = e x + (e y + w)
    rw [map_add, add_assoc]

private abbrev PlaneSpace (n : ℕ) := Plane × (Fin n → ℝ)

private theorem mem_single_shift {E : Type*} [AddCommGroup E]
    {S : Set E} {p x : E} : p ∈ S + {x} ↔ p - x ∈ S := by
  constructor
  · rintro ⟨q, hq, z, hz, rfl⟩
    have hz' : z = x := hz
    subst z
    simpa using hq
  · intro h
    exact ⟨p - x, h, x, rfl, sub_add_cancel p x⟩

private theorem convex_single_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (z : E) :
    Convex ℝ (S + {z}) := by
  intro x hx y hy a b ha hb hab
  rw [mem_single_shift] at hx hy ⊢
  have h := hS hx hy ha hb hab
  rw [smul_sub, smul_sub] at h
  have he : a • x + b • y - z = a • x - a • z + (b • y - b • z) := by
    calc
      _ = a • x + b • y - (a • z + b • z) := by
        rw [← add_smul, hab, one_smul]
      _ = _ := by abel
  rwa [he]

private theorem triangle_compact : IsCompact stdTriangle2D := by
  have hc : IsClosed stdTriangle2D := by
    unfold stdTriangle2D
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
          continuous_const))
  have hbox : IsCompact (Set.Icc (![0, 0] : Plane) ![1, 1]) := isCompact_Icc
  refine hbox.of_isClosed_subset hc ?_
  rintro x ⟨h₀, h₁, h₂⟩
  constructor
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro i
    fin_cases i
    · change x 0 ≤ 1
      linarith
    · change x 1 ≤ 1
      linarith

private theorem triangle_no_upright {U : Set Plane} (hs : U ⊆ stdTriangle2D)
    {r u v w : ℝ} (hr : 1 ≤ r)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)]) :
    ∀ t : Plane, ¬ (0 + t ∈ interior U ∧ p + t ∈ interior U ∧
      q + t ∈ interior U) := by
  rintro t ⟨ht, hpt, hqt⟩
  rw [zero_add] at ht
  let f : ℝ → Plane := fun s => t + s • ![-1, 0]
  have hc : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior U) := isOpen_interior.preimage hc
  have hz : (0 : ℝ) ∈ f ⁻¹' interior U := by
    change t + (0 : ℝ) • (![-1, 0] : Plane) ∈ interior U
    rw [zero_smul, add_zero]
    exact ht
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  have hmem : a / 2 ∈ Metric.ball (0 : ℝ) a := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith : 0 < a / 2)]
    linarith
  have h₀ := (hs (interior_subset (show f (a / 2) ∈ interior U from
    hball hmem))).1
  have h₁ := (hs (interior_subset hpt)).2.1
  have h₂ := (hs (interior_subset hqt)).2.2
  rw [hp] at h₁
  rw [hq] at h₂
  change 0 ≤ t 0 + a / 2 * (-1) at h₀
  change 0 ≤ -(r * u) + t 1 at h₁
  change r * w + t 0 + (r * (1 - w - u) + t 1) ≤ 1 at h₂
  nlinarith only [h₀, h₁, h₂, ha, hr]

private theorem planar_basic_bounds {U : Set Plane}
    (hc : IsCompact U) (hv : Convex ℝ U) {p q : Plane}
    (hp : (0 : Plane) ≠ p) (hq : (0 : Plane) ≠ q) (hpq : p ≠ q)
    (hn : ∀ t : Plane, ¬ (0 + t ∈ interior U ∧ p + t ∈ interior U ∧
      q + t ∈ interior U)) :
    let A := U ∩ (U + {p})
    let B := U ∩ (U + {q})
    let C := (U + {p}) ∩ (U + {q})
    let T := A ∩ (U + {q})
    4 * (volume T).toReal ≤ (volume U).toReal ∧
      0 ≤ (volume U).toReal -
        ((volume A).toReal + (volume B).toReal + (volume C).toReal) := by
  intro A B C T
  rcases Set.eq_empty_or_nonempty (interior U) with he | hne
  · have hfront : frontier U = U := by
      simp [frontier, hc.isClosed.closure_eq, he]
    have hz : volume U = 0 := by
      rw [← hfront]
      first
      | exact hv.addHaar_frontier volume
      | exact hv.addHaar_frontier
    have hz' : volume (U + {p}) = 0 := by
      have hset : U + {p} = (fun y => -p + y) ⁻¹' U := by
        ext y
        rw [mem_single_shift]
        change y - p ∈ U ↔ -p + y ∈ U
        rw [sub_eq_add_neg, add_comm]
      rw [hset, measure_preimage_add, hz]
    have hA : volume A = 0 := measure_mono_null Set.inter_subset_left hz
    have hB : volume B = 0 := measure_mono_null Set.inter_subset_left hz
    have hC : volume C = 0 := measure_mono_null Set.inter_subset_left hz'
    have hT : volume T = 0 := measure_mono_null Set.inter_subset_left hA
    rw [hT, hA, hB, hC, hz]
    norm_num
  · have hU : IsConvexBody U := ⟨hv, hc, hne⟩
    have h₁ := four_triple_le_one (by decide : 1 ≤ 2) hU hp hq hpq hn
    have h₂ := (Triple.theorem_1_3_proof (by decide : 1 ≤ 2) hU hp hq hpq hn).1
    have hzero : U + {(0 : Plane)} = U := by
      ext y
      rw [mem_single_shift, sub_zero]
    unfold tripleOverlap at h₁
    unfold pairOverlap tripleOverlap at h₂
    rw [hzero] at h₁ h₂
    change 4 * ((volume T).toReal / (volume U).toReal) ≤ 1 at h₁
    change (volume A).toReal / (volume U).toReal +
      (volume B).toReal / (volume U).toReal +
      (volume C).toReal / (volume U).toReal +
      (volume T).toReal / (volume U).toReal ≤ 1 at h₂
    rw [← mul_div_assoc, div_le_iff₀ hU.volume_toReal_pos, one_mul] at h₁
    rw [← add_div, ← add_div, ← add_div, div_le_iff₀ hU.volume_toReal_pos,
      one_mul] at h₂
    have ht : 0 ≤ (volume T).toReal := ENNReal.toReal_nonneg
    exact ⟨h₁, by linarith⟩

private theorem planar_triangle_cap {U : Set Plane} (hs : U ⊆ stdTriangle2D)
    {r u v w L : ℝ} (hr : 1 ≤ r)
    (hL : L = 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v))
    (hsl : (r - 1) / r < L)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)]) :
    (volume (U ∩ (U + {p}) ∩ (U + {q}))).toReal ≤
      (r * (L - (r - 1) / r)) ^ 2 * (volume stdTriangle2D).toReal := by
  let a := r * max (1 - v) w
  let b := r * max u (1 - w) - r * u
  let s := r * (L - (r - 1) / r)
  let z : Plane := ![a, b]
  have hrp : 0 < r := by linarith
  have hsp : 0 < s := mul_pos hrp (sub_pos.mpr hsl)
  have hse : s = r * L - r + 1 := by
    unfold s
    field_simp
    <;> ring
  let G := (fun y : Plane => -z + y) ⁻¹' (s • stdTriangle2D)
  have hsub : U ∩ (U + {p}) ∩ (U + {q}) ⊆ G := by
    rintro y ⟨⟨hy, hyp⟩, hyq⟩
    rw [mem_single_shift, hp] at hyp
    rw [mem_single_shift, hq] at hyq
    obtain ⟨h₀, h₁, h₂⟩ := hs hy
    obtain ⟨hp₀, hp₁, hp₂⟩ := hs hyp
    obtain ⟨hq₀, hq₁, hq₂⟩ := hs hyq
    change 0 ≤ y 0 - r * (1 - v) at hp₀
    change y 0 - r * (1 - v) + (y 1 - -(r * u)) ≤ 1 at hp₂
    change 0 ≤ y 0 - r * w at hq₀
    change 0 ≤ y 1 - r * (1 - w - u) at hq₁
    have ha : a ≤ y 0 := by
      unfold a
      rcases max_choice (1 - v) w with h | h <;> rw [h] <;> linarith
    have hb : b ≤ y 1 := by
      unfold b
      rcases max_choice u (1 - w) with h | h <;> rw [h] <;>
        nlinarith only [h₁, hq₁]
    have hab : y 0 + y 1 ≤ a + b + s := by
      rw [hse, hL]
      unfold a b
      rcases max_choice (1 - u) v with h | h <;> rw [h] <;>
        nlinarith only [h₂, hp₂]
    change ∃ x ∈ stdTriangle2D, s • x = -z + y
    refine ⟨![(y 0 - a) / s, (y 1 - b) / s], ?_, ?_⟩
    · change 0 ≤ (y 0 - a) / s ∧ 0 ≤ (y 1 - b) / s ∧
        (y 0 - a) / s + (y 1 - b) / s ≤ 1
      refine ⟨div_nonneg (sub_nonneg.mpr ha) hsp.le,
        div_nonneg (sub_nonneg.mpr hb) hsp.le, ?_⟩
      rw [← add_div, div_le_iff₀ hsp]
      linarith
    · funext i
      fin_cases i
      · change s * ((y 0 - a) / s) = -a + y 0
        field_simp
        <;> ring
      · change s * ((y 1 - b) / s) = -b + y 1
        field_simp
        <;> ring
  have hv : volume G = volume (s • stdTriangle2D) := by
    unfold G
    rw [measure_preimage_add]
  have hcompact : IsCompact (s • stdTriangle2D) := by
    exact triangle_compact.image (show Continuous (fun y : Plane => s • y) by fun_prop)
  have hf : volume G ≠ ⊤ := by rw [hv]; exact hcompact.measure_lt_top.ne
  have h := ENNReal.toReal_mono hf (measure_mono hsub)
  rw [hv, Measure.addHaar_smul, ENNReal.toReal_mul] at h
  change _ ≤ s ^ 2 * (volume stdTriangle2D).toReal
  simpa [Plane, Module.finrank_pi, abs_of_pos hsp, ENNReal.toReal_ofReal,
    hsp.le, abs_of_nonneg (sq_nonneg s)] using h

private abbrev Grid := ℤ × ℤ

private def gridRight : Grid := (1, 0)
private def gridUp : Grid := (0, 1)
private def gridDiag : Grid := (-1, 1)

private def gridEdges (V : Finset Grid) (d : Grid) : Finset Grid :=
  V.filter (fun z => z + d ∈ V)

private def gridTips (V : Finset Grid) (d : Grid) : Finset Grid :=
  V \ gridEdges V d

private theorem gridEdges_subset (V : Finset Grid) (d : Grid) :
    gridEdges V d ⊆ V :=
  Finset.filter_subset _ _

private theorem gridEdges_mem {V : Finset Grid} {d z : Grid} :
    z ∈ gridEdges V d ↔ z ∈ V ∧ z + d ∈ V :=
  Finset.mem_filter

private theorem gridTips_mem {V : Finset Grid} {d z : Grid} :
    z ∈ gridTips V d ↔ z ∈ V ∧ z + d ∉ V := by
  simp only [gridTips, Finset.mem_sdiff, gridEdges_mem]
  tauto

private theorem gridTips_card (V : Finset Grid) (d : Grid) :
    (gridTips V d).card + (gridEdges V d).card = V.card := by
  unfold gridTips
  rw [Finset.card_sdiff_of_subset (gridEdges_subset V d)]
  exact Nat.sub_add_cancel (Finset.card_le_card (gridEdges_subset V d))

private def GridConvex (V : Finset Grid) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ d : Grid, ∀ n : ℤ,
    0 < n → y = x + n • d → x + d ∈ V

private def GridNoUp (V : Finset Grid) : Prop :=
  ∀ z ∈ V, z + gridRight ∈ V → z + gridUp ∉ V

private theorem grid_horizontal_step {V : Finset Grid} (hc : GridConvex V)
    {x y : Grid} (hx : x ∈ V) (hy : y ∈ V)
    (he : x.2 = y.2) (hlt : x.1 < y.1) :
    x + gridRight ∈ V := by
  refine hc x hx y hy gridRight (y.1 - x.1) (by omega) ?_
  apply Prod.ext <;> simp [gridRight, he] <;> omega

private theorem grid_horizontal_between {V : Finset Grid} (hc : GridConvex V)
    {x y : Grid} (hx : x ∈ V) (hy : y ∈ V)
    (he : x.2 = y.2) (k : ℤ) (hk : x.1 ≤ k) (hk' : k ≤ y.1) :
    (k, x.2) ∈ V := by
  have haux (n : ℕ) (hn : x.1 + (n : ℤ) ≤ y.1) :
      (x.1 + (n : ℤ), x.2) ∈ V := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hprev := ih (by omega)
      have hstep := grid_horizontal_step hc hprev hy he (by
        simp only
        omega)
      have heq : (x.1 + (n : ℤ), x.2) + gridRight =
          (x.1 + ((n + 1 : ℕ) : ℤ), x.2) := by
        apply Prod.ext <;> simp [gridRight] <;> omega
      rwa [heq] at hstep
  have heq : x.1 + ((k - x.1).toNat : ℤ) = k := by omega
  have h := haux (k - x.1).toNat (by omega)
  rwa [heq] at h

private theorem grid_row_tip {V : Finset Grid} {z : Grid} (hz : z ∈ V) :
    ∃ x ∈ gridTips V gridRight, x.2 = z.2 := by
  let R := V.filter (fun x => x.2 = z.2)
  have hR : R.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image R Prod.fst hR
  obtain ⟨hxV, he⟩ := Finset.mem_filter.mp hx
  refine ⟨x, gridTips_mem.mpr ⟨hxV, ?_⟩, he⟩
  intro hn
  have hmem : x + gridRight ∈ R :=
    Finset.mem_filter.mpr ⟨hn, by simpa [gridRight] using he⟩
  have h := hmax _ hmem
  simp [gridRight] at h

private theorem grid_bridge_upper {V : Finset Grid} {x : Grid}
    (hx : x ∈ gridEdges V gridUp ∪ gridEdges V gridDiag) :
    x ∈ V ∧ ∃ y ∈ V, y.2 = x.2 + 1 ∧ x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨h₁, h₂⟩ := gridEdges_mem.mp h
    exact ⟨h₁, x + gridUp, h₂, by simp [gridUp],
      by simp [gridUp], by simp [gridUp]⟩
  · obtain ⟨h₁, h₂⟩ := gridEdges_mem.mp h
    refine ⟨h₁, x + gridDiag, h₂, ?_, ?_, ?_⟩ <;>
      simp [gridDiag] <;> omega

private theorem grid_bridge_no_order {V : Finset Grid}
    (hc : GridConvex V) (hn : GridNoUp V)
    {x y : Grid}
    (hx : x ∈ gridEdges V gridUp ∪ gridEdges V gridDiag)
    (hy : y ∈ gridEdges V gridUp ∪ gridEdges V gridDiag)
    (he : x.2 = y.2) (hlt : x.1 < y.1) :
    False := by
  obtain ⟨hxV, a, ha, ha₂, ha₀, ha₁⟩ := grid_bridge_upper hx
  obtain ⟨hyV, b, hb, hb₂, hb₀, hb₁⟩ := grid_bridge_upper hy
  have hr := grid_horizontal_step hc hxV hyV he hlt
  have hu := grid_horizontal_between hc ha hb (by omega) x.1 ha₁ (by omega)
  have heq : (x.1, a.2) = x + gridUp := by
    apply Prod.ext <;> simp [gridUp, ha₂]
  rw [heq] at hu
  exact hn x hxV hr hu

private theorem grid_bridge_injective {V : Finset Grid}
    (hc : GridConvex V) (hn : GridNoUp V) :
    Set.InjOn Prod.snd
      (↑(gridEdges V gridUp ∪ gridEdges V gridDiag) : Set Grid) := by
  intro x hx y hy he
  have h₁ : ¬ x.1 < y.1 := grid_bridge_no_order hc hn hx hy he
  have h₂ : ¬ y.1 < x.1 := grid_bridge_no_order hc hn hy hx he.symm
  exact Prod.ext (by omega) he

private theorem grid_bridge_card {V : Finset Grid}
    (hc : GridConvex V) (hn : GridNoUp V) (hne : V.Nonempty) :
    (gridEdges V gridUp ∪ gridEdges V gridDiag).card <
      (gridTips V gridRight).card := by
  let E := gridEdges V gridUp ∪ gridEdges V gridDiag
  let R := gridTips V gridRight
  have hsub : E.image Prod.snd ⊆ R.image Prod.snd := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, he⟩ := grid_row_tip (grid_bridge_upper hx).1
    exact Finset.mem_image.mpr ⟨y, hy, he⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image V Prod.snd hne
  obtain ⟨y, hy, he⟩ := grid_row_tip hz
  have htop : z.2 ∈ R.image Prod.snd := Finset.mem_image.mpr ⟨y, hy, he⟩
  have hnot : z.2 ∉ E.image Prod.snd := by
    intro h
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp h
    obtain ⟨_, a, ha, ha₂, _, _⟩ := grid_bridge_upper hx
    have hle := hmax a ha
    change x.2 = z.2 at hxz
    change a.2 ≤ z.2 at hle
    omega
  have hlt : (E.image Prod.snd).card < (R.image Prod.snd).card := by
    apply Finset.card_lt_card
    exact ⟨hsub, fun h => hnot (h htop)⟩
  have hec : (E.image Prod.snd).card = E.card :=
    Finset.card_image_iff.mpr (grid_bridge_injective hc hn)
  rw [hec] at hlt
  exact lt_of_lt_of_le hlt Finset.card_image_le

private theorem grid_euler {V : Finset Grid}
    (hc : GridConvex V) (hn : GridNoUp V) (hne : V.Nonempty) :
    (1 : ℝ) ≤ (V.card : ℝ) -
      ((gridEdges V gridRight).card + (gridEdges V gridUp).card +
       ((gridEdges V gridDiag).card : ℝ)) +
      ((gridEdges V gridUp ∩ gridEdges V gridDiag).card : ℝ) := by
  have h₁ := grid_bridge_card hc hn hne
  have h₂ := gridTips_card V gridRight
  have h₃ := Finset.card_union_add_card_inter
    (gridEdges V gridUp) (gridEdges V gridDiag)
  have hnat :
      1 + ((gridEdges V gridRight).card + (gridEdges V gridUp).card +
        (gridEdges V gridDiag).card) ≤
      V.card + (gridEdges V gridUp ∩ gridEdges V gridDiag).card := by omega
  have hreal :
      (1 : ℝ) + ((gridEdges V gridRight).card + (gridEdges V gridUp).card +
        ((gridEdges V gridDiag).card : ℝ)) ≤
      (V.card : ℝ) + (gridEdges V gridUp ∩ gridEdges V gridDiag).card := by
    exact_mod_cast hnat
  linarith

private theorem grid_three_values {V : Finset Grid} (f : Grid → ℤ)
    (hw : ∀ x ∈ V, ∀ y ∈ V, f x - f y < 3) :
    (V.image f).card ≤ 3 := by
  rcases V.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image V f hne
  have hs : V.image f ⊆ ({f z, f z + 1, f z + 2} : Finset ℤ) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have h₁ := hmin x hx
    have h₂ := hw x hx z hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : ({f z, f z + 1, f z + 2} : Finset ℤ).card ≤ 3 := by
    calc
      _ ≤ ({f z + 1, f z + 2} : Finset ℤ).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({f z + 2} : Finset ℤ).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = 3 := by simp
  exact (Finset.card_le_card hs).trans hcard

private theorem grid_tips_bound {V : Finset Grid} (hc : GridConvex V)
    (d : Grid) (f : Grid → ℤ)
    (hw : ∀ x ∈ V, ∀ y ∈ V, f x - f y < 3)
    (hdir : ∀ x y : Grid, f x = f y → x ≠ y →
      (∃ n : ℤ, 0 < n ∧ y = x + n • d) ∨
      (∃ n : ℤ, 0 < n ∧ x = y + n • d)) :
    (gridTips V d).card ≤ 3 := by
  have hinj : Set.InjOn f (↑(gridTips V d) : Set Grid) := by
    intro x hx y hy he
    obtain ⟨hxV, hx'⟩ := gridTips_mem.mp hx
    obtain ⟨hyV, hy'⟩ := gridTips_mem.mp hy
    by_contra hne
    rcases hdir x y he hne with ⟨n, hn, heq⟩ | ⟨n, hn, heq⟩
    · exact hx' (hc x hxV y hyV d n hn heq)
    · exact hy' (hc y hyV x hxV d n hn heq)
  have hs : (gridTips V d).image f ⊆ V.image f := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨x, (gridTips_mem.mp hx).1, rfl⟩
  rw [← Finset.card_image_iff.mpr hinj]
  exact (Finset.card_le_card hs).trans (grid_three_values f hw)

private def GridNarrow (V : Finset Grid) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    x.1 - y.1 < 3 ∧ x.2 - y.2 < 3 ∧
    x.1 + x.2 - (y.1 + y.2) < 3

private theorem grid_small_card {V : Finset Grid} (hc : GridConvex V)
    (hn : GridNoUp V) (hw : GridNarrow V)
    (ht : gridEdges V gridUp ∩ gridEdges V gridDiag = ∅) :
    V.card ≤ 4 := by
  rcases V.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hR := grid_tips_bound hc gridRight Prod.snd
    (fun x hx y hy => (hw x hx y hy).2.1) (by
      intro x y he hne
      change x.2 = y.2 at he
      have hxy : x.1 ≠ y.1 := fun h => hne (Prod.ext h he)
      rcases lt_or_gt_of_ne hxy with h | h
      · left
        refine ⟨y.1 - x.1, by omega, ?_⟩
        apply Prod.ext <;> simp [gridRight, he] <;> omega
      · right
        refine ⟨x.1 - y.1, by omega, ?_⟩
        apply Prod.ext <;> simp [gridRight, he] <;> omega)
  have hU := grid_tips_bound hc gridUp Prod.fst
    (fun x hx y hy => (hw x hx y hy).1) (by
      intro x y he hne
      change x.1 = y.1 at he
      have hxy : x.2 ≠ y.2 := fun h => hne (Prod.ext he h)
      rcases lt_or_gt_of_ne hxy with h | h
      · left
        refine ⟨y.2 - x.2, by omega, ?_⟩
        apply Prod.ext <;> simp [gridUp, he] <;> omega
      · right
        refine ⟨x.2 - y.2, by omega, ?_⟩
        apply Prod.ext <;> simp [gridUp, he] <;> omega)
  have hD := grid_tips_bound hc gridDiag (fun x => x.1 + x.2)
    (fun x hx y hy => (hw x hx y hy).2.2) (by
      intro x y he hne
      change x.1 + x.2 = y.1 + y.2 at he
      have hxy : x.2 ≠ y.2 := fun h => hne (Prod.ext (by omega) h)
      rcases lt_or_gt_of_ne hxy with h | h
      · left
        refine ⟨y.2 - x.2, by omega, ?_⟩
        apply Prod.ext <;> simp [gridDiag] <;> omega
      · right
        refine ⟨x.2 - y.2, by omega, ?_⟩
        apply Prod.ext <;> simp [gridDiag] <;> omega)
  have h₁ := grid_bridge_card hc hn hne
  have h₂ := gridTips_card V gridRight
  have h₃ := gridTips_card V gridUp
  have h₄ := gridTips_card V gridDiag
  have h₅ := Finset.card_union_add_card_inter
    (gridEdges V gridUp) (gridEdges V gridDiag)
  rw [ht, Finset.card_empty] at h₅
  omega

private theorem grid_outside_cost {V : Finset Grid} (hc : GridConvex V)
    (hn : GridNoUp V) (hw : GridNarrow V)
    (ht : gridEdges V gridUp ∩ gridEdges V gridDiag = ∅) :
    (V.card : ℝ) ≤ 4 * ((V.card : ℝ) -
      ((gridEdges V gridRight).card + (gridEdges V gridUp).card +
       ((gridEdges V gridDiag).card : ℝ))) := by
  rcases V.eq_empty_or_nonempty with he | hne
  · simp [he, gridEdges]
  have h₁ := grid_euler hc hn hne
  rw [ht, Finset.card_empty, Nat.cast_zero] at h₁
  have h₂ : (V.card : ℝ) ≤ 4 := by
    exact_mod_cast grid_small_card hc hn hw ht
  linarith

private noncomputable def gridShift (z : Grid) : Plane :=
  ![(z.1 : ℝ), (z.2 : ℝ)]

private theorem gridShift_add (x y : Grid) :
    gridShift (x + y) = gridShift x + gridShift y := by
  funext i
  fin_cases i <;> simp [gridShift]

private theorem gridShift_zsmul (n : ℤ) (x : Grid) :
    gridShift (n • x) = (n : ℝ) • gridShift x := by
  funext i
  fin_cases i <;> simp [gridShift, smul_eq_mul]

private theorem grid_fiber_convex {S : Set Plane} (hc : Convex ℝ S)
    {t : Plane} {V : Finset Grid}
    (hV : ∀ z, z ∈ V ↔ t + gridShift z ∈ S) :
    GridConvex V := by
  intro x hx y hy d n hn he
  have hnr : (1 : ℝ) ≤ n := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hnp : (0 : ℝ) < n := by linarith
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnp.le
  have hi' : (n : ℝ)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_iff₀ hnp]
    linarith
  have h := hc ((hV x).mp hx) ((hV y).mp hy)
    (sub_nonneg.mpr hi') hi (show 1 - (n : ℝ)⁻¹ + (n : ℝ)⁻¹ = 1 by ring)
  rw [he, gridShift_add, gridShift_zsmul] at h
  apply (hV _).mpr
  rw [gridShift_add]
  have heq :
      (1 - (n : ℝ)⁻¹) • (t + gridShift x) +
        (n : ℝ)⁻¹ • (t + (gridShift x + (n : ℝ) • gridShift d)) =
      t + (gridShift x + gridShift d) := by
    rw [← add_assoc t (gridShift x) ((n : ℝ) • gridShift d),
      smul_add (n : ℝ)⁻¹ (t + gridShift x),
      smul_smul, inv_mul_cancel₀ hnp.ne', one_smul,
      ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_assoc]
  rwa [heq] at h

private theorem linear_range_triangle {a b c : ℝ}
    (hc : 0 ≤ c)
    (ha : -c ≤ a ∧ a ≤ c)
    (hb : -c ≤ b ∧ b ≤ c)
    (hab : -c ≤ a - b ∧ a - b ≤ c)
    {x y : Plane} (hx : x ∈ stdTriangle2D) (hy : y ∈ stdTriangle2D) :
    a * (x 0 - y 0) + b * (x 1 - y 1) ≤ c := by
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy
  let m := a * y 0 + b * y 1 + c
  have hm : 0 ≤ m := by
    unfold m
    nlinarith only [mul_le_mul_of_nonneg_right ha.1 hy₀,
      mul_le_mul_of_nonneg_right hb.1 hy₁,
      mul_le_mul_of_nonneg_left hy₂ hc]
  have hma : a ≤ m := by
    unfold m
    nlinarith only [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hy₂),
      mul_le_mul_of_nonneg_right hab.2 hy₁,
      mul_nonneg hc hy₀]
  have hmb : b ≤ m := by
    unfold m
    nlinarith only [mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr hy₂),
      mul_le_mul_of_nonneg_right hab.1 hy₀,
      mul_nonneg hc hy₁]
  have hle : a * x 0 + b * x 1 ≤ m := by
    nlinarith only [mul_le_mul_of_nonneg_right hma hx₀,
      mul_le_mul_of_nonneg_right hmb hx₁,
      mul_le_mul_of_nonneg_left hx₂ hm]
  unfold m at hle
  nlinarith only [hle]

private theorem lattice_width_bound {r u v w L : ℝ}
    (hr : 1 ≤ r) (hL : 1 / 3 ≤ L)
    (hu : L ≤ u ∧ u ≤ 1 - L) (hv : L ≤ v ∧ v ≤ 1 - L)
    (hw : L ≤ w ∧ w ≤ 1 - L)
    {x y X Y : Plane}
    (hX : X ∈ stdTriangle2D) (hY : Y ∈ stdTriangle2D)
    (h₀ : X 0 - Y 0 =
      r * (1 - v) * (x 0 - y 0) + r * w * (x 1 - y 1))
    (h₁ : X 1 - Y 1 =
      -(r * u) * (x 0 - y 0) + r * (1 - w - u) * (x 1 - y 1)) :
    x 0 - y 0 ≤ 3 ∧ x 1 - y 1 ≤ 3 ∧
      x 0 + x 1 - (y 0 + y 1) ≤ 3 := by
  have hc : 0 ≤ 1 - L := by linarith [hu.1, hu.2]
  have hD := determinant_lower hu hv hw
  have hLp : 0 < L := by linarith
  have hcp : 0 < 1 - L := by linarith [hu.1, hu.2]
  have hDp : 0 < det₀ u v w := lt_of_lt_of_le (mul_pos hLp hcp) hD
  have hrp : 0 < r := by linarith
  have hscale : 1 - L ≤ 3 * (r * det₀ u v w) := by
    nlinarith only [mul_le_mul_of_nonneg_right hL hc, hD,
      mul_le_mul_of_nonneg_right hr hDp.le]
  have hpos := mul_pos hrp hDp
  have ha := linear_range_triangle (a := 1 - w - u) (b := -w) hc
    (by constructor <;> linarith [hw.1, hw.2, hu.1, hu.2])
    (by constructor <;> linarith [hw.1, hw.2])
    (by constructor <;> linarith [hu.1, hu.2]) hX hY
  have hb := linear_range_triangle (a := u) (b := 1 - v) hc
    (by constructor <;> linarith [hu.1, hu.2])
    (by constructor <;> linarith [hv.1, hv.2])
    (by constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]) hX hY
  have hd := linear_range_triangle (a := 1 - w) (b := 1 - v - w) hc
    (by constructor <;> linarith [hw.1, hw.2])
    (by constructor <;> linarith [hv.1, hv.2, hw.1, hw.2])
    (by constructor <;> linarith [hv.1, hv.2]) hX hY
  rw [h₀, h₁] at ha hb hd
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hpos
    apply le_trans _ hscale
    unfold det₀
    nlinarith only [ha]
  · apply le_of_mul_le_mul_right _ hpos
    apply le_trans _ hscale
    unfold det₀
    nlinarith only [hb]
  · apply le_of_mul_le_mul_right _ hpos
    apply le_trans _ hscale
    unfold det₀
    nlinarith only [hd]

private theorem grid_narrow_of_width {S : Set Plane}
    (hw : ∀ x ∈ S, ∀ y ∈ S,
      x 0 - y 0 ≤ 3 ∧ x 1 - y 1 ≤ 3 ∧
      x 0 + x 1 - (y 0 + y 1) ≤ 3)
    {t : Plane} {V : Finset Grid}
    (hV : ∀ z, z ∈ V ↔ t + gridShift z ∈ S)
    (hi : ∀ z ∈ V, t + gridShift z ∈ interior S) :
    GridNarrow V := by
  intro x hx y hy
  let f : ℝ → Plane := fun s => t + gridShift x + s • ![1, 1]
  have hc : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior S) := isOpen_interior.preimage hc
  have hz : (0 : ℝ) ∈ f ⁻¹' interior S := by
    change t + gridShift x + (0 : ℝ) • (![1, 1] : Plane) ∈ interior S
    rw [zero_smul, add_zero]
    exact hi x hx
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  have hm : a / 2 ∈ Metric.ball (0 : ℝ) a := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith : 0 < a / 2)]
    linarith
  have hp : f (a / 2) ∈ S := interior_subset (hball hm)
  obtain ⟨h₀, h₁, h₂⟩ := hw _ hp _ ((hV y).mp hy)
  change t 0 + (x.1 : ℝ) + a / 2 * 1 - (t 0 + (y.1 : ℝ)) ≤ 3 at h₀
  change t 1 + (x.2 : ℝ) + a / 2 * 1 - (t 1 + (y.2 : ℝ)) ≤ 3 at h₁
  change t 0 + (x.1 : ℝ) + a / 2 * 1 +
      (t 1 + (x.2 : ℝ) + a / 2 * 1) -
      (t 0 + (y.1 : ℝ) + (t 1 + (y.2 : ℝ))) ≤ 3 at h₂
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (x.1 : ℝ) - y.1 < 3 by linarith)
  · exact_mod_cast (show (x.2 : ℝ) - y.2 < 3 by linarith)
  · exact_mod_cast (show (x.1 : ℝ) + x.2 - (y.1 + (y.2 : ℝ)) < 3 by linarith)

private def gridCell (a : Plane) : Set Plane :=
  {x | ∀ i, a i ≤ x i ∧ x i < a i + 1}

private theorem gridCell_measurable (a : Plane) : MeasurableSet (gridCell a) := by
  have he : gridCell a = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹'
      Set.Ico (a i) (a i + 1) := by
    ext x
    simp [gridCell]
  rw [he]
  exact MeasurableSet.iInter (fun i =>
    measurableSet_Ico.preimage (continuous_apply i).measurable)

private theorem gridCell_finite (a : Plane) : volume (gridCell a) ≠ ⊤ := by
  have hs : gridCell a ⊆ Set.Icc a (fun i => a i + 1) := by
    intro x hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hs)

private theorem grid_cell_unique {a t s : Plane} {z w : Grid}
    (ht : t ∈ gridCell a) (hs : s ∈ gridCell a)
    (he : t + gridShift z = s + gridShift w) : z = w := by
  have haux (x y b : ℝ) (i j : ℤ)
      (hx : b ≤ x ∧ x < b + 1) (hy : b ≤ y ∧ y < b + 1)
      (heq : x + i = y + j) : i = j := by
    have h₁ : i - j < 1 := by
      exact_mod_cast (show (i : ℝ) - j < 1 by linarith [hx.1, hy.2])
    have h₂ : j - i < 1 := by
      exact_mod_cast (show (j : ℝ) - i < 1 by linarith [hy.1, hx.2])
    omega
  exact Prod.ext (haux _ _ _ z.1 w.1 (ht 0) (hs 0) (congrFun he 0))
    (haux _ _ _ z.2 w.2 (ht 1) (hs 1) (congrFun he 1))

private theorem grid_cell_cover (a x : Plane) :
    ∃ z : Grid, ∃ t ∈ gridCell a, t + gridShift z = x := by
  let z : Grid := (⌊x 0 - a 0⌋, ⌊x 1 - a 1⌋)
  refine ⟨z, x - gridShift z, ?_, sub_add_cancel _ _⟩
  intro i
  have he : gridShift z i = (⌊x i - a i⌋ : ℤ) := by
    fin_cases i <;> rfl
  rw [Pi.sub_apply, he]
  constructor
  · linarith [Int.floor_le (x i - a i)]
  · linarith [Int.lt_floor_add_one (x i - a i)]

private theorem grid_finite_window {S : Set Plane} (hS : IsCompact S)
    (a : Plane) :
    ∃ N : Finset Grid, ∀ t ∈ gridCell a, ∀ z : Grid,
      t + gridShift z ∈ S → z ∈ N := by
  let B := Set.Icc a (fun i => a i + 1)
  have hB : IsCompact B := isCompact_Icc
  have hC : IsCompact (S - B) := by
    have he : S - B =
        (fun p : Plane × Plane => p.1 - p.2) '' (S ×ˢ B) := by
      ext x
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
      · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
        exact ⟨y, hy, z, hz, rfl⟩
    rw [he]
    exact (hS.prod hB).image (continuous_fst.sub continuous_snd)
  have hne : (insert (0 : Plane) (S - B)).Nonempty := ⟨0, by simp⟩
  obtain ⟨x, hx, hmax⟩ := (hC.insert (0 : Plane)).exists_isMaxOn
    hne continuous_norm.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  refine ⟨I ×ˢ I, ?_⟩
  intro t ht z hz
  have htB : t ∈ B := ⟨fun i => (ht i).1, fun i => (ht i).2.le⟩
  have hzC : gridShift z ∈ S - B :=
    ⟨t + gridShift z, hz, t, htB, by abel⟩
  have hnorm : ‖gridShift z‖ ≤ ‖x‖ :=
    hmax (Set.mem_insert_of_mem _ hzC)
  have hcoord (i : Fin 2) : |gridShift z i| < (n : ℝ) := by
    have hle : ‖gridShift z i‖ ≤ ‖gridShift z‖ := norm_le_pi_norm _ _
    rw [Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt (hle.trans hnorm) hn
  have h₁ : |(z.1 : ℝ)| < (n : ℝ) := hcoord 0
  have h₂ : |(z.2 : ℝ)| < (n : ℝ) := hcoord 1
  have h₁' : |z.1| < (n : ℤ) := by exact_mod_cast h₁
  have h₂' : |z.2| < (n : ℤ) := by exact_mod_cast h₂
  rw [Finset.mem_product]
  simp only [I, Finset.mem_Icc]
  rw [abs_lt] at h₁' h₂'
  omega

private noncomputable def gridCount (N : Finset Grid) (S : Set Plane) (t : Plane) : ℝ :=
  ((N.filter (fun z => t + gridShift z ∈ S)).card : ℝ)

private theorem gridCount_sum (N : Finset Grid) (S : Set Plane) (t : Plane) :
    gridCount N S t =
      ∑ z ∈ N, ((fun x : Plane => gridShift z + x) ⁻¹' S).indicator
        (fun _ => (1 : ℝ)) t := by
  unfold gridCount
  rw [← Finset.sum_boole]
  simp only [Set.indicator, Set.mem_preimage, add_comm t]

private theorem grid_partition_integral {S : Set Plane}
    (hS : IsCompact S) (a : Plane) (N : Finset Grid)
    (hN : ∀ t ∈ gridCell a, ∀ z : Grid, t + gridShift z ∈ S → z ∈ N) :
    IntegrableOn (gridCount N S) (gridCell a) volume ∧
      (∫ t in gridCell a, gridCount N S t) = (volume S).toReal := by
  let Q (z : Grid) := (fun x : Plane => gridShift z + x) ⁻¹' S
  let P (z : Grid) := S ∩ (fun x : Plane => -gridShift z + x) ⁻¹' gridCell a
  have hcell := gridCell_measurable a
  have hQ (z : Grid) : MeasurableSet (Q z) :=
    hS.measurableSet.preimage (measurable_const.add measurable_id)
  have hP (z : Grid) : MeasurableSet (P z) :=
    hS.measurableSet.inter
      (hcell.preimage (measurable_const.add measurable_id))
  have hf (z : Grid) : volume (P z) ≠ ⊤ :=
    ne_top_of_le_ne_top hS.measure_lt_top.ne (measure_mono Set.inter_subset_left)
  have hshift (z : Grid) :
      volume (Q z ∩ gridCell a) = volume (P z) := by
    have he : Q z ∩ gridCell a =
        (fun x : Plane => gridShift z + x) ⁻¹' P z := by
      ext x
      change (gridShift z + x ∈ S ∧ x ∈ gridCell a) ↔
        (gridShift z + x ∈ S ∧ -gridShift z + (gridShift z + x) ∈ gridCell a)
      rw [neg_add_cancel_left]
    rw [he, measure_preimage_add]
  have hdisj (z w : Grid) (hne : z ≠ w) : Disjoint (P z) (P w) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have hz : -gridShift z + x ∈ gridCell a := hx.2
    have hw : -gridShift w + x ∈ gridCell a := hy.2
    exact hne (grid_cell_unique (z := z) (w := w) hz hw (by abel))
  have hcover : (⋃ z ∈ N, P z) = S := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨z, _, hz⟩
      exact hz.1
    · intro hx
      obtain ⟨z, t, ht, he⟩ := grid_cell_cover a x
      have hz : z ∈ N := hN t ht z (by rwa [he])
      refine ⟨z, hz, hx, ?_⟩
      change -gridShift z + x ∈ gridCell a
      rw [← he, show -gridShift z + (t + gridShift z) = t by abel]
      exact ht
  have hsum (M : Finset Grid) :
      (volume (⋃ z ∈ M, P z)).toReal = ∑ z ∈ M, (volume (P z)).toReal := by
    induction M using Finset.induction_on with
    | empty => simp
    | @insert z M hz ih =>
      have hd : Disjoint (P z) (⋃ w ∈ M, P w) := by
        rw [Set.disjoint_left]
        intro x hx hy
        obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hy
        exact Set.disjoint_left.mp (hdisj z w (by
          intro he
          exact hz (he.symm ▸ hw))) hx hxw
      have hm : MeasurableSet (⋃ w ∈ M, P w) :=
        M.measurableSet_biUnion (fun w _ => hP w)
      have hs : (⋃ w ∈ M, P w) ⊆ S := by
        intro x hx
        obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hx
        exact hw.1
      have hfin : volume (⋃ w ∈ M, P w) ≠ ⊤ :=
        ne_top_of_le_ne_top hS.measure_lt_top.ne (measure_mono hs)
      rw [Finset.set_biUnion_insert, measure_union hd hm,
        ENNReal.toReal_add (hf z) hfin, ih, Finset.sum_insert hz]
  let μ := (volume : Measure Plane).restrict (gridCell a)
  have hi (z : Grid) :
      Integrable ((Q z).indicator (fun _ => (1 : ℝ))) μ := by
    apply (integrable_indicator_iff (hQ z)).mpr
    have hfin : μ (Q z) ≠ ⊤ := by
      change volume.restrict (gridCell a) (Q z) ≠ ⊤
      rw [Measure.restrict_apply (hQ z), hshift]
      exact hf z
    exact integrableOn_const hfin
  have he (z : Grid) :
      (∫ t, (Q z).indicator (fun _ => (1 : ℝ)) t ∂μ) =
        (volume (P z)).toReal := by
    have h₁ : (∫ t, (Q z).indicator (fun _ => (1 : ℝ)) t ∂μ) =
        (μ (Q z)).toReal := integral_indicator_one (hQ z)
    rw [h₁]
    change (volume.restrict (gridCell a) (Q z)).toReal = _
    rw [Measure.restrict_apply (hQ z), hshift]
  have heq : gridCount N S =
      (fun t => ∑ z ∈ N, (Q z).indicator (fun _ => (1 : ℝ)) t) :=
    funext (gridCount_sum N S)
  rw [heq]
  constructor
  · exact integrable_finsetSum _ (fun z _ => hi z)
  · change (∫ t, ∑ z ∈ N, (Q z).indicator (fun _ => (1 : ℝ)) t ∂μ) = _
    rw [integral_finsetSum _ (fun z _ => hi z)]
    simp_rw [he]
    rw [← hsum N, hcover]

private noncomputable def gridPair (S : Set Plane) (d : Grid) : Set Plane :=
  S ∩ (fun x => x + gridShift d) ⁻¹' S

private noncomputable def gridTriple (S : Set Plane) : Set Plane :=
  gridPair S gridUp ∩ gridPair S gridDiag

private theorem gridPair_compact {S : Set Plane} (hS : IsCompact S) (d : Grid) :
    IsCompact (gridPair S d) :=
  hS.inter_right (hS.isClosed.preimage (continuous_id.add continuous_const))

private theorem gridTriple_compact {S : Set Plane} (hS : IsCompact S) :
    IsCompact (gridTriple S) :=
  (gridPair_compact hS gridUp).inter_right (gridPair_compact hS gridDiag).isClosed

private theorem grid_generic_offsets {S : Set Plane}
    (hc : Convex ℝ S) (a : Plane) :
    ∀ᵐ t ∂(volume.restrict (gridCell a)), ∀ z : Grid,
      t + gridShift z ∈ S → t + gridShift z ∈ interior S := by
  apply ae_restrict_of_ae
  rw [ae_all_iff]
  intro z
  have hz : volume (frontier S) = 0 := by
    first
    | exact hc.addHaar_frontier volume
    | exact hc.addHaar_frontier
  have hnull : volume ((fun t : Plane => gridShift z + t) ⁻¹' frontier S) = 0 := by
    rw [measure_preimage_add, hz]
  rw [ae_iff]
  apply measure_mono_null _ hnull
  intro t ht
  change ¬ (t + gridShift z ∈ S → t + gridShift z ∈ interior S) at ht
  change gridShift z + t ∈ frontier S
  rw [add_comm]
  exact ⟨subset_closure (by tauto), by tauto⟩

private theorem grid_fiber_counts {S : Set Plane} {a t : Plane} {N : Finset Grid}
    (ht : t ∈ gridCell a)
    (hN : ∀ s ∈ gridCell a, ∀ z : Grid, s + gridShift z ∈ S → z ∈ N) :
    let V := N.filter (fun z => t + gridShift z ∈ S)
    (∀ z, z ∈ V ↔ t + gridShift z ∈ S) ∧
    (∀ d, gridCount N (gridPair S d) t = ((gridEdges V d).card : ℝ)) ∧
    gridCount N (gridTriple S) t =
      ((gridEdges V gridUp ∩ gridEdges V gridDiag).card : ℝ) := by
  intro V
  have hV (z : Grid) : z ∈ V ↔ t + gridShift z ∈ S := by
    rw [show V = _ from rfl, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hN t ht z h, h⟩⟩
  have he (d : Grid) :
      N.filter (fun z => t + gridShift z ∈ gridPair S d) = gridEdges V d := by
    ext z
    rw [Finset.mem_filter, gridEdges_mem, hV, hV, gridShift_add, ← add_assoc]
    change (z ∈ N ∧ t + gridShift z ∈ S ∧
      t + gridShift z + gridShift d ∈ S) ↔ _
    exact ⟨And.right, fun h => ⟨hN t ht z h.1, h⟩⟩
  refine ⟨hV, fun d => ?_, ?_⟩
  · unfold gridCount
    rw [he]
  · have htr :
        N.filter (fun z => t + gridShift z ∈ gridTriple S) =
        gridEdges V gridUp ∩ gridEdges V gridDiag := by
      rw [← he, ← he]
      ext z
      simp only [Finset.mem_filter, Finset.mem_inter, gridTriple, Set.mem_inter_iff]
      tauto
    unfold gridCount
    rw [htr]

private theorem grid_integrated_euler {S M : Set Plane}
    (hS : IsCompact S) (hc : Convex ℝ S) (hM : IsCompact M)
    (a : Plane)
    (hn : ∀ x ∈ interior S, x + gridShift gridRight ∈ interior S →
      x + gridShift gridUp ∉ interior S)
    (hcover : ∀ t ∈ gridCell a, ∃ z : Grid, t + gridShift z ∈ S ∪ M) :
    let cost := (volume S).toReal -
      ((volume (gridPair S gridRight)).toReal +
       (volume (gridPair S gridUp)).toReal +
       (volume (gridPair S gridDiag)).toReal)
    (volume (gridCell a)).toReal ≤
      cost + (volume (gridTriple S)).toReal + (volume M).toReal := by
  intro cost
  obtain ⟨N, hN⟩ := grid_finite_window (hS.union hM) a
  have hNS : ∀ t ∈ gridCell a, ∀ z : Grid, t + gridShift z ∈ S → z ∈ N :=
    fun t ht z hz => hN t ht z (Or.inl hz)
  have hNM : ∀ t ∈ gridCell a, ∀ z : Grid, t + gridShift z ∈ M → z ∈ N :=
    fun t ht z hz => hN t ht z (Or.inr hz)
  obtain ⟨iS, eS⟩ := grid_partition_integral hS a N hNS
  obtain ⟨iM, eM⟩ := grid_partition_integral hM a N hNM
  have pair (d : Grid) := grid_partition_integral (gridPair_compact hS d) a N
    (fun t ht z hz => hNS t ht z hz.1)
  obtain ⟨iR, eR⟩ := pair gridRight
  obtain ⟨iU, eU⟩ := pair gridUp
  obtain ⟨iD, eD⟩ := pair gridDiag
  obtain ⟨iT, eT⟩ := grid_partition_integral (gridTriple_compact hS) a N
    (fun t ht z hz => hNS t ht z hz.1.1)
  let μ := (volume : Measure Plane).restrict (gridCell a)
  let F := fun t => gridCount N S t -
      (gridCount N (gridPair S gridRight) t +
       gridCount N (gridPair S gridUp) t +
       gridCount N (gridPair S gridDiag) t) +
      gridCount N (gridTriple S) t + gridCount N M t
  have iRU : Integrable (fun t => gridCount N (gridPair S gridRight) t +
      gridCount N (gridPair S gridUp) t) μ := iR.add iU
  have iRUD : Integrable (fun t => gridCount N (gridPair S gridRight) t +
      gridCount N (gridPair S gridUp) t + gridCount N (gridPair S gridDiag) t) μ :=
    iRU.add iD
  have iC : Integrable (fun t => gridCount N S t -
      (gridCount N (gridPair S gridRight) t +
       gridCount N (gridPair S gridUp) t +
       gridCount N (gridPair S gridDiag) t)) μ := iS.sub iRUD
  have iCT : Integrable (fun t => gridCount N S t -
      (gridCount N (gridPair S gridRight) t +
       gridCount N (gridPair S gridUp) t +
       gridCount N (gridPair S gridDiag) t) +
      gridCount N (gridTriple S) t) μ := iC.add iT
  have iF : Integrable F μ := iCT.add iM
  have iOne : Integrable (fun _ : Plane => (1 : ℝ)) μ :=
    integrableOn_const (gridCell_finite a)
  have hpoint : ∀ᵐ t ∂μ, (1 : ℝ) ≤ F t := by
    filter_upwards [ae_restrict_mem (gridCell_measurable a),
      grid_generic_offsets hc a] with t ht hi
    let V := N.filter (fun z => t + gridShift z ∈ S)
    obtain ⟨hV, hE, hT⟩ := grid_fiber_counts ht hNS
    have hconv : GridConvex V := grid_fiber_convex hc hV
    have hno : GridNoUp V := by
      intro z hz hr hu
      have hx := hi z ((hV z).mp hz)
      have h₁ := hi _ ((hV _).mp hr)
      have h₂ := hi _ ((hV _).mp hu)
      rw [gridShift_add, ← add_assoc] at h₁ h₂
      exact hn _ hx h₁ h₂
    unfold F
    rw [hE, hE, hE, hT]
    change (1 : ℝ) ≤ (V.card : ℝ) -
      ((gridEdges V gridRight).card + (gridEdges V gridUp).card +
        ((gridEdges V gridDiag).card : ℝ)) +
      ((gridEdges V gridUp ∩ gridEdges V gridDiag).card : ℝ) + gridCount N M t
    rcases V.eq_empty_or_nonempty with he | hne
    · obtain ⟨z, hz⟩ := hcover t ht
      have hzM : t + gridShift z ∈ M := by
        rcases hz with h | h
        · have hv : z ∈ V := (hV z).mpr h
          rw [he] at hv
          exact False.elim (Finset.notMem_empty _ hv)
        · exact h
      have hpos : 1 ≤ gridCount N M t := by
        have hmem : z ∈ N.filter (fun w => t + gridShift w ∈ M) :=
          Finset.mem_filter.mpr ⟨hNM t ht z hzM, hzM⟩
        have hp := Finset.card_pos.mpr ⟨z, hmem⟩
        unfold gridCount
        exact_mod_cast hp
      simpa [he, gridEdges] using hpos
    · have hp : 0 ≤ gridCount N M t := by unfold gridCount; positivity
      exact (grid_euler hconv hno hne).trans (le_add_of_nonneg_right hp)
  have h := integral_mono_ae iOne iF hpoint
  change (∫ _ : Plane in gridCell a, (1 : ℝ)) ≤
    ∫ t in gridCell a, F t at h
  unfold F at h
  rw [setIntegral_const, smul_eq_mul, mul_one,
    integral_add iCT iM, integral_add iC iT, integral_sub iS iRUD,
    integral_add iRU iD, integral_add iR iU,
    eS, eR, eU, eD, eT, eM] at h
  exact h

private theorem grid_integrated_outside {S : Set Plane}
    (hS : IsCompact S) (hc : Convex ℝ S)
    (hn : ∀ x ∈ interior S, x + gridShift gridRight ∈ interior S →
      x + gridShift gridUp ∉ interior S)
    (hw : ∀ x ∈ S, ∀ y ∈ S,
      x 0 - y 0 ≤ 3 ∧ x 1 - y 1 ≤ 3 ∧
      x 0 + x 1 - (y 0 + y 1) ≤ 3)
    (ht : ¬ (gridTriple S).Nonempty) :
    (volume S).toReal ≤ 4 * ((volume S).toReal -
      ((volume (gridPair S gridRight)).toReal +
       (volume (gridPair S gridUp)).toReal +
       (volume (gridPair S gridDiag)).toReal)) := by
  let a : Plane := 0
  obtain ⟨N, hN⟩ := grid_finite_window hS a
  obtain ⟨iS, eS⟩ := grid_partition_integral hS a N hN
  have pair (d : Grid) := grid_partition_integral (gridPair_compact hS d) a N
    (fun t ht z hz => hN t ht z hz.1)
  obtain ⟨iR, eR⟩ := pair gridRight
  obtain ⟨iU, eU⟩ := pair gridUp
  obtain ⟨iD, eD⟩ := pair gridDiag
  let μ := (volume : Measure Plane).restrict (gridCell a)
  let F := fun t => gridCount N S t -
      (gridCount N (gridPair S gridRight) t +
       gridCount N (gridPair S gridUp) t +
       gridCount N (gridPair S gridDiag) t)
  have iRU : Integrable (fun t => gridCount N (gridPair S gridRight) t +
      gridCount N (gridPair S gridUp) t) μ := iR.add iU
  have iRUD : Integrable (fun t => gridCount N (gridPair S gridRight) t +
      gridCount N (gridPair S gridUp) t + gridCount N (gridPair S gridDiag) t) μ :=
    iRU.add iD
  have iF : Integrable F μ := iS.sub iRUD
  have hpoint : ∀ᵐ t ∂μ, gridCount N S t ≤ 4 * F t := by
    filter_upwards [ae_restrict_mem (gridCell_measurable a),
      grid_generic_offsets hc a] with t hcell hi
    let V := N.filter (fun z => t + gridShift z ∈ S)
    obtain ⟨hV, hE, hT⟩ := grid_fiber_counts hcell hN
    have hconv : GridConvex V := grid_fiber_convex hc hV
    have hno : GridNoUp V := by
      intro z hz hr hu
      have hx := hi z ((hV z).mp hz)
      have h₁ := hi _ ((hV _).mp hr)
      have h₂ := hi _ ((hV _).mp hu)
      rw [gridShift_add, ← add_assoc] at h₁ h₂
      exact hn _ hx h₁ h₂
    have hnarrow : GridNarrow V :=
      grid_narrow_of_width hw hV (fun z hz => hi z ((hV z).mp hz))
    have hempty : gridEdges V gridUp ∩ gridEdges V gridDiag = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzV, hu⟩ := gridEdges_mem.mp h₁
      have hd := (gridEdges_mem.mp h₂).2
      have hu' := (hV _).mp hu
      have hd' := (hV _).mp hd
      rw [gridShift_add, ← add_assoc] at hu' hd'
      have hz' := (hV z).mp hzV
      exact ht ⟨t + gridShift z, ⟨hz', hu'⟩, ⟨hz', hd'⟩⟩
    unfold F
    rw [hE, hE, hE]
    exact grid_outside_cost hconv hno hnarrow hempty
  have h := integral_mono_ae iS (iF.const_mul (4 : ℝ)) hpoint
  unfold F at h
  rw [integral_const_mul, integral_sub iS iRUD,
    integral_add iRU iD, integral_add iR iU, eS, eR, eU, eD] at h
  exact h

private noncomputable def gridStamp (z : Plane) (s : ℝ) (A : Set Plane) :
    Set Plane :=
  (fun x => z + s • x) '' A

private theorem gridStamp_compact (z : Plane) (s : ℝ) :
    IsCompact (gridStamp z s stdTriangle2D) := by
  exact triangle_compact.image
    (show Continuous (fun x : Plane => z + s • x) by fun_prop)

private theorem gridStamp_volume (z : Plane) (s : ℝ) (A : Set Plane) :
    (volume (gridStamp z s A)).toReal = s ^ 2 * (volume A).toReal := by
  have he : gridStamp z s A = (fun x => -z + x) ⁻¹' (s • A) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -z + (z + s • y) ∈ s • A
      rw [neg_add_cancel_left]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change s • y = -z + x at he
      change z + s • y = x
      rw [he]
      abel
  rw [he, measure_preimage_add, Measure.addHaar_smul, ENNReal.toReal_mul]
  simp [Plane, Module.finrank_pi, ENNReal.toReal_ofReal,
    abs_of_nonneg (sq_nonneg s), sq_abs, sq_nonneg s]

private theorem grid_factors {s a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ s) :
    ∃ x ∈ stdTriangle2D, s * x 0 = a ∧ s * x 1 = b := by
  have hsn : 0 ≤ s := by linarith
  rcases eq_or_lt_of_le hsn with he | hp
  · refine ⟨![0, 0], ?_, ?_, ?_⟩
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) + 0 ≤ 1
      norm_num
    · change s * 0 = a
      linarith
    · change s * 0 = b
      linarith
  · refine ⟨![a / s, b / s], ?_, ?_, ?_⟩
    · change 0 ≤ a / s ∧ 0 ≤ b / s ∧ a / s + b / s ≤ 1
      refine ⟨div_nonneg ha hp.le, div_nonneg hb hp.le, ?_⟩
      rw [← add_div, div_le_iff₀ hp]
      linarith
    · change s * (a / s) = a
      field_simp
    · change s * (b / s) = b
      field_simp

private theorem grid_triangle_body : IsConvexBody stdTriangle2D := by
  refine ⟨?_, triangle_compact, ?_⟩
  · rintro x ⟨hx₀, hx₁, hx₂⟩ y ⟨hy₀, hy₁, hy₂⟩ a b ha hb hab
    change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
      a * x 0 + b * y 0 + (a * x 1 + b * y 1) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀),
      add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁), ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hx₂ ha,
      mul_le_mul_of_nonneg_left hy₂ hb, hab]
  · let G : Set Plane := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
    have ho : IsOpen G :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt ((continuous_apply 0).add (continuous_apply 1))
            continuous_const))
    have hs : G ⊆ stdTriangle2D :=
      fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    refine ⟨![1 / 3, 1 / 3], interior_maximal hs ho ?_⟩
    change 0 < (1 / 3 : ℝ) ∧ 0 < (1 / 3 : ℝ) ∧
      (1 / 3 : ℝ) + 1 / 3 < 1
    norm_num

private theorem grid_triangle_strict {x : Plane}
    (hx : x ∈ interior stdTriangle2D) :
    0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  have step (v : Plane) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ stdTriangle2D := by
    have ho : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' interior stdTriangle2D) :=
      isOpen_interior.preimage (by fun_prop)
    have hz : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' interior stdTriangle2D := by
      change x + (0 : ℝ) • v ∈ interior stdTriangle2D
      rwa [zero_smul, add_zero]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
    refine ⟨r / 2, by linarith, interior_subset (hball ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith : 0 < r / 2)]
    linarith
  obtain ⟨a, ha, ha'⟩ := step ![-1, 0]
  obtain ⟨b, hb, hb'⟩ := step ![0, -1]
  obtain ⟨c, hc, hc'⟩ := step ![1, 0]
  have h₀ := ha'.1
  have h₁ := hb'.2.1
  have h₂ := hc'.2.2
  change 0 ≤ x 0 + a * (-1) at h₀
  change 0 ≤ x 1 + b * (-1) at h₁
  change x 0 + c * 1 + (x 1 + c * 0) ≤ 1 at h₂
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem grid_cell_half (a : Plane) :
    2 * (volume stdTriangle2D).toReal ≤ (volume (gridCell a)).toReal := by
  let b : Plane := ![a 0 + 1, a 1 + 1]
  let A := (fun x : Plane => -a + x) ⁻¹' interior stdTriangle2D
  let B := gridStamp b (-1) (interior stdTriangle2D)
  have hA (x : Plane) (hx : x ∈ A) :
      a 0 < x 0 ∧ a 1 < x 1 ∧ x 0 + x 1 < a 0 + a 1 + 1 := by
    obtain ⟨h₀, h₁, h₂⟩ := grid_triangle_strict
      (show -a + x ∈ interior stdTriangle2D from hx)
    change 0 < -a 0 + x 0 at h₀
    change 0 < -a 1 + x 1 at h₁
    change -a 0 + x 0 + (-a 1 + x 1) < 1 at h₂
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB (x : Plane) (hx : x ∈ B) :
      x 0 < a 0 + 1 ∧ x 1 < a 1 + 1 ∧ a 0 + a 1 + 1 < x 0 + x 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h₀, h₁, h₂⟩ := grid_triangle_strict hy
    change a 0 + 1 + (-1) * y 0 < a 0 + 1 ∧
      a 1 + 1 + (-1) * y 1 < a 1 + 1 ∧
      a 0 + a 1 + 1 < a 0 + 1 + (-1) * y 0 + (a 1 + 1 + (-1) * y 1)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hd : Disjoint B A := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (hB x hx).2.2.not_ge (hA x hy).2.2.le
  have hs : B ∪ A ⊆ gridCell a := by
    intro x hx i
    rcases hx with hx | hx
    · obtain ⟨h₀, h₁, h₂⟩ := hB x hx
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 < a 0 + 1
        exact ⟨by linarith, h₀⟩
      · change a 1 ≤ x 1 ∧ x 1 < a 1 + 1
        exact ⟨by linarith, h₁⟩
    · obtain ⟨h₀, h₁, h₂⟩ := hA x hx
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 < a 0 + 1
        exact ⟨h₀.le, by linarith⟩
      · change a 1 ≤ x 1 ∧ x 1 < a 1 + 1
        exact ⟨h₁.le, by linarith⟩
  have hm : MeasurableSet A :=
    isOpen_interior.measurableSet.preimage (measurable_const.add measurable_id)
  have hfA : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (gridCell_finite a)
      (measure_mono (Set.Subset.trans Set.subset_union_right hs))
  have hfB : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (gridCell_finite a)
      (measure_mono (Set.Subset.trans Set.subset_union_left hs))
  have eA : volume A = volume stdTriangle2D := by
    unfold A
    rw [measure_preimage_add, grid_triangle_body.volume_interior_eq]
  have eB : (volume B).toReal = (volume stdTriangle2D).toReal := by
    unfold B
    rw [gridStamp_volume, grid_triangle_body.volume_interior_eq]
    norm_num
  have h := ENNReal.toReal_mono (gridCell_finite a) (measure_mono hs)
  rw [measure_union hd hm, ENNReal.toReal_add hfB hfA, eB, eA] at h
  linarith

private noncomputable def gridApex (S : Set Plane) : Set Plane :=
  S ∩ (S + {gridShift gridRight}) ∩ (S + {gridShift gridUp})

private theorem gridApex_compact {S : Set Plane} (hS : IsCompact S) :
    IsCompact (gridApex S) := by
  exact (hS.inter_right (hS.add isCompact_singleton).isClosed).inter_right
    (hS.add isCompact_singleton).isClosed

private theorem gridApex_convex {S : Set Plane} (hc : Convex ℝ S) :
    Convex ℝ (gridApex S) := by
  exact (hc.inter (convex_single_shift hc _)).inter (convex_single_shift hc _)

private theorem gridTriple_apex (S : Set Plane) :
    gridTriple S = (fun x => gridShift gridUp + x) ⁻¹' gridApex S := by
  have hd : gridShift gridDiag = gridShift gridUp - gridShift gridRight := by
    funext i
    fin_cases i <;> norm_num [gridShift, gridDiag, gridRight, gridUp]
  ext x
  simp only [gridTriple, gridPair, gridApex, Set.mem_inter_iff, Set.mem_preimage,
    mem_single_shift, hd]
  rw [show gridShift gridUp + x - gridShift gridUp = x by abel,
    show gridShift gridUp + x - gridShift gridRight =
      x + (gridShift gridUp - gridShift gridRight) by abel,
    add_comm (gridShift gridUp) x]
  tauto

private theorem grid_apex_down {S : Set Plane} (hc : Convex ℝ S)
    {c y : Plane} (h : c ∈ gridApex S)
    (hx : y 0 ≤ c 0) (hy : y 1 ≤ c 1)
    (hs : c 0 + c 1 ≤ y 0 + y 1 + 1) :
    y ∈ S := by
  have h₀ : c ∈ S := h.1.1
  have h₁ : c - gridShift gridRight ∈ S := mem_single_shift.mp h.1.2
  have h₂ : c - gridShift gridUp ∈ S := mem_single_shift.mp h.2
  let a := c 0 - y 0
  let b := c 1 - y 1
  let s := a + b
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  have hsn : 0 ≤ s := add_nonneg ha hb
  have hsu : s ≤ 1 := by unfold s a b; linarith
  rcases eq_or_lt_of_le hsn with he | hp
  · have heq : y = c := by
      unfold s a b at he
      funext i
      fin_cases i
      · change y 0 = c 0
        linarith
      · change y 1 = c 1
        linarith
    rwa [heq]
  have hab : a / s + b / s = 1 := by
    rw [← add_div]
    exact div_self hp.ne'
  have hm := hc h₁ h₂ (div_nonneg ha hp.le) (div_nonneg hb hp.le) hab
  have hm' := hc h₀ hm (sub_nonneg.mpr hsu) hp.le
    (show 1 - s + s = 1 by ring)
  have hsa : s * (a / s) = a := by field_simp
  have hsb : s * (b / s) = b := by field_simp
  rw [smul_add, smul_smul, smul_smul, hsa, hsb] at hm'
  have heq : (1 - s) • c +
      (a • (c - gridShift gridRight) + b • (c - gridShift gridUp)) = y := by
    have hr : gridShift gridRight = (![1, 0] : Plane) := by
      funext i
      fin_cases i <;> norm_num [gridShift, gridRight]
    have hu : gridShift gridUp = (![0, 1] : Plane) := by
      funext i
      fin_cases i <;> norm_num [gridShift, gridUp]
    rw [hr, hu]
    funext i
    fin_cases i
    · change (1 - s) * c 0 + (a * (c 0 - 1) + b * (c 0 - 0)) = y 0
      unfold s a b
      ring
    · change (1 - s) * c 1 + (a * (c 1 - 0) + b * (c 1 - 1)) = y 1
      unfold s a b
      ring
  rwa [heq] at hm'

private theorem grid_coord_between {C : Set Plane} (hc : Convex ℝ C)
    (i : Fin 2) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (hxt : x i ≤ t) (hty : t ≤ y i) :
    ∃ z ∈ C, z i = t := by
  rcases eq_or_lt_of_le (hxt.trans hty) with he | hp
  · exact ⟨x, hx, by linarith⟩
  let s := (t - x i) / (y i - x i)
  have hd : 0 < y i - x i := sub_pos.mpr hp
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxt) hd.le
  have hs' : s ≤ 1 := by
    unfold s
    rw [div_le_iff₀ hd]
    linarith
  refine ⟨_, hc hx hy (sub_nonneg.mpr hs') hs
    (show 1 - s + s = 1 by ring), ?_⟩
  change (1 - s) * x i + s * y i = t
  unfold s
  field_simp
  <;> ring

private theorem grid_align_apex {S : Set Plane} (hc : Convex ℝ S)
    {c t : Plane} (h : c ∈ gridApex S)
    (he : c 0 = t 0 ∨ c 1 = t 1) :
    ∃ z : Grid, t + gridShift z ∈ S := by
  rcases he with he | he
  · let n := ⌊c 1 - t 1⌋
    have hn : (n : ℝ) ≤ c 1 - t 1 := Int.floor_le _
    have hn' : c 1 - t 1 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨(0, n), grid_apex_down hc h ?_ ?_ ?_⟩
    · change t 0 + ((0 : ℤ) : ℝ) ≤ c 0
      rw [Int.cast_zero]
      linarith
    · change t 1 + (n : ℝ) ≤ c 1
      linarith
    · change c 0 + c 1 ≤ t 0 + ((0 : ℤ) : ℝ) + (t 1 + (n : ℝ)) + 1
      rw [Int.cast_zero]
      linarith
  · let n := ⌊c 0 - t 0⌋
    have hn : (n : ℝ) ≤ c 0 - t 0 := Int.floor_le _
    have hn' : c 0 - t 0 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨(n, 0), grid_apex_down hc h ?_ ?_ ?_⟩
    · change t 0 + (n : ℝ) ≤ c 0
      linarith
    · change t 1 + ((0 : ℤ) : ℝ) ≤ c 1
      rw [Int.cast_zero]
      linarith
    · change c 0 + c 1 ≤ t 0 + (n : ℝ) + (t 1 + ((0 : ℤ) : ℝ)) + 1
      rw [Int.cast_zero]
      linarith

private theorem grid_apex_cover {S : Set Plane} (hc : Convex ℝ S)
    {x y w : Plane} (hx : x ∈ gridApex S) (hy : y ∈ gridApex S)
    (hw : w ∈ gridApex S) :
    let a : Plane := ![x 0 - 1, y 1 - 1]
    let W := x 0 + y 1 - (w 0 + w 1)
    let M := gridStamp a (max (1 - W) 0) stdTriangle2D
    ∀ t ∈ gridCell a, ∃ z : Grid, t + gridShift z ∈ S ∪ M := by
  intro a W M t ht
  have ht₀ : x 0 - 1 ≤ t 0 ∧ t 0 < x 0 - 1 + 1 := ht 0
  have ht₁ : y 1 - 1 ≤ t 1 ∧ t 1 < y 1 - 1 + 1 := ht 1
  have hC := gridApex_convex hc
  by_cases h₀ : w 0 ≤ t 0
  · obtain ⟨c, hcm, he⟩ := grid_coord_between hC 0 hw hx h₀
      (show t 0 ≤ x 0 by linarith [ht₀.2])
    obtain ⟨z, hz⟩ := grid_align_apex (t := t) hc hcm (Or.inl he)
    exact ⟨z, Or.inl hz⟩
  by_cases h₁ : w 1 ≤ t 1
  · obtain ⟨c, hcm, he⟩ := grid_coord_between hC 1 hw hy h₁
      (show t 1 ≤ y 1 by linarith [ht₁.2])
    obtain ⟨z, hz⟩ := grid_align_apex (t := t) hc hcm (Or.inr he)
    exact ⟨z, Or.inl hz⟩
  have hz : gridShift (0 : Grid) = 0 := by
    funext i
    fin_cases i <;> simp [gridShift]
  refine ⟨0, ?_⟩
  rw [hz, add_zero]
  by_cases hs : w 0 + w 1 ≤ t 0 + t 1 + 1
  · exact Or.inl (grid_apex_down hc hw (by linarith) (by linarith) hs)
  right
  let s := max (1 - W) 0
  have hl : 1 - W ≤ s := le_max_left _ _
  have ha : 0 ≤ t 0 - (x 0 - 1) := sub_nonneg.mpr ht₀.1
  have hb : 0 ≤ t 1 - (y 1 - 1) := sub_nonneg.mpr ht₁.1
  have hab : t 0 - (x 0 - 1) + (t 1 - (y 1 - 1)) ≤ s := by
    unfold W at hl
    linarith
  obtain ⟨q, hq, hq₀, hq₁⟩ := grid_factors ha hb hab
  refine ⟨q, hq, ?_⟩
  change a + s • q = t
  funext i
  fin_cases i
  · change x 0 - 1 + s * q 0 = t 0
    linarith
  · change y 1 - 1 + s * q 1 = t 1
    linarith

private theorem grid_apex_area {S : Set Plane}
    {x y w : Plane}
    (hx : ∀ z ∈ gridApex S, z 0 ≤ x 0)
    (hy : ∀ z ∈ gridApex S, z 1 ≤ y 1)
    (hw : ∀ z ∈ gridApex S, w 0 + w 1 ≤ z 0 + z 1) :
    (volume (gridTriple S)).toReal ≤
      (x 0 + y 1 - (w 0 + w 1)) ^ 2 * (volume stdTriangle2D).toReal := by
  let W := x 0 + y 1 - (w 0 + w 1)
  let b : Plane := ![x 0, y 1]
  have hs : gridApex S ⊆ gridStamp b (-W) stdTriangle2D := by
    intro z hz
    have ha : 0 ≤ x 0 - z 0 := sub_nonneg.mpr (hx z hz)
    have hb : 0 ≤ y 1 - z 1 := sub_nonneg.mpr (hy z hz)
    have hab : x 0 - z 0 + (y 1 - z 1) ≤ W := by
      unfold W
      linarith [hw z hz]
    obtain ⟨q, hq, hq₀, hq₁⟩ := grid_factors ha hb hab
    refine ⟨q, hq, ?_⟩
    change b + (-W) • q = z
    funext i
    fin_cases i
    · change x 0 + -W * q 0 = z 0
      nlinarith only [hq₀]
    · change y 1 + -W * q 1 = z 1
      nlinarith only [hq₁]
  have hf : volume (gridStamp b (-W) stdTriangle2D) ≠ ⊤ :=
    (gridStamp_compact b (-W)).measure_lt_top.ne
  have h := ENNReal.toReal_mono hf (measure_mono hs)
  rw [gridStamp_volume, neg_sq] at h
  rw [gridTriple_apex, measure_preimage_add]
  exact h

set_option maxHeartbeats 600000 in
private theorem grid_integrated_inside {S : Set Plane}
    (hS : IsCompact S) (hc : Convex ℝ S)
    (hn : ∀ x ∈ interior S, x + gridShift gridRight ∈ interior S →
      x + gridShift gridUp ∉ interior S)
    (ht : (gridTriple S).Nonempty)
    (hcap : (volume (gridTriple S)).toReal ≤ (volume stdTriangle2D).toReal) :
    (volume stdTriangle2D).toReal ≤ (volume S).toReal -
      ((volume (gridPair S gridRight)).toReal +
       (volume (gridPair S gridUp)).toReal +
       (volume (gridPair S gridDiag)).toReal) := by
  have hne : (gridApex S).Nonempty := by
    obtain ⟨z, hz⟩ := ht
    rw [gridTriple_apex] at hz
    exact ⟨gridShift gridUp + z, hz⟩
  have hC := gridApex_compact hS
  obtain ⟨x, hx, hmax₀⟩ := hC.exists_isMaxOn hne
    (continuous_apply 0).continuousOn
  obtain ⟨y, hy, hmax₁⟩ := hC.exists_isMaxOn hne
    (continuous_apply 1).continuousOn
  obtain ⟨w, hw, hmin⟩ := hC.exists_isMinOn hne
    ((continuous_apply 0).add (continuous_apply 1)).continuousOn
  let W := x 0 + y 1 - (w 0 + w 1)
  let a : Plane := ![x 0 - 1, y 1 - 1]
  let s := max (1 - W) 0
  let M := gridStamp a s stdTriangle2D
  have hW : 0 ≤ W := by
    have h₀ : w 0 ≤ x 0 := hmax₀ hw
    have h₁ : w 1 ≤ y 1 := hmax₁ hw
    unfold W
    linarith
  have harea : (volume (gridTriple S)).toReal ≤
      W ^ 2 * (volume stdTriangle2D).toReal :=
    grid_apex_area (x := x) (y := y) (w := w)
      (fun _ h => hmax₀ h) (fun _ h => hmax₁ h) (fun _ h => hmin h)
  have hM : IsCompact M := gridStamp_compact a s
  have hcover : ∀ t ∈ gridCell a, ∃ z : Grid, t + gridShift z ∈ S ∪ M :=
    grid_apex_cover hc hx hy hw
  have he := grid_integrated_euler hS hc hM a hn hcover
  have hhalf := grid_cell_half a
  have hm : (volume M).toReal = s ^ 2 * (volume stdTriangle2D).toReal :=
    gridStamp_volume a s stdTriangle2D
  have hsum : (volume (gridTriple S)).toReal + (volume M).toReal ≤
      (volume stdTriangle2D).toReal := by
    rw [hm]
    rcases le_total W 1 with h | h
    · have hs : s = 1 - W := max_eq_left (sub_nonneg.mpr h)
      rw [hs]
      have hsq : W ^ 2 + (1 - W) ^ 2 ≤ 1 := by
        nlinarith only [mul_nonneg hW (sub_nonneg.mpr h)]
      have hp : 0 ≤ (volume stdTriangle2D).toReal := ENNReal.toReal_nonneg
      nlinarith only [harea, mul_le_mul_of_nonneg_right hsq hp]
    · have hs : s = 0 := max_eq_right (sub_nonpos.mpr h)
      rw [hs]
      simpa using hcap
  dsimp only at he
  linarith only [he, hhalf, hsum]

private theorem planar_cap_det {U : Set Plane}
    (hc : IsCompact U) (hv : Convex ℝ U) (hs : U ⊆ stdTriangle2D)
    {r u v w : ℝ} (hr : 1 ≤ r)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)])
    (hD : 0 < det₀ u v w) :
    (volume (U ∩ (U + {p}) ∩ (U + {q}))).toReal ≤
      r ^ 2 * det₀ u v w * (volume stdTriangle2D).toReal := by
  let T := U ∩ (U + {p}) ∩ (U + {q})
  have htn : 0 ≤ (volume T).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le htn with he | ht
  · change (volume T).toReal ≤ _
    rw [← he]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hD.le) ENNReal.toReal_nonneg
  have hU : IsConvexBody U := by
    refine ⟨hv, hc, ?_⟩
    rcases Set.eq_empty_or_nonempty (interior U) with he | hne
    · have hf : frontier U = U := by
        simp [frontier, hc.isClosed.closure_eq, he]
      have hz : volume (frontier U) = 0 := by
        first
        | exact hv.addHaar_frontier volume
        | exact hv.addHaar_frontier
      rw [hf] at hz
      have ht₀ : volume T = 0 :=
        measure_mono_null (fun _ h => h.1.1) hz
      rw [ht₀, ENNReal.toReal_zero] at ht
      exact False.elim (lt_irrefl _ ht)
    · exact hne
  have hz : U + {(0 : Plane)} = U := by
    ext x
    rw [mem_single_shift, sub_zero]
  have htr : 0 < tripleOverlap U 0 p q := by
    unfold tripleOverlap
    rw [hz]
    exact div_pos ht hU.volume_toReal_pos
  obtain ⟨X, t, ht', hX, hXp, hXq⟩ := common_dilated_translate hU htr
  rw [smul_zero, sub_zero] at hX
  rw [hp] at hXp
  rw [hq] at hXq
  let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
  obtain ⟨hsl, hu, hv', hw⟩ :=
    column_bounds (r := r) (u := u) (v := v) (w := w)
      hr ht' (hs hX) (hs hXp) (hs hXq)
  change (r - 1) / r < L at hsl
  change L ≤ u ∧ u ≤ 1 - L at hu
  change L ≤ v ∧ v ≤ 1 - L at hv'
  change L ≤ w ∧ w ≤ 1 - L at hw
  have hrp : 0 < r := by linarith
  have hd : 0 ≤ (r - 1) / r := div_nonneg (sub_nonneg.mpr hr) hrp.le
  have hLp : 0 < L := lt_of_le_of_lt hd hsl
  have hhalf : L ≤ 1 / 2 := by linarith [hu.1, hu.2]
  have hdet : L ^ 2 ≤ det₀ u v w := by
    nlinarith only [determinant_lower hu hv' hw,
      mul_le_mul_of_nonneg_left hhalf hLp.le]
  have hsq : (L - (r - 1) / r) ^ 2 ≤ L ^ 2 := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hsl.le),
      sq_nonneg ((r - 1) / r)]
  have hscale : (r * (L - (r - 1) / r)) ^ 2 ≤ r ^ 2 * det₀ u v w := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hsq.trans hdet) (sq_nonneg _)
  exact (planar_triangle_cap hs hr (L := L) (u := u) (v := v) (w := w)
    rfl hsl hp hq).trans
      (mul_le_mul_of_nonneg_right hscale ENNReal.toReal_nonneg)

set_option maxHeartbeats 600000 in
private theorem grid_linear_chart (p q : Plane)
    {J : ℝ} (hJ : 0 < J) (hdet : p 0 * q 1 - q 0 * p 1 = J) :
    ∃ e : Plane ≃ₗ[ℝ] Plane,
      (∀ x : Plane, e x 0 = p 0 * x 0 + q 0 * x 1) ∧
      (∀ x : Plane, e x 1 = p 1 * x 0 + q 1 * x 1) ∧
      (∀ A : Set Plane, (volume (e '' A)).toReal = J * (volume A).toReal) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![p 0, q 0; p 1, q 1]
  let f : Plane →ₗ[ℝ] Plane := Matrix.toLin' M
  have hf₀ (x : Plane) : f x 0 = p 0 * x 0 + q 0 * x 1 := by
    simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf₁ (x : Plane) : f x 1 = p 1 * x 0 + q 1 * x 1 := by
    simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfd : LinearMap.det f = J := by
    unfold f
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    exact hdet
  have hinj : Function.Injective f := by
    intro x y he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    rw [hf₀, hf₀] at h₀
    rw [hf₁, hf₁] at h₁
    funext i
    fin_cases i
    · change x 0 = y 0
      apply mul_left_cancel₀ hJ.ne'
      rw [← hdet]
      linear_combination q 1 * h₀ - q 0 * h₁
    · change x 1 = y 1
      apply mul_left_cancel₀ hJ.ne'
      rw [← hdet]
      linear_combination p 0 * h₁ - p 1 * h₀
  have hsurj : Function.Surjective f := by
    intro y
    let x : Plane := ![(q 1 * y 0 - q 0 * y 1) / J,
      (p 0 * y 1 - p 1 * y 0) / J]
    refine ⟨x, ?_⟩
    funext i
    fin_cases i
    · change f x 0 = y 0
      rw [hf₀]
      change p 0 * ((q 1 * y 0 - q 0 * y 1) / J) +
        q 0 * ((p 0 * y 1 - p 1 * y 0) / J) = y 0
      field_simp
      <;> rw [← hdet] <;> ring
    · change f x 1 = y 1
      rw [hf₁]
      change p 1 * ((q 1 * y 0 - q 0 * y 1) / J) +
        q 1 * ((p 0 * y 1 - p 1 * y 0) / J) = y 1
      field_simp
      <;> rw [← hdet] <;> ring
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, hf₀, hf₁, ?_⟩
  intro A
  change (volume (f '' A)).toReal = _
  rw [Measure.addHaar_image_linearMap, hfd, abs_of_pos hJ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le]

private theorem grid_chart_volume (e : Plane ≃ₗ[ℝ] Plane)
    {J : ℝ} (hscale : ∀ A : Set Plane,
      (volume (e '' A)).toReal = J * (volume A).toReal)
    (z : Plane) (A : Set Plane) :
    (volume A).toReal =
      J * (volume ((fun x => z + e x) ⁻¹' A)).toReal := by
  have he : e '' ((fun x => z + e x) ⁻¹' A) =
      (fun y => z + y) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change z + e (e.symm y) ∈ A
      rw [e.apply_symm_apply]
      exact hy
  have h := hscale ((fun x => z + e x) ⁻¹' A)
  rw [he, measure_preimage_add] at h
  exact h

private theorem grid_chart_sets (e : Plane ≃ₗ[ℝ] Plane)
    (U : Set Plane) {p q : Plane}
    (hr : e (gridShift gridRight) = p)
    (hu : e (gridShift gridUp) = q)
    (hd : e (gridShift gridDiag) = q - p) :
    let S := e ⁻¹' U
    (fun x => p + e x) ⁻¹' (U ∩ (U + {p})) = gridPair S gridRight ∧
    (fun x => q + e x) ⁻¹' (U ∩ (U + {q})) = gridPair S gridUp ∧
    (fun x => q + e x) ⁻¹' ((U + {p}) ∩ (U + {q})) = gridPair S gridDiag ∧
    (fun x => q + e x) ⁻¹' (U ∩ (U + {p}) ∩ (U + {q})) = gridTriple S := by
  intro S
  have h₁ (x : Plane) : p + e x - p = e x := by abel
  have h₂ (x : Plane) : q + e x - q = e x := by abel
  have h₃ (x : Plane) : q + e x - p = e x + (q - p) := by abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [gridPair, S, Set.mem_preimage, Set.mem_inter_iff,
      mem_single_shift, map_add, hr, h₁]
    rw [add_comm p]
    tauto
  · ext x
    simp only [gridPair, S, Set.mem_preimage, Set.mem_inter_iff,
      mem_single_shift, map_add, hu, h₂]
    rw [add_comm q]
    tauto
  · ext x
    simp only [gridPair, S, Set.mem_preimage, Set.mem_inter_iff,
      mem_single_shift, map_add, hd, h₂, h₃]
    tauto
  · ext x
    simp only [gridTriple, gridPair, S, Set.mem_preimage, Set.mem_inter_iff,
      mem_single_shift, map_add, hu, hd, h₂, h₃]
    rw [add_comm q]
    tauto

set_option maxHeartbeats 1200000 in
private theorem planar_counting_bound {U : Set Plane}
    (hc : IsCompact U) (hv : Convex ℝ U) (hs : U ⊆ stdTriangle2D)
    {r u v w L : ℝ} (hr : 1 ≤ r) (hLp : 0 < L)
    (hu : L ≤ u ∧ u ≤ 1 - L) (hv' : L ≤ v ∧ v ≤ 1 - L)
    (hw : L ≤ w ∧ w ≤ 1 - L)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)])
    (hn : ∀ t : Plane, ¬ (0 + t ∈ interior U ∧ p + t ∈ interior U ∧
      q + t ∈ interior U)) :
    let A := U ∩ (U + {p})
    let B := U ∩ (U + {q})
    let C := (U + {p}) ∩ (U + {q})
    let T := A ∩ (U + {q})
    let cost := (volume U).toReal -
      ((volume A).toReal + (volume B).toReal + (volume C).toReal)
    (T.Nonempty →
      r ^ 2 * det₀ u v w * (volume stdTriangle2D).toReal ≤ cost) ∧
    (¬ T.Nonempty → 1 / 3 ≤ L → (volume U).toReal ≤ 4 * cost) := by
  intro A B C T cost
  let J := r ^ 2 * det₀ u v w
  have hrp : 0 < r := by linarith
  have hD : 0 < det₀ u v w :=
    lt_of_lt_of_le (mul_pos hLp (by linarith [hu.1, hu.2]))
      (determinant_lower hu hv' hw)
  have hJ : 0 < J := mul_pos (sq_pos_of_pos hrp) hD
  have hdet : p 0 * q 1 - q 0 * p 1 = J := by
    rw [hp, hq]
    change r * (1 - v) * (r * (1 - w - u)) - r * w * (-(r * u)) =
      r ^ 2 * det₀ u v w
    unfold det₀
    ring
  obtain ⟨e, he₀, he₁, hscale⟩ := grid_linear_chart p q hJ hdet
  let S := e ⁻¹' U
  have hS : IsCompact S := by
    have he : S = e.symm '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ U
        rwa [e.apply_symm_apply]
    rw [he]
    exact hc.image e.symm.toLinearMap.continuous_of_finiteDimensional
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change e (a • x + b • y) ∈ U
    rw [map_add, map_smul, map_smul]
    exact hv hx hy ha hb hab
  have heR : e (gridShift gridRight) = p := by
    funext i
    fin_cases i
    · change e (gridShift gridRight) 0 = p 0
      rw [he₀]
      simp [gridShift, gridRight]
    · change e (gridShift gridRight) 1 = p 1
      rw [he₁]
      simp [gridShift, gridRight]
  have heU : e (gridShift gridUp) = q := by
    funext i
    fin_cases i
    · change e (gridShift gridUp) 0 = q 0
      rw [he₀]
      simp [gridShift, gridUp]
    · change e (gridShift gridUp) 1 = q 1
      rw [he₁]
      simp [gridShift, gridUp]
  have heD : e (gridShift gridDiag) = q - p := by
    have he : gridShift gridDiag = gridShift gridUp - gridShift gridRight := by
      funext i
      fin_cases i <;> norm_num [gridShift, gridDiag, gridRight, gridUp]
    rw [he, map_sub, heR, heU]
  have hi (x : Plane) (hx : x ∈ interior S) : e x ∈ interior U := by
    have hs' : e.symm ⁻¹' interior S ⊆ U := by
      intro y hy
      have hy' : e.symm y ∈ interior S := hy
      have h : e.symm y ∈ S := interior_subset hy'
      change e (e.symm y) ∈ U at h
      rwa [e.apply_symm_apply] at h
    have ho : IsOpen (e.symm ⁻¹' interior S) :=
      isOpen_interior.preimage e.symm.toLinearMap.continuous_of_finiteDimensional
    apply interior_maximal hs' ho
    change e.symm (e x) ∈ interior S
    rwa [e.symm_apply_apply]
  have hno : ∀ x ∈ interior S, x + gridShift gridRight ∈ interior S →
      x + gridShift gridUp ∉ interior S := by
    intro x hx hxr hxu
    have h₁ := hi _ hxr
    have h₂ := hi _ hxu
    rw [map_add, heR, add_comm] at h₁
    rw [map_add, heU, add_comm] at h₂
    exact hn (e x) ⟨by rw [zero_add]; exact hi x hx, h₁, h₂⟩
  obtain ⟨hsetA, hsetB, hsetC, hsetT⟩ := grid_chart_sets e U heR heU heD
  have eS : (volume U).toReal = J * (volume S).toReal := by
    have h := grid_chart_volume e hscale 0 U
    simpa only [zero_add] using h
  have eA := grid_chart_volume e hscale p (U ∩ (U + {p}))
  have eB := grid_chart_volume e hscale q (U ∩ (U + {q}))
  have eC := grid_chart_volume e hscale q ((U + {p}) ∩ (U + {q}))
  have eT := grid_chart_volume e hscale q (U ∩ (U + {p}) ∩ (U + {q}))
  rw [hsetA] at eA
  rw [hsetB] at eB
  rw [hsetC] at eC
  rw [hsetT] at eT
  let c := (volume S).toReal -
    ((volume (gridPair S gridRight)).toReal +
     (volume (gridPair S gridUp)).toReal +
     (volume (gridPair S gridDiag)).toReal)
  have ecost : cost = J * c := by
    unfold cost A B C c
    rw [eS, eA, eB, eC]
    ring
  have hne : T.Nonempty ↔ (gridTriple S).Nonempty := by
    change T.Nonempty ↔ (gridTriple (e ⁻¹' U)).Nonempty
    rw [← hsetT]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e.symm (x - q), ?_⟩
      change q + e (e.symm (x - q)) ∈ T
      rw [e.apply_symm_apply, show q + (x - q) = x by abel]
      exact hx
    · rintro ⟨x, hx⟩
      exact ⟨q + e x, hx⟩
  constructor
  · intro ht
    have hcap : (volume (gridTriple S)).toReal ≤
        (volume stdTriangle2D).toReal := by
      apply le_of_mul_le_mul_left _ hJ
      rw [← eT]
      exact planar_cap_det hc hv hs hr hp hq hD
    have hbound : (volume stdTriangle2D).toReal ≤ c :=
      grid_integrated_inside hS hSc hno (hne.mp ht) hcap
    rw [ecost]
    exact mul_le_mul_of_nonneg_left hbound hJ.le
  · intro ht hthird
    have hwidth : ∀ x ∈ S, ∀ y ∈ S,
        x 0 - y 0 ≤ 3 ∧ x 1 - y 1 ≤ 3 ∧
        x 0 + x 1 - (y 0 + y 1) ≤ 3 := by
      intro x hx y hy
      have hX : e x ∈ stdTriangle2D := hs hx
      have hY : e y ∈ stdTriangle2D := hs hy
      apply lattice_width_bound hr hthird hu hv' hw hX hY
      · rw [he₀, he₀, hp, hq]
        change r * (1 - v) * x 0 + r * w * x 1 -
          (r * (1 - v) * y 0 + r * w * y 1) =
          r * (1 - v) * (x 0 - y 0) + r * w * (x 1 - y 1)
        ring
      · rw [he₁, he₁, hp, hq]
        change -(r * u) * x 0 + r * (1 - w - u) * x 1 -
          (-(r * u) * y 0 + r * (1 - w - u) * y 1) =
          -(r * u) * (x 0 - y 0) + r * (1 - w - u) * (x 1 - y 1)
        ring
    have hbound : (volume S).toReal ≤ 4 * c :=
      grid_integrated_outside hS hSc hno hwidth (fun h => ht (hne.mpr h))
    rw [ecost, eS]
    nlinarith only [mul_le_mul_of_nonneg_left hbound hJ.le]

private theorem planar_difference_volume {U : Set Plane}
    (hc : IsCompact U) (hs : U ⊆ stdTriangle2D) :
    (volume (symmDiff U stdTriangle2D)).toReal + (volume U).toReal =
      (volume stdTriangle2D).toReal := by
  have he : symmDiff U stdTriangle2D = stdTriangle2D \ U := by
    ext x
    constructor
    · rintro (⟨hx, hn⟩ | h)
      · exact False.elim (hn (hs hx))
      · exact h
    · exact Or.inr
  have hd : Disjoint (stdTriangle2D \ U) U := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => hx.2 hy
  have hu : (stdTriangle2D \ U) ∪ U = stdTriangle2D := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hs h
    · intro h
      by_cases hx : x ∈ U
      · exact Or.inr hx
      · exact Or.inl ⟨h, hx⟩
  have hf : volume (stdTriangle2D \ U) ≠ ⊤ :=
    ne_top_of_le_ne_top triangle_compact.measure_lt_top.ne
      (measure_mono Set.sdiff_subset)
  have h := measure_union (μ := volume) hd hc.measurableSet
  rw [hu] at h
  rw [he, ← ENNReal.toReal_add hf hc.measure_lt_top.ne, ← h]

set_option maxHeartbeats 800000 in
private theorem planar_local_bounds {U R : Set Plane}
    (hc : IsCompact U) (hv : Convex ℝ U) (hs : U ⊆ stdTriangle2D)
    {r u v w L : ℝ} (hr : 1 ≤ r)
    (hL : L = 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v))
    (hsl : (r - 1) / r < L)
    (hu : L ≤ u ∧ u ≤ 1 - L) (hv' : L ≤ v ∧ v ≤ 1 - L)
    (hw : L ≤ w ∧ w ≤ 1 - L)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)])
    (hR : ∀ x, x ∈ R ↔ x ∈ stdTriangle2D ∧
      (U ∩ (U + {p}) ∩ (U + {q})).Nonempty) :
    let A := U ∩ (U + {p})
    let B := U ∩ (U + {q})
    let C := (U + {p}) ∩ (U + {q})
    let T := A ∩ (U + {q})
    let cost := (volume U).toReal -
      ((volume A).toReal + (volume B).toReal + (volume C).toReal)
    let J := r ^ 2 * det₀ u v w
    let s := r * (L - (r - 1) / r)
    (volume T).toReal ≤ s ^ 2 * (volume R).toReal ∧
    J * (volume R).toReal ≤ cost ∧
    (1 / 3 ≤ L →
      (volume (symmDiff U R)).toReal + 4 * (volume T).toReal +
        4 * (J * (volume R).toReal) ≤ (volume R).toReal + 4 * cost) := by
  intro A B C T cost J s
  have hrp : 0 < r := by linarith
  have hLp : 0 < L :=
    lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hr) hrp.le) hsl
  have hp₀ : 0 < p 0 := by
    rw [hp]
    change 0 < r * (1 - v)
    exact mul_pos hrp (by linarith [hv'.2])
  have hq₀ : 0 < q 0 := by
    rw [hq]
    change 0 < r * w
    exact mul_pos hrp (by linarith [hw.1])
  have hpq₁ : p 1 < q 1 := by
    rw [hp, hq]
    change -(r * u) < r * (1 - w - u)
    nlinarith only [mul_pos hrp (show 0 < 1 - w by linarith [hw.2])]
  have hp' : (0 : Plane) ≠ p := by
    intro h
    rw [← h] at hp₀
    exact lt_irrefl _ hp₀
  have hq' : (0 : Plane) ≠ q := by
    intro h
    rw [← h] at hq₀
    exact lt_irrefl _ hq₀
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpq₁
    exact lt_irrefl _ hpq₁
  have hn := triangle_no_upright hs hr hp hq
  obtain ⟨hfour, hcost⟩ := planar_basic_bounds hc hv hp' hq' hpq hn
  obtain ⟨hin, hout⟩ := planar_counting_bound hc hv hs hr hLp hu hv' hw hp hq hn
  change 4 * (volume T).toReal ≤ (volume U).toReal at hfour
  change 0 ≤ cost at hcost
  change T.Nonempty → J * (volume stdTriangle2D).toReal ≤ cost at hin
  change ¬ T.Nonempty → 1 / 3 ≤ L → (volume U).toReal ≤ 4 * cost at hout
  by_cases ht : T.Nonempty
  · have he : R = stdTriangle2D := by
      ext x
      exact (hR x).trans ⟨And.left, fun h => ⟨h, ht⟩⟩
    rw [he]
    refine ⟨planar_triangle_cap hs hr hL hsl hp hq, hin ht, ?_⟩
    intro _
    linarith only [planar_difference_volume hc hs, hfour, hin ht]
  · have he : R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => ht ((hR x).mp hx).2
    have hte : T = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
    have hd : symmDiff U R = U := by
      rw [he]
      ext x
      simp [symmDiff]
    rw [hd, he, hte, measure_empty, ENNReal.toReal_zero]
    refine ⟨by simp, by simpa using hcost, ?_⟩
    intro hthird
    linarith only [hout ht hthird]

private def planeSection {n : ℕ} (S : Set (PlaneSpace n)) (t : Fin n → ℝ) :
    Set Plane := (fun x => (x, t)) ⁻¹' S

private noncomputable def sectionArea {n : ℕ} (S : Set (PlaneSpace n))
    (t : Fin n → ℝ) : ℝ :=
  (volume (planeSection S t)).toReal

private theorem planeSection_shift {n : ℕ} (S : Set (PlaneSpace n))
    (t : Fin n → ℝ) (p : Plane) :
    planeSection (S + {(p, 0)}) t = planeSection S t + {p} := by
  ext x
  change (x, t) ∈ S + {(p, 0)} ↔ x ∈ planeSection S t + {p}
  rw [mem_single_shift, mem_single_shift]
  change (x - p, t - 0) ∈ S ↔ (x - p, t) ∈ S
  rw [sub_zero]

private theorem planeSection_inter {n : ℕ} (S A : Set (PlaneSpace n))
    (t : Fin n → ℝ) :
    planeSection (S ∩ A) t = planeSection S t ∩ planeSection A t := rfl

private theorem planeSection_diff {n : ℕ} (S A : Set (PlaneSpace n))
    (t : Fin n → ℝ) :
    planeSection (symmDiff S A) t = symmDiff (planeSection S t) (planeSection A t) :=
  rfl

private theorem planeSection_convex {n : ℕ} {S : Set (PlaneSpace n)}
    (hS : Convex ℝ S) (t : Fin n → ℝ) :
    Convex ℝ (planeSection S t) := by
  intro x hx y hy a b ha hb hab
  have h := hS (show (x, t) ∈ S from hx) (show (y, t) ∈ S from hy) ha hb hab
  change (a • x + b • y, a • t + b • t) ∈ S at h
  rw [← add_smul, hab, one_smul] at h
  exact h

private theorem planeSection_projection {n : ℕ} {S : Set (PlaneSpace n)}
    {t : Fin n → ℝ} :
    t ∈ Prod.snd '' S ↔ (planeSection S t).Nonempty := by
  constructor
  · rintro ⟨⟨x, y⟩, hx, hy⟩
    change y = t at hy
    subst y
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨(x, t), hx, rfl⟩

private theorem plane_fubini {n : ℕ} {S : Set (PlaneSpace n)}
    (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (sectionArea S) volume ∧
      (∫ t, sectionArea S t) = (volume S).toReal := by
  let f : PlaneSpace n → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hi : Integrable f
      ((volume : Measure Plane).prod (volume : Measure (Fin n → ℝ))) := by
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have heq : sectionArea S = (fun t => ∫ x : Plane, f (x, t)) := by
    funext t
    have ht : MeasurableSet (planeSection S t) :=
      hm.preimage (measurable_id.prodMk measurable_const)
    have hfun : (fun x : Plane => f (x, t)) =
        (planeSection S t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : (x, t) ∈ S <;> simp [f, planeSection, Set.indicator, hx]
    rw [hfun]
    exact (integral_indicator_one ht).symm
  rw [heq]
  constructor
  · first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  · rw [← integral_prod_symm f hi]
    exact integral_indicator_one hm

private theorem plane_fubini_compact {n : ℕ} {S : Set (PlaneSpace n)}
    (hc : IsCompact S) :
    Integrable (sectionArea S) volume ∧
      (∫ t, sectionArea S t) = (volume S).toReal :=
  plane_fubini hc.measurableSet hc.measure_lt_top.ne

set_option maxHeartbeats 1000000 in
private theorem integrate_plane_bounds {n : ℕ}
    {S A B C T P : Set (PlaneSpace n)}
    (hS : IsCompact S) (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) (hT : IsCompact T) (hP : IsCompact P)
    (J s L : ℝ)
    (hloc : ∀ t : Fin n → ℝ,
      let cost := sectionArea S t -
        (sectionArea A t + sectionArea B t + sectionArea C t)
      sectionArea T t ≤ s ^ 2 * sectionArea P t ∧
      J * sectionArea P t ≤ cost ∧
      (1 / 3 ≤ L →
        sectionArea (symmDiff S P) t + 4 * sectionArea T t +
          4 * (J * sectionArea P t) ≤ sectionArea P t + 4 * cost)) :
    let cost := (volume S).toReal -
      ((volume A).toReal + (volume B).toReal + (volume C).toReal)
    (volume T).toReal ≤ s ^ 2 * (volume P).toReal ∧
    J * (volume P).toReal ≤ cost ∧
    (1 / 3 ≤ L →
      (volume (symmDiff S P)).toReal + 4 * (volume T).toReal +
        4 * (J * (volume P).toReal) ≤ (volume P).toReal + 4 * cost) := by
  have hdm : MeasurableSet (symmDiff S P) := by
    exact (hS.measurableSet.diff hP.measurableSet).union
      (hP.measurableSet.diff hS.measurableSet)
  have hdf : volume (symmDiff S P) ≠ ⊤ := by
    have hsub : symmDiff S P ⊆ S ∪ P := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    exact ne_top_of_le_ne_top (hS.union hP).measure_lt_top.ne (measure_mono hsub)
  obtain ⟨iS, eS⟩ := plane_fubini_compact hS
  obtain ⟨iA, eA⟩ := plane_fubini_compact hA
  obtain ⟨iB, eB⟩ := plane_fubini_compact hB
  obtain ⟨iC, eC⟩ := plane_fubini_compact hC
  obtain ⟨iT, eT⟩ := plane_fubini_compact hT
  obtain ⟨iP, eP⟩ := plane_fubini_compact hP
  obtain ⟨iD, eD⟩ := plane_fubini hdm hdf
  let cost := fun t => sectionArea S t -
    (sectionArea A t + sectionArea B t + sectionArea C t)
  have iAB : Integrable (fun t => sectionArea A t + sectionArea B t) volume :=
    iA.add iB
  have iABC : Integrable (fun t =>
      sectionArea A t + sectionArea B t + sectionArea C t) volume :=
    iAB.add iC
  have iCost : Integrable cost volume := iS.sub iABC
  have eCost : (∫ t, cost t) = (volume S).toReal -
      ((volume A).toReal + (volume B).toReal + (volume C).toReal) := by
    unfold cost
    rw [integral_sub iS iABC, integral_add iAB iC, integral_add iA iB,
      eS, eA, eB, eC]
  have iJP := iP.const_mul J
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_mono iT (iP.const_mul (s ^ 2)) (fun t => (hloc t).1)
    rw [integral_const_mul, eT, eP] at h
    exact h
  · have h := integral_mono iJP iCost (fun t => (hloc t).2.1)
    rw [integral_const_mul, eP, eCost] at h
    exact h
  · intro hthird
    have i4T := iT.const_mul (4 : ℝ)
    have i4JP := iJP.const_mul (4 : ℝ)
    have i4C := iCost.const_mul (4 : ℝ)
    have iDT : Integrable (fun t =>
        sectionArea (symmDiff S P) t + 4 * sectionArea T t) volume :=
      iD.add i4T
    have h := integral_mono (iDT.add i4JP) (iP.add i4C)
      (fun t => (hloc t).2.2 hthird)
    simp only [Pi.add_apply] at h
    rw [integral_add iDT i4JP, integral_add iD i4T, integral_add iP i4C,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, eD, eT, eP, eCost] at h
    exact h

private theorem plane_base_interior {n : ℕ} {B : Set (Fin n → ℝ)}
    (hc : IsCompact B) (hv : Convex ℝ B)
    (hp : 0 < (volume (stdTriangle2D ×ˢ B)).toReal) :
    (interior B).Nonempty := by
  rcases Set.eq_empty_or_nonempty (interior B) with he | hne
  · have hfront : frontier B = B := by
      simp [frontier, hc.isClosed.closure_eq, he]
    have hz : volume (frontier B) = 0 := by
      first
      | exact hv.addHaar_frontier volume
      | exact hv.addHaar_frontier
    rw [hfront] at hz
    change 0 < (((volume : Measure Plane).prod
      (volume : Measure (Fin n → ℝ))) (stdTriangle2D ×ˢ B)).toReal at hp
    rw [Measure.prod_prod, hz, mul_zero, ENNReal.toReal_zero] at hp
    exact False.elim (lt_irrefl _ hp)
  · exact hne

set_option maxHeartbeats 1000000 in
private theorem plane_body_estimates {n : ℕ} {S : Set (PlaneSpace n)}
    (hS : IsConvexBody S) (hstrip : ∀ y ∈ S, y.1 ∈ stdTriangle2D)
    {r u v w L : ℝ} (hr : 1 ≤ r)
    (hL : L = 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v))
    (hsl : (r - 1) / r < L)
    (hu : L ≤ u ∧ u ≤ 1 - L) (hv : L ≤ v ∧ v ≤ 1 - L)
    (hw : L ≤ w ∧ w ≤ 1 - L)
    {p q : Plane} (hp : p = ![r * (1 - v), -(r * u)])
    (hq : q = ![r * w, r * (1 - w - u)])
    (ht : 0 < (volume (S ∩ (S + {(p, 0)}) ∩ (S + {(q, 0)}))).toReal) :
    let A := S ∩ (S + {(p, 0)})
    let B := S ∩ (S + {(q, 0)})
    let C := (S + {(p, 0)}) ∩ (S + {(q, 0)})
    let T := A ∩ (S + {(q, 0)})
    let cost := (volume S).toReal -
      ((volume A).toReal + (volume B).toReal + (volume C).toReal)
    let D := det₀ u v w
    ∃ (Z : Set (Fin n → ℝ)) (b m : ℝ),
      IsConvexBody Z ∧ 0 < b ∧ 0 ≤ m ∧
      D * (volume T).toReal ≤ b * (L - (r - 1) / r) ^ 2 ∧
      b + m ≤ cost ∧
      (1 / 3 ≤ L →
        D * ((volume (symmDiff S (stdTriangle2D ×ˢ Z))).toReal +
          4 * (volume T).toReal - 4 * m) ≤ b) := by
  intro A B C T cost D
  let Z := Prod.snd '' T
  let P := stdTriangle2D ×ˢ Z
  let J := r ^ 2 * D
  let s := r * (L - (r - 1) / r)
  have hSp : IsCompact (S + {(p, 0)}) := hS.isCompact.add isCompact_singleton
  have hSq : IsCompact (S + {(q, 0)}) := hS.isCompact.add isCompact_singleton
  have hA : IsCompact A := hS.isCompact.inter_right hSp.isClosed
  have hB : IsCompact B := hS.isCompact.inter_right hSq.isClosed
  have hC : IsCompact C := hSp.inter_right hSq.isClosed
  have hT : IsCompact T := hA.inter_right hSq.isClosed
  have hTc : Convex ℝ T :=
    (hS.convex.inter (convex_single_shift hS.convex (p, 0))).inter
      (convex_single_shift hS.convex (q, 0))
  have hZ : IsCompact Z := hT.image continuous_snd
  have hZc : Convex ℝ Z := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨_, hTc hx hy ha hb hab, rfl⟩
  have hP : IsCompact P := triangle_compact.prod hZ
  have hloc (t : Fin n → ℝ) :
      let c := sectionArea S t -
        (sectionArea A t + sectionArea B t + sectionArea C t)
      sectionArea T t ≤ s ^ 2 * sectionArea P t ∧
      J * sectionArea P t ≤ c ∧
      (1 / 3 ≤ L →
        sectionArea (symmDiff S P) t + 4 * sectionArea T t +
          4 * (J * sectionArea P t) ≤ sectionArea P t + 4 * c) := by
    have hs : planeSection S t ⊆ stdTriangle2D :=
      fun x hx => hstrip (x, t) hx
    have hc : IsCompact (planeSection S t) := by
      refine triangle_compact.of_isClosed_subset ?_ hs
      exact hS.isClosed.preimage
        (show Continuous (fun x : Plane => (x, t)) by fun_prop)
    have heA : planeSection A t =
        planeSection S t ∩ (planeSection S t + {p}) := by
      unfold A
      rw [planeSection_inter, planeSection_shift]
    have heB : planeSection B t =
        planeSection S t ∩ (planeSection S t + {q}) := by
      unfold B
      rw [planeSection_inter, planeSection_shift]
    have heC : planeSection C t =
        (planeSection S t + {p}) ∩ (planeSection S t + {q}) := by
      unfold C
      rw [planeSection_inter, planeSection_shift, planeSection_shift]
    have heT : planeSection T t =
        planeSection S t ∩ (planeSection S t + {p}) ∩
          (planeSection S t + {q}) := by
      unfold T
      rw [planeSection_inter, heA, planeSection_shift]
    have heP (x : Plane) : x ∈ planeSection P t ↔ x ∈ stdTriangle2D ∧
        (planeSection S t ∩ (planeSection S t + {p}) ∩
          (planeSection S t + {q})).Nonempty := by
      change (x ∈ stdTriangle2D ∧ t ∈ Prod.snd '' T) ↔ _
      rw [planeSection_projection, heT]
    dsimp only
    unfold sectionArea
    rw [heA, heB, heC, heT, planeSection_diff]
    exact planar_local_bounds hc (planeSection_convex hS.convex t)
      hs hr hL hsl hu hv hw hp hq heP
  obtain ⟨harea, hbudget, hmiss⟩ :=
    integrate_plane_bounds hS.isCompact hA hB hC hT hP J s L hloc
  change 0 < (volume T).toReal at ht
  change J * (volume P).toReal ≤ cost at hbudget
  have hPn : 0 ≤ (volume P).toReal := ENNReal.toReal_nonneg
  have hPp : 0 < (volume P).toReal := by
    rcases eq_or_lt_of_le hPn with h | h
    · rw [← h, mul_zero] at harea
      exact False.elim (ht.not_ge harea)
    · exact h
  have hrp : 0 < r := by linarith
  have hLp : 0 < L :=
    lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hr) hrp.le) hsl
  have hD : 0 < D := lt_of_lt_of_le
    (mul_pos hLp (by linarith [hu.1, hu.2])) (determinant_lower hu hv hw)
  have hJ : 0 < J := mul_pos (sq_pos_of_pos hrp) hD
  let b := J * (volume P).toReal
  let m := cost - b
  have hb : 0 < b := mul_pos hJ hPp
  have hm : 0 ≤ m := sub_nonneg.mpr hbudget
  refine ⟨Z, b, m, ⟨hZc, hZ, plane_base_interior hZ hZc hPp⟩,
    hb, hm, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left harea hD.le
    unfold s at h
    unfold b J
    nlinarith only [h]
  · unfold m
    linarith
  · intro hthird
    have h := hmiss hthird
    change (volume (symmDiff S P)).toReal + 4 * (volume T).toReal +
      4 * b ≤ (volume P).toReal + 4 * cost at h
    have h₁ : (volume (symmDiff S P)).toReal + 4 * (volume T).toReal -
        4 * m ≤ (volume P).toReal := by
      unfold m
      linarith
    have h₂ : D * (volume P).toReal ≤ b := by
      have hrsq : 1 ≤ r ^ 2 := by nlinarith
      unfold b J
      nlinarith only [mul_le_mul_of_nonneg_right hrsq (mul_nonneg hD.le hPn)]
    exact (mul_le_mul_of_nonneg_left h₁ hD.le).trans h₂

set_option maxHeartbeats 800000 in
private theorem plane_overlap_normalization {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ}
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] PlaneSpace (d - 2))
    (hadd : ∀ x y, Φ (x + y) = Φ.linear x + Φ y)
    {p q : Plane}
    (hp : Φ.linear (x₂ - x₁) = (p, 0))
    (hq : Φ.linear (x₃ - x₁) = (q, 0)) :
    let S := Φ '' K
    let A := S ∩ (S + {(p, 0)})
    let B := S ∩ (S + {(q, 0)})
    let C := (S + {(p, 0)}) ∩ (S + {(q, 0)})
    let T := A ∩ (S + {(q, 0)})
    let V := (volume S).toReal
    0 < V ∧
    (volume A).toReal = pairOverlap K x₁ x₂ * V ∧
    (volume B).toReal = pairOverlap K x₁ x₃ * V ∧
    (volume C).toReal = pairOverlap K x₂ x₃ * V ∧
    (volume T).toReal = tripleOverlap K x₁ x₂ x₃ * V := by
  intro S A B C T V
  haveI := product_volume_haar Plane (Fin (d - 2) → ℝ)
  obtain ⟨c, hc, hscale⟩ := affine_volume_scale Φ
  let F := fun M : Set (Fin d → ℝ) =>
    (fun y => Φ.linear x₁ + y) ⁻¹' (Φ '' M)
  have hF (M : Set (Fin d → ℝ)) (hM : IsCompact M) :
      (volume (F M)).toReal = (volume M).toReal / (volume K).toReal * V := by
    unfold F V S
    rw [measure_preimage_add, hscale M hM, hscale K hK.isCompact]
    have hpos := hK.volume_toReal_pos
    field_simp
    <;> ring
  have hmove (x z : Fin d → ℝ) :
      Φ (z + x) = Φ.linear x₁ + (Φ.linear (x - x₁) + Φ z) := by
    rw [add_comm z x, hadd, map_sub]
    abel
  have hshift (x : Fin d → ℝ) (a : PlaneSpace (d - 2))
      (hx : Φ.linear (x - x₁) = a) : F (K + {x}) = S + {a} := by
    ext y
    change Φ.linear x₁ + y ∈ Φ '' (K + {x}) ↔ y ∈ S + {a}
    rw [mem_single_shift]
    constructor
    · rintro ⟨_, ⟨z, hz, w, hw, rfl⟩, he⟩
      have hw' : w = x := hw
      subst w
      rw [hmove, hx] at he
      have he' : a + Φ z = y := add_left_cancel he
      refine ⟨z, hz, ?_⟩
      rw [← he']
      abel
    · rintro ⟨z, hz, he⟩
      refine ⟨z + x, ⟨z, hz, x, rfl, rfl⟩, ?_⟩
      rw [hmove, hx, he]
      abel
  have hinter (M N : Set (Fin d → ℝ)) : F (M ∩ N) = F M ∩ F N := by
    unfold F
    rw [Set.image_inter Φ.injective, Set.preimage_inter]
  have h₁ : F (K + {x₁}) = S := by
    rw [hshift x₁ 0 (by rw [sub_self, map_zero])]
    ext y
    rw [mem_single_shift, sub_zero]
  have h₂ := hshift x₂ (p, 0) hp
  have h₃ := hshift x₃ (q, 0) hq
  have hc₁ : IsCompact (K + {x₁}) := hK.isCompact.add isCompact_singleton
  have hc₂ : IsCompact (K + {x₂}) := hK.isCompact.add isCompact_singleton
  have hc₃ : IsCompact (K + {x₃}) := hK.isCompact.add isCompact_singleton
  have hc₁₂ := hc₁.inter_right hc₂.isClosed
  have e₁₂ := hF _ hc₁₂
  have e₁₃ := hF _ (hc₁.inter_right hc₃.isClosed)
  have e₂₃ := hF _ (hc₂.inter_right hc₃.isClosed)
  have e₁₂₃ := hF _ (hc₁₂.inter_right hc₃.isClosed)
  rw [hinter, h₁, h₂] at e₁₂
  rw [hinter, h₁, h₃] at e₁₃
  rw [hinter, h₂, h₃] at e₂₃
  rw [hinter, hinter, h₁, h₂, h₃] at e₁₂₃
  refine ⟨?_, e₁₂, e₁₃, e₂₃, e₁₂₃⟩
  unfold V S
  rw [hscale K hK.isCompact]
  exact mul_pos hc hK.volume_toReal_pos

private theorem planar_slice_estimates {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K))
    (ha : 0 < tripleOverlap K x₁ x₂ x₃)
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] Plane × (Fin (d - 2) → ℝ))
    (hS : IsConvexBody (Φ '' K))
    (hstrip : ∀ y ∈ Φ '' K, y.1 ∈ stdTriangle2D)
    (hadd : ∀ x y, Φ (x + y) = Φ.linear x + Φ y)
    {r u v w : ℝ} (hr : 1 ≤ r)
    (h₂ : Φ.linear (x₂ - x₁) = (![r * (1 - v), -(r * u)], 0))
    (h₃ : Φ.linear (x₃ - x₁) = (![r * w, r * (1 - w - u)], 0))
    (hL : (r - 1) / r <
      2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)) :
    ∃ (B : Set (Fin (d - 2) → ℝ)) (p m : ℝ),
      let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
      let D := det₀ u v w
      let V := (volume (Φ '' K)).toReal
      let a := tripleOverlap K x₁ x₂ x₃
      let W := pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃
      IsConvexBody B ∧ 0 < p ∧ 0 ≤ m ∧
      D * (a * V) ≤ p * (L - (r - 1) / r) ^ 2 ∧
      p + m ≤ (1 - W) * V ∧
      (1 / 3 ≤ L →
        D * ((volume (symmDiff (Φ '' K) (stdTriangle2D ×ˢ B))).toReal +
          4 * (a * V) - 4 * m) ≤ p) := by
  let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
  let p : Plane := ![r * (1 - v), -(r * u)]
  let q : Plane := ![r * w, r * (1 - w - u)]
  change (r - 1) / r < L at hL
  change Φ.linear (x₂ - x₁) = (p, 0) at h₂
  change Φ.linear (x₃ - x₁) = (q, 0) at h₃
  have h₁ := le_max_left (1 - v) w
  have h₂' := le_max_right (1 - v) w
  have h₃' := le_max_left u (1 - w)
  have h₄ := le_max_right u (1 - w)
  have h₅ := le_max_left (1 - u) v
  have h₆ := le_max_right (1 - u) v
  have hcols : (L ≤ u ∧ u ≤ 1 - L) ∧ (L ≤ v ∧ v ≤ 1 - L) ∧
      (L ≤ w ∧ w ≤ 1 - L) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      unfold L <;> linarith only [h₁, h₂', h₃', h₄, h₅, h₆]
  obtain ⟨hu, hv, hw⟩ := hcols
  obtain ⟨hV, e₁₂, e₁₃, e₂₃, eT⟩ :=
    plane_overlap_normalization hK Φ hadd h₂ h₃
  have ht : 0 < (volume ((Φ '' K) ∩ ((Φ '' K) + {(p, 0)}) ∩
      ((Φ '' K) + {(q, 0)}))).toReal := by
    rw [eT]
    exact mul_pos ha hV
  obtain ⟨B, b, m, hB, hb, hm, harea, hcost, hmiss⟩ :=
    plane_body_estimates hS hstrip hr (L := L) (u := u) (v := v) (w := w)
      rfl hL hu hv hw (p := p) (q := q) rfl rfl ht
  rw [eT] at harea hmiss
  rw [e₁₂, e₁₃, e₂₃] at hcost
  refine ⟨B, b, m, hB, hb, hm, harea, ?_, hmiss⟩
  nlinarith only [hcost]

private theorem stability_slice_data {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K))
    (ha : 0 < tripleOverlap K x₁ x₂ x₃) :
    ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] Plane × (Fin (d - 2) → ℝ))
      (B : Set (Fin (d - 2) → ℝ)) (v : Plane × (Fin (d - 2) → ℝ))
      (L δ r u₁ u₂ u₃ p m : ℝ) (b : Fin 3 → Fin 3 → ℝ),
      let D := det₀ u₁ u₂ u₃
      let V := (volume (Φ '' K)).toReal
      let a := tripleOverlap K x₁ x₂ x₃
      let W := pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃
      let xs : Fin 3 → (Fin d → ℝ) := ![x₁, x₂, x₃]
      IsConvexBody B ∧ 0 < V ∧ 0 < p ∧ 0 ≤ m ∧
      0 ≤ δ ∧ δ < L ∧ 1 ≤ r ∧ δ * r = r - 1 ∧
      (L ≤ u₁ ∧ u₁ ≤ 1 - L) ∧ (L ≤ u₂ ∧ u₂ ≤ 1 - L) ∧
      (L ≤ u₃ ∧ u₃ ≤ 1 - L) ∧
      D * (a * V) ≤ p * (L - δ) ^ 2 ∧
      p + m ≤ (1 - W) * V ∧
      (1 / 3 ≤ L →
        D * ((volume (symmDiff (Φ '' K) (stdTriangle2D ×ˢ B))).toReal +
          4 * (a * V) - 4 * m) ≤ p) ∧
      (∀ j : Fin 3, (Φ (xs j) + v).2 = (Φ (xs 0) + v).2 ∧
        ∀ k : Fin 3,
          baryCoords (Φ (xs j) + v).1 k = r * b j k + (1 - r) / 3 ∧
          (j = k → b j k = 0) ∧ (j ≠ k → L ≤ b j k ∧ b j k ≤ 1 - L)) := by
  obtain ⟨F, z, r, u, v, w, hframe⟩ := triangle_frame hK hNoTrans ha
  dsimp only at hframe
  obtain ⟨hKz, hr, hsl, hu, hv, hw, h₂, h₃⟩ := hframe
  let L := 2 - (max (1 - v) w + max u (1 - w) + max (1 - u) v)
  let δ := (r - 1) / r
  have hrp : 0 < r := by linarith
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hr) hrp.le
  have hδr : δ * r = r - 1 := div_mul_cancel₀ _ hrp.ne'
  change δ < L at hsl
  change L ≤ u ∧ u ≤ 1 - L at hu
  change L ≤ v ∧ v ≤ 1 - L at hv
  change L ≤ w ∧ w ≤ 1 - L at hw
  have hLp : 0 < L := lt_of_le_of_lt hδ hsl
  have hD : 0 < det₀ u v w :=
    lt_of_lt_of_le (mul_pos hLp (by linarith [hu.1, hu.2]))
      (determinant_lower hu hv hw)
  have hdet : F (x₂ - x₁) 0 * F (x₃ - x₁) 1 -
      F (x₃ - x₁) 0 * F (x₂ - x₁) 1 ≠ 0 := by
    rw [h₂, h₃]
    change r * (1 - v) * (r * (1 - w - u)) - r * w * (-(r * u)) ≠ 0
    have he : r * (1 - v) * (r * (1 - w - u)) - r * w * (-(r * u)) =
        r ^ 2 * det₀ u v w := by
      unfold det₀
      ring
    rw [he]
    exact (mul_pos (sq_pos_of_pos hrp) hD).ne'
  obtain ⟨Φ, hp, hq, hS, hstrip, hadd⟩ :=
    plane_chart hK F z hKz (x₂ - x₁) (x₃ - x₁) hdet
  rw [h₂] at hp
  rw [h₃] at hq
  obtain ⟨B, p, m, hest⟩ :=
    planar_slice_estimates hd hK h12 h13 h23 hNoTrans ha Φ hS hstrip hadd
      (r := r) (u := u) (v := v) (w := w) hr hp hq hsl
  dsimp only at hest
  obtain ⟨hB, hpp, hm, harea, hbudget, hmiss⟩ := hest
  haveI := product_volume_haar Plane (Fin (d - 2) → ℝ)
  obtain ⟨c, hc, hscale⟩ := affine_volume_scale Φ
  have hV : 0 < (volume (Φ '' K)).toReal := by
    rw [hscale K hK.isCompact]
    exact mul_pos hc hK.volume_toReal_pos
  let b : Fin 3 → Fin 3 → ℝ :=
    ![![0, u, 1 - u], ![1 - v, 0, v], ![w, 1 - w, 0]]
  let xs : Fin 3 → (Fin d → ℝ) := ![x₁, x₂, x₃]
  let target : Fin 3 → Plane × (Fin (d - 2) → ℝ) :=
    fun j => (![r * b j 0 + (1 - r) / 3, r * b j 1 + (1 - r) / 3], 0)
  let shift := target 0 - Φ x₁
  have hmove (x : Fin d → ℝ) :
      Φ x + shift = Φ.linear (x - x₁) + target 0 := by
    have he := hadd (x - x₁) x₁
    rw [sub_add_cancel] at he
    unfold shift
    rw [he]
    abel
  have hcent (j : Fin 3) : Φ (xs j) + shift = target j := by
    fin_cases j
    · change Φ x₁ + (target 0 - Φ x₁) = target 0
      abel
    · change Φ x₂ + shift = target 1
      rw [hmove, hp]
      apply Prod.ext
      · funext i
        fin_cases i <;> simp [target, b] <;> ring
      · exact zero_add _
    · change Φ x₃ + shift = target 2
      rw [hmove, hq]
      apply Prod.ext
      · funext i
        fin_cases i <;> simp [target, b] <;> ring
      · exact zero_add _
  have hcoords (j k : Fin 3) :
      baryCoords (target j).1 k = r * b j k + (1 - r) / 3 := by
    fin_cases j <;> fin_cases k <;> simp [target, b, baryCoords] <;> ring
  have hbounds (j k : Fin 3) :
      (j = k → b j k = 0) ∧ (j ≠ k → L ≤ b j k ∧ b j k ≤ 1 - L) := by
    fin_cases j <;> fin_cases k <;> norm_num [b] <;>
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]
  refine ⟨Φ, B, shift, L, δ, r, u, v, w, p, m, b, hB, hV, hpp, hm,
    hδ, hsl, hr, hδr, hu, hv, hw, harea, hbudget, hmiss, ?_⟩
  intro j
  change (Φ (xs j) + shift).2 = (Φ (xs 0) + shift).2 ∧
    ∀ k : Fin 3, baryCoords (Φ (xs j) + shift).1 k = r * b j k + (1 - r) / 3 ∧
      (j = k → b j k = 0) ∧ (j ≠ k → L ≤ b j k ∧ b j k ≤ 1 - L)
  rw [hcent j, hcent 0]
  exact ⟨rfl, fun k => ⟨hcoords j k, hbounds j k⟩⟩

/-- Quantitative stability, exported as Theorem 2.3 in version 1 of the paper. -/
theorem theorem_2_1_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K))
    {ε : ℝ} (ha : 0 < tripleOverlap K x₁ x₂ x₃) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hSlack : 1 - (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃) ≤
      (1 + ε) * tripleOverlap K x₁ x₂ x₃) :
    ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) × (Fin (d - 2) → ℝ))
      (B : Set (Fin (d - 2) → ℝ)) (v : (Fin 2 → ℝ) × (Fin (d - 2) → ℝ)),
      IsConvexBody B ∧
      (volume (symmDiff (Φ '' K) (stdTriangle2D ×ˢ B))).toReal / (volume (Φ '' K)).toReal ≤
        (4 * ε + ε ^ 2) * tripleOverlap K x₁ x₂ x₃ ∧
      (4 * ε + ε ^ 2) * tripleOverlap K x₁ x₂ x₃ ≤ ε + ε ^ 2 / 4 ∧
      let xs : Fin 3 → (Fin d → ℝ) := ![x₁, x₂, x₃]
      ∀ j : Fin 3, (Φ (xs j) + v).2 = (Φ (xs 0) + v).2 ∧
        ∀ k : Fin 3, |baryCoords (Φ (xs j) + v).1 k - triangleEdgeMidpoint j k| ≤ ε / 2 := by
  obtain ⟨Φ, B, v, L, δ, r, u₁, u₂, u₃, p, m, b, hdata⟩ :=
    stability_slice_data hd hK h12 h13 h23 hNoTrans ha
  dsimp only at hdata
  obtain ⟨hB, hV, hp, hm, hδ, hδL, hr, hrδ, hu₁, hu₂, hu₃,
    harea, hbudget, hmiss, hc⟩ := hdata
  let D := det₀ u₁ u₂ u₃
  let V := (volume (Φ '' K)).toReal
  let a := tripleOverlap K x₁ x₂ x₃
  have hL : L ≤ 1 / 2 := by linarith [hu₁.1, hu₁.2]
  have hdet : L * (1 - L) ≤ D := determinant_lower hu₁ hu₂ hu₃
  have hD : 0 < D :=
    lt_of_lt_of_le (mul_pos (by linarith : 0 < L) (by linarith : 0 < 1 - L)) hdet
  have hbudget' : p + m ≤ (1 + ε) * (a * V) := by
    calc
      p + m ≤ _ := hbudget
      _ ≤ ((1 + ε) * tripleOverlap K x₁ x₂ x₃) * V :=
        mul_le_mul_of_nonneg_right hSlack hV.le
      _ = (1 + ε) * (a * V) := by rw [mul_assoc]
  have hsl : D ≤ (1 + ε) * (L - δ) ^ 2 := by
    have h₁ : p ≤ (1 + ε) * (a * V) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hD.le
    have h₃ := mul_le_mul_of_nonneg_left harea (show 0 ≤ 1 + ε by linarith)
    apply le_of_mul_le_mul_right _ hp
    change D * p ≤ (1 + ε) * (L - δ) ^ 2 * p
    change D * (a * V) ≤ p * (L - δ) ^ 2 at harea
    have h₄ := mul_le_mul_of_nonneg_left harea (show 0 ≤ 1 + ε by linarith)
    nlinarith only [h₂, h₄]
  obtain ⟨hthird, hhalf, hdet', _, hr', hr''⟩ :=
    stability_parameters hε0 hε1 hδ hδL hL hdet hsl hr hrδ
  refine ⟨Φ, B, v, hB, ?_, ?_, ?_⟩
  · exact volume_scalar_bound hε0 hD hp hm hV hdet' hbudget' (hmiss hthird)
  · exact final_scalar_bound (four_triple_le_one hd hK h12 h13 h23 hNoTrans) hε0
  · dsimp only
    intro j
    refine ⟨(hc j).1, ?_⟩
    intro k
    rw [((hc j).2 k).1]
    exact center_scalar_bound hε0 hhalf hr hr' hr'' ((hc j).2 k).2

private theorem interior_step {S : Set Plane} {p : Plane}
    (hp : p ∈ interior S) (v : Plane) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ S := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have ho : IsOpen ((fun t : ℝ => p + t • v) ⁻¹' interior S) :=
    isOpen_interior.preimage hc
  have hz : (0 : ℝ) ∈ (fun t : ℝ => p + t • v) ⁻¹' interior S := by
    simpa using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨r / 2, by linarith, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

private def wedge (a b s e : ℝ) : Set Plane :=
  {p | (a ≤ p 0 ∧ b ≤ p 1 ∧ p 0 + p 1 ≤ a + b + s) ∧ p 0 ≤ a + s - e}

private theorem wedge_body (a b s e : ℝ) (he : 0 ≤ e) (hs : e < s) :
    IsConvexBody (wedge a b s e) := by
  have hclosed : IsClosed (wedge a b s e) := by
    unfold wedge
    exact ((isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
          continuous_const))).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have hbox : IsCompact (Set.Icc (![a, b] : Plane) ![a + s, b + s]) := isCompact_Icc
  refine ⟨?_, hbox.of_isClosed_subset hclosed ?_, ?_⟩
  · intro x hx y hy u v hu hv huv
    obtain ⟨⟨hx₀, hx₁, hx₂⟩, hx₃⟩ := hx
    obtain ⟨⟨hy₀, hy₁, hy₂⟩, hy₃⟩ := hy
    change (a ≤ u * x 0 + v * y 0 ∧ b ≤ u * x 1 + v * y 1 ∧
      u * x 0 + v * y 0 + (u * x 1 + v * y 1) ≤ a + b + s) ∧
      u * x 0 + v * y 0 ≤ a + s - e
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hx₀ hu,
        mul_le_mul_of_nonneg_left hy₀ hv, congrArg (fun z : ℝ => z * a) huv]
    · nlinarith only [mul_le_mul_of_nonneg_left hx₁ hu,
        mul_le_mul_of_nonneg_left hy₁ hv, congrArg (fun z : ℝ => z * b) huv]
    · nlinarith only [mul_le_mul_of_nonneg_left hx₂ hu,
        mul_le_mul_of_nonneg_left hy₂ hv,
        congrArg (fun z : ℝ => z * (a + b + s)) huv]
    · nlinarith only [mul_le_mul_of_nonneg_left hx₃ hu,
        mul_le_mul_of_nonneg_left hy₃ hv,
        congrArg (fun z : ℝ => z * (a + s - e)) huv]
  · intro p hp
    obtain ⟨⟨hp₀, hp₁, hp₂⟩, hp₃⟩ := hp
    constructor
    · intro i
      fin_cases i
      · exact hp₀
      · exact hp₁
    · intro i
      fin_cases i
      · change p 0 ≤ a + s
        linarith
      · change p 1 ≤ b + s
        linarith
  · let U : Set Plane :=
      {p | (a < p 0 ∧ b < p 1 ∧ p 0 + p 1 < a + b + s) ∧ p 0 < a + s - e}
    have ho : IsOpen U := by
      unfold U
      exact ((isOpen_lt continuous_const (continuous_apply 0)).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt ((continuous_apply 0).add (continuous_apply 1))
            continuous_const))).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    have hsub : U ⊆ wedge a b s e := by
      rintro p ⟨⟨h₀, h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₀.le, h₁.le, h₂.le⟩, h₃.le⟩
    refine ⟨![a + (s - e) / 3, b + (s - e) / 3], interior_maximal hsub ho ?_⟩
    change (a < a + (s - e) / 3 ∧ b < b + (s - e) / 3 ∧
      a + (s - e) / 3 + (b + (s - e) / 3) < a + b + s) ∧
      a + (s - e) / 3 < a + s - e
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> linarith

private theorem truncated_eq_wedge (η : ℝ) :
    truncatedTriangle2D η = wedge 0 0 1 η := by
  ext p
  simp [truncatedTriangle2D, stdTriangle2D, wedge]

private theorem truncated_body {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    IsConvexBody (truncatedTriangle2D η) := by
  rw [truncated_eq_wedge]
  exact wedge_body 0 0 1 η hη0.le (by linarith)

private theorem std_body : IsConvexBody stdTriangle2D := by
  have heq : stdTriangle2D = wedge 0 0 1 0 := by
    ext p
    simp only [stdTriangle2D, wedge, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      exact ⟨⟨h₀, h₁, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h₀, h₁, h₂⟩, _⟩
      exact ⟨h₀, h₁, by linarith⟩
  rw [heq]
  exact wedge_body 0 0 1 0 le_rfl (by norm_num)

private theorem truncated_interior {η : ℝ} {p : Plane}
    (hp : p ∈ interior (truncatedTriangle2D η)) :
    0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 := by
  obtain ⟨s, hs, hs'⟩ := interior_step hp ![-1, 0]
  obtain ⟨t, ht, ht'⟩ := interior_step hp ![0, -1]
  obtain ⟨u, hu, hu'⟩ := interior_step hp ![1, 0]
  have h₀ := hs'.1.1
  have h₁ := ht'.1.2.1
  have h₂ := hu'.1.2.2
  change 0 ≤ p 0 + s * (-1) at h₀
  change 0 ≤ p 1 + t * (-1) at h₁
  change p 0 + u * 1 + (p 1 + u * 0) ≤ 1 at h₂
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem truncated_no_translate (η : ℝ) :
    ∀ t : Plane,
      ¬ (triangleEdgeMidpoint2D 0 + t ∈ interior (truncatedTriangle2D η) ∧
         triangleEdgeMidpoint2D 1 + t ∈ interior (truncatedTriangle2D η) ∧
         triangleEdgeMidpoint2D 2 + t ∈ interior (truncatedTriangle2D η)) := by
  rintro t ⟨h₀, h₁, h₂⟩
  have h₀' := (truncated_interior h₀).1
  have h₁' := (truncated_interior h₁).2.1
  have h₂' := (truncated_interior h₂).2.2
  change 0 < 0 + t 0 at h₀'
  change 0 < 0 + t 1 at h₁'
  change 1 / 2 + t 0 + (1 / 2 + t 1) < 1 at h₂'
  linarith

private def planarCopy (z : Plane) (r : ℝ) (A : Set Plane) : Set Plane :=
  (fun p => -z + p) ⁻¹' (r • A)

private theorem volume_shift_preimage {d : ℕ} (z : Fin d → ℝ)
    (A : Set (Fin d → ℝ)) :
    volume ((fun p => z + p) ⁻¹' A) = volume A := by
  first
  | exact measure_preimage_add volume z A
  | exact (measurePreserving_add_left volume z).measure_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding A
  | have hmap : Measure.map (fun p => z + p) volume = volume :=
      (measurePreserving_add_left volume z).map_eq
    calc
      _ = (Measure.map (fun p => z + p) volume) A :=
        ((MeasurableEquiv.addLeft z).measurableEmbedding.map_apply volume A).symm
      _ = _ := by rw [hmap]

private theorem planarCopy_volume (z : Plane) {r : ℝ} (hr : 0 < r) (A : Set Plane) :
    (volume (planarCopy z r A)).toReal = r ^ 2 * (volume A).toReal := by
  unfold planarCopy
  rw [volume_shift_preimage, Measure.addHaar_smul, ENNReal.toReal_mul]
  simp [Module.finrank_pi, abs_of_pos hr, ENNReal.toReal_ofReal, hr.le,
    abs_of_nonneg (sq_nonneg r)]

private theorem full_wedge_copy (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    wedge a b s 0 = planarCopy ![a, b] s stdTriangle2D := by
  ext p
  change ((a ≤ p 0 ∧ b ≤ p 1 ∧ p 0 + p 1 ≤ a + b + s) ∧ p 0 ≤ a + s - 0) ↔
    ∃ q ∈ stdTriangle2D, s • q = -![a, b] + p
  constructor
  · rintro ⟨⟨h₀, h₁, h₂⟩, _⟩
    refine ⟨![(p 0 - a) / s, (p 1 - b) / s], ?_, ?_⟩
    · change 0 ≤ (p 0 - a) / s ∧ 0 ≤ (p 1 - b) / s ∧
        (p 0 - a) / s + (p 1 - b) / s ≤ 1
      refine ⟨div_nonneg (sub_nonneg.mpr h₀) hs.le,
        div_nonneg (sub_nonneg.mpr h₁) hs.le, ?_⟩
      rw [← add_div, div_le_iff₀ hs]
      linarith
    · funext i
      fin_cases i
      · change s * ((p 0 - a) / s) = -a + p 0
        field_simp
        <;> ring
      · change s * ((p 1 - b) / s) = -b + p 1
        field_simp
        <;> ring
  · rintro ⟨q, ⟨h₀, h₁, h₂⟩, hq⟩
    have hq₀ := congrFun hq 0
    have hq₁ := congrFun hq 1
    change s * q 0 = -a + p 0 at hq₀
    change s * q 1 = -b + p 1 at hq₁
    have h₃ := mul_nonneg hs.le h₀
    have h₄ := mul_nonneg hs.le h₁
    have h₅ := mul_le_mul_of_nonneg_left h₂ hs.le
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith

private theorem full_wedge_volume (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    (volume (wedge a b s 0)).toReal = s ^ 2 * (volume stdTriangle2D).toReal := by
  rw [full_wedge_copy a b hs, planarCopy_volume _ hs]

private theorem wedge_volume (a b : ℝ) {s e : ℝ} (he : 0 ≤ e) (hs : e < s) :
    (volume (wedge a b s e)).toReal =
      (s ^ 2 - e ^ 2) * (volume stdTriangle2D).toReal := by
  have hs' : 0 < s := lt_of_le_of_lt he hs
  rcases eq_or_lt_of_le he with heq | he'
  · subst e
    simpa using full_wedge_volume a b hs'
  let A := wedge a b s e
  let C := wedge (a + s - e) b e 0
  let F := wedge a b s 0
  have hA : IsConvexBody A := wedge_body a b s e he hs
  have hC : IsConvexBody C := wedge_body (a + s - e) b e 0 le_rfl he'
  have hAF : A ⊆ F := by
    rintro p ⟨⟨h₀, h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₀, h₁, h₂⟩, by linarith⟩
  have hCF : C ⊆ F := by
    rintro p ⟨⟨h₀, h₁, h₂⟩, h₃⟩
    exact ⟨⟨by linarith, h₁, by linarith⟩, by linarith⟩
  have hcover : F ⊆ A ∪ C := by
    rintro p ⟨⟨h₀, h₁, h₂⟩, h₃⟩
    rcases le_total (p 0) (a + s - e) with h | h
    · exact Or.inl ⟨⟨h₀, h₁, h₂⟩, h⟩
    · exact Or.inr ⟨⟨h, h₁, by linarith⟩, by linarith⟩
  have hd : Disjoint A (interior C) := by
    rw [Set.disjoint_left]
    intro p hp hpi
    obtain ⟨t, ht, ht'⟩ := interior_step hpi ![-1, 0]
    have h₀ := ht'.1.1
    change a + s - e ≤ p 0 + t * (-1) at h₀
    have h₁ : p 0 ≤ a + s - e := hp.2
    linarith
  have hlow : volume F ≤ volume A + volume C :=
    (measure_mono hcover).trans (measure_union_le A C)
  have hupp : volume A + volume C ≤ volume F := by
    have hsub : A ∪ interior C ⊆ F :=
      Set.union_subset hAF (Set.Subset.trans interior_subset hCF)
    have h := measure_mono (μ := volume) hsub
    rw [measure_union hd isOpen_interior.measurableSet, hC.volume_interior_eq] at h
    exact h
  have hv := congrArg ENNReal.toReal (le_antisymm hlow hupp)
  rw [ENNReal.toReal_add hA.volume_lt_top.ne hC.volume_lt_top.ne] at hv
  change (volume (wedge a b s 0)).toReal =
    (volume (wedge a b s e)).toReal +
      (volume (wedge (a + s - e) b e 0)).toReal at hv
  rw [full_wedge_volume a b hs', full_wedge_volume (a + s - e) b he'] at hv
  nlinarith only [hv]

private theorem mem_translate_plane {A : Set Plane} {p x : Plane} :
    p ∈ A + {x} ↔ p - x ∈ A := by
  constructor
  · rintro ⟨q, hq, z, hz, rfl⟩
    have hz' : z = x := hz
    subst z
    simpa using hq
  · intro h
    exact ⟨p - x, h, x, rfl, sub_add_cancel p x⟩

private theorem cut_translate_mem (η : ℝ) (p x : Plane) :
    p ∈ truncatedTriangle2D η + {x} ↔
      (0 ≤ p 0 - x 0 ∧ 0 ≤ p 1 - x 1 ∧
        p 0 - x 0 + (p 1 - x 1) ≤ 1) ∧ p 0 - x 0 ≤ 1 - η := by
  rw [mem_translate_plane]
  rfl

private theorem cut_intersections {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    let K := truncatedTriangle2D η
    let A := K + {triangleEdgeMidpoint2D 0}
    let B := K + {triangleEdgeMidpoint2D 1}
    let C := K + {triangleEdgeMidpoint2D 2}
    A ∩ B = wedge (1 / 2) (1 / 2) (1 / 2) η ∧
    A ∩ C = wedge (1 / 2) (1 / 2) (1 / 2) η ∧
    B ∩ C = wedge (1 / 2) (1 / 2) (1 / 2) 0 ∧
    A ∩ B ∩ C = wedge (1 / 2) (1 / 2) (1 / 2) η := by
  dsimp only
  have m₀₀ : triangleEdgeMidpoint2D 0 0 = 0 := rfl
  have m₀₁ : triangleEdgeMidpoint2D 0 1 = 1 / 2 := rfl
  have m₁₀ : triangleEdgeMidpoint2D 1 0 = 1 / 2 := rfl
  have m₁₁ : triangleEdgeMidpoint2D 1 1 = 0 := rfl
  have m₂₀ : triangleEdgeMidpoint2D 2 0 = 1 / 2 := rfl
  have m₂₁ : triangleEdgeMidpoint2D 2 1 = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext p
    simp only [Set.mem_inter_iff, cut_translate_mem, m₀₀, m₀₁, m₁₀, m₁₁, m₂₀, m₂₁,
      wedge, Set.mem_setOf_eq]
    constructor <;> intro h <;> and_intros <;> linarith

private theorem cut_overlap_formulas {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    let K := truncatedTriangle2D η
    let m₀ := triangleEdgeMidpoint2D 0
    let m₁ := triangleEdgeMidpoint2D 1
    let m₂ := triangleEdgeMidpoint2D 2
    let c := (1 / 4 - η ^ 2) / (1 - η ^ 2)
    pairOverlap K m₀ m₁ = c ∧ pairOverlap K m₀ m₂ = c ∧
    pairOverlap K m₁ m₂ = (1 / 4) / (1 - η ^ 2) ∧
    tripleOverlap K m₀ m₁ m₂ = c := by
  dsimp only
  obtain ⟨h₀₁, h₀₂, h₁₂, h₀₁₂⟩ := cut_intersections hη0 hη1
  have hηsq : η ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg hη0.le (sub_nonneg.mpr hη1)]
  have hd : 0 < 1 - η ^ 2 := by linarith
  have hA : 0 < (volume stdTriangle2D).toReal := std_body.volume_toReal_pos
  have hKvol : (volume (truncatedTriangle2D η)).toReal =
      (1 - η ^ 2) * (volume stdTriangle2D).toReal := by
    rw [truncated_eq_wedge, wedge_volume 0 0 hη0.le (by linarith : η < 1)]
    norm_num
  have hsmall : (volume (wedge (1 / 2) (1 / 2) (1 / 2) η)).toReal =
      (1 / 4 - η ^ 2) * (volume stdTriangle2D).toReal := by
    rw [wedge_volume _ _ hη0.le (by linarith : η < 1 / 2)]
    ring
  have hfull : (volume (wedge (1 / 2) (1 / 2) (1 / 2) 0)).toReal =
      (1 / 4) * (volume stdTriangle2D).toReal := by
    rw [full_wedge_volume _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  unfold pairOverlap tripleOverlap
  rw [h₀₁₂, h₀₁, h₀₂, h₁₂, hKvol, hsmall, hfull]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

private theorem sharpness_arithmetic {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    let c := (1 / 4 - η ^ 2) / (1 - η ^ 2)
    let f := (1 / 4) / (1 - η ^ 2)
    let ε := (1 - (c + c + f) - c) / c
    0 < c ∧ ε = 2 * η ^ 2 / (1 / 4 - η ^ 2) ∧ 3 * ε / 12800 ≤ η ^ 2 / 400 := by
  have hηsq : η ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg hη0.le (sub_nonneg.mpr hη1)]
  have hd : 0 < 1 - η ^ 2 := by linarith
  have hn : 0 < 1 / 4 - η ^ 2 := by linarith
  have hε :
      (1 - ((1 / 4 - η ^ 2) / (1 - η ^ 2) +
        (1 / 4 - η ^ 2) / (1 - η ^ 2) + (1 / 4) / (1 - η ^ 2)) -
        (1 / 4 - η ^ 2) / (1 - η ^ 2)) / ((1 / 4 - η ^ 2) / (1 - η ^ 2)) =
      2 * η ^ 2 / (1 / 4 - η ^ 2) := by
    field_simp
    <;> ring
  dsimp only
  refine ⟨div_pos hn hd, hε, ?_⟩
  rw [hε]
  have hbound : 2 * η ^ 2 / (1 / 4 - η ^ 2) ≤ 32 * η ^ 2 / 3 := by
    apply (div_le_iff₀ hn).mpr
    have h := mul_le_mul_of_nonneg_left
      (show 3 / 16 ≤ 1 / 4 - η ^ 2 by linarith) (sq_nonneg η)
    nlinarith only [h]
  linarith

private noncomputable def blend (g : ℝ) (p q : Plane) : Plane :=
  (1 - g) • p + g • q

private theorem shrink_hit {A B : Set Plane} {g : ℝ}
    (hA : Convex ℝ A) (hg : 0 < g) (hg' : g ≤ 1)
    (hfin : volume (symmDiff A B) ≠ ⊤)
    (hsmall : (volume (symmDiff A B)).toReal < g ^ 2 * (volume A).toReal)
    {p : Plane} (hp : p ∈ A) :
    ∃ q ∈ A, blend g p q ∈ B := by
  by_contra h
  have hsub : planarCopy ((1 - g) • p) g A ⊆ symmDiff A B := by
    intro z hz
    change ∃ q ∈ A, g • q = -((1 - g) • p) + z at hz
    obtain ⟨q, hq, heq⟩ := hz
    have hblend : blend g p q = z := by
      unfold blend
      rw [heq]
      abel
    rw [← hblend]
    have hm : blend g p q ∈ A :=
      hA hp hq (sub_nonneg.mpr hg') hg.le (by ring)
    exact Or.inl ⟨hm, fun hb => h ⟨q, hq, hb⟩⟩
  have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [planarCopy_volume _ hg] at hle
  exact (not_lt_of_ge hle) hsmall

private def respects_blend (f : Plane → ℝ) : Prop :=
  ∀ (g : ℝ) (p q : Plane), f (blend g p q) = (1 - g) * f p + g * f q

private theorem blend_coord (i : Fin 2) :
    respects_blend (fun p => p i) := by
  intro g p q
  rfl

private theorem blend_third :
    respects_blend (fun p => 1 - p 0 - p 1) := by
  intro g p q
  change 1 - ((1 - g) * p 0 + g * q 0) - ((1 - g) * p 1 + g * q 1) =
    (1 - g) * (1 - p 0 - p 1) + g * (1 - q 0 - q 1)
  ring

private theorem blend_sub {f h : Plane → ℝ} (hf : respects_blend f)
    (hh : respects_blend h) : respects_blend (fun p => f p - h p) := by
  intro g p q
  change f (blend g p q) - h (blend g p q) =
    (1 - g) * (f p - h p) + g * (f q - h q)
  rw [hf g p q, hh g p q]
  ring

private theorem vertex_above {v₀ v₁ v₂ : Plane} {f : Plane → ℝ} {c : ℝ}
    (hf : respects_blend f)
    {p : Plane} (hp : p ∈ convexHull ℝ ({v₀, v₁, v₂} : Set Plane))
    (hpc : c < f p) :
    ∃ v ∈ ({v₀, v₁, v₂} : Set Plane), c < f v := by
  by_contra h
  have hsub : ({v₀, v₁, v₂} : Set Plane) ⊆ {q | f q ≤ c} := by
    intro q hq
    exact le_of_not_gt (fun ht => h ⟨q, hq, ht⟩)
  have hc : Convex ℝ {q | f q ≤ c} := by
    intro x hx y hy a b ha hb hab
    change f x ≤ c at hx
    change f y ≤ c at hy
    change f (a • x + b • y) ≤ c
    have heq : a • x + b • y = blend b x y := by
      unfold blend
      rw [show 1 - b = a by linarith]
    rw [heq, hf]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - b by linarith),
      mul_le_mul_of_nonneg_left hy hb]
  exact (not_lt_of_ge (show f p ≤ c from convexHull_min hsub hc hp)) hpc

private theorem protrusion_bound {A T : Set Plane} {g u : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1 / 4) (hu : u ≤ 1)
    (hT : IsCompact T) (hne : T.Nonempty)
    (hhit : ∀ p ∈ T, ∃ q ∈ T, blend g p q ∈ A)
    {f : Plane → ℝ} (hc : Continuous f) (hf : respects_blend f)
    (hA : ∀ p ∈ A, 0 ≤ f p ∧ f p ≤ u) :
    ∀ p ∈ T, -(2 * g) ≤ f p ∧ f p ≤ u + 2 * g := by
  obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn hne hc.continuousOn
  obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn hne hc.continuousOn
  obtain ⟨q, hq, hqx⟩ := hhit x hx
  obtain ⟨z, hz, hzy⟩ := hhit y hy
  have h₁ := (hA _ hqx).1
  have h₂ := (hA _ hzy).2
  rw [hf] at h₁ h₂
  have h₃ : f q ≤ f y := hmax hq
  have h₄ : f x ≤ f z := hmin hz
  have h₅ : f x ≤ f y := hmin hy
  have hlow : 0 ≤ f x + g * (f y - f x) := by
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₃ hg.le]
  have hupp : f y - g * (f y - f x) ≤ u := by
    nlinarith only [h₂, mul_le_mul_of_nonneg_left h₄ hg.le]
  have hw : f y - f x ≤ 2 := by
    nlinarith only [hlow, hupp, hu,
      mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr h₅)]
  have hw' := mul_le_mul_of_nonneg_left hw hg.le
  intro p hp
  have hpx : f x ≤ f p := hmin hp
  have hpy : f p ≤ f y := hmax hp
  constructor <;> linarith

private theorem triangle_four_caps_impossible {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (v₀ v₁ v₂ : Plane)
    (hbox : ∀ p ∈ ({v₀, v₁, v₂} : Set Plane),
      -(η / 9) ≤ p 0 ∧ -(η / 9) ≤ p 1 ∧
      -(η / 9) ≤ 1 - p 0 - p 1 ∧ p 0 ≤ 1 - η + η / 9)
    (ha : ∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 3 / 4 < p 1)
    (hb : ∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 3 / 4 < 1 - p 0 - p 1)
    (hc : ∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 1 - 5 * η / 4 < p 0 - p 1)
    (hd : ∃ p ∈ ({v₀, v₁, v₂} : Set Plane),
      1 - 5 * η / 4 < p 0 - (1 - p 0 - p 1)) :
    False := by
  obtain ⟨a, ha, ha'⟩ := ha
  obtain ⟨b, hb, hb'⟩ := hb
  obtain ⟨c, hc, hc'⟩ := hc
  obtain ⟨d, hd, hd'⟩ := hd
  obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := hbox a ha
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := hbox b hb
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := hbox c hc
  obtain ⟨hd₀, hd₁, hd₂, hd₃⟩ := hbox d hd
  have hab : a ≠ b := by
    intro h
    rw [← h] at hb'
    linarith
  have hac : a ≠ c := by
    intro h
    rw [← h] at hc'
    linarith
  have had : a ≠ d := by
    intro h
    rw [← h] at hd'
    linarith
  have hbc : b ≠ c := by
    intro h
    rw [← h] at hc'
    linarith
  have hbd : b ≠ d := by
    intro h
    rw [← h] at hd'
    linarith
  have hcd : c ≠ d := by
    intro h
    rw [← h] at hd'
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  grind

private theorem triangle_caps {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (v₀ v₁ v₂ : Plane)
    (hhit : ∀ p ∈ truncatedTriangle2D η, ∃ q ∈ truncatedTriangle2D η,
      blend (η / 18) p q ∈ convexHull ℝ ({v₀, v₁, v₂} : Set Plane)) :
    (∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 3 / 4 < p 1) ∧
    (∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 3 / 4 < 1 - p 0 - p 1) ∧
    (∃ p ∈ ({v₀, v₁, v₂} : Set Plane), 1 - 5 * η / 4 < p 0 - p 1) ∧
    (∃ p ∈ ({v₀, v₁, v₂} : Set Plane),
      1 - 5 * η / 4 < p 0 - (1 - p 0 - p 1)) := by
  have ha : (![0, 1] : Plane) ∈ truncatedTriangle2D η := by
    change (0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (0 : ℝ) + 1 ≤ 1) ∧ 0 ≤ 1 - η
    refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by linarith⟩
  have hb : (![0, 0] : Plane) ∈ truncatedTriangle2D η := by
    change (0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) + 0 ≤ 1) ∧ 0 ≤ 1 - η
    refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by linarith⟩
  have hc : (![1 - η, 0] : Plane) ∈ truncatedTriangle2D η := by
    change (0 ≤ 1 - η ∧ 0 ≤ (0 : ℝ) ∧ 1 - η + 0 ≤ 1) ∧ 1 - η ≤ 1 - η
    refine ⟨⟨by linarith, le_rfl, by linarith⟩, le_rfl⟩
  have hd : (![1 - η, η] : Plane) ∈ truncatedTriangle2D η := by
    change (0 ≤ 1 - η ∧ 0 ≤ η ∧ 1 - η + η ≤ 1) ∧ 1 - η ≤ 1 - η
    refine ⟨⟨by linarith, hη0.le, by linarith⟩, le_rfl⟩
  obtain ⟨a, ha', haT⟩ := hhit _ ha
  obtain ⟨b, hb', hbT⟩ := hhit _ hb
  obtain ⟨c, hc', hcT⟩ := hhit _ hc
  obtain ⟨d, hd', hdT⟩ := hhit _ hd
  have hg : 0 ≤ η / 18 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply vertex_above (blend_coord 1) haT
    change 3 / 4 < (1 - η / 18) * 1 + η / 18 * a 1
    nlinarith only [hη1, mul_nonneg hg ha'.1.2.1]
  · apply vertex_above blend_third hbT
    change 3 / 4 < 1 - ((1 - η / 18) * 0 + η / 18 * b 0) -
      ((1 - η / 18) * 0 + η / 18 * b 1)
    have h : 0 ≤ 1 - b 0 - b 1 := by linarith [hb'.1.2.2]
    nlinarith only [hη1, mul_nonneg hg h]
  · apply vertex_above (blend_sub (blend_coord 0) (blend_coord 1)) hcT
    change 1 - 5 * η / 4 <
      ((1 - η / 18) * (1 - η) + η / 18 * c 0) -
      ((1 - η / 18) * 0 + η / 18 * c 1)
    have h : -1 ≤ c 0 - c 1 := by linarith [hc'.1.1, hc'.1.2.2]
    nlinarith only [hη0, sq_nonneg η, mul_le_mul_of_nonneg_left h hg]
  · apply vertex_above (blend_sub (blend_coord 0) blend_third) hdT
    change 1 - 5 * η / 4 <
      ((1 - η / 18) * (1 - η) + η / 18 * d 0) -
      (1 - ((1 - η / 18) * (1 - η) + η / 18 * d 0) -
        ((1 - η / 18) * η + η / 18 * d 1))
    have h : -1 ≤ d 0 - (1 - d 0 - d 1) := by
      linarith [hd'.1.1, hd'.1.2.1]
    nlinarith only [hη0, sq_nonneg η, mul_le_mul_of_nonneg_left h hg]

private theorem triangle_distance {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (v₀ v₁ v₂ : Plane) :
    let K := truncatedTriangle2D η
    let T := convexHull ℝ ({v₀, v₁, v₂} : Set Plane)
    η ^ 2 / 400 ≤ (volume (symmDiff K T)).toReal / (volume K).toReal := by
  intro K T
  have hK : IsConvexBody K := truncated_body hη0 hη1
  have hT : IsCompact T := by
    exact (show ({v₀, v₁, v₂} : Set Plane).Finite by simp).isCompact_convexHull ℝ
  have hTc : Convex ℝ T := convex_convexHull ℝ _
  have hsub : ({v₀, v₁, v₂} : Set Plane) ⊆ T := subset_convexHull ℝ _
  have hne : T.Nonempty := ⟨v₀, hsub (by simp)⟩
  let S := symmDiff K T
  have hfin : volume S ≠ ⊤ := by
    have hs : S ⊆ K ∪ T := by
      intro p hp
      rcases hp with hp | hp
      · exact Or.inl hp.1
      · exact Or.inr hp.1
    exact ne_top_of_le_ne_top (hK.isCompact.union hT).measure_lt_top.ne
      (measure_mono hs)
  have hcover : K ⊆ T ∪ S := by
    intro p hp
    by_cases ht : p ∈ T
    · exact Or.inl ht
    · exact Or.inr (Or.inl ⟨hp, ht⟩)
  have hvol : (volume K).toReal ≤ (volume T).toReal + (volume S).toReal := by
    have h := (measure_mono (μ := volume) hcover).trans (measure_union_le T S)
    have h' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hT.measure_lt_top.ne, hfin⟩) h
    rwa [ENNReal.toReal_add hT.measure_lt_top.ne hfin] at h'
  have hKp : 0 < (volume K).toReal := hK.volume_toReal_pos
  by_contra! h
  have hsmall : (volume S).toReal < η ^ 2 / 400 * (volume K).toReal :=
    (div_lt_iff₀ hKp).mp h
  have hηsq : η ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg hη0.le (sub_nonneg.mpr hη1)]
  have htbig : 9 / 10 * (volume K).toReal < (volume T).toReal := by
    nlinarith only [hsmall, hvol, hKp, mul_le_mul_of_nonneg_right hηsq hKp.le]
  have hg : 0 < η / 18 := by positivity
  have hg' : η / 18 ≤ 1 / 4 := by linarith
  have hg'' : η / 18 ≤ 1 := by linarith
  have hsk : (volume S).toReal < (η / 18) ^ 2 * (volume K).toReal := by
    nlinarith only [hsmall, mul_pos (sq_pos_of_pos hη0) hKp]
  have hst : (volume S).toReal < (η / 18) ^ 2 * (volume T).toReal := by
    nlinarith only [hsmall, mul_pos (sq_pos_of_pos hη0) hKp,
      mul_lt_mul_of_pos_left htbig (sq_pos_of_pos hη0)]
  have hitK : ∀ p ∈ K, ∃ q ∈ K, blend (η / 18) p q ∈ T := by
    intro p hp
    exact shrink_hit hK.convex hg hg'' hfin hsk hp
  have hrev : symmDiff T K = S := symmDiff_comm T K
  have hitT : ∀ p ∈ T, ∃ q ∈ T, blend (η / 18) p q ∈ K := by
    intro p hp
    exact shrink_hit hTc hg hg'' (by rw [hrev]; exact hfin)
      (by rw [hrev]; exact hst) hp
  have hx := protrusion_bound hg hg' (show 1 - η ≤ 1 by linarith)
    hT hne hitT (continuous_apply 0) (blend_coord 0)
    (fun _ hp => ⟨hp.1.1, hp.2⟩)
  have hy := protrusion_bound hg hg' (show (1 : ℝ) ≤ 1 from le_rfl)
    hT hne hitT (continuous_apply 1) (blend_coord 1)
    (fun p hp => ⟨hp.1.2.1, by linarith [hp.1.1, hp.1.2.2]⟩)
  have hz := protrusion_bound hg hg' (show (1 : ℝ) ≤ 1 from le_rfl)
    hT hne hitT (show Continuous (fun p : Plane => 1 - p 0 - p 1) by fun_prop)
    blend_third (fun p hp => by
      constructor <;> linarith [hp.1.1, hp.1.2.1, hp.1.2.2])
  have hbox : ∀ p ∈ ({v₀, v₁, v₂} : Set Plane),
      -(η / 9) ≤ p 0 ∧ -(η / 9) ≤ p 1 ∧
      -(η / 9) ≤ 1 - p 0 - p 1 ∧ p 0 ≤ 1 - η + η / 9 := by
    intro p hp
    have h₀ := hx p (hsub hp)
    have h₁ := hy p (hsub hp)
    have h₂ := hz p (hsub hp)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨ha, hb, hc, hd⟩ := triangle_caps hη0 hη1 v₀ v₁ v₂ hitK
  exact triangle_four_caps_impossible hη0 hη1 v₀ v₁ v₂ hbox ha hb hc hd

theorem appendix_A_linear_sharpness_proof {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    let K := truncatedTriangle2D η
    let m₀ := triangleEdgeMidpoint2D 0
    let m₁ := triangleEdgeMidpoint2D 1
    let m₂ := triangleEdgeMidpoint2D 2
    let W := pairOverlap K m₀ m₁ + pairOverlap K m₀ m₂ + pairOverlap K m₁ m₂
    let a := tripleOverlap K m₀ m₁ m₂
    let ε := (1 - W - a) / a
    IsConvexBody K ∧
    (∀ t : Fin 2 → ℝ, ¬ (m₀ + t ∈ interior K ∧ m₁ + t ∈ interior K ∧ m₂ + t ∈ interior K)) ∧
    0 < a ∧
    ε = 2 * η ^ 2 / (1 / 4 - η ^ 2) ∧
    ∀ (v₀ v₁ v₂ : Fin 2 → ℝ),
      let T := convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ))
      3 * ε / 12800 ≤ η ^ 2 / 400 ∧
      η ^ 2 / 400 ≤ (volume (symmDiff K T)).toReal / (volume K).toReal := by
  dsimp only
  obtain ⟨h₀₁, h₀₂, h₁₂, h₀₁₂⟩ := cut_overlap_formulas hη0 hη1
  obtain ⟨ha, he, hbound⟩ := sharpness_arithmetic hη0 hη1
  rw [h₀₁, h₀₂, h₁₂, h₀₁₂]
  refine ⟨truncated_body hη0 hη1, truncated_no_translate η, ha, he, ?_⟩
  intro v₀ v₁ v₂
  exact ⟨hbound, triangle_distance hη0 hη1 v₀ v₁ v₂⟩

private theorem collinear_displacement_not_mem {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ = (1 - α) • x₁ + α • x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K)) :
    x₃ - x₁ ∉ interior K - interior K := by
  rintro ⟨y₃, hy₃, y₁, hy₁, heq⟩
  change y₃ - y₁ = x₃ - x₁ at heq
  have h₁ : x₁ + (y₁ - x₁) = y₁ := by abel
  have h₃ : x₃ + (y₁ - x₁) = y₃ := by
    calc
      x₃ + (y₁ - x₁) = (x₃ - x₁) + y₁ := by abel
      _ = (y₃ - y₁) + y₁ := by rw [heq]
      _ = y₃ := sub_add_cancel _ _
  have h₂ : x₂ + (y₁ - x₁) =
      (1 - α) • (x₁ + (y₁ - x₁)) + α • (x₃ + (y₁ - x₁)) := by
    rw [hx₂]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply hNoTrans (y₁ - x₁)
  refine ⟨by rwa [h₁], ?_, by rwa [h₃]⟩
  rw [h₂, h₁, h₃]
  exact hK.convex.interior hy₁ hy₃ (by linarith) hα0.le (by ring)

private theorem chord_deficit {α l : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    2 * min α (1 - α) * min l (1 - l) ≤
      l - (max (l - α) 0 + max (l - (1 - α)) 0) := by
  have hb0 : 0 ≤ min α (1 - α) := le_min hα0.le (by linarith)
  have hb1 : min α (1 - α) ≤ 1 / 2 := by
    have h₁ := min_le_left α (1 - α)
    have h₂ := min_le_right α (1 - α)
    linarith
  have hm0 : 0 ≤ min l (1 - l) := le_min hl0 (sub_nonneg.mpr hl1)
  have hm1 : min l (1 - l) ≤ 1 / 2 := by
    have h₁ := min_le_left l (1 - l)
    have h₂ := min_le_right l (1 - l)
    linarith
  have h₁ : 2 * min α (1 - α) * min l (1 - l) ≤ min l (1 - l) := by
    nlinarith only [mul_le_mul_of_nonneg_right hb1 hm0]
  have h₂ : 2 * min α (1 - α) * min l (1 - l) ≤ min α (1 - α) := by
    nlinarith only [mul_le_mul_of_nonneg_left hm1 hb0]
  have h₃ := h₁.trans (min_le_left l (1 - l))
  have h₄ := h₁.trans (min_le_right l (1 - l))
  have h₅ := h₂.trans (min_le_left α (1 - α))
  have h₆ := h₂.trans (min_le_right α (1 - α))
  rcases le_total (l - α) 0 with ha | ha <;>
    rcases le_total (l - (1 - α)) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    linarith
  · rw [max_eq_right ha, max_eq_left hb]
    linarith
  · rw [max_eq_left ha, max_eq_right hb]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]
    linarith

private abbrev Transverse (n : ℕ) := Fin n → ℝ

private def chordPair {n : ℕ} (S : Set (ℝ × Transverse n)) (a : ℝ) :
    Set (ℝ × Transverse n) :=
  S ∩ (fun p => (p.1 + a, p.2)) ⁻¹' S

private noncomputable def chordBase {n : ℕ} (S : Set (ℝ × Transverse n)) : Set (Transverse n) :=
  Prod.snd '' chordPair S (1 / 2)

private def chordSlice {n : ℕ} (S : Set (ℝ × Transverse n)) (t : Transverse n) :
    Set ℝ :=
  (fun x => (x, t)) ⁻¹' S

private theorem chordPair_compact {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsCompact S) (a : ℝ) : IsCompact (chordPair S a) := by
  have hc : Continuous (fun p : ℝ × Transverse n => (p.1 + a, p.2)) := by
    fun_prop
  exact hS.inter_right (hS.isClosed.preimage hc)

private theorem chordPair_convex {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : Convex ℝ S) (a : ℝ) : Convex ℝ (chordPair S a) := by
  intro x hx y hy u v hu hv huv
  refine ⟨hS hx.1 hy.1 hu hv huv, ?_⟩
  have h := hS hx.2 hy.2 hu hv huv
  change ((u • x + v • y).1 + a, (u • x + v • y).2) ∈ S
  have heq :
      ((u • x + v • y).1 + a, (u • x + v • y).2) =
        u • (x.1 + a, x.2) + v • (y.1 + a, y.2) := by
    apply Prod.ext
    · change u * x.1 + v * y.1 + a = u * (x.1 + a) + v * (y.1 + a)
      nlinarith only [congrArg (fun z : ℝ => z * a) huv]
    · rfl
  rw [heq]
  exact h

private theorem chordBase_compact {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsCompact S) : IsCompact (chordBase S) :=
  (chordPair_compact hS _).image continuous_snd

private theorem chordBase_convex {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : Convex ℝ S) : Convex ℝ (chordBase S) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨u • p + v • q, chordPair_convex hS _ hp hq hu hv huv, rfl⟩

private theorem chordSlice_interval {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsConvexBody S) (hstrip : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1)
    (t : Transverse n) :
    chordSlice S t = ∅ ∨
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ chordSlice S t = Set.Icc a b := by
  let A := chordSlice S t
  have hsub : A ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact hstrip (x, t) hx
  have hclosed : IsClosed A := by
    exact hS.isClosed.preimage (show Continuous (fun x : ℝ => (x, t)) by fun_prop)
  have hcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed hsub
  rcases Set.eq_empty_or_nonempty A with h | h
  · exact Or.inl h
  right
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn h continuous_id.continuousOn
  obtain ⟨b, hb, hmax⟩ := hcompact.exists_isMaxOn h continuous_id.continuousOn
  have hab : a ≤ b := hmin hb
  refine ⟨a, b, (hsub ha).1, hab, (hsub hb).2, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hmin hx, hmax hx⟩
  · rintro x ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hxa : x = a := by linarith
      rwa [hxa]
    let u := (x - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hax) hba.le
    have hu' : u ≤ 1 := by
      apply (div_le_iff₀ hba).mpr
      linarith
    have hcomb := hS.convex (show (a, t) ∈ S from ha) (show (b, t) ∈ S from hb)
      (sub_nonneg.mpr hu') hu (show 1 - u + u = 1 by ring)
    have heq : (1 - u) • (a, t) + u • (b, t) = (x, t) := by
      apply Prod.ext
      · change (1 - u) * a + u * b = x
        dsimp [u]
        field_simp
        <;> ring
      · change (1 - u) • t + u • t = t
        rw [← add_smul, sub_add_cancel, one_smul]
    rw [heq] at hcomb
    exact hcomb

private theorem chordSlice_pair {n : ℕ} {S : Set (ℝ × Transverse n)}
    {t : Transverse n} {a b : ℝ} (hs : chordSlice S t = Set.Icc a b)
    {c : ℝ} (hc : 0 ≤ c) :
    chordSlice (chordPair S c) t = Set.Icc a (b - c) := by
  ext x
  change (x ∈ chordSlice S t ∧ x + c ∈ chordSlice S t) ↔ _
  rw [hs]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem chordBase_iff {n : ℕ} {S : Set (ℝ × Transverse n)}
    {t : Transverse n} {a b : ℝ} (hs : chordSlice S t = Set.Icc a b) :
    t ∈ chordBase S ↔ 1 / 2 ≤ b - a := by
  constructor
  · rintro ⟨⟨x, z⟩, hx, hz⟩
    change z = t at hz
    subst z
    have h : x ∈ chordSlice (chordPair S (1 / 2)) t := hx
    rw [chordSlice_pair hs (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith [h.1, h.2]
  · intro h
    refine ⟨(a, t), ?_, rfl⟩
    change a ∈ chordSlice (chordPair S (1 / 2)) t
    rw [chordSlice_pair hs (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ⟨le_rfl, by linarith⟩

private theorem interval_volume_real (a b : ℝ) :
    (volume (Set.Icc a b)).toReal = max (b - a) 0 := by
  rw [Real.volume_Icc, ENNReal.toReal_ofReal']

private theorem chordSlice_error {n : ℕ} {S : Set (ℝ × Transverse n)}
    {t : Transverse n} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : chordSlice S t = Set.Icc a b) :
    (volume (chordSlice (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S)) t)).toReal =
      min (b - a) (1 - (b - a)) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans hb⟩
  by_cases ht : t ∈ chordBase S
  · have hlen := (chordBase_iff hs).mp ht
    have heq :
        chordSlice (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S)) t =
          Set.Icc (0 : ℝ) 1 \ Set.Icc a b := by
      ext x
      change ((x ∈ chordSlice S t ∧ ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S)) ∨
        ((x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S) ∧ x ∉ chordSlice S t)) ↔ _
      rw [hs]
      simp only [ht, and_true, Set.mem_sdiff]
      constructor
      · rintro (⟨h₁, h₂⟩ | h)
        · exact False.elim (h₂ (hsub h₁))
        · exact h
      · exact Or.inr
    rw [heq, min_eq_right (by linarith : 1 - (b - a) ≤ b - a)]
    have hd : Disjoint (Set.Icc (0 : ℝ) 1 \ Set.Icc a b) (Set.Icc a b) := by
      rw [Set.disjoint_left]
      exact fun _ hx hy => hx.2 hy
    have hu : (Set.Icc (0 : ℝ) 1 \ Set.Icc a b) ∪ Set.Icc a b =
        Set.Icc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact hsub hx
      · intro hx
        by_cases h : x ∈ Set.Icc a b
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
    have hv := measure_union (μ := volume) hd measurableSet_Icc
    rw [hu] at hv
    have hf : volume (Set.Icc (0 : ℝ) 1 \ Set.Icc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top.ne)
        (measure_mono Set.sdiff_subset)
    have hv' := congrArg ENNReal.toReal hv
    rw [ENNReal.toReal_add hf isCompact_Icc.measure_lt_top.ne,
      interval_volume_real, interval_volume_real,
      max_eq_left (sub_nonneg.mpr hab)] at hv'
    norm_num at hv'
    linarith
  · have hlen : b - a < 1 / 2 := lt_of_not_ge (fun h => ht ((chordBase_iff hs).mpr h))
    have heq :
        chordSlice (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S)) t =
          Set.Icc a b := by
      ext x
      change ((x ∈ chordSlice S t ∧ ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S)) ∨
        ((x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S) ∧ x ∉ chordSlice S t)) ↔ _
      rw [hs]
      simp [ht]
    rw [heq, interval_volume_real, max_eq_left (sub_nonneg.mpr hab),
      min_eq_left (by linarith : b - a ≤ 1 - (b - a))]

private theorem chordSlice_estimate {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsConvexBody S) (hstrip : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : Transverse n) :
    2 * min α (1 - α) *
        (volume (chordSlice (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S)) t)).toReal ≤
      (volume (chordSlice S t)).toReal -
        ((volume (chordSlice (chordPair S α) t)).toReal +
         (volume (chordSlice (chordPair S (1 - α)) t)).toReal) := by
  rcases chordSlice_interval hS hstrip t with hempty | ⟨a, b, ha, hab, hb, hs⟩
  · have hnone : t ∉ chordBase S := by
      rintro ⟨⟨x, z⟩, hx, hz⟩
      change z = t at hz
      subst z
      have h : x ∈ chordSlice S t := hx.1
      rw [hempty] at h
      exact h
    have hpair (c : ℝ) : chordSlice (chordPair S c) t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h : x ∈ chordSlice S t := hx.1
      rw [hempty] at h
      exact h
    have herr :
        chordSlice (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S)) t = ∅ := by
      ext x
      change ((x ∈ chordSlice S t ∧ ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S)) ∨
        ((x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ chordBase S) ∧ x ∉ chordSlice S t)) ↔ _
      simp [hempty, hnone]
    rw [herr, hpair, hpair, hempty]
    simp
  · rw [chordSlice_error ha hab hb hs, chordSlice_pair hs hα0.le,
      chordSlice_pair hs (by linarith : 0 ≤ 1 - α), hs,
      interval_volume_real, interval_volume_real, interval_volume_real,
      max_eq_left (sub_nonneg.mpr hab)]
    rw [show b - α - a = b - a - α by ring,
      show b - (1 - α) - a = b - a - (1 - α) by ring]
    exact chord_deficit hα0 hα1 (sub_nonneg.mpr hab) (by linarith)

private theorem chord_fubini {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (fun t => (volume (chordSlice S t)).toReal) volume ∧
      (∫ t, (volume (chordSlice S t)).toReal) = (volume S).toReal := by
  let f : ℝ × Transverse n → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hi : Integrable f
      ((volume : Measure ℝ).prod (volume : Measure (Transverse n))) := by
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have heq : (fun t => (volume (chordSlice S t)).toReal) =
      (fun t => ∫ x : ℝ, f (x, t)) := by
    funext t
    have ht : MeasurableSet (chordSlice S t) :=
      hm.preimage (measurable_id.prodMk measurable_const)
    have hfun : (fun x : ℝ => f (x, t)) =
        (chordSlice S t).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : (x, t) ∈ S <;> simp [f, chordSlice, Set.indicator, hx]
    rw [hfun]
    exact (integral_indicator_one ht).symm
  rw [heq]
  constructor
  · first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  · rw [← integral_prod_symm f hi]
    exact integral_indicator_one hm

private theorem chord_integrated {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsConvexBody S) (hstrip : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    2 * min α (1 - α) *
      (volume (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S))).toReal ≤
      (volume S).toReal -
        ((volume (chordPair S α)).toReal + (volume (chordPair S (1 - α))).toReal) := by
  let P := Set.Icc (0 : ℝ) 1 ×ˢ chordBase S
  have hP : IsCompact P := isCompact_Icc.prod (chordBase_compact hS.isCompact)
  have hdiff : MeasurableSet (symmDiff S P) := by
    exact (hS.isClosed.measurableSet.diff hP.isClosed.measurableSet).union
      (hP.isClosed.measurableSet.diff hS.isClosed.measurableSet)
  have hfin : volume (symmDiff S P) ≠ ⊤ := by
    have hsub : symmDiff S P ⊆ S ∪ P := by
      intro p hp
      rcases hp with hp | hp
      · exact Or.inl hp.1
      · exact Or.inr hp.1
    exact ne_top_of_le_ne_top (hS.isCompact.union hP).measure_lt_top.ne
      (measure_mono hsub)
  have hA := chordPair_compact hS.isCompact α
  have hB := chordPair_compact hS.isCompact (1 - α)
  obtain ⟨iS, eS⟩ := chord_fubini hS.isClosed.measurableSet hS.isCompact.measure_lt_top.ne
  obtain ⟨iA, eA⟩ := chord_fubini hA.isClosed.measurableSet hA.measure_lt_top.ne
  obtain ⟨iB, eB⟩ := chord_fubini hB.isClosed.measurableSet hB.measure_lt_top.ne
  obtain ⟨iD, eD⟩ := chord_fubini hdiff hfin
  have iAB : Integrable (fun t =>
      (volume (chordSlice (chordPair S α) t)).toReal +
      (volume (chordSlice (chordPair S (1 - α)) t)).toReal) volume :=
    iA.add iB
  have h := integral_mono (iD.const_mul (2 * min α (1 - α)))
    (iS.sub iAB) (chordSlice_estimate hS hstrip hα0 hα1)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_const_mul, integral_sub iS iAB, integral_add iA iB,
    eD, eS, eA, eB] at h
  exact h

private theorem chordBase_interior {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsConvexBody S)
    (hsmall : (volume (symmDiff S (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S))).toReal <
      (volume S).toReal) :
    (interior (chordBase S)).Nonempty := by
  rcases Set.eq_empty_or_nonempty (interior (chordBase S)) with he | hne
  · have hcompact := chordBase_compact hS.isCompact
    have hfront : frontier (chordBase S) = chordBase S := by
      simp [frontier, hcompact.isClosed.closure_eq, he]
    have hz : volume (frontier (chordBase S)) = 0 := by
      first
      | exact (chordBase_convex hS.convex).addHaar_frontier volume
      | exact (chordBase_convex hS.convex).addHaar_frontier
    rw [hfront] at hz
    let P := Set.Icc (0 : ℝ) 1 ×ˢ chordBase S
    have hp : volume P = 0 := by
      change ((volume : Measure ℝ).prod (volume : Measure (Transverse n)))
        (Set.Icc (0 : ℝ) 1 ×ˢ chordBase S) = 0
      rw [Measure.prod_prod, hz, mul_zero]
    have hP : IsCompact P := isCompact_Icc.prod hcompact
    have hcover : S ⊆ symmDiff S P ∪ P := by
      intro x hx
      by_cases h : x ∈ P
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    have hsub : symmDiff S P ⊆ S ∪ P := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    have hf : volume (symmDiff S P) ≠ ⊤ :=
      ne_top_of_le_ne_top (hS.isCompact.union hP).measure_lt_top.ne
        (measure_mono hsub)
    have hle := (measure_mono (μ := volume) hcover).trans
      (measure_union_le (symmDiff S P) P)
    rw [hp, add_zero] at hle
    exact False.elim (hsmall.not_ge (ENNReal.toReal_mono hf hle))
  · exact hne

private theorem chord_unit_null {n : ℕ} {S : Set (ℝ × Transverse n)}
    (hS : IsConvexBody S) (hstrip : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1) :
    (volume (chordPair S 1)).toReal = 0 := by
  have hA := chordPair_compact hS.isCompact 1
  have he := (chord_fubini hA.isClosed.measurableSet hA.measure_lt_top.ne).2
  have hs (t : Transverse n) :
      (volume (chordSlice (chordPair S 1) t)).toReal = 0 := by
    have hsub : chordSlice (chordPair S 1) t ⊆ ({0} : Set ℝ) := by
      intro x hx
      have h₁ : 0 ≤ x := (hstrip (x, t) hx.1).1
      have h₂ : x + 1 ≤ 1 := (hstrip (x + 1, t) hx.2).2
      exact Set.mem_singleton_iff.mpr (by linarith)
    rw [measure_mono_null hsub (measure_singleton (0 : ℝ)), ENNReal.toReal_zero]
  rw [← he]
  simp [hs]

private theorem chord_separation {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {v : Fin d → ℝ}
    (hv : v ∉ interior K - interior K) :
    ∃ (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (m : ℝ),
      L v = 1 ∧ ∀ x ∈ K, L x - m ∈ Set.Icc (0 : ℝ) 1 := by
  have hopen : IsOpen (interior K - interior K) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨(fun z => z + y) ⁻¹' interior K, ?_,
      isOpen_interior.preimage (continuous_id.add continuous_const), ?_⟩
    · intro z hz
      exact ⟨z + y, hz, y, hy, add_sub_cancel_right z y⟩
    · change x - y + y ∈ interior K
      simpa using hx
  have hconv : Convex ℝ (interior K - interior K) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨z, hz, w, hw, rfl⟩ a b ha hb hab
    refine ⟨_, hK.convex.interior hx hz ha hb hab,
      _, hK.convex.interior hy hw ha hb hab, ?_⟩
    change a • x + b • z - (a • y + b • w) =
      a • (x - y) + b • (z - w)
    rw [smul_sub, smul_sub]
    abel
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen hv
  obtain ⟨z, hz⟩ := hK.interior_nonempty
  have hzero : (0 : Fin d → ℝ) ∈ interior K - interior K :=
    ⟨z, hz, z, hz, sub_self z⟩
  have hp : 0 < f v := by
    simpa using hf 0 hzero
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := (f v)⁻¹ • f.toLinearMap
  have hL (x : Fin d → ℝ) : L x = f x / f v := by
    change (f v)⁻¹ * f x = f x / f v
    rw [div_eq_mul_inv, mul_comm]
  have hLv : L v = 1 := by rw [hL, div_self hp.ne']
  have hc : Continuous L := L.continuous_of_finiteDimensional
  have hcl : K ⊆ closure (interior K) := body_subset_closure_interior hK
  have hinner (x : Fin d → ℝ) (hx : x ∈ interior K)
      (y : Fin d → ℝ) (hy : y ∈ interior K) : L x - L y ≤ 1 := by
    have h := hf (x - y) ⟨x, hx, y, hy, rfl⟩
    rw [← map_sub, hL, div_le_iff₀ hp, one_mul]
    exact h.le
  have hleft (x : Fin d → ℝ) (hx : x ∈ K)
      (y : Fin d → ℝ) (hy : y ∈ interior K) : L x - L y ≤ 1 := by
    have hs : interior K ⊆ {t | L t - L y ≤ 1} :=
      fun t ht => hinner t ht y hy
    have hclosed : IsClosed {t | L t - L y ≤ 1} :=
      isClosed_le (hc.sub continuous_const) continuous_const
    exact closure_minimal hs hclosed (hcl hx)
  have hwidth (x : Fin d → ℝ) (hx : x ∈ K)
      (y : Fin d → ℝ) (hy : y ∈ K) : L x - L y ≤ 1 := by
    have hs : interior K ⊆ {t | L x - L t ≤ 1} :=
      fun t ht => hleft x hx t ht
    have hclosed : IsClosed {t | L x - L t ≤ 1} :=
      isClosed_le (continuous_const.sub hc) continuous_const
    exact closure_minimal hs hclosed (hcl hy)
  obtain ⟨x, hx, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty hc.continuousOn
  exact ⟨L, L x, hLv, fun y hy =>
    ⟨sub_nonneg.mpr (hmin hy), hwidth y hy x hx⟩⟩

private theorem split_functional {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (v : Fin d → ℝ) (hv : L v = 1) :
    ∃ e : (Fin d → ℝ) ≃ₗ[ℝ] ℝ × Transverse (d - 1),
      e v = (1, 0) ∧ ∀ x, (e x).1 = L x := by
  let Q : (Fin d → ℝ) ≃ₗ[ℝ] ℝ × LinearMap.ker L :=
    { toFun := fun x => (L x, ⟨x - L x • v, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]⟩)
      invFun := fun p => p.1 • v + p.2.val
      left_inv := by
        intro x
        change L x • v + (x - L x • v) = x
        abel
      right_inv := by
        rintro ⟨a, x⟩
        have hx : L x.val = 0 := x.property
        have he : L (a • v + x.val) = a := by
          rw [map_add, map_smul, hv, hx, smul_eq_mul, mul_one, add_zero]
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          change a • v + x.val - L (a • v + x.val) • v = x.val
          rw [he]
          abel
      map_add' := by
        intro x y
        apply Prod.ext
        · exact map_add L x y
        · apply Subtype.ext
          change x + y - L (x + y) • v = (x - L x • v) + (y - L y • v)
          rw [map_add, add_smul]
          abel
      map_smul' := by
        intro c x
        apply Prod.ext
        · exact map_smul L c x
        · apply Subtype.ext
          change c • x - L (c • x) • v = c • (x - L x • v)
          rw [map_smul, smul_eq_mul, mul_smul, smul_sub] }
  have hdim : Module.finrank ℝ (LinearMap.ker L) =
      Module.finrank ℝ (Transverse (d - 1)) := by
    have h := Q.finrank_eq
    simp [Module.finrank_prod, Module.finrank_pi] at h
    simp [Transverse, Module.finrank_pi]
    omega
  let M : LinearMap.ker L ≃ₗ[ℝ] Transverse (d - 1) := by
    first
    | exact LinearEquiv.ofFinrankEq _ _ hdim
    | exact LinearEquiv.ofFinrankEq ℝ _ _ hdim
    | exact LinearEquiv.ofFinrankEq _ hdim
  let e := Q.trans ((LinearEquiv.refl ℝ ℝ).prodCongr M)
  have hQ : Q v = (1, 0) := by
    apply Prod.ext
    · exact hv
    · apply Subtype.ext
      change v - L v • v = 0
      rw [hv, one_smul, sub_self]
  refine ⟨e, ?_, fun _ => rfl⟩
  change ((Q v).1, M (Q v).2) = (1, 0)
  rw [hQ]
  simp

private theorem chord_chart {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {v : Fin d → ℝ}
    (hv : v ∉ interior K - interior K) :
    ∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × Transverse (d - 1),
      Φ.linear v = (1, 0) ∧ IsConvexBody (Φ '' K) ∧
      (∀ p ∈ Φ '' K, p.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x y, Φ (x + y) = Φ.linear x + Φ y := by
  obtain ⟨L, m, hLv, hstrip⟩ := chord_separation hK hv
  obtain ⟨e, hev, heL⟩ := split_functional L v hLv
  let z : ℝ × Transverse (d - 1) := (-m, 0)
  let Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × Transverse (d - 1) :=
    { toFun := fun x => e x + z
      invFun := fun y => e.symm (y - z)
      left_inv := by
        intro x
        simp
      right_inv := by
        intro y
        simp
      linear := e
      map_vadd' := by
        intros
        simp [vadd_eq_add, add_assoc] }
  have hec : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hec' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous Φ := hec.add continuous_const
  have hc' : Continuous Φ.symm := hec'.comp (continuous_id.sub continuous_const)
  refine ⟨Φ, hev, ⟨?_, hK.isCompact.image hc, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
    change e (a • x + b • y) + z = a • (e x + z) + b • (e y + z)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • e x) (a • z) (b • e y) (b • z),
      ← add_smul, hab, one_smul]
  · obtain ⟨x, hx⟩ := hK.interior_nonempty
    have hsub : Φ.symm ⁻¹' interior K ⊆ Φ '' K := by
      intro p hp
      exact ⟨Φ.symm p, interior_subset hp, Φ.apply_symm_apply p⟩
    refine ⟨Φ x, interior_maximal hsub (isOpen_interior.preimage hc') ?_⟩
    change Φ.symm (Φ x) ∈ interior K
    rwa [Φ.symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    change (e x).1 + -m ∈ Set.Icc (0 : ℝ) 1
    rw [heL, ← sub_eq_add_neg]
    exact hstrip x hx
  · intro x y
    change e (x + y) + z = e x + (e y + z)
    rw [map_add, add_assoc]

private theorem chord_image_scale {d : ℕ}
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × Transverse (d - 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set (Fin d → ℝ), IsCompact A →
      (volume (Φ '' A)).toReal = c * (volume A).toReal := by
  haveI := product_volume_haar ℝ (Transverse (d - 1))
  exact affine_volume_scale Φ

private theorem normalized_chord_overlap {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K)
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × Transverse (d - 1))
    (hadd : ∀ x y, Φ (x + y) = Φ.linear x + Φ y)
    {c : ℝ} (hscale : ∀ A : Set (Fin d → ℝ), IsCompact A →
      (volume (Φ '' A)).toReal = c * (volume A).toReal)
    {x y : Fin d → ℝ} {a : ℝ} (hdir : Φ.linear (y - x) = (a, 0)) :
    (volume (chordPair (Φ '' K) a)).toReal =
      pairOverlap K x y * (volume (Φ '' K)).toReal := by
  let A := K ∩ (fun q => (y - x) + q) ⁻¹' K
  have hA : IsCompact A :=
    hK.isCompact.inter_right
      (hK.isClosed.preimage (continuous_const.add continuous_id))
  have hmem (p w : Fin d → ℝ) : p ∈ K + {w} ↔ p - w ∈ K := by
    constructor
    · rintro ⟨q, hq, z, hz, rfl⟩
      have hz' : z = w := hz
      subst z
      simpa using hq
    · intro h
      exact ⟨p - w, h, w, rfl, sub_add_cancel p w⟩
  have hset : A = (fun p => y + p) ⁻¹' ((K + {x}) ∩ (K + {y})) := by
    ext q
    change (q ∈ K ∧ (y - x) + q ∈ K) ↔
      (y + q ∈ K + {x} ∧ y + q ∈ K + {y})
    rw [hmem, hmem, show y + q - x = (y - x) + q by abel,
      show y + q - y = q by abel, and_comm]
  have hvol : volume A = volume ((K + {x}) ∩ (K + {y})) := by
    rw [hset, volume_shift_preimage]
  have hmove (q : Fin d → ℝ) :
      Φ ((y - x) + q) = ((Φ q).1 + a, (Φ q).2) := by
    rw [hadd, hdir]
    apply Prod.ext
    · exact add_comm _ _
    · exact zero_add _
  have himage : chordPair (Φ '' K) a = Φ '' A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨q, hq, rfl⟩, ht⟩
      change ((Φ q).1 + a, (Φ q).2) ∈ Φ '' K at ht
      rw [← hmove] at ht
      obtain ⟨s, hs, heq⟩ := ht
      have hs' : s = (y - x) + q := Φ.injective heq
      rw [hs'] at hs
      exact ⟨q, ⟨hq, hs⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, ht⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      change ((Φ q).1 + a, (Φ q).2) ∈ Φ '' K
      exact ⟨(y - x) + q, ht, hmove q⟩
  rw [himage, hscale A hA, hscale K hK.isCompact, pairOverlap, ← hvol]
  have hp := hK.volume_toReal_pos
  field_simp
  <;> ring

private theorem collinear_affine_normalization {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x₁ x₂ x₃ : Fin d → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ = (1 - α) • x₁ + α • x₃) (h13 : x₁ ≠ x₃)
    (hv : x₃ - x₁ ∉ interior K - interior K) :
    ∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × (Fin (d - 1) → ℝ),
      let S := Φ '' K
      Φ.linear (x₃ - x₁) = (1, 0) ∧ IsConvexBody S ∧
      (∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < (volume S).toReal ∧
      (volume S).toReal -
        ((volume (chordPair S α)).toReal + (volume (chordPair S (1 - α))).toReal) =
      (1 - (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃)) *
        (volume S).toReal := by
  obtain ⟨Φ, hlin, hS, hstrip, hadd⟩ := chord_chart hK hv
  obtain ⟨c, hc, hscale⟩ := chord_image_scale Φ
  have hvol : 0 < (volume (Φ '' K)).toReal := by
    rw [hscale K hK.isCompact]
    exact mul_pos hc hK.volume_toReal_pos
  have hx12 : x₂ - x₁ = α • (x₃ - x₁) := by
    rw [hx₂]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx23 : x₃ - x₂ = (1 - α) • (x₃ - x₁) := by
    rw [hx₂]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h12' : Φ.linear (x₂ - x₁) = (α, 0) := by
    rw [hx12, map_smul, hlin]
    apply Prod.ext
    · exact mul_one α
    · exact smul_zero α
  have h23' : Φ.linear (x₃ - x₂) = (1 - α, 0) := by
    rw [hx23, map_smul, hlin]
    apply Prod.ext
    · exact mul_one (1 - α)
    · exact smul_zero (1 - α)
  have e12 := normalized_chord_overlap hK Φ hadd hscale h12'
  have e13 := normalized_chord_overlap hK Φ hadd hscale hlin
  have e23 := normalized_chord_overlap hK Φ hadd hscale h23'
  rw [chord_unit_null hS hstrip] at e13
  refine ⟨Φ, hlin, hS, hstrip, hvol, ?_⟩
  rw [e12, e23]
  nlinarith only [e13]

theorem appendix_A_collinear_stability_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {x₁ x₂ x₃ : Fin d → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx₂ : x₂ = (1 - α) • x₁ + α • x₃) (h13 : x₁ ≠ x₃)
    (hNoTrans : ∀ t : Fin d → ℝ,
      ¬ (x₁ + t ∈ interior K ∧ x₂ + t ∈ interior K ∧ x₃ + t ∈ interior K))
    (hSmall : 1 - (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃) <
      2 * min α (1 - α)) :
    ∃ (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] ℝ × (Fin (d - 1) → ℝ)) (B : Set (Fin (d - 1) → ℝ)),
      Φ.linear (x₃ - x₁) = (1, 0) ∧
      IsConvexBody B ∧
      (volume (symmDiff (Φ '' K) (Set.Icc (0 : ℝ) 1 ×ˢ B))).toReal / (volume (Φ '' K)).toReal ≤
        (1 - (pairOverlap K x₁ x₂ + pairOverlap K x₁ x₃ + pairOverlap K x₂ x₃)) /
          (2 * min α (1 - α)) := by
  have hv := collinear_displacement_not_mem hK hα0 hα1 hx₂ hNoTrans
  obtain ⟨Φ, hΦ⟩ := collinear_affine_normalization hd hK hα0 hα1 hx₂ h13 hv
  dsimp only at hΦ
  obtain ⟨hlin, hS, hstrip, hvol, hover⟩ := hΦ
  have hβ : 0 < 2 * min α (1 - α) :=
    mul_pos (by norm_num) (lt_min hα0 (by linarith))
  have h := chord_integrated hS hstrip hα0 hα1
  rw [hover] at h
  have hsmall' :
      (volume (symmDiff (Φ '' K) (Set.Icc (0 : ℝ) 1 ×ˢ chordBase (Φ '' K)))).toReal <
        (volume (Φ '' K)).toReal := by
    apply lt_of_mul_lt_mul_left _ hβ.le
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right hSmall hvol)
  refine ⟨Φ, chordBase (Φ '' K), hlin,
    ⟨chordBase_convex hS.convex, chordBase_compact hS.isCompact,
      chordBase_interior hS hsmall'⟩, ?_⟩
  apply (div_le_div_iff₀ hvol hβ).mpr
  rw [mul_comm]
  exact h

end PairOverlaps.Stability
