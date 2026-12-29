-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 4: Directed Steps and Eligibility (Lemma 4.1)

Shared directed-step toolkit for Sections 4, 5, 6 and Appendices B–F:
- On a boundary set with no lit triple, `hasLight` is single-valued for `t ∈ int K`,
  and `hasArrow` is single-valued for `t ∈ W ⊆ int K`.
- Short-pair matching (`short_pairs_disjoint`), absence of directed triangles (`no_directed_triangle`),
  and exclusion of short pairs as distinct endpoints of two successive arrows (`not_short_of_two_step`).
- Lemma 4.1 (`\label{J-step}`): predecessor persistence, light persistence, flag uniqueness,
  eligibility of short/flagged pairs, and eligibility uniqueness (`eligible_unique`).
- Missing-arrow count identities (`finite_pair_sum_eq_missing`, `pairOverlapSum_eq_missing_expectation`).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Steps

/-- Directed step arrow `i → j` at `t` relative to a subset `W ⊆ int K`: `i ≠ j` and
`t + j - i ∈ W`. -/
def hasArrow {E : Type*} [AddCommGroup E] (W : Set E) (t i j : E) : Prop :=
  i ≠ j ∧ t + j - i ∈ W

/-- Illumination relation at `t` holds if `i ≠ j` and `t - i` illuminates `j` in `K`. -/
def hasLight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (t i j : E) : Prop :=
  i ≠ j ∧ Illuminates K (t - i) j

/-- Eligibility of `y` at `x ≠ y` in `K` (Lemma 4.1 proof): every affine function with range
`[0, 1]` on `K` vanishing at `x` takes value `< 1/2` at `y`. -/
def IsEligible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∀ (f : E →ᵃ[ℝ] ℝ), (∀ z ∈ K, 0 ≤ f z ∧ f z ≤ 1) →
    (∃ z ∈ K, f z = 1) → f x = 0 → f y < 1 / 2

/-- Number of labels `i ∈ T` with no outgoing `W`-arrow at `t`. -/
noncomputable def missingCount {E : Type*} [AddCommGroup E]
    (W : Set E) (T : Finset E) (t : E) : ℕ :=
  (T.filter (fun i => ∀ j ∈ T.erase i, t + j - i ∉ W)).card

theorem isShortPair_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {i j : E} (h : IsShortPair K i j) : IsShortPair K j i := by
  rcases h with ⟨hne, hmem⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hmem
  refine ⟨hne.symm, Set.mem_sub.mpr ⟨b, hb, a, ha, ?_⟩⟩
  have h1 : (2 : ℝ) • (j - i) = -((2 : ℝ) • (i - j)) := by rw [← smul_neg, neg_sub]
  rw [h1, ← hab, neg_sub]

theorem hasArrow_sub_hasLight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hW : W ⊆ interior K) {S : Set E} (hS : S ⊆ frontier K)
    {t i j : E} (ht : t ∈ W) (hi : i ∈ S) (h : hasArrow W t i j) :
    hasLight K t i j := by
  refine ⟨h.1, ?_, 1, one_pos, ?_⟩
  · intro h0
    have hti : t = i := sub_eq_zero.mp h0
    exact (hS hi).2 (hti ▸ hW ht)
  · rw [one_smul]
    have heq : j + (t - i) = t + j - i := by abel
    rw [heq]
    exact hW h.2

theorem hasLight_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S : Set E} (hS : S ⊆ frontier K) (hNoT : NoLitTriple K S)
    {t i j₁ j₂ : E} (ht : t ∈ interior K)
    (hi : i ∈ S) (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (h1 : hasLight K t i j₁) (h2 : hasLight K t i j₂) : j₁ = j₂ := by
  have hti_ne : t - i ≠ 0 := fun h0 => (hS hi).2 ((sub_eq_zero.mp h0) ▸ ht)
  have hli : Illuminates K (t - i) i := ⟨hti_ne, 1, one_pos, by simpa using ht⟩
  rcases hNoT (t - i) i hi j₁ hj₁ j₂ hj₂ hli h1.2 h2.2 with h | h | h
  · exact absurd h h1.1
  · exact absurd h h2.1
  · exact h

theorem hasArrow_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hW : W ⊆ interior K) {S : Set E} (hS : S ⊆ frontier K)
    (hNoT : NoLitTriple K S) {t i j₁ j₂ : E} (ht : t ∈ W)
    (hi : i ∈ S) (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
    (h1 : hasArrow W t i j₁) (h2 : hasArrow W t i j₂) : j₁ = j₂ :=
  hasLight_unique hS hNoT (hW ht) hi hj₁ hj₂
    (hasArrow_sub_hasLight hW hS ht hi h1) (hasArrow_sub_hasLight hW hS ht hi h2)

theorem reciprocal_implies_short {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hW : W ⊆ interior K) {t i j : E}
    (hij : hasArrow W t i j) (hji : hasArrow W t j i) : IsShortPair K i j := by
  refine ⟨hij.1, Set.mem_sub.mpr ⟨t + i - j, hW hji.2, t + j - i, hW hij.2, ?_⟩⟩
  rw [two_smul]
  abel

theorem no_directed_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hK : IsConvexBody K) (hW : W ⊆ interior K)
    {S : Set E} (hS : S ⊆ frontier K) (hNoT : NoLitTriple K S)
    {t i j k : E} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : hasArrow W t i j) (hjk : hasArrow W t j k) (hki : hasArrow W t k i) : False := by
  let a : E := (1 / 3 : ℝ) • (i + j + k)
  let u : E := t - a
  have h1 : i + u ∈ interior K := by
    have heq : i + u = (2 / 3 : ℝ) • (t + i - k) + (1 / 3 : ℝ) • (t + k - j) := by
      dsimp [u, a]
      module
    rw [heq]
    exact hK.1.interior (hW hki.2) (hW hjk.2) (by norm_num) (by norm_num) (by norm_num)
  have h2 : j + u ∈ interior K := by
    have heq : j + u = (2 / 3 : ℝ) • (t + j - i) + (1 / 3 : ℝ) • (t + i - k) := by
      dsimp [u, a]
      module
    rw [heq]
    exact hK.1.interior (hW hij.2) (hW hki.2) (by norm_num) (by norm_num) (by norm_num)
  have h3 : k + u ∈ interior K := by
    have heq : k + u = (2 / 3 : ℝ) • (t + k - j) + (1 / 3 : ℝ) • (t + j - i) := by
      dsimp [u, a]
      module
    rw [heq]
    exact hK.1.interior (hW hjk.2) (hW hij.2) (by norm_num) (by norm_num) (by norm_num)
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, add_zero] at h1
    exact (hS hi).2 h1
  rcases hNoT u i hi j hj k hk ⟨hu, 1, one_pos, by simpa using h1⟩
      ⟨hu, 1, one_pos, by simpa using h2⟩ ⟨hu, 1, one_pos, by simpa using h3⟩ with h | h | h
  · exact hij.1 h
  · exact hki.1 h.symm
  · exact hjk.1 h

theorem not_short_of_two_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hK : IsConvexBody K) (hW : W ⊆ interior K)
    {S : Set E} (hS : S ⊆ frontier K) (hNoT : NoLitTriple K S)
    {t i j k : E} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : hasArrow W t i j) (hjk : hasArrow W t j k) (hik : i ≠ k) :
    ¬ IsShortPair K i k := by
  intro hshort
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hshort.2
  have ha_eq : a = b + (2 : ℝ) • (i - k) := by
    have := eq_add_of_sub_eq hab
    rw [add_comm] at this
    exact this
  let u : E := (1 / 2 : ℝ) • (t + k - j + a) - i
  have h1 : i + u ∈ interior K := by
    have heq : i + u = (1 / 2 : ℝ) • (t + k - j) + (1 / 2 : ℝ) • a := by
      dsimp [u]; module
    rw [heq]
    exact hK.1.interior (hW hjk.2) ha (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ interior K :=
    hK.1.interior ha hb (by norm_num) (by norm_num) (by norm_num)
  have h2 : j + u ∈ interior K := by
    have heq : j + u = (1 / 2 : ℝ) • (t + j - i) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
      dsimp [u]
      have hba : b = a - (2 : ℝ) • (i - k) := by rw [ha_eq]; abel
      rw [hba]
      module
    rw [heq]
    exact hK.1.interior (hW hij.2) hmid (by norm_num) (by norm_num) (by norm_num)
  have h3 : k + u ∈ interior K := by
    have heq : k + u = (1 / 2 : ℝ) • (t + k - j) + (1 / 2 : ℝ) • b := by
      dsimp [u]
      have hba : b = a - (2 : ℝ) • (i - k) := by rw [ha_eq]; abel
      rw [hba]
      module
    rw [heq]
    exact hK.1.interior (hW hjk.2) hb (by norm_num) (by norm_num) (by norm_num)
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, add_zero] at h1
    exact (hS hi).2 h1
  rcases hNoT u i hi j hj k hk ⟨hu, 1, one_pos, by simpa using h1⟩
      ⟨hu, 1, one_pos, by simpa using h2⟩ ⟨hu, 1, one_pos, by simpa using h3⟩ with h | h | h
  · exact hij.1 h
  · exact hik h
  · exact hjk.1 h

/-- Short pairs form a matching: no label belongs to two distinct short pairs. -/
theorem short_pairs_disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {S : Set E} (hS : S ⊆ frontier K)
    (hNoT : NoLitTriple K S) {i j k : E}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : IsShortPair K i j) (hik : IsShortPair K i k) : j = k := by
  by_contra hjk
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hij.2
  obtain ⟨c, hc, d, hd, hcd⟩ := Set.mem_sub.mp hik.2
  have ha_eq : b = a - (2 : ℝ) • (i - j) := by
    have : a = b + (2 : ℝ) • (i - j) := by rw [add_comm]; exact eq_add_of_sub_eq hab
    rw [this]; abel
  have hc_eq : d = c - (2 : ℝ) • (i - k) := by
    have : c = d + (2 : ℝ) • (i - k) := by rw [add_comm]; exact eq_add_of_sub_eq hcd
    rw [this]; abel
  let u : E := (1 / 2 : ℝ) • (a + c) - i
  have h1 : i + u ∈ interior K := by
    have heq : i + u = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c := by dsimp [u]; module
    rw [heq]
    exact hK.1.interior ha hc (by norm_num) (by norm_num) (by norm_num)
  have h2 : j + u ∈ interior K := by
    have heq : j + u = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c := by dsimp [u]; rw [ha_eq]; module
    rw [heq]
    exact hK.1.interior hb hc (by norm_num) (by norm_num) (by norm_num)
  have h3 : k + u ∈ interior K := by
    have heq : k + u = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • d := by dsimp [u]; rw [hc_eq]; module
    rw [heq]
    exact hK.1.interior ha hd (by norm_num) (by norm_num) (by norm_num)
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, add_zero] at h1
    exact (hS hi).2 h1
  rcases hNoT u i hi j hj k hk ⟨hu, 1, one_pos, by simpa using h1⟩
      ⟨hu, 1, one_pos, by simpa using h2⟩ ⟨hu, 1, one_pos, by simpa using h3⟩ with h | h | h
  · exact hij.1 h
  · exact hik.1 h
  · exact hjk h

theorem step_predecessors {E : Type*} [AddCommGroup E] (W : Set E) (t x y k : E) :
    hasArrow W (t + y - x) k x ↔
      (k ≠ x ∧ ((k = y ∧ t ∈ W) ∨ (k ≠ y ∧ hasArrow W t k y))) := by
  unfold hasArrow
  have heq : t + y - x + x - k = t + y - k := by abel
  rw [heq]
  by_cases hky : k = y
  · subst hky
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    have : t + k - k = t := by abel
    rw [this]
  · simp [hky]

theorem step_light_persist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {S : Set E} (hS : S ⊆ frontier K)
    {t x y k : E} (hx : x ∈ S) (hy : y ∈ S) (hk : k ∈ S)
    (hs : t + y - x ∈ interior K) (hlight : hasLight K t k x) :
    hasLight K (t + y - x) k x := by
  rcases hlight with ⟨hkx, _, c, hc, hmem⟩
  refine ⟨hkx, ?_, c / (1 + c), div_pos hc (by positivity), ?_⟩
  · intro h0
    exact (hS hk).2 ((sub_eq_zero.mp h0) ▸ hs)
  · have hseg : x + (c / (1 + c)) • (t + y - x - k) ∈ openSegment ℝ (x + c • (t - k)) y := by
      have hne : (1 : ℝ) + c ≠ 0 := by positivity
      have hsum : (1 : ℝ) / (1 + c) + c / (1 + c) = 1 := by field_simp [hne]
      refine ⟨1 / (1 + c), c / (1 + c), by positivity, by positivity, hsum, ?_⟩
      have h1 : (1 / (1 + c)) * c = c / (1 + c) := by ring
      calc (1 / (1 + c)) • (x + c • (t - k)) + (c / (1 + c)) • y
          = (1 / (1 + c)) • x + ((1 / (1 + c)) * c) • (t - k) + (c / (1 + c)) • y := by
              rw [smul_add, smul_smul]
        _ = (1 / (1 + c)) • x + (c / (1 + c)) • (t - k) + (c / (1 + c)) • y := by rw [h1]
        _ = ((1 / (1 + c)) + (c / (1 + c))) • x + (c / (1 + c)) • (t + y - x - k) := by
              rw [add_smul, smul_sub, smul_sub, smul_sub, smul_add]
              abel
        _ = x + (c / (1 + c)) • (t + y - x - k) := by rw [hsum, one_smul]
    exact hK.1.openSegment_interior_closure_subset_interior hmem
      (subset_closure (hK.frontier_subset (hS hy))) hseg

theorem step_light_forbids_arrow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hW : W ⊆ interior K) {S : Set E} (hS : S ⊆ frontier K)
    (hNoT : NoLitTriple K S) {t x y k : E}
    (ht : t ∈ interior K) (hx : x ∈ S) (hy : y ∈ S) (hk : k ∈ S)
    (hxy : x ≠ y) (hky : k ≠ y) (hlight : hasLight K t k x) :
    ¬ hasArrow W (t + y - x) k x := by
  intro harrow
  have hmem : t + y - k ∈ interior K := by
    have heq : t + y - x + x - k = t + y - k := by abel
    rw [← heq]
    exact hW harrow.2
  have htk_ne : t - k ≠ 0 := fun h0 => (hS hk).2 ((sub_eq_zero.mp h0) ▸ ht)
  have hlight_y : hasLight K t k y := ⟨hky, htk_ne, 1, one_pos, by
    rw [one_smul]
    have : y + (t - k) = t + y - k := by abel
    rwa [this]⟩
  exact hxy (hasLight_unique hS hNoT ht hk hx hy hlight hlight_y)

theorem flag_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hK : IsConvexBody K) (hW : W ⊆ interior K)
    {S : Set E} (hS : S ⊆ frontier K) (hNoT : NoLitTriple K S)
    {s x y w : E} (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S)
    (hyx : hasArrow W s y x) (hwx : hasArrow W s w x)
    (hly : hasLight K (s + x - y) y x) (hlw : hasLight K (s + x - w) w x) : y = w := by
  by_contra hyw
  have hu : Illuminates K ((1 / 2 : ℝ) • ((s + x - y) - y) + (1 / 2 : ℝ) • ((s + x - w) - w)) x :=
    convex_illuminating_dirs hK.1 (hS hx) hK.isClosed hly.2 hlw.2
      (by norm_num) (by norm_num) (by norm_num)
  have hu_eq : (1 / 2 : ℝ) • ((s + x - y) - y) + (1 / 2 : ℝ) • ((s + x - w) - w) = s + x - y - w := by
    module
  rw [hu_eq] at hu
  have huy : Illuminates K (s + x - y - w) y := ⟨hu.1, 1, one_pos, by
    rw [one_smul]
    have : y + (s + x - y - w) = s + x - w := by abel
    rw [this]; exact hW hwx.2⟩
  have huw : Illuminates K (s + x - y - w) w := ⟨hu.1, 1, one_pos, by
    rw [one_smul]
    have : w + (s + x - y - w) = s + x - y := by abel
    rw [this]; exact hW hyx.2⟩
  rcases hNoT (s + x - y - w) x hx y hy w hw hu huy huw with h | h | h
  · exact hyx.1 h.symm
  · exact hwx.1 h.symm
  · exact hyw h

private theorem affine_strict_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (f : E →ᵃ[ℝ] ℝ)
    (hbounds : ∀ z ∈ K, 0 ≤ f z ∧ f z ≤ 1)
    (hnonconst : ∃ a b : E, f a ≠ f b) {p : E} (hp : p ∈ interior K) :
    0 < f p ∧ f p < 1 := by
  obtain ⟨a, b, hab⟩ := hnonconst
  have hlin_ne : f.linear (b - a) ≠ 0 := by
    intro h0
    have := f.map_vadd a (b - a)
    simp only [vadd_eq_add, sub_add_cancel, h0, zero_add] at this
    exact hab this.symm
  let v : E := if 0 < f.linear (b - a) then b - a else a - b
  have hv_pos : 0 < f.linear v := by
    dsimp [v]
    split_ifs with h
    · exact h
    · rw [show a - b = -(b - a) by abel, map_neg]
      have hlt : f.linear (b - a) < 0 := lt_of_le_of_ne (not_lt.mp h) hlin_ne
      linarith
  have hv_ne : v ≠ 0 := fun h0 => hv_pos.ne' (by rw [h0, map_zero])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let ε : ℝ := r / (2 * ‖v‖)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv_ne))
  have hε_norm : ε * ‖v‖ = r / 2 := by
    dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hv_ne]
  have hplus : p + ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le, hε_norm]
    exact half_lt_self hr
  have hminus : p - ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le, hε_norm]
    exact half_lt_self hr
  have h1 := (hbounds _ hplus).2
  have h2 := (hbounds _ hminus).1
  have hfplus : f (p + ε • v) = f p + ε * f.linear v := by
    simpa [vadd_eq_add, add_comm, smul_eq_mul] using f.map_vadd p (ε • v)
  have hfminus : f (p - ε • v) = f p - ε * f.linear v := by
    have : p - ε • v = ((-ε) • v) +ᵥ p := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [this, f.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]
    ring
  rw [hfplus] at h1
  rw [hfminus] at h2
  have hstep : 0 < ε * f.linear v := mul_pos hε hv_pos
  exact ⟨by linarith, by linarith⟩

theorem isShortPair_implies_eligible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y : E} (h : IsShortPair K x y) : IsEligible K x y := by
  refine ⟨h.1, fun f hbounds ⟨z, _, hz1⟩ hfx0 => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp h.2
  have hnc : ∃ p q : E, f p ≠ f q := ⟨x, z, by linarith⟩
  have ha' := affine_strict_interior f hbounds hnc ha
  have hb' := affine_strict_interior f hbounds hnc hb
  have hdiff : f a - f b = (2 : ℝ) * (f x - f y) := by
    have h1 : f a - f b = f.linear (a - b) := by
      have := f.map_vadd b (a - b)
      simp only [vadd_eq_add, sub_add_cancel] at this
      linarith
    have h2 : f x - f y = f.linear (x - y) := by
      have := f.map_vadd y (x - y)
      simp only [vadd_eq_add, sub_add_cancel] at this
      linarith
    rw [h1, hab, map_smul, smul_eq_mul, h2]
  linarith

theorem flagged_implies_eligible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {s x y : E} (hs : s ∈ interior K)
    (hlight : hasLight K (s + x - y) y x) : IsEligible K x y := by
  refine ⟨hlight.1.symm, fun f hbounds ⟨z, _, hz1⟩ hfx0 => ?_⟩
  rcases hlight with ⟨_, _, c, hc, hmem⟩
  have hnc : ∃ p q : E, f p ≠ f q := ⟨x, z, by linarith⟩
  have hs' := affine_strict_interior f hbounds hnc hs
  have hm' := affine_strict_interior f hbounds hnc hmem
  have hval : f (x + c • (s + x - y - y)) = f x + c * (f s + f x - 2 * f y) := by
    have h1 : f (x + c • (s + x - y - y)) = f x + c * f.linear (s + x - y - y) := by
      simpa [vadd_eq_add, add_comm, smul_eq_mul] using f.map_vadd x (c • (s + x - y - y))
    have h2 : f.linear (s + x - y - y) = f.linear (s - y) + f.linear (x - y) := by
      rw [← map_add]; congr 1; abel
    have hsy : f s - f y = f.linear (s - y) := by
      have := f.map_vadd y (s - y)
      simp only [vadd_eq_add, sub_add_cancel] at this
      linarith
    have hxy : f x - f y = f.linear (x - y) := by
      have := f.map_vadd y (x - y)
      simp only [vadd_eq_add, sub_add_cancel] at this
      linarith
    rw [h1, h2, ← hsy, ← hxy]
    ring
  rw [hval, hfx0] at hm'
  have h2y : 2 * f y < f s := by nlinarith
  linarith

/-- Eligibility uniqueness (Lemma 4.1): a label `y` is eligible at at most one label `x` in `S`. -/
theorem eligible_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K) {S : Set E}
    (hS : S ⊆ frontier K) (hNoT : NoLitTriple K S) {x p y : E}
    (hx : x ∈ S) (hp : p ∈ S) (hy : y ∈ S)
    (hxy : IsEligible K x y) (hpy : IsEligible K p y) : x = p := by
  by_contra hxp
  -- Separate the diagonal subspace `D` from the open convex set `U = (int K - x) × (int K - p) × (int K - y)`.
  let D : Set (E × E × E) := {q | q.1 = q.2.1 ∧ q.1 = q.2.2}
  let Ux : Set E := (fun t => t - x) '' interior K
  let Up : Set E := (fun t => t - p) '' interior K
  let Uy : Set E := (fun t => t - y) '' interior K
  let U : Set (E × E × E) := Ux ×ˢ (Up ×ˢ Uy)
  have hD_conv : Convex ℝ D := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨ha1, ha2⟩ ⟨b₁, b₂, b₃⟩ ⟨hb1, hb2⟩ c d _ _ _
    dsimp [D] at ha1 ha2 hb1 hb2 ⊢
    exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
  have hU_conv : Convex ℝ U := by
    have h1 : Convex ℝ Ux := hK.1.interior.affine_image (AffineMap.id ℝ E - AffineMap.const ℝ E x)
    have h2 : Convex ℝ Up := hK.1.interior.affine_image (AffineMap.id ℝ E - AffineMap.const ℝ E p)
    have h3 : Convex ℝ Uy := hK.1.interior.affine_image (AffineMap.id ℝ E - AffineMap.const ℝ E y)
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
    have hx' : x + u₁ ∈ interior K := by
      have : x + u₁ = t₁ := by rw [← htu₁]; abel
      rwa [this]
    have hp' : p + u₁ ∈ interior K := by
      have : p + u₁ = t₂ := by rw [← htu₂]; abel
      rwa [this]
    have hy' : y + u₁ ∈ interior K := by
      have : y + u₁ = t₃ := by rw [← htu₃]; abel
      rwa [this]
    have hu_ne : u₁ ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hx'
      exact (hS hx).2 hx'
    rcases hNoT u₁ x hx p hp y hy ⟨hu_ne, 1, one_pos, by simpa using hx'⟩
        ⟨hu_ne, 1, one_pos, by simpa using hp'⟩ ⟨hu_ne, 1, one_pos, by simpa using hy'⟩ with h | h | h
    · exact hxp h
    · exact hxy.1 h
    · exact hpy.1 h
  obtain ⟨L₀, r₀, hUr₀, hDr₀⟩ := geometric_hahn_banach_open hU_conv hU_open hD_conv hdisj.symm
  let L : E × E × E →L[ℝ] ℝ := -L₀
  let r : ℝ := -r₀
  have hUr : ∀ b ∈ U, r < L b := fun b hb => by
    change -r₀ < -L₀ b; linarith [hUr₀ b hb]
  have hDr : ∀ a ∈ D, L a ≤ r := fun a ha => by
    change -L₀ a ≤ -r₀; linarith [hDr₀ a ha]
  -- Since `D` is a subspace, `L` vanishes identically on `D` and `r ≥ 0`.
  have hLD : ∀ u : E, L (u, u, u) = 0 := by
    intro u
    by_contra hne
    let c : ℝ := (|r| + 1) / L (u, u, u)
    have hmem : (c • u, c • u, c • u) ∈ D := ⟨rfl, rfl⟩
    have hle := hDr _ hmem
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
  have hpos_int : ∀ t₁ ∈ interior K, ∀ t₂ ∈ interior K, ∀ t₃ ∈ interior K,
      0 < L₁ (t₁ - x) + L₂ (t₂ - p) + L₃ (t₃ - y) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have hmem : (t₁ - x, t₂ - p, t₃ - y) ∈ U := ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩, ⟨t₃, ht₃, rfl⟩⟩
    have hgt := hUr _ hmem
    rw [hL_split] at hgt
    linarith
  have hcl : closure (interior K) = K := by
    apply Set.Subset.antisymm
    · exact hK.isClosed.closure_subset_iff.mpr interior_subset
    · intro z hz
      obtain ⟨q₀, hq₀⟩ := hK.2.2
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (1 / 2 : ℝ) (ε / (2 * (‖q₀ - z‖ + 1)))
      have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - δ) • z + δ • q₀, ?_, ?_⟩
      · exact hK.1.openSegment_interior_closure_subset_interior hq₀ (subset_closure hz)
          ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
      · rw [dist_eq_norm]
        have hsub' : z - ((1 - δ) • z + δ • q₀) = (-δ) • (q₀ - z) := by
          rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
        rw [hsub', norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
        calc δ * ‖q₀ - z‖ ≤ (ε / (2 * (‖q₀ - z‖ + 1))) * ‖q₀ - z‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < (ε / (2 * (‖q₀ - z‖ + 1))) * (‖q₀ - z‖ + 1) := by gcongr; linarith
          _ = ε / 2 := by field_simp [show ‖q₀ - z‖ + 1 ≠ 0 by positivity]
          _ < ε := half_lt_self hε
  have hnonneg_K : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ t₃ ∈ K,
      0 ≤ L₁ (t₁ - x) + L₂ (t₂ - p) + L₃ (t₃ - y) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    have hcont : Continuous fun q : E × E × E => L₁ (q.1 - x) + L₂ (q.2.1 - p) + L₃ (q.2.2 - y) :=
      ((L₁.continuous.comp (continuous_fst.sub continuous_const)).add
        (L₂.continuous.comp ((continuous_fst.comp continuous_snd).sub continuous_const))).add
        (L₃.continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
    have hmem : (t₁, t₂, t₃) ∈ closure (interior K ×ˢ (interior K ×ˢ interior K)) := by
      rw [closure_prod_eq, closure_prod_eq, hcl]
      exact ⟨ht₁, ht₂, ht₃⟩
    have hsub : interior K ×ˢ (interior K ×ˢ interior K) ⊆
        {q : E × E × E | 0 ≤ L₁ (q.1 - x) + L₂ (q.2.1 - p) + L₃ (q.2.2 - y)} := by
      rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
      exact (hpos_int a ha b hb c hc).le
    exact (isClosed_le continuous_const hcont).closure_subset_iff.mpr hsub hmem
  let C : ℝ := -(L₁ x + L₂ p + L₃ y)
  have hC_pos : 0 < C := by
    obtain ⟨q₀, hq₀⟩ := hK.2.2
    have h1 := hpos_int q₀ hq₀ q₀ hq₀ q₀ hq₀
    have h2 : L₁ (q₀ - x) + L₂ (q₀ - p) + L₃ (q₀ - y) = C := by
      simp only [map_sub, C]
      have := hsumL q₀
      linarith
    linarith
  have hxK : x ∈ K := hK.frontier_subset (hS hx)
  have hpK : p ∈ K := hK.frontier_subset (hS hp)
  have hyK : y ∈ K := hK.frontier_subset (hS hy)
  let g₁ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₁.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₁ x)
  let g₂ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₂.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₂ p)
  let g₃ : E →ᵃ[ℝ] ℝ := (C⁻¹ • L₃.toLinearMap).toAffineMap - AffineMap.const ℝ E (C⁻¹ * L₃ y)
  have hg₁_eq : ∀ z, g₁ z = L₁ (z - x) / C := fun z => by
    simp [g₁, map_sub, div_eq_inv_mul, mul_sub]
  have hg₂_eq : ∀ z, g₂ z = L₂ (z - p) / C := fun z => by
    simp [g₂, map_sub, div_eq_inv_mul, mul_sub]
  have hg₃_eq : ∀ z, g₃ z = L₃ (z - y) / C := fun z => by
    simp [g₃, map_sub, div_eq_inv_mul, mul_sub]
  have hg_sum : ∀ z, g₁ z + g₂ z + g₃ z = 1 := fun z => by
    rw [hg₁_eq, hg₂_eq, hg₃_eq]
    have hnum : L₁ (z - x) + L₂ (z - p) + L₃ (z - y) = C := by
      simp only [map_sub, C]
      have := hsumL z
      linarith
    calc L₁ (z - x) / C + L₂ (z - p) / C + L₃ (z - y) / C
        = (L₁ (z - x) + L₂ (z - p) + L₃ (z - y)) / C := by ring
      _ = C / C := by rw [hnum]
      _ = 1 := div_self hC_pos.ne'
  have hg₁_nn : ∀ z ∈ K, 0 ≤ g₁ z := fun z hz => by
    rw [hg₁_eq]
    have := hnonneg_K z hz p hpK y hyK
    simp only [sub_self, map_zero, add_zero] at this
    exact div_nonneg this hC_pos.le
  have hg₂_nn : ∀ z ∈ K, 0 ≤ g₂ z := fun z hz => by
    rw [hg₂_eq]
    have := hnonneg_K x hxK z hz y hyK
    simp only [sub_self, map_zero, zero_add, add_zero] at this
    exact div_nonneg this hC_pos.le
  have hg₃_nn : ∀ z ∈ K, 0 ≤ g₃ z := fun z hz => by
    rw [hg₃_eq]
    have := hnonneg_K x hxK p hpK z hz
    simp only [sub_self, map_zero, zero_add] at this
    exact div_nonneg this hC_pos.le
  have hg₁_le1 : ∀ z ∈ K, g₁ z ≤ 1 := fun z hz => by
    have := hg_sum z; have := hg₂_nn z hz; have := hg₃_nn z hz; linarith
  have hg₂_le1 : ∀ z ∈ K, g₂ z ≤ 1 := fun z hz => by
    have := hg_sum z; have := hg₁_nn z hz; have := hg₃_nn z hz; linarith
  have hg₁_y : g₁ y < 1 / 2 := by
    have hcont : Continuous g₁ := by
      have : (g₁ : E → ℝ) = fun z => L₁ (z - x) / C := funext hg₁_eq
      rw [this]
      exact (L₁.continuous.comp (continuous_id.sub continuous_const)).div_const C
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont.continuousOn
    by_cases hM : g₁ z₁ = 0
    · have hle : g₁ y ≤ 0 := hM ▸ hz₁max hyK
      linarith
    · have hMpos : 0 < g₁ z₁ := lt_of_le_of_ne (hg₁_nn z₁ hz₁K) (Ne.symm hM)
      have hMle1 : g₁ z₁ ≤ 1 := hg₁_le1 z₁ hz₁K
      let f₁ : E →ᵃ[ℝ] ℝ := ((g₁ z₁)⁻¹ • g₁.linear).toAffineMap + AffineMap.const ℝ E ((g₁ z₁)⁻¹ * g₁ 0)
      have hf₁_eq : ∀ z, f₁ z = g₁ z / g₁ z₁ := fun z => by
        have hlin : g₁ z = g₁.linear z + g₁ 0 := by
          simpa [vadd_eq_add] using g₁.map_vadd 0 z
        simp [f₁, hlin, div_eq_inv_mul, mul_add]
      have hf₁_lt : f₁ y < 1 / 2 := hxy.2 f₁
        (fun z hz => by
          rw [hf₁_eq]
          exact ⟨div_nonneg (hg₁_nn z hz) hMpos.le, (div_le_one hMpos).mpr (hz₁max hz)⟩)
        ⟨z₁, hz₁K, by rw [hf₁_eq, div_self hMpos.ne']⟩
        (by rw [hf₁_eq, hg₁_eq, sub_self, map_zero, zero_div, zero_div])
      rw [hf₁_eq, div_lt_iff₀ hMpos] at hf₁_lt
      nlinarith
  have hg₂_y : g₂ y < 1 / 2 := by
    have hcont : Continuous g₂ := by
      have : (g₂ : E → ℝ) = fun z => L₂ (z - p) / C := funext hg₂_eq
      rw [this]
      exact (L₂.continuous.comp (continuous_id.sub continuous_const)).div_const C
    obtain ⟨z₂, hz₂K, hz₂max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont.continuousOn
    by_cases hM : g₂ z₂ = 0
    · have hle : g₂ y ≤ 0 := hM ▸ hz₂max hyK
      linarith
    · have hMpos : 0 < g₂ z₂ := lt_of_le_of_ne (hg₂_nn z₂ hz₂K) (Ne.symm hM)
      have hMle1 : g₂ z₂ ≤ 1 := hg₂_le1 z₂ hz₂K
      let f₂ : E →ᵃ[ℝ] ℝ := ((g₂ z₂)⁻¹ • g₂.linear).toAffineMap + AffineMap.const ℝ E ((g₂ z₂)⁻¹ * g₂ 0)
      have hf₂_eq : ∀ z, f₂ z = g₂ z / g₂ z₂ := fun z => by
        have hlin : g₂ z = g₂.linear z + g₂ 0 := by
          simpa [vadd_eq_add] using g₂.map_vadd 0 z
        simp [f₂, hlin, div_eq_inv_mul, mul_add]
      have hf₂_lt : f₂ y < 1 / 2 := hpy.2 f₂
        (fun z hz => by
          rw [hf₂_eq]
          exact ⟨div_nonneg (hg₂_nn z hz) hMpos.le, (div_le_one hMpos).mpr (hz₂max hz)⟩)
        ⟨z₂, hz₂K, by rw [hf₂_eq, div_self hMpos.ne']⟩
        (by rw [hf₂_eq, hg₂_eq, sub_self, map_zero, zero_div, zero_div])
      rw [hf₂_eq, div_lt_iff₀ hMpos] at hf₂_lt
      nlinarith
  have hg₃_y : g₃ y = 0 := by rw [hg₃_eq, sub_self, map_zero, zero_div]
  have hsum_y := hg_sum y
  linarith

section MissingCountIdentities

theorem outgoing_arrow_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set E} (hW : W ⊆ interior K) {S T : Finset E}
    (hS : (S : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    {t : E} (ht : t ∈ W) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, if t + j - i ∈ W then (1 : ℝ) else 0) +
      (missingCount W T t : ℝ) = (T.card : ℝ) := by
  have h_each : ∀ i ∈ T,
      (∑ j ∈ T.erase i, if t + j - i ∈ W then (1 : ℝ) else 0) +
        (if ∀ j ∈ T.erase i, t + j - i ∉ W then (1 : ℝ) else 0) = 1 := by
    intro i hi
    by_cases hex : ∃ j ∈ T.erase i, t + j - i ∈ W
    · obtain ⟨j₀, hj₀, hmem⟩ := hex
      have hnot : ¬ (∀ j ∈ T.erase i, t + j - i ∉ W) := fun h => h j₀ hj₀ hmem
      rw [if_neg hnot, add_zero]
      rw [Finset.sum_eq_single j₀]
      · simp [hmem]
      · intro j hj hne
        rw [if_neg]
        intro hjmem
        have hj₀T : j₀ ∈ T := Finset.mem_of_mem_erase hj₀
        have hjT : j ∈ T := Finset.mem_of_mem_erase hj
        have h1 : hasArrow W t i j₀ := ⟨(Finset.ne_of_mem_erase hj₀).symm, hmem⟩
        have h2 : hasArrow W t i j := ⟨(Finset.ne_of_mem_erase hj).symm, hjmem⟩
        exact hne (hasArrow_unique hW hS hNoT ht (hTS hi) (hTS hjT) (hTS hj₀T) h2 h1)
      · intro hnotmem; exact absurd hj₀ hnotmem
    · push Not at hex
      rw [if_pos hex]
      have hzero : ∑ j ∈ T.erase i, (if t + j - i ∈ W then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
      rw [hzero, zero_add]
  have hsum : ∑ i ∈ T, ((∑ j ∈ T.erase i, if t + j - i ∈ W then (1 : ℝ) else 0) +
      (if ∀ j ∈ T.erase i, t + j - i ∉ W then (1 : ℝ) else 0)) = ∑ _i ∈ T, (1 : ℝ) :=
    Finset.sum_congr rfl h_each
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hmiss : (missingCount W T t : ℝ) =
      ∑ i ∈ T, if ∀ j ∈ T.erase i, t + j - i ∉ W then (1 : ℝ) else 0 := by
    unfold missingCount
    rw [Finset.sum_boole]
  linarith

theorem finite_pair_sum_eq_missing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S T F : Finset E}
    (hS : (S : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (S : Set E)) (hTS : T ⊆ S)
    (hF : (F : Set E) ⊆ interior K) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ)) +
      (∑ t ∈ F, (missingCount (F : Set E) T t : ℝ)) =
      (T.card : ℝ) * (F.card : ℝ) := by
  have hcard_eq : ∀ i j : E,
      (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ) =
        ∑ t ∈ F, if t + j - i ∈ (F : Set E) then (1 : ℝ) else 0 := by
    intro i j
    have hbij : ((F.image (· + i)) ∩ (F.image (· + j))).card =
        (F.filter (fun t => t + j - i ∈ (F : Set E))).card := by
      refine Finset.card_bij (fun z _ => z - j) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        obtain ⟨s, hsF, hsi⟩ := Finset.mem_image.mp hz1
        obtain ⟨t, htF, htj⟩ := Finset.mem_image.mp hz2
        have hzj : z - j = t := by rw [← htj]; abel
        rw [Finset.mem_filter, hzj]
        refine ⟨htF, ?_⟩
        have : t + j - i = s := by
          have : t + j = s + i := htj.trans hsi.symm
          rw [this]; abel
        rw [this]; exact hsF
      · intro z₁ _ z₂ _ h
        have := congr_arg (· + j) h
        simpa using this
      · intro t ht
        obtain ⟨htF, hmem⟩ := Finset.mem_filter.mp ht
        refine ⟨t + j, Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨t, htF, rfl⟩⟩, by abel⟩
        refine Finset.mem_image.mpr ⟨t + j - i, hmem, by abel⟩
    rw [hbij, Finset.sum_boole]
  calc (∑ i ∈ T, ∑ j ∈ T.erase i, (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ)) +
        ∑ t ∈ F, (missingCount (F : Set E) T t : ℝ)
      = (∑ i ∈ T, ∑ j ∈ T.erase i, ∑ t ∈ F, if t + j - i ∈ (F : Set E) then (1 : ℝ) else 0) +
        ∑ t ∈ F, (missingCount (F : Set E) T t : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcard_eq i j
    _ = ∑ t ∈ F, ((∑ i ∈ T, ∑ j ∈ T.erase i, if t + j - i ∈ (F : Set E) then (1 : ℝ) else 0) +
          (missingCount (F : Set E) T t : ℝ)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ _t ∈ F, (T.card : ℝ) :=
          Finset.sum_congr rfl fun t ht => by
            convert outgoing_arrow_sum_eq hF hS hNoT hTS ht
    _ = (T.card : ℝ) * (F.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem pairOverlap_eq_lintegral_indicator {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    (i j : Fin d → ℝ) :
    pairOverlap K i j * (volume K).toReal =
      ∫ t in interior K, (if t + j - i ∈ interior K then (1 : ℝ) else 0) := by
  have hKpos := hK.volume_toReal_pos
  unfold pairOverlap
  rw [div_mul_cancel₀ _ hKpos.ne']
  have hvol_eq : volume ((K + {i}) ∩ (K + {j})) =
      volume ((interior K + {i}) ∩ (interior K + {j})) := by
    apply le_antisymm
    · have hsub : (K + {i}) ∩ (K + {j}) ⊆
          ((interior K + {i}) ∩ (interior K + {j})) ∪
            ((frontier K + {i}) ∪ (frontier K + {j})) := by
        rintro z ⟨⟨a, ha, i', hi', hzi⟩, ⟨b, hb, j', hj', hzj⟩⟩
        rw [Set.mem_singleton_iff] at hi' hj'
        rw [hi'] at hzi
        rw [hj'] at hzj
        by_cases hai : a ∈ interior K
        · by_cases hbi : b ∈ interior K
          · exact Or.inl ⟨⟨a, hai, i, rfl, hzi⟩, ⟨b, hbi, j, rfl, hzj⟩⟩
          · refine Or.inr (Or.inr ⟨b, ?_, j, rfl, hzj⟩)
            rw [hK.frontier_eq_sdiff]; exact ⟨hb, hbi⟩
        · refine Or.inr (Or.inl ⟨a, ?_, i, rfl, hzi⟩)
          rw [hK.frontier_eq_sdiff]; exact ⟨ha, hai⟩
      have hnull : volume ((frontier K + {i}) ∪ (frontier K + {j})) = 0 := by
        have htr : ∀ v : Fin d → ℝ, volume (frontier K + {v}) = 0 := fun v => by
          have : frontier K + {v} = (fun t => t + (-v)) ⁻¹' frontier K := by
            ext z; simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_preimage]
            constructor
            · rintro ⟨a, ha, _, rfl, rfl⟩; simpa using ha
            · intro hz; exact ⟨z + (-v), hz, v, rfl, by abel⟩
          rw [this, measure_preimage_add_right, hK.volume_frontier_zero]
        exact measure_mono_null (Set.Subset.rfl) (by
          exact le_antisymm ((measure_union_le _ _).trans (by rw [htr i, htr j, add_zero])) bot_le)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
    · exact measure_mono (Set.inter_subset_inter
        (Set.add_subset_add interior_subset Set.Subset.rfl)
        (Set.add_subset_add interior_subset Set.Subset.rfl))
  rw [hvol_eq]
  have hpre : (interior K + {i}) ∩ (interior K + {j}) =
      (fun z => z + (-j)) ⁻¹' (interior K ∩ {t | t + j - i ∈ interior K}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_add, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨a, ha, i', hi', hzi⟩, ⟨b, hb, j', hj', hzj⟩⟩
      rw [hi'] at hzi
      rw [hj'] at hzj
      have h1 : z + (-j) = b := by rw [← hzj]; abel
      rw [h1]
      refine ⟨hb, ?_⟩
      have h2 : b + j - i = a := by
        have : b + j = a + i := hzj.trans hzi.symm
        rw [this]; abel
      rwa [h2]
    · rintro ⟨hb, ha⟩
      refine ⟨⟨z + (-j) + j - i, ha, i, rfl, by abel⟩, ⟨z + (-j), hb, j, rfl, by abel⟩⟩
  rw [hpre, measure_preimage_add_right]
  have hopen : IsOpen {t : Fin d → ℝ | t + j - i ∈ interior K} :=
    isOpen_interior.preimage ((continuous_id.add continuous_const).sub continuous_const)
  have hmeas : MeasurableSet {t : Fin d → ℝ | t + j - i ∈ interior K} := hopen.measurableSet
  have hfn : (fun t : Fin d → ℝ => if t + j - i ∈ interior K then (1 : ℝ) else 0) =
      Set.indicator {t | t + j - i ∈ interior K} (fun _ => (1 : ℝ)) := by
    ext t; simp [Set.indicator]
  rw [hfn, setIntegral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm]
  rfl

theorem pairOverlapSum_eq_missing_expectation {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S) :
    (T.card : ℝ) - 2 * pairOverlapSum K T =
      (∫ t in interior K, (missingCount (interior K) T t : ℝ)) / (volume K).toReal := by
  have hKpos := hK.volume_toReal_pos
  have hvol_int : (volume (interior K)).toReal = (volume K).toReal := by
    rw [hK.volume_interior_eq]
  have hint_ind : ∀ i j : Fin d → ℝ,
      IntegrableOn (fun t : Fin d → ℝ => if t + j - i ∈ interior K then (1 : ℝ) else 0)
        (interior K) volume := by
    intro i j
    have hopen : IsOpen {t : Fin d → ℝ | t + j - i ∈ interior K} :=
      isOpen_interior.preimage ((continuous_id.add continuous_const).sub continuous_const)
    have hfn : (fun t : Fin d → ℝ => if t + j - i ∈ interior K then (1 : ℝ) else 0) =
        Set.indicator {t | t + j - i ∈ interior K} (fun _ => (1 : ℝ)) := by
      ext t; simp [Set.indicator]
    rw [hfn]
    refine (integrableOn_const (by rw [hK.volume_interior_eq]; exact hK.volume_lt_top.ne)).indicator
      hopen.measurableSet
  have hint_fsum : ∀ (A : Finset (Fin d → ℝ)) (f : (Fin d → ℝ) → (Fin d → ℝ) → ℝ),
      (∀ a ∈ A, IntegrableOn (f a) (interior K) volume) →
      IntegrableOn (fun t => ∑ a ∈ A, f a t) (interior K) volume := by
    intro A f hf
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      have hfun : (fun t => ∑ x ∈ insert a A, f x t) = fun t => f a t + ∑ x ∈ A, f x t := by
        ext t; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hint_int_fsum : ∀ (A : Finset (Fin d → ℝ)) (f : (Fin d → ℝ) → (Fin d → ℝ) → ℝ),
      (∀ a ∈ A, IntegrableOn (f a) (interior K) volume) →
      (∫ t in interior K, ∑ a ∈ A, f a t) = ∑ a ∈ A, ∫ t in interior K, f a t := by
    intro A f hf
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      have hfun : (fun t => ∑ x ∈ insert a A, f x t) = fun t => f a t + ∑ x ∈ A, f x t := by
        ext t; exact Finset.sum_insert ha
      have h1 : IntegrableOn (f a) (interior K) volume := hf a (Finset.mem_insert_self _ _)
      have h2 : IntegrableOn (fun t => ∑ x ∈ A, f x t) (interior K) volume :=
        hint_fsum A f fun x hx => hf x (Finset.mem_insert_of_mem hx)
      rw [hfun, integral_add h1 h2, Finset.sum_insert ha,
        ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]
  have hint_sum : IntegrableOn
      (fun t : Fin d → ℝ => ∑ i ∈ T, ∑ j ∈ T.erase i, if t + j - i ∈ interior K then (1 : ℝ) else 0)
      (interior K) volume :=
    hint_fsum T (fun i t => ∑ j ∈ T.erase i, if t + j - i ∈ interior K then (1 : ℝ) else 0)
      fun i _ => hint_fsum (T.erase i) (fun j t => if t + j - i ∈ interior K then (1 : ℝ) else 0)
        fun j _ => hint_ind i j
  have hint_const : IntegrableOn (fun _ : Fin d → ℝ => (T.card : ℝ)) (interior K) volume :=
    integrableOn_const (by rw [hK.volume_interior_eq]; exact hK.volume_lt_top.ne)
  have hmiss_eq : Set.EqOn
      (fun t : Fin d → ℝ => (missingCount (interior K) T t : ℝ))
      (fun t : Fin d → ℝ => (T.card : ℝ) -
        ∑ i ∈ T, ∑ j ∈ T.erase i, if t + j - i ∈ interior K then (1 : ℝ) else 0)
      (interior K) := by
    intro t ht
    have h : (∑ i ∈ T, ∑ j ∈ T.erase i, if t + j - i ∈ interior K then (1 : ℝ) else 0) +
        (missingCount (interior K) T t : ℝ) = (T.card : ℝ) := by
      convert outgoing_arrow_sum_eq Set.Subset.rfl hS hNoT hTS ht
    dsimp only
    linarith
  have hInt : (∫ t in interior K, (missingCount (interior K) T t : ℝ)) =
      (T.card : ℝ) * (volume K).toReal - 2 * pairOverlapSum K T * (volume K).toReal := by
    rw [setIntegral_congr_fun isOpen_interior.measurableSet hmiss_eq,
      integral_sub hint_const hint_sum, setIntegral_const, smul_eq_mul,
      Measure.real_def, hvol_int, mul_comm (volume K).toReal]
    congr 1
    rw [hint_int_fsum T _ (fun i _ => hint_fsum (T.erase i) _ fun j _ => hint_ind i j)]
    have hpair : 2 * pairOverlapSum K T * (volume K).toReal =
        ∑ i ∈ T, ∑ j ∈ T.erase i, pairOverlap K i j * (volume K).toReal := by
      unfold pairOverlapSum
      have h2 : 2 * (1 / 2 * ∑ i ∈ T, ∑ j ∈ T.erase i, pairOverlap K i j) * (volume K).toReal =
          (∑ i ∈ T, ∑ j ∈ T.erase i, pairOverlap K i j) * (volume K).toReal := by ring
      rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [hpair]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint_int_fsum (T.erase i) _ (fun j _ => hint_ind i j)]
    refine Finset.sum_congr rfl fun j _ => (pairOverlap_eq_lintegral_indicator hK i j).symm
  rw [hInt]
  field_simp [hKpos.ne']

end MissingCountIdentities

end PairOverlaps.Steps
