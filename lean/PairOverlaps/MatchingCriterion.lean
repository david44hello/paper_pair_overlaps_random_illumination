-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.FiniteCount
public import PairOverlaps.Edmonds
public import PairOverlaps.Triple
public import Mathlib.Tactic

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.MatchingCriterion

set_option maxHeartbeats 1200000

private abbrev Pt (d : ℕ) := Fin d → ℝ

section Weights

variable {α : Type*}

private noncomputable def weight (w : α → α → ℝ) (T : Finset α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, w a b

private theorem weight_congr {w v : α → α → ℝ} {T : Finset α}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → w a b = v a b) :
    weight w T = weight v T := by
  unfold weight
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact h a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

private theorem weight_mono {w v : α → α → ℝ} {T : Finset α}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → w a b ≤ v a b) :
    weight w T ≤ weight v T := by
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  exact h a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

private theorem weight_strict_mono {w v : α → α → ℝ} {T : Finset α}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → w a b ≤ v a b)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (hlt : w x y < v x y) :
    weight w T < weight v T := by
  unfold weight
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Finset.sum_lt_sum
  · intro a ha
    apply Finset.sum_le_sum
    intro b hb
    exact h a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm
  · refine ⟨x, hx, Finset.sum_lt_sum ?_ ?_⟩
    · intro b hb
      exact h x hx b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm
    · exact ⟨y, Finset.mem_erase.mpr ⟨hne.symm, hy⟩, hlt⟩

private theorem weight_nonneg {w : α → α → ℝ} {T : Finset α}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 ≤ w a b) :
    0 ≤ weight w T := by
  unfold weight
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro b hb
  exact h a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

private theorem weight_singleton (w : α → α → ℝ) (a : α) :
    weight w {a} = 0 := by
  simp [weight]

private theorem weight_pair {w : α → α → ℝ} (hsym : ∀ a b, w a b = w b a)
    {a b : α} (hab : a ≠ b) :
    weight w {a, b} = w a b := by
  have h₁ : ({a, b} : Finset α).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have h₂ : ({a, b} : Finset α).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  unfold weight
  rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
    h₁, h₂, Finset.sum_singleton, Finset.sum_singleton, hsym b a]
  ring

private theorem weight_insert {w : α → α → ℝ} (hsym : ∀ a b, w a b = w b a)
    {T : Finset α} {x : α} (hx : x ∉ T) :
    weight w (insert x T) = weight w T + ∑ y ∈ T, w x y := by
  have hrow : ∀ a ∈ T, (∑ b ∈ (insert x T).erase a, w a b) =
      w x a + ∑ b ∈ T.erase a, w a b := by
    intro a ha
    have hax : a ≠ x := by
      rintro rfl
      exact hx ha
    have he : (insert x T).erase a = insert x (T.erase a) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    rw [he, Finset.sum_insert (by simp [hx]), hsym a x]
  unfold weight
  rw [Finset.sum_insert hx, Finset.erase_insert hx,
    Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  ring

private theorem weight_triple {w : α → α → ℝ} (hsym : ∀ a b, w a b = w b a)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    weight w {a, b, c} = w a b + w a c + w b c := by
  rw [weight_insert hsym (by simp [hab, hac]),
    weight_pair hsym hbc, Finset.sum_insert (by simpa using hbc),
    Finset.sum_singleton]
  ring

private theorem weight_smul (c : ℝ) (w : α → α → ℝ) (T : Finset α) :
    weight (fun a b => c * w a b) T = c * weight w T := by
  unfold weight
  simp only [← Finset.mul_sum]
  ring

private theorem weight_sum {β : Type*} (I : Finset β) (p : β → ℝ)
    (w : β → α → α → ℝ) (T : Finset α) :
    weight (fun a b => ∑ i ∈ I, p i * w i a b) T =
      ∑ i ∈ I, p i * weight (w i) T := by
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih, ← weight_smul]
    unfold weight
    simp only [Finset.sum_add_distrib, mul_add]

private theorem weight_full {w : α → α → ℝ} (hd : ∀ a, w a a = 0)
    (T : Finset α) :
    weight w T = (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T, w a b := by
  unfold weight
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  simpa [hd] using Finset.sum_erase_add T (w a) ha

private theorem weight_union {w : α → α → ℝ} (hs : ∀ a b, w a b = w b a)
    (hd : ∀ a, w a a = 0) {A B : Finset α} (hab : Disjoint A B)
    (hz : ∀ a ∈ A, ∀ b ∈ B, w a b = 0) :
    weight w (A ∪ B) = weight w A + weight w B := by
  rw [weight_full hd, weight_full hd, weight_full hd, Finset.sum_union hab]
  have hA : ∀ a ∈ A, (∑ b ∈ A ∪ B, w a b) = ∑ b ∈ A, w a b := by
    intro a ha
    rw [Finset.sum_union hab, Finset.sum_eq_zero (s := B) (hz a ha), add_zero]
  have hB : ∀ b ∈ B, (∑ a ∈ A ∪ B, w b a) = ∑ a ∈ B, w b a := by
    intro b hb
    rw [Finset.sum_union hab]
    have h : ∑ a ∈ A, w b a = 0 :=
      Finset.sum_eq_zero fun a ha => (hs b a).trans (hz a ha b hb)
    rw [h, zero_add]
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, mul_add]

private theorem degree_subset {w : α → α → ℝ} {S T : Finset α}
    (hn : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ w a b)
    (hd : ∀ a ∈ S, ∑ b ∈ S.erase a, w a b ≤ 1)
    (hTS : T ⊆ S) {a : α} (ha : a ∈ T) :
    ∑ b ∈ T.erase a, w a b ≤ 1 := by
  refine le_trans ?_ (hd a (hTS ha))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro b hb
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hb).1, hTS (Finset.mem_erase.mp hb).2⟩
  · intro b hb _
    exact hn a (hTS ha) b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm

private theorem weight_even_bound {w : α → α → ℝ} {T : Finset α}
    (hd : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ 1) :
    weight w T ≤ (T.card : ℝ) / 2 := by
  have h := Finset.sum_le_sum hd
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold weight
  linarith

private theorem exists_positive_of_average_gt {β : Type*}
    {I : Finset β} {p f : β → ℝ}
    (hn : ∀ i ∈ I, 0 ≤ p i) (hp : ∑ i ∈ I, p i = 1)
    {c : ℝ} (h : c < ∑ i ∈ I, p i * f i) :
    ∃ i ∈ I, 0 < p i ∧ c < f i := by
  by_contra! hneg
  have hle : ∑ i ∈ I, p i * f i ≤ ∑ i ∈ I, p i * c := by
    apply Finset.sum_le_sum
    intro i hi
    rcases (hn i hi).eq_or_lt with he | he
    · simp [← he]
    · exact mul_le_mul_of_nonneg_left (hneg i hi he) he.le
  rw [← Finset.sum_mul, hp, one_mul] at hle
  exact (not_le.mpr h) hle

private theorem exists_le_average {β : Type*} {I : Finset β} {p : β → ℝ}
    (hn : ∀ i ∈ I, 0 ≤ p i) (hp : ∑ i ∈ I, p i = 1) (f : β → ℝ) :
    ∃ i ∈ I, 0 < p i ∧ f i ≤ ∑ j ∈ I, p j * f j := by
  let c := ∑ j ∈ I, p j * f j
  by_contra! hneg
  have hpos : ∃ i ∈ I, 0 < p i := by
    by_contra! h
    have hzero : ∑ i ∈ I, p i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hn i hi)
    linarith
  obtain ⟨i, hi, hpi⟩ := hpos
  have hlt : ∑ j ∈ I, p j * c < ∑ j ∈ I, p j * f j := by
    apply Finset.sum_lt_sum
    · intro j hj
      rcases (hn j hj).eq_or_lt with he | he
      · simp [← he]
      · exact mul_le_mul_of_nonneg_left (hneg j hj he).le he.le
    · exact ⟨i, hi, mul_lt_mul_of_pos_left (hneg i hi hpi) hpi⟩
  rw [← Finset.sum_mul, hp, one_mul] at hlt
  exact lt_irrefl c hlt

end Weights

section PointInstances

private noncomputable abbrev pointDecEq (d : ℕ) : DecidableEq (Fin d → ℝ) :=
  fun a b => Classical.propDecidable (a = b)

attribute [local instance 2000] pointDecEq

private theorem pairWeight_eq {d : ℕ} (K : Set (Pt d)) (T : Finset (Pt d)) :
    pairOverlapSum K T = weight (pairOverlap K) T := by
  unfold pairOverlapSum weight
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun inst : DecidableEq (Pt d) =>
    ∑ b ∈ @Finset.erase (Pt d) inst T a, pairOverlap K a b)
    (Subsingleton.elim _ _)

private theorem critical_change {V : Type*} [Fintype V]
    {i j : DecidableEq V} {G : SimpleGraph V}
    (h : @IsFactorCritical V _ i G) : @IsFactorCritical V _ j G := by
  cases Subsingleton.elim i j
  exact h

section Geometry

variable {d : ℕ} {K : Set (Fin d → ℝ)} {S T : Finset (Fin d → ℝ)}

private theorem noTriple_subset (h : NoLitTriple K (S : Set (Pt d))) (ht : T ⊆ S) :
    NoLitTriple K (T : Set (Pt d)) := by
  intro u x hx y hy z hz
  exact h u x (ht hx) y (ht hy) z (ht hz)

private theorem overlap_symm (K : Set (Pt d)) (x y : Pt d) :
    pairOverlap K x y = pairOverlap K y x := by
  unfold pairOverlap
  rw [Set.inter_comm]

private theorem overlap_nonneg (K : Set (Pt d)) (x y : Pt d) :
    0 ≤ pairOverlap K x y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem triple_nonneg (K : Set (Pt d)) (x y z : Pt d) :
    0 ≤ tripleOverlap K x y z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem add_singleton_image {E : Type*} [Add E] (A : Set E) (x : E) :
    A + {x} = (fun t => t + x) '' A := by
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hb' : b = x := hb
    subst b
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, x, rfl, rfl⟩

private theorem mem_translate {E : Type*} [AddCommGroup E] {A : Set E} {x z : E} :
    z ∈ A + {x} ↔ z - x ∈ A := by
  rw [add_singleton_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨z - x, h, sub_add_cancel z x⟩

private theorem translate_open {E : Type*} [NormedAddCommGroup E]
    {A : Set E} (h : IsOpen A) (x : E) : IsOpen (A + {x}) := by
  have he : A + {x} = (fun z => z - x) ⁻¹' A := by
    ext z
    exact mem_translate
  rw [he]
  exact h.preimage (continuous_id.sub continuous_const)

private theorem translate_sub {E : Type*} [AddCommGroup E]
    {A B : Set E} (h : A ⊆ B) (x : E) : A + {x} ⊆ B + {x} := by
  intro z hz
  exact mem_translate.mpr (h (mem_translate.mp hz))

private theorem translate_volume (A : Set (Pt d)) (x : Pt d) :
    volume (A + {x}) = volume A := by
  have he : A + {x} = (fun z => -x + z) ⁻¹' A := by
    ext z
    rw [mem_translate]
    simp [sub_eq_add_neg, add_comm]
  rw [he, measure_preimage_add]

private theorem translate_ae (hK : IsConvexBody K) (x : Pt d) :
    K + {x} =ᵐ[volume] interior K + {x} := by
  have hzero : volume (frontier K + {x}) = 0 := by
    rw [translate_volume, hK.volume_frontier_zero]
  have hout : ∀ᵐ z ∂volume, z ∉ frontier K + {x} := by
    rw [ae_iff]
    apply measure_mono_null _ hzero
    intro z hz
    exact Classical.byContradiction hz
  filter_upwards [hout] with z hz
  refine ⟨fun h => ?_, fun h => translate_sub interior_subset x h⟩
  by_contra hnot
  apply hz
  rw [mem_translate, hK.frontier_eq_sdiff]
  exact ⟨mem_translate.mp h, fun h' => hnot (mem_translate.mpr h')⟩

private theorem overlap_interior (hK : IsConvexBody K) (x y : Pt d) :
    pairOverlap K x y =
      (volume ((interior K + {x}) ∩ (interior K + {y}))).toReal /
        (volume K).toReal := by
  unfold pairOverlap
  have he : (K + {x}) ∩ (K + {y}) =ᵐ[volume]
      (interior K + {x}) ∩ (interior K + {y}) := by
    filter_upwards [translate_ae hK x, translate_ae hK y] with z hx hy
    change (z ∈ K + {x} ∧ z ∈ K + {y}) ↔
      (z ∈ interior K + {x} ∧ z ∈ interior K + {y})
    apply and_congr
    · simpa only [eq_iff_iff] using hx
    · simpa only [eq_iff_iff] using hy
  rw [measure_congr he]

private theorem overlap_pos_iff (hK : IsConvexBody K)
    {x y : Pt d} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    0 < pairOverlap K x y ↔ AreCompatible K x y := by
  rw [overlap_interior hK, areCompatible_iff_inter_interior_nonempty hK hx hy hne,
    ← add_singleton_image, ← add_singleton_image]
  let A := (interior K + {x}) ∩ (interior K + {y})
  have hfin : volume A < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.inter_subset_left :
      A ⊆ interior K + {x})) ?_
    rw [translate_volume, hK.volume_interior_eq]
    exact hK.volume_lt_top
  change 0 < (volume A).toReal / (volume K).toReal ↔ A.Nonempty
  constructor
  · intro hp
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at hp
    simp at hp
  · intro ha
    have ho : IsOpen A :=
      (translate_open isOpen_interior x).inter (translate_open isOpen_interior y)
    exact div_pos (ENNReal.toReal_pos (ho.measure_pos volume ha).ne' hfin.ne)
      hK.volume_toReal_pos

private theorem overlap_zero_of_incompatible (hK : IsConvexBody K)
    {x y : Pt d} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (hn : ¬ AreCompatible K x y) :
    pairOverlap K x y = 0 := by
  exact le_antisymm (le_of_not_gt fun h => hn ((overlap_pos_iff hK hx hy hne).mp h))
    (overlap_nonneg K x y)

private theorem marked_positive (hK : IsConvexBody K)
    {x y z : Pt d} (hm : IsMarkedTriple K x y z) :
    0 < tripleOverlap K x y z := by
  let A := (interior K + {x}) ∩ (interior K + {y}) ∩ (interior K + {z})
  let B := (K + {x}) ∩ (K + {y}) ∩ (K + {z})
  have ho : IsOpen A :=
    ((translate_open isOpen_interior x).inter
      (translate_open isOpen_interior y)).inter (translate_open isOpen_interior z)
  have hs : A ⊆ B := by
    intro t ht
    exact ⟨⟨translate_sub interior_subset x ht.1.1,
      translate_sub interior_subset y ht.1.2⟩, translate_sub interior_subset z ht.2⟩
  have hp : 0 < volume B :=
    lt_of_lt_of_le (ho.measure_pos volume hm.2.2.2) (measure_mono hs)
  have hf : volume B < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show B ⊆ K + {x} from fun _ h => h.1.1)) ?_
    rw [translate_volume]
    exact hK.volume_lt_top
  exact div_pos (ENNReal.toReal_pos hp.ne' hf.ne) hK.volume_toReal_pos

private theorem no_translate_three (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    {x y z : Pt d} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ t : Pt d, ¬ (x + t ∈ interior K ∧ y + t ∈ interior K ∧ z + t ∈ interior K) := by
  rintro t ⟨htx, hty, htz⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact (hS hx).2 (by simpa using htx)
  have hix : Illuminates K t x := ⟨ht, 1, one_pos, by simpa using htx⟩
  have hiy : Illuminates K t y := ⟨ht, 1, one_pos, by simpa using hty⟩
  have hiz : Illuminates K t z := ⟨ht, 1, one_pos, by simpa using htz⟩
  rcases hn t x hx y hy z hz hix hiy hiz with h | h | h
  · exact hxy h
  · exact hxz h
  · exact hyz h

private theorem marked_three_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    (hc : S.card = 3)
    (hm : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, IsMarkedTriple K x y z) :
    pairOverlapSum K S < ((S.card : ℝ) - 1) / 2 := by
  obtain ⟨x, hx, y, hy, z, hz, hmark⟩ := hm
  have hp := marked_positive hK hmark
  obtain ⟨hxy, hxz, hyz, _⟩ := hmark
  have hsub : ({x, y, z} : Finset (Pt d)) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have he : ({x, y, z} : Finset (Pt d)) = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    simp [hc, hxy, hxz, hyz]
  have ht := (Triple.theorem_1_3_proof hd hK hxy hxz hyz
    (no_translate_three hS hn hx hy hz hxy hxz hyz)).1
  rw [pairWeight_eq, hc, ← he, weight_triple (overlap_symm K) hxy hxz hyz]
  norm_num
  linarith

private theorem finite_odd_volume (hK : IsConvexBody K)
    (hT : (T : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (T : Set (Pt d))) (ho : Odd T.card) :
    ((T.card : ℝ) + 1) / 2 ≤ volRatio K (T : Set (Pt d)) := by
  obtain ⟨p, hp⟩ := ho
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨μ, hμ, hm, hv⟩ := exists_uniform_measure_eq_volRatio hK
  have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
        0 * ((F.filter (fun t => t ∈ interior K)).card : ℝ) ≤
        ((F + T).card : ℝ) := by
    intro F hF
    rw [zero_mul, add_zero]
    exact_mod_cast FiniteCount.finite_odd_bound hK hT hn hp hF
  have h := MeasurePass.lemma_L_pass hne isOpen_interior.measurableSet
    isOpen_interior.measurableSet (Set.Subset.rfl : interior K ⊆ interior K)
    ((p + 1 : ℕ) : ℝ) 0 hfin μ hμ hm
  rw [hv T, zero_mul, add_zero] at h
  rw [hp]
  push_cast at h ⊢
  linarith

private theorem exists_three_of_card_gt_two {α : Type*} {C : Finset α}
    (hc : 2 < C.card) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have h₁ : 0 < (C.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h₁
  have h₂ : 0 < ((C.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h₂
  obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz'
  exact ⟨x, hx, y, hyC, z, hzC, hyx.symm, hzx.symm, hzy.symm⟩

private theorem lit_card_le_two (hn : NoLitTriple K (S : Set (Pt d)))
    {C : Finset (Pt d)} (hC : C ⊆ S) (hl : IsLitSet K (C : Set (Pt d))) :
    C.card ≤ 2 := by
  obtain ⟨u, hu⟩ := hl
  by_contra! hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := exists_three_of_card_gt_two hc
  rcases hn u x (hC hx) y (hC hy) z (hC hz) (hu x hx) (hu y hy) (hu z hz)
    with h | h | h
  · exact hxy h
  · exact hxz h
  · exact hyz h

private theorem minLights_card_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) :
    S.card ≤ 2 * minLights K (S : Set (Pt d)) := by
  have hdim : 1 ≤ Module.finrank ℝ (Pt d) := by
    simpa [Pt] using hd
  obtain ⟨U, hU, hu⟩ := exists_minLights_attained hdim hK
    (hS.trans hK.frontier_subset)
  let C : Pt d → Finset (Pt d) := fun u => S.filter (Illuminates K u)
  have hcov : S ⊆ U.biUnion C := by
    intro x hx
    obtain ⟨u, hmem, hi⟩ := hu x hx
    exact Finset.mem_biUnion.mpr ⟨u, hmem, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hcard : ∀ u ∈ U, (C u).card ≤ 2 := by
    intro u _
    apply lit_card_le_two hn (Finset.filter_subset _ _)
    exact ⟨u, fun x hx => (Finset.mem_filter.mp hx).2⟩
  calc
    S.card ≤ (U.biUnion C).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ U, (C u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 2 := Finset.sum_le_sum hcard
    _ = 2 * minLights K (S : Set (Pt d)) := by
      simp [hU, Nat.mul_comm]

private theorem odd_minLights_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) (ho : Odd S.card) :
    ((S.card : ℝ) + 1) / 2 ≤ (minLights K (S : Set (Pt d)) : ℝ) := by
  obtain ⟨p, hp⟩ := ho
  have hc := minLights_card_bound hd hK hS hn
  have h : S.card + 1 ≤ 2 * minLights K (S : Set (Pt d)) := by omega
  have hr : (S.card : ℝ) + 1 ≤ 2 * (minLights K (S : Set (Pt d)) : ℝ) := by
    exact_mod_cast h
  linarith

private theorem strict_odd_volume_compatible (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) (ho : Odd S.card)
    (he : (S : Set (Pt d)) ⊆ K.extremePoints ℝ)
    (hc : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y) :
    ((S.card : ℝ) + 1) / 2 < volRatio K (S : Set (Pt d)) := by
  have hconn : IsConnected (interior K) :=
    hK.convex.interior.isConnected hK.interior_nonempty
  obtain ⟨W, hW, hw, ⟨U, hu, heq⟩, hgain⟩ :=
    FiniteCount.proposition_13_1_proof hd hK he hn hc
      (Set.Subset.rfl : interior K ⊆ interior K) hconn
  let μ : Measure (Pt d) := (volume K)⁻¹ • volume.restrict (interior K)
  have hk0 := hK.volume_pos.ne'
  have hkf := hK.volume_lt_top.ne
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, hK.volume_interior_eq, ENNReal.inv_mul_cancel hk0 hkf]
  have hm : μ (interior K) = 1 := by
    simp [μ, Measure.restrict_apply isOpen_interior.measurableSet,
      hK.volume_interior_eq, ENNReal.inv_mul_cancel hk0 hkf]
  have hopenpos : ∀ V : Set (Pt d), IsOpen V → (V ∩ interior K).Nonempty →
      0 < μ V := by
    intro V hv hvn
    have hp := (hv.inter isOpen_interior).measure_pos volume hvn
    rw [show μ = (volume K)⁻¹ • volume.restrict (interior K) from rfl,
      Measure.smul_apply, Measure.restrict_apply hv.measurableSet]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hkf) hp.ne'
  have hsupp : interior K ∩ measureSupport μ = interior K := by
    apply Set.inter_eq_self_of_subset_left
    intro x hx V hv hxV
    exact hopenpos V hv ⟨x, hxV, hx⟩
  have hwopen : IsOpen W := heq.symm ▸ isOpen_interior.inter hu
  have hwpos : 0 < μ W := by
    apply hopenpos W hwopen
    obtain ⟨x, hx⟩ := hw
    exact ⟨x, hx, hW hx⟩
  have hwfin : μ W < ⊤ := by
    exact lt_of_le_of_lt (measure_mono hW) (by rw [hm]; simp)
  have hwr := ENNReal.toReal_pos hwpos.ne' hwfin.ne
  have hpos : 0 < ((2 : ℝ) ^ S.card)⁻¹ * (μ W).toReal :=
    mul_pos (by positivity) hwr
  have hupper : translateEnvelope μ (S : Set (Pt d)) ≤
      volRatio K (S : Set (Pt d)) := by
    let A := K + (S : Set (Pt d))
    let ν : Measure (Pt d) := (volume K)⁻¹ • volume.restrict A
    have hcompact : IsCompact A :=
      hK.isCompact.add S.finite_toSet.isCompact
    have hdom : ∀ x ∈ (S : Set (Pt d)), translateMeasure μ x ≤ ν := by
      intro x hx
      apply Measure.le_iff.mpr
      intro V hv
      have hmeas : Measurable (fun t : Pt d => t + x) :=
        (continuous_id.add continuous_const).measurable
      rw [translateMeasure, Measure.map_apply hmeas hv]
      change ((volume K)⁻¹ • volume.restrict (interior K))
          ((fun t => t + x) ⁻¹' V) ≤
        ((volume K)⁻¹ • volume.restrict A) V
      rw [Measure.smul_apply, Measure.smul_apply,
        Measure.restrict_apply (hmeas hv), Measure.restrict_apply hv]
      change (volume K)⁻¹ * volume (((fun t => t + x) ⁻¹' V) ∩ interior K) ≤
        (volume K)⁻¹ * volume (V ∩ A)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← translate_volume (((fun t => t + x) ⁻¹' V) ∩ interior K) x]
      apply measure_mono
      rw [add_singleton_image]
      rintro _ ⟨t, ⟨ht, hti⟩, rfl⟩
      exact ⟨ht, ⟨t, interior_subset hti, x, hx, rfl⟩⟩
    have hν : ν Set.univ = (volume K)⁻¹ * volume A := by
      simp [ν]
    have hle : sInf {r : ℝ≥0∞ | ∃ ν' : Measure (Pt d),
        (∀ x ∈ (S : Set (Pt d)), translateMeasure μ x ≤ ν') ∧
          ν' Set.univ = r} ≤ ν Set.univ :=
      sInf_le ⟨ν, hdom, rfl⟩
    have hνfin : ν Set.univ ≠ ⊤ := by
      rw [hν]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk0)
        hcompact.measure_lt_top.ne
    have hr := ENNReal.toReal_mono hνfin hle
    rw [hν, ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
    unfold translateEnvelope volRatio
    simpa [A, div_eq_mul_inv, mul_comm] using hr
  have hg := hgain μ hprob hm hsupp
  have hl := odd_minLights_bound hd hK hS hn ho
  linarith

private theorem strict_odd_volume (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) (ho : Odd S.card)
    (he : (S : Set (Pt d)) ⊆ K.extremePoints ℝ) (hc : 3 ≤ S.card) :
    ((S.card : ℝ) + 1) / 2 < volRatio K (S : Set (Pt d)) := by
  by_cases hp : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y
  · exact strict_odd_volume_compatible hd hK hS hn ho he hp
  · have ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → AreAntipodal K x y := by
      intro x hx y hy hxy
      apply (not_areCompatible_iff_areAntipodal hK (hS hx) (hS hy) hxy).mp
      exact fun h => hp ⟨x, hx, y, hy, h⟩
    obtain ⟨μ, hμ, hm, hv⟩ := exists_uniform_measure_eq_volRatio hK
    letI : IsProbabilityMeasure μ := hμ
    have hvol := translateEnvelope_eq_card_of_pairwise_antipodal hK
      (hS.trans hK.frontier_subset) ha μ hm
    rw [hv S] at hvol
    have hcr : (3 : ℝ) ≤ S.card := by exact_mod_cast hc
    linarith

private noncomputable def patch (K : Set (Pt d)) (x y : Pt d) : Set (Pt d) :=
  {t | t ∈ interior K ∧ y + (t - x) ∈ interior K}

private theorem patch_open (K : Set (Pt d)) (x y : Pt d) :
    IsOpen (patch K x y) := by
  exact isOpen_interior.inter
    (isOpen_interior.preimage
      (continuous_const.add (continuous_id.sub continuous_const)))

private theorem patch_volume (hK : IsConvexBody K) (x y : Pt d) :
    pairOverlap K x y = (volume (patch K x y)).toReal / (volume K).toReal := by
  have he : patch K x y + {y} = (interior K + {x}) ∩ (interior K + {y}) := by
    ext z
    rw [mem_translate, Set.mem_inter_iff, mem_translate, mem_translate]
    change (z - y ∈ interior K ∧ y + (z - y - x) ∈ interior K) ↔ _
    rw [show y + (z - y - x) = z - x by abel]
    exact and_comm
  rw [overlap_interior hK, ← he, translate_volume]

private theorem patch_disjoint (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) {x : Pt d} (hx : x ∈ S) :
    Set.PairwiseDisjoint (↑(S.erase x) : Set (Pt d)) (patch K x) := by
  intro y hy z hz hyz
  obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz
  change Disjoint (patch K x y) (patch K x z)
  rw [Set.disjoint_left]
  intro t hty htz
  apply no_translate_three hS hn hx hyS hzS hyx.symm hzx.symm hyz (t - x)
  exact ⟨by rw [show x + (t - x) = t by abel]; exact hty.1, hty.2, htz.2⟩

private theorem degree_formula (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) {x : Pt d} (hx : x ∈ S) :
    (∑ y ∈ S.erase x, pairOverlap K x y) =
      (volume (⋃ y ∈ S.erase x, patch K x y)).toReal / (volume K).toReal := by
  have hf : ∀ y ∈ S.erase x, volume (patch K x y) ≠ ⊤ := by
    intro y _
    exact (lt_of_le_of_lt
      (measure_mono (show patch K x y ⊆ K from fun _ h => interior_subset h.1))
      hK.volume_lt_top).ne
  rw [measure_biUnion_finset (patch_disjoint hS hn hx)
    (fun y _ => (patch_open K x y).measurableSet), ENNReal.toReal_sum hf,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => patch_volume hK x y

private theorem degree_le (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) {x : Pt d} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, pairOverlap K x y ≤ 1 := by
  rw [degree_formula hK hS hn hx, div_le_iff₀ hK.volume_toReal_pos, one_mul]
  apply ENNReal.toReal_mono hK.volume_lt_top.ne
  apply measure_mono
  apply Set.iUnion_subset
  intro y
  apply Set.iUnion_subset
  intro _
  exact fun _ h => interior_subset h.1

private theorem extreme_patch_gap (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    {x : Pt d} (hx : x ∈ S) (he : x ∈ K.extremePoints ℝ) :
    ∃ W : Set (Pt d), IsOpen W ∧ W.Nonempty ∧ W ⊆ interior K ∧
      Disjoint W (⋃ y ∈ S.erase x, patch K x y) := by
  have hsub : convexHull ℝ (S : Set (Pt d)) ⊆ K :=
    convexHull_min (hS.trans hK.frontier_subset) hK.convex
  have hex : x ∈ (convexHull ℝ (S : Set (Pt d))).extremePoints ℝ := by
    refine ⟨subset_convexHull ℝ _ hx, ?_⟩
    intro y hy z hz hseg
    exact he.2 (hsub hy) (hsub hz) hseg
  obtain ⟨ℓ, hℓ⟩ := FiniteCount.exists_strict_max_linear_of_extreme hx hex
  by_cases hne : (S.erase x).Nonempty
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (S.erase x) ℓ hne
    have hgap := hℓ y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1
    let A := ℓ '' interior K
    have hAn : A.Nonempty := hK.interior_nonempty.image ℓ
    have hAb : BddBelow A := by
      have hb := (hK.isCompact.image ℓ.continuous).bddBelow
      exact hb.mono (Set.image_mono interior_subset)
    let m := sInf A
    let W := interior K ∩ {t | ℓ t < m + (ℓ x - ℓ y)}
    have hw : W.Nonempty := by
      have hm : sInf A < m + (ℓ x - ℓ y) := by
        dsimp [m]
        linarith
      obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hAn hm
      obtain ⟨t, ht, rfl⟩ := hr
      exact ⟨t, ht, hrlt⟩
    refine ⟨W, isOpen_interior.inter (isOpen_lt ℓ.continuous continuous_const),
      hw, Set.inter_subset_left, ?_⟩
    rw [Set.disjoint_left]
    intro t ht hu
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hzS, htz⟩ := Set.mem_iUnion.mp hz
    have hlo : m ≤ ℓ (z + (t - x)) :=
      csInf_le hAb ⟨_, htz.2, rfl⟩
    have hup : ℓ t < m + (ℓ x - ℓ y) := ht.2
    rw [map_add, map_sub] at hlo
    linarith [hmax z hzS]
  · have hem : S.erase x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    exact ⟨interior K, isOpen_interior, hK.interior_nonempty, Set.Subset.rfl,
      by simp [hem]⟩

private theorem degree_lt (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) {x : Pt d} (hx : x ∈ S)
    (he : x ∈ K.extremePoints ℝ) :
    ∑ y ∈ S.erase x, pairOverlap K x y < 1 := by
  obtain ⟨W, ho, hw, hs, hd⟩ := extreme_patch_gap hK hS hx he
  let A := ⋃ y ∈ S.erase x, patch K x y
  have hA : A ⊆ interior K := by
    apply Set.iUnion_subset
    intro y
    apply Set.iUnion_subset
    intro _
    exact fun _ h => h.1
  have hle : volume A + volume W ≤ volume K := by
    rw [← measure_union hd.symm ho.measurableSet]
    exact measure_mono ((Set.union_subset hA hs).trans interior_subset)
  have hfA : volume A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hA.trans interior_subset)) hK.volume_lt_top).ne
  have hfW : volume W ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hs.trans interior_subset)) hK.volume_lt_top).ne
  have hreal := ENNReal.toReal_mono hK.volume_lt_top.ne hle
  rw [ENNReal.toReal_add hfA hfW] at hreal
  have hp := ENNReal.toReal_pos (ho.measure_pos volume hw).ne' hfW
  rw [degree_formula hK hS hn hx, div_lt_iff₀ hK.volume_toReal_pos, one_mul]
  change (volume A).toReal < _
  linarith

end Geometry

section InclusionExclusion

variable {d : ℕ} {K : Set (Fin d → ℝ)}

private def HasMark (K : Set (Pt d)) (T : Finset (Pt d)) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, IsMarkedTriple K x y z

private theorem translate_union (K : Set (Pt d)) (T : Finset (Pt d)) :
    K + (T : Set (Pt d)) = ⋃ x ∈ T, K + {x} := by
  ext t
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
      ⟨hx, ⟨a, ha, x, rfl, rfl⟩⟩⟩
  · intro h
    obtain ⟨x, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hx, h⟩ := Set.mem_iUnion.mp h
    rw [add_singleton_image] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ha, x, hx, rfl⟩

private theorem translate_union_ae (hK : IsConvexBody K) (T : Finset (Pt d)) :
    K + (T : Set (Pt d)) =ᵐ[volume] interior K + (T : Set (Pt d)) := by
  rw [translate_union, translate_union]
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    simp only [Finset.set_biUnion_insert]
    filter_upwards [translate_ae hK a, ih] with z hz hz'
    change (z ∈ K + {a} ∨ z ∈ ⋃ x ∈ T, K + {x}) ↔
      (z ∈ interior K + {a} ∨ z ∈ ⋃ x ∈ T, interior K + {x})
    apply or_congr
    · simpa only [eq_iff_iff] using hz
    · simpa only [eq_iff_iff] using hz'

private theorem intersection_union_bound (hK : IsConvexBody K)
    (x : Pt d) (T : Finset (Pt d)) :
    (volume ((interior K + {x}) ∩ (interior K + (T : Set (Pt d))))).toReal ≤
      ∑ y ∈ T, (volume ((interior K + {x}) ∩ (interior K + {y}))).toReal := by
  let f := fun y : Pt d => (interior K + {x}) ∩ (interior K + {y})
  have hf : ∀ y ∈ T, volume (f y) ≠ ⊤ := by
    intro y _
    refine (lt_of_le_of_lt (measure_mono (Set.inter_subset_left :
      f y ⊆ interior K + {x})) ?_).ne
    rw [translate_volume, hK.volume_interior_eq]
    exact hK.volume_lt_top
  have he : (interior K + {x}) ∩ (interior K + (T : Set (Pt d))) =
      ⋃ y ∈ T, f y := by
    rw [translate_union]
    simp only [Set.inter_iUnion, f]
  rw [he]
  have hle : volume (⋃ y ∈ T, f y) ≤ ∑ y ∈ T, volume (f y) := by
    exact measure_biUnion_finset_le _ _
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) hle
  rw [ENNReal.toReal_sum hf] at hr
  exact hr

private theorem intersection_union_eq (hK : IsConvexBody K)
    {x : Pt d} {T : Finset (Pt d)} (hx : x ∉ T)
    (hm : ¬ HasMark K (insert x T)) :
    (volume ((interior K + {x}) ∩ (interior K + (T : Set (Pt d))))).toReal =
      ∑ y ∈ T, (volume ((interior K + {x}) ∩ (interior K + {y}))).toReal := by
  let f := fun y : Pt d => (interior K + {x}) ∩ (interior K + {y})
  have hf : ∀ y ∈ T, volume (f y) ≠ ⊤ := by
    intro y _
    refine (lt_of_le_of_lt (measure_mono (Set.inter_subset_left :
      f y ⊆ interior K + {x})) ?_).ne
    rw [translate_volume, hK.volume_interior_eq]
    exact hK.volume_lt_top
  have he : (interior K + {x}) ∩ (interior K + (T : Set (Pt d))) =
      ⋃ y ∈ T, f y := by
    rw [translate_union]
    simp only [Set.inter_iUnion, f]
  have hd : Set.PairwiseDisjoint (T : Set (Pt d)) f := by
    intro y hy z hz hyz
    change Disjoint (f y) (f z)
    rw [Set.disjoint_left]
    intro t hty htz
    have hxy : x ≠ y := by
      rintro rfl
      exact hx hy
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    exact hm ⟨x, Finset.mem_insert_self _ _, y, Finset.mem_insert_of_mem hy,
      z, Finset.mem_insert_of_mem hz, hxy, hxz, hyz, t, hty, htz.2⟩
  have hmeas : ∀ y ∈ T, MeasurableSet (f y) := by
    intro y _
    exact ((translate_open isOpen_interior x).inter
      (translate_open isOpen_interior y)).measurableSet
  rw [he, measure_biUnion_finset hd hmeas, ENNReal.toReal_sum hf]

private theorem ratio_insert (hK : IsConvexBody K)
    (x : Pt d) (T : Finset (Pt d)) :
    volRatio K ((insert x T : Finset (Pt d)) : Set (Pt d)) =
      1 + volRatio K (T : Set (Pt d)) -
        (volume ((interior K + {x}) ∩ (interior K + (T : Set (Pt d))))).toReal /
          (volume K).toReal := by
  let A := interior K + {x}
  let B := interior K + (T : Set (Pt d))
  have hA : volume A = volume K := by
    rw [show A = interior K + {x} from rfl, translate_volume, hK.volume_interior_eq]
  have hB : volume B ≠ ⊤ := by
    have hsub : B ⊆ K + (T : Set (Pt d)) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, interior_subset ha, b, hb, rfl⟩
    exact (lt_of_le_of_lt (measure_mono hsub)
      (hK.isCompact.add T.finite_toSet.isCompact).measure_lt_top).ne
  have hAm : MeasurableSet A := (translate_open isOpen_interior x).measurableSet
  have hBopen : IsOpen B := by
    dsimp [B]
    rw [translate_union]
    exact isOpen_iUnion fun y => isOpen_iUnion fun _ => translate_open isOpen_interior y
  have hAf : volume A ≠ ⊤ := hA ▸ hK.volume_lt_top.ne
  have hUf : volume (A ∪ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hAf, lt_top_iff_ne_top.mpr hB⟩)).ne
  have hIf : volume (A ∩ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (lt_top_iff_ne_top.mpr hAf)).ne
  have hadd : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hBopen.measurableSet
  have hr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hUf hIf, ENNReal.toReal_add hAf hB, hA] at hr
  have he : interior K + ((insert x T : Finset (Pt d)) : Set (Pt d)) = A ∪ B := by
    dsimp [A, B]
    rw [translate_union, translate_union]
    simp
  unfold volRatio
  rw [measure_congr (translate_union_ae hK (insert x T)),
    measure_congr (translate_union_ae hK T), he]
  change (volume (A ∪ B)).toReal / (volume K).toReal =
    1 + (volume B).toReal / (volume K).toReal -
      (volume (A ∩ B)).toReal / (volume K).toReal
  have hp := hK.volume_toReal_pos.ne'
  field_simp
  linarith

private theorem inclusion_exclusion (hK : IsConvexBody K) (T : Finset (Pt d)) :
    ((T.card : ℝ) - pairOverlapSum K T ≤ volRatio K (T : Set (Pt d))) ∧
    (¬ HasMark K T →
      (T.card : ℝ) - pairOverlapSum K T = volRatio K (T : Set (Pt d))) := by
  simp only [pairWeight_eq]
  induction T using Finset.induction_on with
  | empty => simp [weight, volRatio_empty]
  | @insert x T hx ih =>
    have hsum : (∑ y ∈ T, pairOverlap K x y) =
        (∑ y ∈ T, (volume ((interior K + {x}) ∩ (interior K + {y}))).toReal) /
          (volume K).toReal := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => overlap_interior hK x y
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      weight_insert (overlap_symm K) hx, hsum, ratio_insert hK]
    constructor
    · have hle := div_le_div_of_nonneg_right
        (intersection_union_bound hK x T) hK.volume_toReal_pos.le
      linarith [ih.1]
    · intro hm
      have hm' : ¬ HasMark K T := by
        rintro ⟨a, ha, b, hb, c, hc, h⟩
        exact hm ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb,
          c, Finset.mem_insert_of_mem hc, h⟩
      rw [intersection_union_eq hK hx hm]
      linarith [ih.2 hm']

private theorem ratio_pair (hK : IsConvexBody K) {x y : Pt d} (hne : x ≠ y) :
    volRatio K (({x, y} : Finset (Pt d)) : Set (Pt d)) = 2 - pairOverlap K x y := by
  have hm : ¬ HasMark K {x, y} := by
    rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> contradiction
  have he := (inclusion_exclusion hK {x, y}).2 hm
  rw [pairWeight_eq, weight_pair (overlap_symm K) hne] at he
  simpa [hne] using he.symm

end InclusionExclusion

section PartitionCounting

variable {α : Type*}

private noncomputable def together (P : Finset (Finset α)) (a b : α) : ℝ :=
  if ∃ C ∈ P, a ∈ C ∧ b ∈ C then 1 else 0

private theorem together_symm (P : Finset (Finset α)) (a b : α) :
    together P a b = together P b a := by
  unfold together
  have h : (∃ C ∈ P, a ∈ C ∧ b ∈ C) ↔ ∃ C ∈ P, b ∈ C ∧ a ∈ C := by
    constructor
    · rintro ⟨C, hc, ha, hb⟩
      exact ⟨C, hc, hb, ha⟩
    · rintro ⟨C, hc, hb, ha⟩
      exact ⟨C, hc, ha, hb⟩
  simp only [h]

private theorem class_exists {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) {a : α} (ha : a ∈ S) :
    ∃ C ∈ P, a ∈ C := by
  rw [← hp.2.2] at ha
  exact Finset.mem_biUnion.mp ha

private theorem class_unique {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) {a : α} {C D : Finset α}
    (hc : C ∈ P) (hd : D ∈ P) (hac : a ∈ C) (had : a ∈ D) :
    C = D := by
  by_contra hne
  exact Finset.disjoint_left.mp (hp.2.1 C hc D hd hne) hac had

private theorem class_count_insert {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) {x : α} {C : Finset α}
    (hc : C ∈ P) (hx : x ∈ C) (Y : Finset α) :
    partitionClassCount P (insert x Y) =
      partitionClassCount P Y + if (C ∩ Y).Nonempty then 0 else 1 := by
  let Q := P.filter (fun D => (D ∩ Y).Nonempty)
  have he : P.filter (fun D => (D ∩ insert x Y).Nonempty) = insert C Q := by
    ext D
    simp only [Q, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hd, a, ha⟩
      obtain ⟨had, hay⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_insert.mp hay with rfl | hay
      · exact Or.inl (class_unique hp hd hc had hx)
      · exact Or.inr ⟨hd, a, Finset.mem_inter.mpr ⟨had, hay⟩⟩
    · rintro (rfl | ⟨hd, a, ha⟩)
      · exact ⟨hc, x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨had, hay⟩ := Finset.mem_inter.mp ha
        exact ⟨hd, a, Finset.mem_inter.mpr ⟨had, Finset.mem_insert_of_mem hay⟩⟩
  unfold partitionClassCount
  rw [he]
  by_cases h : (C ∩ Y).Nonempty
  · have hmem : C ∈ Q := Finset.mem_filter.mpr ⟨hc, h⟩
    rw [Finset.insert_eq_of_mem hmem, if_pos h, add_zero]
  · have hmem : C ∉ Q := fun h' => h (Finset.mem_filter.mp h').2
    rw [Finset.card_insert_of_notMem hmem, if_neg h]

private theorem together_degree {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) (hs : ∀ C ∈ P, C.card ≤ 2)
    {x : α} {C : Finset α} (hc : C ∈ P) (hx : x ∈ C)
    {Y : Finset α} (hxy : x ∉ Y) :
    (∑ y ∈ Y, together P x y) = if (C ∩ Y).Nonempty then 1 else 0 := by
  have hiff : ∀ y, (∃ D ∈ P, x ∈ D ∧ y ∈ D) ↔ y ∈ C := by
    intro y
    constructor
    · rintro ⟨D, hd, hxd, hyd⟩
      rwa [← class_unique hp hd hc hxd hx]
    · intro hy
      exact ⟨C, hc, hx, hy⟩
  by_cases h : (C ∩ Y).Nonempty
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hyc, hyY⟩ := Finset.mem_inter.mp hy
    have hne : x ≠ y := by
      rintro rfl
      exact hxy hyY
    have he : ({x, y} : Finset α) = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      · simpa [hne] using hs C hc
    rw [if_pos (show (C ∩ Y).Nonempty from ⟨y, hy⟩)]
    rw [Finset.sum_eq_single_of_mem y hyY]
    · simp [together, hiff, hyc]
    · intro z hz hzy
      have hzc : z ∉ C := by
        rw [← he]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h' => h'.elim (fun e => hxy (e ▸ hz)) hzy
      simp [together, hiff, hzc]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    have hyc : y ∉ C := fun hyc => h ⟨y, Finset.mem_inter.mpr ⟨hyc, hy⟩⟩
    simp [together, hiff, hyc]

private theorem partition_weight {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) (hs : ∀ C ∈ P, C.card ≤ 2)
    {Y : Finset α} (hy : Y ⊆ S) :
    (partitionClassCount P Y : ℝ) = (Y.card : ℝ) - weight (together P) Y := by
  induction Y using Finset.induction_on with
  | empty => simp [partitionClassCount, weight]
  | @insert x Y hx ih =>
    have hys : Y ⊆ S := fun _ ha => hy (Finset.mem_insert_of_mem ha)
    obtain ⟨C, hc, hxc⟩ := class_exists hp (hy (Finset.mem_insert_self x Y))
    rw [class_count_insert hp hc hxc, Finset.card_insert_of_notMem hx,
      weight_insert (together_symm P) hx, together_degree hp hs hc hxc hx]
    push_cast
    rw [ih hys]
    split <;> norm_num <;> ring

private theorem partition_card_bound {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) (hs : ∀ C ∈ P, C.card ≤ 2)
    {Y : Finset α} (hy : Y ⊆ S) :
    Y.card ≤ 2 * partitionClassCount P Y := by
  let Q := P.filter (fun C => (C ∩ Y).Nonempty)
  have hcov : Y ⊆ Q.biUnion id := by
    intro x hx
    obtain ⟨C, hc, hxc⟩ := class_exists hp (hy hx)
    exact Finset.mem_biUnion.mpr
      ⟨C, Finset.mem_filter.mpr ⟨hc, x, Finset.mem_inter.mpr ⟨hxc, hx⟩⟩, hxc⟩
  calc
    Y.card ≤ (Q.biUnion id).card := Finset.card_le_card hcov
    _ ≤ ∑ C ∈ Q, (id C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ Q, 2 := by
      apply Finset.sum_le_sum
      intro C hc
      exact hs C (Finset.mem_filter.mp hc).1
    _ = 2 * partitionClassCount P Y := by
      simp [Q, partitionClassCount, Nat.mul_comm]

private theorem partition_odd {S : Finset α} {P : Finset (Finset α)}
    (hp : IsPartitionOn S P) (hs : ∀ C ∈ P, C.card ≤ 2)
    {Y : Finset α} (hy : Y ⊆ S) (ho : Odd Y.card) :
    weight (together P) Y ≤ ((Y.card : ℝ) - 1) / 2 := by
  have h := partition_card_bound hp hs hy
  obtain ⟨k, hk⟩ := ho
  have hn : Y.card + 1 ≤ 2 * partitionClassCount P Y := by omega
  have hr : (Y.card : ℝ) + 1 ≤ 2 * (partitionClassCount P Y : ℝ) := by
    exact_mod_cast hn
  linarith [partition_weight hp hs hy]

private theorem expected_partition_weight {S : Finset α}
    {Ps : Finset (Finset (Finset α))} {p : Finset (Finset α) → ℝ}
    (hp : ∀ P ∈ Ps, IsPartitionOn S P)
    (hs : ∀ P ∈ Ps, ∀ C ∈ P, C.card ≤ 2)
    (hprob : ∑ P ∈ Ps, p P = 1) {Y : Finset α} (hy : Y ⊆ S) :
    expectedPartitionClassCount Ps p Y = (Y.card : ℝ) -
      weight (fun a b => ∑ P ∈ Ps, p P * together P a b) Y := by
  unfold expectedPartitionClassCount
  rw [weight_sum Ps p together Y]
  calc
    _ = ∑ P ∈ Ps, p P * ((Y.card : ℝ) - weight (together P) Y) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [partition_weight (hp P hP) (hs P hP) hy]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]

private theorem partition_necessity {d : ℕ} {K : Set (Pt d)}
    (hK : IsConvexBody K) {S : Finset (Pt d)}
    (hn : NoLitTriple K (S : Set (Pt d)))
    {Ps : Finset (Finset (Finset (Pt d)))} {p : Finset (Finset (Pt d)) → ℝ}
    (hp : IsRandomIlluminablePartition K S Ps p)
    (hvol : ∀ Y, Y ⊆ S → expectedPartitionClassCount Ps p Y ≤ volRatio K (Y : Set (Pt d))) :
    ∀ T, T ⊆ S → Odd T.card → pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  let v := fun a b => ∑ P ∈ Ps, p P * together P a b
  have hpart : ∀ P ∈ Ps, IsPartitionOn S P := fun P hP => (hp.1 P hP).1
  have hsmall : ∀ P ∈ Ps, ∀ C ∈ P, C.card ≤ 2 := by
    intro P hP C hc
    exact lit_card_le_two hn ((hpart P hP).1 C hc).2 ((hp.1 P hP).2.1 C hc)
  have vsym : ∀ a b, v a b = v b a := by
    intro a b
    apply Finset.sum_congr rfl
    intro P _
    rw [together_symm P a b]
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → pairOverlap K a b ≤ v a b := by
    intro a ha b hb hab
    have hsub : ({a, b} : Finset (Pt d)) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have h := hvol _ hsub
    rw [expected_partition_weight hpart hsmall hp.2 hsub, ratio_pair hK hab] at h
    change (({a, b} : Finset (Pt d)).card : ℝ) - weight v {a, b} ≤ _ at h
    rw [weight_pair vsym hab] at h
    simp [hab] at h
    linarith
  intro T ht ho
  rw [pairWeight_eq]
  refine le_trans (weight_mono (v := v)
    (fun a ha b hb hab => hpair a (ht ha) b (ht hb) hab)) ?_
  dsimp [v]
  rw [weight_sum Ps p together T]
  calc
    _ ≤ ∑ P ∈ Ps, p P * (((T.card : ℝ) - 1) / 2) := by
      apply Finset.sum_le_sum
      intro P hP
      exact mul_le_mul_of_nonneg_left
        (partition_odd (hpart P hP) (hsmall P hP) ht ho) (hp.1 P hP).2.2
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]

end PartitionCounting

section MatchingCounting

variable {α : Type*}

private noncomputable def edgeIndicator (M : Finset (Sym2 α)) (a b : α) : ℝ :=
  if s(a, b) ∈ M then 1 else 0

private theorem matching_endpoints {S : Finset α} {M : Finset (Sym2 α)}
    (hm : IsMatchingOn S M) {a b : α} (he : s(a, b) ∈ M) :
    a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  have h := hm.1 _ he
  refine ⟨?_, h.2 a (by simp), h.2 b (by simp)⟩
  intro hab
  subst b
  exact h.1 (by simp)

private theorem matching_partition_structure {S : Finset α} {M : Finset (Sym2 α)}
    (hm : IsMatchingOn S M) :
    IsPartitionOn S (matchingToPartition S M) ∧
    (∀ C ∈ matchingToPartition S M, C.card ≤ 2) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      together (matchingToPartition S M) a b = edgeIndicator M a b) := by
  let P := matchingToPartition S M
  let F := fun e : Sym2 α => S.filter (fun x => x ∈ e)
  have hcases : ∀ C ∈ P,
      (∃ e ∈ M, C = F e) ∨
      (∃ x ∈ S, (∀ e ∈ M, x ∉ e) ∧ C = {x}) := by
    intro C hC
    unfold P matchingToPartition at hC
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨e, he, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Or.inr ⟨x, hxS, hxM, rfl⟩
  have hpair : ∀ a b, s(a, b) ∈ M → F s(a, b) = {a, b} := by
    intro a b he
    obtain ⟨_, ha, hb⟩ := matching_endpoints hm he
    ext x
    simp only [F, Finset.mem_filter, Sym2.mem_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with rfl | rfl <;> assumption
  have hmem : ∀ e ∈ M, F e ∈ P := by
    intro e he
    unfold P matchingToPartition
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hsub : ∀ C ∈ P, C.Nonempty ∧ C ⊆ S := by
    intro C hc
    rcases hcases C hc with ⟨e, he, rfl⟩ | ⟨x, hx, _, rfl⟩
    · refine ⟨?_, Finset.filter_subset _ _⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [hpair a b he]
        exact ⟨a, Finset.mem_insert_self _ _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hx⟩
  have hdis : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D := by
    intro C hc D hd hne
    rw [Finset.disjoint_left]
    intro x hxc hxd
    rcases hcases C hc with ⟨e, he, rfl⟩ | ⟨a, ha, ham, rfl⟩
    · have hxe := (Finset.mem_filter.mp hxc).2
      rcases hcases D hd with ⟨f, hf, rfl⟩ | ⟨b, hb, hbm, rfl⟩
      · have hef : e ≠ f := fun h => hne (congrArg F h)
        exact hm.2 e he f hf hef x hxe (Finset.mem_filter.mp hxd).2
      · have hxb := Finset.mem_singleton.mp hxd
        subst b
        exact hbm e he hxe
    · have hxa := Finset.mem_singleton.mp hxc
      subst a
      rcases hcases D hd with ⟨f, hf, rfl⟩ | ⟨b, hb, hbm, rfl⟩
      · exact ham f hf (Finset.mem_filter.mp hxd).2
      · have hxb := Finset.mem_singleton.mp hxd
        subst b
        exact hne rfl
  have hcover : P.biUnion id = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hc, hxC⟩ := Finset.mem_biUnion.mp hx
      exact (hsub C hc).2 hxC
    · intro hx
      by_cases h : ∃ e ∈ M, x ∈ e
      · obtain ⟨e, he, hxe⟩ := h
        exact Finset.mem_biUnion.mpr
          ⟨F e, hmem e he, Finset.mem_filter.mpr ⟨hx, hxe⟩⟩
      · have hxM : ∀ e ∈ M, x ∉ e := fun e he hxe => h ⟨e, he, hxe⟩
        have hxP : ({x} : Finset α) ∈ P := by
          unfold P matchingToPartition
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨hx, hxM⟩, rfl⟩)
        exact Finset.mem_biUnion.mpr ⟨{x}, hxP, Finset.mem_singleton_self x⟩
  refine ⟨⟨hsub, hdis, hcover⟩, ?_, ?_⟩
  · intro C hc
    rcases hcases C hc with ⟨e, he, rfl⟩ | ⟨x, _, _, rfl⟩
    · induction e using Sym2.inductionOn with
      | _ a b =>
        have hab := (matching_endpoints hm he).1
        rw [hpair a b he]
        simp [hab]
    · simp
  · intro a ha b hb hab
    have hiff : (∃ C ∈ P, a ∈ C ∧ b ∈ C) ↔ s(a, b) ∈ M := by
      constructor
      · rintro ⟨C, hc, hac, hbc⟩
        rcases hcases C hc with ⟨e, he, rfl⟩ | ⟨x, _, _, rfl⟩
        · have heq := (Sym2.mem_and_mem_iff hab).mp
            ⟨(Finset.mem_filter.mp hac).2, (Finset.mem_filter.mp hbc).2⟩
          rwa [← heq]
        · exact (hab ((Finset.mem_singleton.mp hac).trans
            (Finset.mem_singleton.mp hbc).symm)).elim
      · intro he
        exact ⟨F s(a, b), hmem _ he,
          Finset.mem_filter.mpr ⟨ha, Sym2.mem_mk_left _ _⟩,
          Finset.mem_filter.mpr ⟨hb, Sym2.mem_mk_right _ _⟩⟩
    change together P a b = edgeIndicator M a b
    simp only [together, edgeIndicator, hiff]

private theorem matching_partition_lit {d : ℕ} {K : Set (Pt d)}
    (hK : IsConvexBody K) {S : Finset (Pt d)}
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    {M : Finset (Sym2 (Pt d))} (hm : IsMatchingOn S M)
    (hc : ∀ x y, s(x, y) ∈ M → AreCompatible K x y) :
    ∀ C ∈ matchingToPartition S M, IsLitSet K (C : Set (Pt d)) := by
  intro C hC
  unfold matchingToPartition at hC
  rcases Finset.mem_union.mp hC with hC | hC
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hC
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨u, hua, hub⟩ := (hc a b he).2
      refine ⟨u, ?_⟩
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      simp only [Sym2.mem_iff] at ht'
      rcases ht' with rfl | rfl <;> assumption
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hxS := (Finset.mem_filter.mp hx).1
    obtain ⟨t, ht⟩ := hK.interior_nonempty
    have hxt : x ≠ t := by
      rintro rfl
      exact (hS hxS).2 ht
    refine ⟨t - x, ?_⟩
    intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst y
    exact illuminates_sub_of_mem_interior hxt ht

private theorem matching_count_formula {S : Finset α} {M : Finset (Sym2 α)}
    (hm : IsMatchingOn S M) {Y : Finset α} (hy : Y ⊆ S) :
    (matchingClassCount S M Y : ℝ) = (Y.card : ℝ) - weight (edgeIndicator M) Y := by
  obtain ⟨hp, hs, he⟩ := matching_partition_structure hm
  unfold matchingClassCount
  rw [partition_weight hp hs hy]
  congr 1
  exact weight_congr fun a ha b hb hab => he a (hy ha) b (hy hb) hab

private theorem edge_prob_sum (Ms : Finset (Finset (Sym2 α)))
    (p : Finset (Sym2 α) → ℝ) (a b : α) :
    matchingEdgeProb Ms p a b = ∑ M ∈ Ms, p M * edgeIndicator M a b := by
  unfold matchingEdgeProb
  apply Finset.sum_congr rfl
  intro M _
  by_cases h : s(a, b) ∈ M <;> simp [edgeIndicator, h]

private theorem expected_matching_formula {S : Finset α}
    {Ms : Finset (Finset (Sym2 α))} {p : Finset (Sym2 α) → ℝ}
    (hm : IsRandomMatching S Ms p) {Y : Finset α} (hy : Y ⊆ S) :
    expectedMatchingClassCount S Ms p Y =
      (Y.card : ℝ) - weight (matchingEdgeProb Ms p) Y := by
  have he : matchingEdgeProb Ms p =
      fun a b => ∑ M ∈ Ms, p M * edgeIndicator M a b :=
    funext fun a => funext fun b => edge_prob_sum Ms p a b
  unfold expectedMatchingClassCount
  rw [he, weight_sum Ms p edgeIndicator Y]
  calc
    _ = ∑ M ∈ Ms, p M * ((Y.card : ℝ) - weight (edgeIndicator M) Y) := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [matching_count_formula (hm.1 M hM).1 hy]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm.2, one_mul]

private theorem edge_prob_positive {S : Finset α}
    {Ms : Finset (Finset (Sym2 α))} {p : Finset (Sym2 α) → ℝ}
    (hm : IsRandomMatching S Ms p) {M : Finset (Sym2 α)}
    (hM : M ∈ Ms) (hp : 0 < p M) {a b : α} (he : s(a, b) ∈ M) :
    0 < matchingEdgeProb Ms p a b := by
  unfold matchingEdgeProb
  have hle := Finset.single_le_sum
    (f := fun N => if s(a, b) ∈ N then p N else 0)
    (fun N hN => by
      split
      · exact (hm.1 N hN).2
      · exact le_rfl) hM
  rw [if_pos he] at hle
  exact hp.trans_le hle

private theorem matching_supported {d : ℕ} {K : Set (Pt d)}
    (hK : IsConvexBody K) {S : Finset (Pt d)}
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    {Ms : Finset (Finset (Sym2 (Pt d)))} {p : Finset (Sym2 (Pt d)) → ℝ}
    (hm : IsRandomMatching S Ms p)
    (hz : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ¬ AreCompatible K a b → matchingEdgeProb Ms p a b = 0) :
    ∀ M ∈ Ms, 0 < p M → ∀ a b, s(a, b) ∈ M → AreCompatible K a b := by
  intro M hM hp a b he
  obtain ⟨hne, ha, hb⟩ := matching_endpoints (hm.1 M hM).1 he
  by_contra h
  exact (edge_prob_positive hm hM hp he).ne' (hz a ha b hb hne h)

private theorem push_distribution {β γ : Type*} [DecidableEq γ] (I : Finset β) (p : β → ℝ)
    (f : β → γ) :
    ∃ q : γ → ℝ,
      (∀ y ∈ I.image f, (∀ i ∈ I, 0 ≤ p i) → 0 ≤ q y) ∧
      ∀ g : γ → ℝ, ∑ y ∈ I.image f, q y * g y = ∑ i ∈ I, p i * g (f i) := by
  let q := fun y => ∑ i ∈ I, if f i = y then p i else 0
  refine ⟨q, ?_, ?_⟩
  · intro y _ hn
    apply Finset.sum_nonneg
    intro i hi
    split
    · exact hn i hi
    · exact le_rfl
  · intro g
    dsimp [q]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_image_of_mem f hi)]
    · simp
    · intro y _ hne
      simp [Ne.symm hne]

private theorem partition_of_matching {d : ℕ} {K : Set (Pt d)}
    (hK : IsConvexBody K) {S : Finset (Pt d)}
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    {Ms : Finset (Finset (Sym2 (Pt d)))} {p : Finset (Sym2 (Pt d)) → ℝ}
    (hm : IsRandomMatching S Ms p)
    (hc : ∀ M ∈ Ms, 0 < p M → ∀ x y, s(x, y) ∈ M → AreCompatible K x y) :
    ∃ (Ps : Finset (Finset (Finset (Pt d)))) (q : Finset (Finset (Pt d)) → ℝ),
      IsRandomIlluminablePartition K S Ps q ∧
      ∀ Y, expectedPartitionClassCount Ps q Y = expectedMatchingClassCount S Ms p Y := by
  let I := Ms.filter (fun M => 0 < p M)
  let f := matchingToPartition S
  obtain ⟨q, hq, hpush⟩ := push_distribution I p f
  have hnon : ∀ M ∈ I, 0 ≤ p M := fun M hM => (Finset.mem_filter.mp hM).2.le
  have hrestrict : ∀ g : Finset (Sym2 (Pt d)) → ℝ,
      ∑ M ∈ I, p M * g M = ∑ M ∈ Ms, p M * g M := by
    intro g
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro M hM hnot
    have hn : ¬ 0 < p M := fun h => hnot (Finset.mem_filter.mpr ⟨hM, h⟩)
    have he : p M = 0 := le_antisymm (le_of_not_gt hn) (hm.1 M hM).2
    simp [he]
  refine ⟨I.image f, q, ⟨?_, ?_⟩, ?_⟩
  · intro P hP
    have hpos := hq P hP hnon
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hmem, hpm⟩ := Finset.mem_filter.mp hM
    have hmatch := (hm.1 M hmem).1
    exact ⟨(matching_partition_structure hmatch).1,
      matching_partition_lit hK hS hmatch (hc M hmem hpm), hpos⟩
  · have h := hpush (fun _ => 1)
    have h' := hrestrict (fun _ => 1)
    simp only [mul_one] at h h'
    exact h.trans (h'.trans hm.2)
  · intro Y
    unfold expectedPartitionClassCount expectedMatchingClassCount
    rw [hpush (fun P => (partitionClassCount P Y : ℝ))]
    exact hrestrict (fun M => (matchingClassCount S M Y : ℝ))

end MatchingCounting

section OddReduction

variable {d : ℕ} {K : Set (Fin d → ℝ)} {S T : Finset (Fin d → ℝ)}

private theorem weight_image {α β : Type*} {w : β → β → ℝ}
    (hd : ∀ a, w a a = 0) (f : α → β) (hf : Function.Injective f)
    (U : Finset α) :
    weight (fun a b => w (f a) (f b)) U = weight w (U.image f) := by
  rw [weight_full (w := fun a b => w (f a) (f b)) (fun a => hd (f a)),
    weight_full hd, Finset.sum_image hf.injOn]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_image hf.injOn]

private theorem perfect_of_large_weight {α : Type*} {U : Finset α}
    {w : α → α → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hdiag : ∀ a, w a a = 0)
    (hn : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 0 ≤ w a b)
    (hd : ∀ a ∈ U, ∑ b ∈ U, w a b ≤ 1)
    (hodd : ∀ A : Finset α, A ⊆ U → Odd A.card →
      weight w A ≤ ((A.card : ℝ) - 1) / 2)
    (heven : ∃ k : ℕ, U.card = 2 * k)
    (hlarge : ((U.card : ℝ) - 2) / 2 < weight w U) :
    ∃ M : Finset (Sym2 α), IsMatchingOn U M ∧
      (∀ a b, s(a, b) ∈ M → 0 < w a b) ∧
      ∀ a ∈ U, ∃ e ∈ M, a ∈ e := by
  have hdeg : ∀ a ∈ U, ∑ b ∈ U.erase a, w a b ≤ 1 := by
    intro a ha
    have he := Finset.sum_erase_add U (w a) ha
    rw [hdiag, add_zero] at he
    rw [he]
    exact hd a ha
  obtain ⟨Ms, p, hm, hmarg⟩ :=
    (Edmonds.lemma_3_3_edmonds U w hsym hdiag).mpr ⟨hn, hdeg, hodd⟩
  have heq : weight w U = ∑ M ∈ Ms, p M * weight (edgeIndicator M) U := by
    rw [← weight_sum Ms p edgeIndicator U]
    apply weight_congr
    intro a ha b hb hab
    rw [← edge_prob_sum, hmarg a ha b hb hab]
  rw [heq] at hlarge
  obtain ⟨M, hM, hp, hgt⟩ := exists_positive_of_average_gt
    (p := p) (f := fun M => weight (edgeIndicator M) U)
    (fun N hN => (hm.1 N hN).2) hm.2 hlarge
  have hmatch := (hm.1 M hM).1
  refine ⟨M, hmatch, ?_, ?_⟩
  · intro a b hab
    obtain ⟨hne, ha, hb⟩ := matching_endpoints hmatch hab
    rw [← hmarg a ha b hb hne]
    exact edge_prob_positive hm hM hp hab
  · intro a ha
    by_contra hmiss
    have hzero : ∑ b ∈ U.erase a, edgeIndicator M a b = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hnot : s(a, b) ∉ M :=
        fun h => hmiss ⟨s(a, b), h, Sym2.mem_mk_left _ _⟩
      simp [edgeIndicator, hnot]
    have hsym' : ∀ x y, edgeIndicator M x y = edgeIndicator M y x := by
      intro x y
      unfold edgeIndicator
      rw [Sym2.eq_swap]
    have hin := weight_insert hsym' (Finset.notMem_erase a U)
    rw [Finset.insert_erase ha, hzero, add_zero] at hin
    obtain ⟨k, hk⟩ := heven
    have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨a, ha⟩)
    have hc : (U.erase a).card + 1 = U.card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    have ho : Odd (U.erase a).card := ⟨k - 1, by omega⟩
    obtain ⟨hpart, hsmall, hedge⟩ := matching_partition_structure hmatch
    have hb := partition_odd hpart hsmall (Finset.erase_subset a U) ho
    have he : weight (together (matchingToPartition U M)) (U.erase a) =
        weight (edgeIndicator M) (U.erase a) := by
      apply weight_congr
      intro x hx y hy hxy
      exact hedge x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
    rw [he] at hb
    have hcr : ((U.erase a).card : ℝ) + 1 = (U.card : ℝ) := by
      exact_mod_cast hc
    linarith

private def Required (K : Set (Pt d)) (T : Finset (Pt d)) : Prop :=
  5 ≤ T.card → HasMark K T →
    IsTwoConnected (compatGraph K T) ∧ IsFactorCritical (compatGraph K T)

private theorem factor_critical_of_violation
    {w : Pt d → Pt d → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hdiag : ∀ a, w a a = 0)
    (hn : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 ≤ w a b)
    (hd : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ 1)
    (hsupp : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 < w a b → AreCompatible K a b)
    (ho : Odd T.card)
    (hbad : ((T.card : ℝ) - 1) / 2 < weight w T)
    (hproper : ∀ U : Finset (Pt d), U ⊂ T → Odd U.card →
      weight w U ≤ ((U.card : ℝ) - 1) / 2) :
    IsFactorCritical (compatGraph K T) := by
  intro v
  let U : Finset T := Finset.univ.erase v
  let f : T → Pt d := Subtype.val
  let W := fun a b : T => w (f a) (f b)
  have hf : Function.Injective f := Subtype.val_injective
  have him : U.image f = T.erase v.val := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.property⟩
    · intro ha
      obtain ⟨hne, hat⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_image.mpr ⟨⟨a, hat⟩, ?_, rfl⟩
      exact Finset.mem_erase.mpr
        ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩
  have hsub : U.image f ⊂ T := by
    rw [him]
    exact ⟨Finset.erase_subset _ _, fun h =>
      Finset.notMem_erase _ _ (h v.property)⟩
  have hcard : U.card + 1 = T.card := by
    have he := Finset.card_image_of_injective U hf
    rw [him, Finset.card_erase_of_mem v.property] at he
    have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨v.val, v.property⟩)
    omega
  have hnon : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 0 ≤ W a b := by
    intro a _ b _ hab
    exact hn _ a.property _ b.property (fun h => hab (hf h))
  have hdeg : ∀ a ∈ U, ∑ b ∈ U, W a b ≤ 1 := by
    intro a ha
    have hfa := Finset.mem_image_of_mem f ha
    have hle := degree_subset hn hd hsub.1 hfa
    have he := Finset.sum_erase_add (U.image f) (w (f a)) hfa
    rw [hdiag, add_zero, Finset.sum_image hf.injOn] at he
    rw [he] at hle
    exact hle
  have hodd : ∀ A : Finset T, A ⊆ U → Odd A.card →
      weight W A ≤ ((A.card : ℝ) - 1) / 2 := by
    intro A ha hA
    have hai : A.image f ⊆ U.image f := Finset.image_mono f ha
    have hproper' : A.image f ⊂ T :=
      ⟨hai.trans hsub.1, fun h => hsub.2 (h.trans hai)⟩
    have hci := Finset.card_image_of_injective A hf
    have hb := hproper _ hproper' (by rwa [hci])
    rw [hci, ← weight_image hdiag f hf] at hb
    exact hb
  have hlarge : ((U.card : ℝ) - 2) / 2 < weight W U := by
    have he := weight_insert hsym (Finset.notMem_erase v.val T)
    rw [Finset.insert_erase v.property] at he
    have hcr : (U.card : ℝ) + 1 = (T.card : ℝ) := by exact_mod_cast hcard
    dsimp [W]
    rw [weight_image hdiag f hf, him]
    linarith [hd v.val v.property]
  obtain ⟨k, hk⟩ := ho
  obtain ⟨M, hm, hp, hcov⟩ := perfect_of_large_weight
    (U := U) (w := W) (fun a b => hsym _ _) (fun a => hdiag _)
    hnon hdeg hodd ⟨k, by omega⟩ hlarge
  refine ⟨M, hm, ?_, ?_⟩
  · intro e he a b hab
    subst e
    have hne := (matching_endpoints hm he).1
    exact hsupp _ a.property _ b.property (fun h => hne (hf h)) (hp a b he)
  · intro u hu
    exact hcov u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)

private theorem no_cut_of_violation
    {w : Pt d → Pt d → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hdiag : ∀ a, w a a = 0)
    (hd : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ 1)
    (ho : Odd T.card)
    (hbad : ((T.card : ℝ) - 1) / 2 < weight w T)
    (hproper : ∀ U : Finset (Pt d), U ⊂ T → Odd U.card →
      weight w U ≤ ((U.card : ℝ) - 1) / 2)
    {v : Pt d} (hv : v ∈ T) {A B : Finset (Pt d)}
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hab : Disjoint A B) (he : A ∪ B = T.erase v)
    (hz : ∀ a ∈ A, ∀ b ∈ B, w a b = 0) :
    False := by
  have hav : v ∉ A := by
    intro h
    have : v ∈ T.erase v := he ▸ Finset.mem_union_left B h
    exact (Finset.mem_erase.mp this).1 rfl
  have hbv : v ∉ B := by
    intro h
    have : v ∈ T.erase v := he ▸ Finset.mem_union_right A h
    exact (Finset.mem_erase.mp this).1 rfl
  have has : A ⊆ T := by
    intro a h
    have : a ∈ T.erase v := he ▸ Finset.mem_union_left B h
    exact (Finset.mem_erase.mp this).2
  have hbs : B ⊆ T := by
    intro b h
    have : b ∈ T.erase v := he ▸ Finset.mem_union_right A h
    exact (Finset.mem_erase.mp this).2
  have hA : A ⊂ T := ⟨has, fun h => hav (h hv)⟩
  have hB : B ⊂ T := ⟨hbs, fun h => hbv (h hv)⟩
  have hia : insert v A ⊂ T := by
    refine ⟨Finset.insert_subset hv has, ?_⟩
    obtain ⟨b, hbb⟩ := hb
    intro h
    rcases Finset.mem_insert.mp (h (hbs hbb)) with h' | h'
    · exact hbv (h' ▸ hbb)
    · exact Finset.disjoint_left.mp hab h' hbb
  have hib : insert v B ⊂ T := by
    refine ⟨Finset.insert_subset hv hbs, ?_⟩
    obtain ⟨a, haa⟩ := ha
    intro h
    rcases Finset.mem_insert.mp (h (has haa)) with h' | h'
    · exact hav (h' ▸ haa)
    · exact Finset.disjoint_left.mp hab haa h'
  have hcard : A.card + B.card + 1 = T.card := by
    rw [← Finset.card_union_of_disjoint hab, he, Finset.card_erase_of_mem hv]
    have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨v, hv⟩)
    omega
  have hcr : (A.card : ℝ) + (B.card : ℝ) + 1 = (T.card : ℝ) := by
    exact_mod_cast hcard
  have hw : weight w T = weight w A + weight w B +
      ∑ b ∈ T.erase v, w v b := by
    have h := weight_insert hsym (Finset.notMem_erase v T)
    rw [Finset.insert_erase hv, ← he, weight_union hsym hdiag hab hz] at h
    rw [← he]
    exact h
  obtain ⟨k, hk⟩ := ho
  by_cases hao : Odd A.card
  · obtain ⟨a, ha'⟩ := hao
    have hbo : Odd B.card := by
      refine ⟨B.card / 2, ?_⟩
      omega
    have h₁ := hproper A hA ⟨a, ha'⟩
    have h₂ := hproper B hB hbo
    linarith [hd v hv]
  · have hna : A.card ≠ 2 * (A.card / 2) + 1 :=
      fun h => hao ⟨_, h⟩
    have hao' : Odd (insert v A).card := by
      rw [Finset.card_insert_of_notMem hav]
      exact ⟨A.card / 2, by omega⟩
    have hbo' : Odd (insert v B).card := by
      rw [Finset.card_insert_of_notMem hbv]
      exact ⟨B.card / 2, by omega⟩
    have h₁ := hproper _ hia hao'
    have h₂ := hproper _ hib hbo'
    rw [weight_insert hsym hav, Finset.card_insert_of_notMem hav,
      Nat.cast_add, Nat.cast_one] at h₁
    rw [weight_insert hsym hbv, Finset.card_insert_of_notMem hbv,
      Nat.cast_add, Nat.cast_one] at h₂
    rw [← he, Finset.sum_union hab] at hw
    linarith

private theorem two_connected_of_violation
    {w : Pt d → Pt d → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hdiag : ∀ a, w a a = 0)
    (hn : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 ≤ w a b)
    (hd : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ 1)
    (hsupp : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 < w a b → AreCompatible K a b)
    (ho : Odd T.card) (hc : 5 ≤ T.card)
    (hbad : ((T.card : ℝ) - 1) / 2 < weight w T)
    (hproper : ∀ U : Finset (Pt d), U ⊂ T → Odd U.card →
      weight w U ≤ ((U.card : ℝ) - 1) / 2) :
    IsTwoConnected (compatGraph K T) := by
  let G := compatGraph K T
  have hdel : ∀ v : T, (G.induce {u : T | u ≠ v}).Connected := by
    intro v
    let V := {u : T | u ≠ v}
    let H := G.induce V
    have hne : Nonempty V := by
      have hp : 0 < (T.erase v.val).card := by
        rw [Finset.card_erase_of_mem v.property]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hx
      exact ⟨⟨⟨x, hxt⟩, fun h => hxv (congrArg Subtype.val h)⟩⟩
    letI : Nonempty V := hne
    refine ⟨?_⟩
    intro a b
    by_contra hnot
    let R := fun x : Pt d => ∃ z : V, z.val.val = x ∧ H.Reachable a z
    let A := (T.erase v.val).filter R
    let B := (T.erase v.val).filter (fun x => ¬ R x)
    have hmem : ∀ z : V, z.val.val ∈ T.erase v.val := by
      intro z
      exact Finset.mem_erase.mpr
        ⟨fun h => z.property (Subtype.ext h), z.val.property⟩
    have ha : A.Nonempty := by
      refine ⟨a.val.val, Finset.mem_filter.mpr ⟨hmem a, a, rfl, ?_⟩⟩
      exact ⟨SimpleGraph.Walk.nil⟩
    have hb : B.Nonempty := by
      refine ⟨b.val.val, Finset.mem_filter.mpr ⟨hmem b, ?_⟩⟩
      rintro ⟨z, hz, hr⟩
      have he : z = b := Subtype.ext (Subtype.ext hz)
      subst z
      exact hnot hr
    have hab : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    have he : A ∪ B = T.erase v.val := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hr : R x
        · exact Or.inl ⟨hx, hr⟩
        · exact Or.inr ⟨hx, hr⟩
    have hz : ∀ x ∈ A, ∀ y ∈ B, w x y = 0 := by
      intro x hx y hy
      obtain ⟨hxt, z, hzx, hr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyt, hnr⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyv, hyT⟩ := Finset.mem_erase.mp hyt
      have hxT := (Finset.mem_erase.mp hxt).2
      have hxy : x ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp hab hx hy
      refine le_antisymm (le_of_not_gt ?_) (hn x hxT y hyT hxy)
      intro hpos
      let t : V := ⟨⟨y, hyT⟩, fun h => hyv (congrArg Subtype.val h)⟩
      have hadj : H.Adj z t := by
        change AreCompatible K z.val.val y
        rw [hzx]
        exact hsupp x hxT y hyT hxy hpos
      exact hnr ⟨t, rfl, hr.trans hadj.reachable⟩
    exact no_cut_of_violation hsym hdiag hd ho hbad hproper
      v.property ha hb hab he hz
  haveI : Nonempty T := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact ⟨⟨x, hx⟩⟩
  refine ⟨⟨?_⟩, hdel⟩
  · intro a b
    by_cases he : a = b
    · subst b
      exact ⟨SimpleGraph.Walk.nil⟩
    have hba : b.val ∈ T.erase a.val := Finset.mem_erase.mpr
      ⟨fun h => he (Subtype.ext h.symm), b.property⟩
    have hp : 0 < ((T.erase a.val).erase b.val).card := by
      rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem a.property]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    obtain ⟨hxb, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxa, hxT⟩ := Finset.mem_erase.mp hx'
    let v : T := ⟨x, hxT⟩
    have hav : a ≠ v := fun h => hxa (congrArg Subtype.val h.symm)
    have hbv : b ≠ v := fun h => hxb (congrArg Subtype.val h.symm)
    let f : (G.induce {u : T | u ≠ v}) →g G :=
      ⟨Subtype.val, fun h => h⟩
    exact ((hdel v).preconnected ⟨a, hav⟩ ⟨b, hbv⟩).map f

private theorem reduce_weights {w : Pt d → Pt d → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hdiag : ∀ a, w a a = 0)
    (hn : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ w a b)
    (hd : ∀ a ∈ S, ∑ b ∈ S.erase a, w a b ≤ 1)
    (hsupp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < w a b → AreCompatible K a b)
    (hcheck : ∀ T, T ⊆ S → Odd T.card → 3 ≤ T.card → Required K T →
      weight w T ≤ ((T.card : ℝ) - 1) / 2) :
    ∀ T, T ⊆ S → Odd T.card → weight w T ≤ ((T.card : ℝ) - 1) / 2 := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht ho
    by_cases hc : 3 ≤ T.card
    · by_contra! hbad
      have hproper : ∀ U : Finset (Pt d), U ⊂ T → Odd U.card →
          weight w U ≤ ((U.card : ℝ) - 1) / 2 := by
        intro U hu huodd
        exact ih U hu (hu.1.trans ht) huodd
      have hn' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 ≤ w a b :=
        fun a ha b hb => hn a (ht ha) b (ht hb)
      have hd' : ∀ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ 1 :=
        fun _ ha => degree_subset hn hd ht ha
      have hs' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 0 < w a b → AreCompatible K a b :=
        fun a ha b hb => hsupp a (ht ha) b (ht hb)
      have hr : Required K T := by
        intro h5 _
        exact ⟨two_connected_of_violation hsym hdiag hn' hd' hs' ho h5 hbad hproper,
          factor_critical_of_violation hsym hdiag hn' hd' hs' ho hbad hproper⟩
      exact (not_le.mpr hbad) (hcheck T ht ho hc hr)
    · obtain ⟨k, hk⟩ := ho
      have h1 : T.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp [weight_singleton]

private theorem required_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) (htest : SatisfiesReducedOddTests K S)
    (ht : T ⊆ S) (ho : Odd T.card) (hc : 3 ≤ T.card) (hr : Required K T) :
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have hT : (T : Set (Pt d)) ⊆ frontier K := fun _ h => hS (ht h)
  have hnT := noTriple_subset hn ht
  by_cases hm : HasMark K T
  · by_cases h5 : 5 ≤ T.card
    · obtain ⟨h₂, hf⟩ := hr h5 hm
      exact htest T ht ho h5 hm h₂ (critical_change hf)
    · obtain ⟨k, hk⟩ := ho
      exact (marked_three_bound hd hK hT hnT (by omega) hm).le
  · have hv := finite_odd_volume hK hT hnT ho
    have he := (inclusion_exclusion hK T).2 hm
    linarith

private theorem required_strict_bound (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    (he : (S : Set (Pt d)) ⊆ K.extremePoints ℝ)
    (htest : SatisfiesStrictReducedOddTests K S)
    (ht : T ⊆ S) (ho : Odd T.card) (hc : 3 ≤ T.card) (hr : Required K T) :
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2 := by
  have hT : (T : Set (Pt d)) ⊆ frontier K := fun _ h => hS (ht h)
  have hnT := noTriple_subset hn ht
  by_cases hm : HasMark K T
  · by_cases h5 : 5 ≤ T.card
    · obtain ⟨h₂, hf⟩ := hr h5 hm
      exact htest T ht ho h5 hm h₂ (critical_change hf)
    · obtain ⟨k, hk⟩ := ho
      exact marked_three_bound hd hK hT hnT (by omega) hm
  · have hv := strict_odd_volume hd hK hT hnT ho (fun _ h => he (ht h)) hc
    have hi := (inclusion_exclusion hK T).2 hm
    linarith

private noncomputable def offDiag (K : Set (Pt d)) (a b : Pt d) : ℝ :=
  if a = b then 0 else pairOverlap K a b

private theorem offDiag_symm (K : Set (Pt d)) (a b : Pt d) :
    offDiag K a b = offDiag K b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [offDiag, h, Ne.symm h, overlap_symm K a b]

private theorem offDiag_degree (K : Set (Pt d)) (S : Finset (Pt d)) (a : Pt d) :
    ∑ b ∈ S.erase a, offDiag K a b = ∑ b ∈ S.erase a, pairOverlap K a b := by
  apply Finset.sum_congr rfl
  intro b hb
  simp [offDiag, (Finset.mem_erase.mp hb).1.symm]

private theorem offDiag_weight (K : Set (Pt d)) (T : Finset (Pt d)) :
    weight (offDiag K) T = pairOverlapSum K T := by
  rw [pairWeight_eq]
  apply weight_congr
  intro a _ b _ hab
  simp [offDiag, hab]

private theorem reduced_to_all (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d))) (htest : SatisfiesReducedOddTests K S) :
    ∀ T, T ⊆ S → Odd T.card → pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have hnon : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ offDiag K a b := by
    intro a _ b _ hab
    simpa [offDiag, hab] using overlap_nonneg K a b
  have hdeg : ∀ a ∈ S, ∑ b ∈ S.erase a, offDiag K a b ≤ 1 := by
    intro a ha
    rw [offDiag_degree]
    exact degree_le hK hS hn ha
  have hsupp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < offDiag K a b → AreCompatible K a b := by
    intro a ha b hb hab hp
    apply (overlap_pos_iff hK (hK.frontier_subset (hS ha))
      (hK.frontier_subset (hS hb)) hab).mp
    simpa [offDiag, hab] using hp
  have hcheck : ∀ U, U ⊆ S → Odd U.card → 3 ≤ U.card → Required K U →
      weight (offDiag K) U ≤ ((U.card : ℝ) - 1) / 2 := by
    intro U hu ho hc hr
    rw [offDiag_weight]
    exact required_bound hd hK hS hn htest hu ho hc hr
  intro U hu ho
  rw [← offDiag_weight]
  exact reduce_weights (offDiag_symm K) (fun a => by simp [offDiag])
    hnon hdeg hsupp hcheck U hu ho

end OddReduction

section StrictScaling

open Filter Topology

private theorem eventually_finset {α β : Type*} {l : Filter β} (I : Finset α)
    (P : α → β → Prop) (h : ∀ i ∈ I, ∀ᶠ x in l, P i x) :
    ∀ᶠ x in l, ∀ i ∈ I, P i x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hi := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h a (Finset.mem_insert_self a I), hi] with x hx hI
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact hx
    · exact hI i hi'

private theorem scale_strict {a b : ℝ} (h : a < b) :
    ∀ᶠ c in 𝓝[>] (1 : ℝ), c * a ≤ b := by
  have hc : Continuous (fun c : ℝ => c * a) := continuous_id.mul continuous_const
  have he : ∀ᶠ c in 𝓝 (1 : ℝ), c * a < b :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using h : (1 : ℝ) * a < b))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h' => h'.le

variable {d : ℕ} {K : Set (Fin d → ℝ)} {S : Finset (Fin d → ℝ)}

private theorem exists_scale (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    (he : (S : Set (Pt d)) ⊆ K.extremePoints ℝ)
    (htest : SatisfiesStrictReducedOddTests K S) :
    ∃ c : ℝ, 1 < c ∧
      (∀ a ∈ S, c * (∑ b ∈ S.erase a, pairOverlap K a b) ≤ 1) ∧
      ∀ T, T ⊆ S → Odd T.card → 3 ≤ T.card → Required K T →
        c * pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
  have hdeg : ∀ᶠ c in 𝓝[>] (1 : ℝ),
      ∀ a ∈ S, c * (∑ b ∈ S.erase a, pairOverlap K a b) ≤ 1 := by
    apply eventually_finset
    intro a ha
    exact scale_strict (degree_lt hK hS hn ha (he ha))
  have hodd : ∀ᶠ c in 𝓝[>] (1 : ℝ), ∀ T ∈ S.powerset,
      Odd T.card → 3 ≤ T.card → Required K T →
        c * pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 := by
    apply eventually_finset
    intro T ht
    by_cases h : Odd T.card ∧ 3 ≤ T.card ∧ Required K T
    · have hb := required_strict_bound hd hK hS hn he htest
        (Finset.mem_powerset.mp ht) h.1 h.2.1 h.2.2
      filter_upwards [scale_strict hb] with c hc
      exact fun _ _ _ => hc
    · exact Filter.Eventually.of_forall fun _ ho hc hr => (h ⟨ho, hc, hr⟩).elim
  have hgt : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc, hcd, hco⟩ := (hgt.and (hdeg.and hodd)).exists
  exact ⟨c, hc, hcd, fun T ht => hco T (Finset.mem_powerset.mpr ht)⟩

private theorem scaled_matching (hd : 1 ≤ d) (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    (he : (S : Set (Pt d)) ⊆ K.extremePoints ℝ)
    (htest : SatisfiesStrictReducedOddTests K S) :
    ∃ (Ms : Finset (Finset (Sym2 (Pt d)))) (p : Finset (Sym2 (Pt d)) → ℝ),
      IsRandomMatching S Ms p ∧
      (∀ a ∈ S, ∀ b ∈ S, AreCompatible K a b →
        pairOverlap K a b < matchingEdgeProb Ms p a b) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ AreCompatible K a b →
        matchingEdgeProb Ms p a b = 0) ∧
      (∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Pt d))) ∧
      (∀ Y, Y ⊆ S → (∃ x ∈ Y, ∃ y ∈ Y, AreCompatible K x y) →
        expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Pt d))) := by
  obtain ⟨c, hc, hdeg, hcheck⟩ := exists_scale hd hK hS hn he htest
  let w := fun a b => c * offDiag K a b
  have hc0 : 0 < c := by linarith
  have hsym : ∀ a b, w a b = w b a := by
    intro a b
    dsimp [w]
    rw [offDiag_symm K a b]
  have hdiag : ∀ a, w a a = 0 := by simp [w, offDiag]
  have hnon : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ w a b := by
    intro a _ b _ hab
    simpa [w, offDiag, hab] using mul_nonneg hc0.le (overlap_nonneg K a b)
  have hdegree : ∀ a ∈ S, ∑ b ∈ S.erase a, w a b ≤ 1 := by
    intro a ha
    dsimp [w]
    rw [← Finset.mul_sum, offDiag_degree]
    exact hdeg a ha
  have hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ AreCompatible K a b → w a b = 0 := by
    intro a ha b hb hab hnot
    have hz := overlap_zero_of_incompatible hK (hK.frontier_subset (hS ha))
      (hK.frontier_subset (hS hb)) hab hnot
    simp [w, offDiag, hab, hz]
  have hsupp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 < w a b → AreCompatible K a b := by
    intro a ha b hb hab hp
    by_contra hnot
    exact hp.ne' (hzero a ha b hb hab hnot)
  have hreq : ∀ T, T ⊆ S → Odd T.card → 3 ≤ T.card → Required K T →
      weight w T ≤ ((T.card : ℝ) - 1) / 2 := by
    intro T ht ho h3 hr
    dsimp [w]
    rw [weight_smul, offDiag_weight]
    exact hcheck T ht ho h3 hr
  have hall := reduce_weights hsym hdiag hnon hdegree hsupp hreq
  obtain ⟨Ms, p, hm, hmarg⟩ :=
    (Edmonds.lemma_3_3_edmonds S w hsym hdiag).mpr ⟨hnon, hdegree, hall⟩
  have hstrict : ∀ a ∈ S, ∀ b ∈ S, AreCompatible K a b →
      pairOverlap K a b < matchingEdgeProb Ms p a b := by
    intro a ha b hb hab
    rw [hmarg a ha b hb hab.1]
    have hp := (overlap_pos_iff hK (hK.frontier_subset (hS ha))
      (hK.frontier_subset (hS hb)) hab.1).mpr hab
    simpa [w, offDiag, hab.1] using mul_lt_mul_of_pos_right hc hp
  have hmono : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      pairOverlap K a b ≤ matchingEdgeProb Ms p a b := by
    intro a ha b hb hab
    rw [hmarg a ha b hb hab]
    simpa [w, offDiag, hab] using
      mul_le_mul_of_nonneg_right hc.le (overlap_nonneg K a b)
  refine ⟨Ms, p, hm, hstrict, ?_, ?_, ?_⟩
  · intro a ha b hb hab hnot
    rw [hmarg a ha b hb hab, hzero a ha b hb hab hnot]
  · intro Y hy
    rw [expected_matching_formula hm hy]
    have hw : pairOverlapSum K Y ≤ weight (matchingEdgeProb Ms p) Y := by
      rw [pairWeight_eq]
      exact weight_mono fun a ha b hb hab => hmono a (hy ha) b (hy hb) hab
    exact le_trans (sub_le_sub_left hw _) (inclusion_exclusion hK Y).1
  · intro Y hy hpair
    obtain ⟨x, hx, y, hy', hxy⟩ := hpair
    rw [expected_matching_formula hm hy]
    have hw : pairOverlapSum K Y < weight (matchingEdgeProb Ms p) Y := by
      rw [pairWeight_eq]
      exact weight_strict_mono
        (fun a ha b hb hab => hmono a (hy ha) b (hy hb) hab)
        hx hy' hxy.1 (hstrict x (hy hx) y (hy hy') hxy)
    exact lt_of_lt_of_le (sub_lt_sub_left hw _) (inclusion_exclusion hK Y).1

end StrictScaling

section ExactMatching

variable {d : ℕ} {K : Set (Fin d → ℝ)} {S : Finset (Fin d → ℝ)}

private theorem exact_matching (hK : IsConvexBody K)
    (hS : (S : Set (Pt d)) ⊆ frontier K)
    (hn : NoLitTriple K (S : Set (Pt d)))
    (hall : ∀ T, T ⊆ S → Odd T.card → pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2) :
    ∃ (Ms : Finset (Finset (Sym2 (Pt d)))) (p : Finset (Sym2 (Pt d)) → ℝ),
      IsRandomMatching S Ms p ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → matchingEdgeProb Ms p i j = pairOverlap K i j) ∧
      (∀ M ∈ Ms, 0 < p M → ∀ x y, s(x, y) ∈ M → AreCompatible K x y) ∧
      ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Pt d)) := by
  have hnon : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ offDiag K a b := by
    intro a _ b _ hab
    simpa [offDiag, hab] using overlap_nonneg K a b
  have hdeg : ∀ a ∈ S, ∑ b ∈ S.erase a, offDiag K a b ≤ 1 := by
    intro a ha
    rw [offDiag_degree]
    exact degree_le hK hS hn ha
  have hodd : ∀ T, T ⊆ S → Odd T.card →
      weight (offDiag K) T ≤ ((T.card : ℝ) - 1) / 2 := by
    intro T ht ho
    rw [offDiag_weight]
    exact hall T ht ho
  obtain ⟨Ms, p, hm, he⟩ := (Edmonds.lemma_3_3_edmonds S (offDiag K)
    (offDiag_symm K) (fun a => by simp [offDiag])).mpr ⟨hnon, hdeg, hodd⟩
  have hmarg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      matchingEdgeProb Ms p a b = pairOverlap K a b := by
    intro a ha b hb hab
    simpa [offDiag, hab] using he a ha b hb hab
  refine ⟨Ms, p, hm, hmarg, ?_, ?_⟩
  · apply matching_supported hK hS hm
    intro a ha b hb hab hnot
    rw [hmarg a ha b hb hab]
    exact overlap_zero_of_incompatible hK (hK.frontier_subset (hS ha))
      (hK.frontier_subset (hS hb)) hab hnot
  · intro Y hy
    rw [expected_matching_formula hm hy]
    have hw : weight (matchingEdgeProb Ms p) Y = pairOverlapSum K Y := by
      rw [pairWeight_eq]
      exact weight_congr fun a ha b hb hab => hmarg a (hy ha) b (hy hb) hab
    rw [hw]
    exact (inclusion_exclusion hK Y).1

end ExactMatching

end PointInstances

theorem theorem_3_1_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) :
    ((∃ (Ps : Finset (Finset (Finset (Fin d → ℝ)))) (p : Finset (Finset (Fin d → ℝ)) → ℝ),
        IsRandomIlluminablePartition K S Ps p ∧
        ∀ Y, Y ⊆ S → expectedPartitionClassCount Ps p Y ≤ volRatio K (Y : Set (Fin d → ℝ))) ↔
      (∀ T, T ⊆ S → Odd T.card → pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2)) ∧
    ((∀ T, T ⊆ S → Odd T.card → pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2) ↔
      SatisfiesReducedOddTests K S) ∧
    (SatisfiesReducedOddTests K S →
      ∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
        IsRandomMatching S Ms p ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → matchingEdgeProb Ms p i j = pairOverlap K i j) ∧
        (∀ M ∈ Ms, 0 < p M → ∀ x y, s(x, y) ∈ M → AreCompatible K x y) ∧
        ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Fin d → ℝ))) ∧
    ((S : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ → SatisfiesStrictReducedOddTests K S →
      ∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
        IsRandomMatching S Ms p ∧
        (∀ i ∈ S, ∀ j ∈ S, AreCompatible K i j → pairOverlap K i j < matchingEdgeProb Ms p i j) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ AreCompatible K i j → matchingEdgeProb Ms p i j = 0) ∧
        (∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Fin d → ℝ))) ∧
        (∀ Y, Y ⊆ S → (∃ x ∈ Y, ∃ y ∈ Y, AreCompatible K x y) →
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨Ps, p, hp, hv⟩
    exact partition_necessity hK hNoT hp hv
  · intro hall
    obtain ⟨Ms, p, hm, _, hc, hv⟩ := exact_matching hK hS hNoT hall
    obtain ⟨Ps, q, hp, he⟩ := partition_of_matching hK hS hm hc
    refine ⟨Ps, q, hp, ?_⟩
    intro Y hy
    rw [he Y]
    exact hv Y hy
  · intro hall T ht ho _ _ _ _
    exact hall T ht ho
  · exact reduced_to_all hd hK hS hNoT
  · intro ht
    exact exact_matching hK hS hNoT (reduced_to_all hd hK hS hNoT ht)
  · exact scaled_matching hd hK hS hNoT

section Product

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} {K : ∀ i, Set (Fin (d i) → ℝ)}
    {S : ∀ i, Finset (Fin (d i) → ℝ)}

section ProductAux

attribute [local instance 2000] pointDecEq

private theorem product_frontier (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hy : Y ⊆ Fintype.piFinset S) :
    (Y : Set (∀ i, Fin (d i) → ℝ)) ⊆ frontier (Set.univ.pi K) := by
  intro x hx
  have hxi : ∀ i, x i ∈ S i := Fintype.mem_piFinset.mp (hy hx)
  rw [(IsConvexBody.pi hK).frontier_eq_sdiff]
  constructor
  · intro i _
    exact (hK i).frontier_subset (hS i (hxi i))
  · intro hint
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    let f : (Fin (d i) → ℝ) → (∀ j, Fin (d j) → ℝ) :=
      fun t => Function.update x i t
    have hf : Continuous f := by
      apply continuous_pi
      intro j
      by_cases hji : j = i
      · subst j
        simp only [f, Function.update_self]
        exact continuous_id
      · simp only [f, Function.update_of_ne hji]
        exact continuous_const
    have hsub : f ⁻¹' interior (Set.univ.pi K) ⊆ K i := by
      intro t ht
      have ht' : f t ∈ Set.univ.pi K := interior_subset ht
      simpa [f] using ht' i (Set.mem_univ i)
    have hmem : x i ∈ f ⁻¹' interior (Set.univ.pi K) := by
      change Function.update x i (x i) ∈ interior (Set.univ.pi K)
      rw [Function.update_eq_self]
      exact hint
    exact (hS i (hxi i)).2 (interior_maximal hsub
      (isOpen_interior.preimage hf) hmem)

private theorem product_compatible_coordinate (hK : ∀ i, IsConvexBody (K i))
    {x y : ∀ i, Fin (d i) → ℝ}
    (hx : x ∈ Set.univ.pi K) (hy : y ∈ Set.univ.pi K)
    (hc : AreCompatible (Set.univ.pi K) x y)
    {i : ι} (hne : x i ≠ y i) :
    AreCompatible (K i) (x i) (y i) := by
  have hsub := (areCompatible_iff_sub_mem_interior_sub
    (IsConvexBody.pi hK) hx hy hc.1).mp hc
  obtain ⟨a, ha, b, hb, hab⟩ := hsub
  have hcoord : ∀ z ∈ interior (Set.univ.pi K), z i ∈ interior (K i) := by
    intro z hz
    let f : (Fin (d i) → ℝ) → (∀ j, Fin (d j) → ℝ) :=
      fun t => Function.update z i t
    have hf : Continuous f := by
      apply continuous_pi
      intro j
      by_cases hji : j = i
      · subst j
        simp only [f, Function.update_self]
        exact continuous_id
      · simp only [f, Function.update_of_ne hji]
        exact continuous_const
    have hsub' : f ⁻¹' interior (Set.univ.pi K) ⊆ K i := by
      intro t ht
      have ht' : f t ∈ Set.univ.pi K := interior_subset ht
      simpa [f] using ht' i (Set.mem_univ i)
    apply interior_maximal hsub' (isOpen_interior.preimage hf)
    change Function.update z i (z i) ∈ interior (Set.univ.pi K)
    rw [Function.update_eq_self]
    exact hz
  apply (areCompatible_iff_sub_mem_interior_sub (hK i)
    (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) hne).mpr
  refine ⟨a i, hcoord a ha, b i, hcoord b hb, ?_⟩
  exact congrFun hab i

private theorem product_lit_class (hK : ∀ i, IsConvexBody (K i))
    {C : ∀ i, Finset (Fin (d i) → ℝ)}
    (hC : ∀ i, (C i : Set (Fin (d i) → ℝ)) ⊆ K i)
    (hl : ∀ i, IsLitSet (K i) (C i : Set (Fin (d i) → ℝ)))
    (hne : ∀ i, (C i).Nonempty) :
    IsLitSet (Set.univ.pi K)
      {x : ∀ i, Fin (d i) → ℝ | ∀ i, x i ∈ C i} := by
  choose u hu using hl
  refine ⟨u, ?_⟩
  intro x hx
  have hi : ∀ i, Illuminates (K i) (u i) (x i) := fun i => hu i (x i) (hx i)
  have hune : u ≠ 0 := by
    intro h
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact (hi i).1 (congrFun h i)
  have hs : ∀ i, ∃ s : ℝ, 0 < s ∧ x i + s • u i ∈ interior (K i) :=
    fun i => (hi i).2
  choose s hspos hsin using hs
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset ι) s
    Finset.univ_nonempty
  refine ⟨hune, s j, hspos j, ?_⟩
  let V : Set (∀ i, Fin (d i) → ℝ) :=
    ⋂ i, (fun z : ∀ j, Fin (d j) → ℝ => z i) ⁻¹' interior (K i)
  have hop : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_interior.preimage (continuous_apply i)
  have hsub : V ⊆ Set.univ.pi K := by
    intro z hz i _
    exact interior_subset (Set.mem_iInter.mp hz i)
  apply interior_maximal hsub hop
  apply Set.mem_iInter.mpr
  intro i
  exact Illuminates.mono (hK i).convex (hC i (hx i))
    (hspos i) (hsin i) (hspos j) (hj i (Finset.mem_univ i))

private theorem product_partition_lights (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    {P : ∀ i, Finset (Finset (Fin (d i) → ℝ))}
    (hp : ∀ i, IsPartitionOn (S i) (P i))
    (hl : ∀ i, ∀ C ∈ P i, IsLitSet (K i) (C : Set (Fin (d i) → ℝ)))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hy : Y ⊆ Fintype.piFinset S) :
    minLights (Set.univ.pi K) (Y : Set _) ≤
      ((Fintype.piFinset P).filter (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card := by
  let Q := (Fintype.piFinset P).filter (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)
  have hlight : ∀ C ∈ Q, ∃ u : ∀ i, Fin (d i) → ℝ,
      ∀ x : ∀ i, Fin (d i) → ℝ, (∀ i, x i ∈ C i) →
        Illuminates (Set.univ.pi K) u x := by
    intro C hc
    have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
    have hsub : ∀ i, (C i : Set (Fin (d i) → ℝ)) ⊆ K i := by
      intro i x hx
      exact (hK i).frontier_subset (hS i (((hp i).1 _ (hmem i)).2 hx))
    exact product_lit_class hK hsub (fun i => hl i _ (hmem i))
      (fun i => ((hp i).1 _ (hmem i)).1)
  choose! u hu using hlight
  have hcover : IlluminatesSet (Set.univ.pi K) (Q.image u) (Y : Set _) := by
    intro x hx
    have hxi := Fintype.mem_piFinset.mp (hy hx)
    have hclass : ∀ i, ∃ C ∈ P i, x i ∈ C :=
      fun i => class_exists (hp i) (hxi i)
    choose C hc hxc using hclass
    have hCQ : C ∈ Q :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc, x, hx, hxc⟩
    exact ⟨u C, Finset.mem_image_of_mem u hCQ, hu C hCQ x hxc⟩
  exact (minLights_le_of_illuminatesSet hcover).trans Finset.card_image_le

private noncomputable def translateCell {n : ℕ} (A : Set (Pt n))
    (D C : Finset (Pt n)) : Set (Pt n) :=
  {z | D.filter (fun x => z ∈ A + {x}) = C}

private noncomputable def cellMass {n : ℕ} (A : Set (Pt n))
    (D C : Finset (Pt n)) : ℝ :=
  (volume (translateCell A D C)).toReal / (volume A).toReal

private theorem cellMass_nonneg {n : ℕ} (A : Set (Pt n))
    (D C : Finset (Pt n)) : 0 ≤ cellMass A D C :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem mem_cell_iff {n : ℕ} {A : Set (Pt n)}
    {D C : Finset (Pt n)} (hc : C ⊆ D) {z : Pt n} :
    z ∈ translateCell A D C ↔ ∀ x ∈ D, (x ∈ C ↔ z ∈ A + {x}) := by
  change D.filter (fun x => z ∈ A + {x}) = C ↔ _
  constructor
  · intro h x hx
    rw [← h, Finset.mem_filter]
    exact ⟨And.right, fun hz => ⟨hx, hz⟩⟩
  · intro h
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun hx => (h x hx.1).mpr hx.2,
      fun hx => ⟨hc hx, (h x (hc hx)).mp hx⟩⟩

private theorem cell_measurable {n : ℕ} {A : Set (Pt n)}
    (hA : IsConvexBody A) {D C : Finset (Pt n)} (hc : C ⊆ D) :
    MeasurableSet (translateCell A D C) := by
  let B := fun x : D => if x.val ∈ C then A + {x.val} else (A + {x.val})ᶜ
  have he : translateCell A D C = ⋂ x : D, B x := by
    ext z
    rw [mem_cell_iff hc, Set.mem_iInter]
    constructor
    · intro h x
      dsimp [B]
      split
      next hx => exact (h _ x.property).mp hx
      next hx => exact fun hz => hx ((h _ x.property).mpr hz)
    · intro h x hx
      have hz := h ⟨x, hx⟩
      by_cases hm : x ∈ C
      · simp only [B, hm, if_true] at hz
        exact iff_of_true hm hz
      · simp only [B, hm, if_false, Set.mem_compl_iff] at hz
        exact iff_of_false hm hz
  rw [he]
  apply MeasurableSet.iInter
  intro x
  have hm : MeasurableSet (A + {x.val}) := by
    rw [add_singleton_image]
    exact (hA.isCompact.image (continuous_id.add continuous_const)).measurableSet
  dsimp [B]
  split
  · exact hm
  · exact hm.compl

private theorem cell_disjoint {n : ℕ} (A : Set (Pt n)) (D : Finset (Pt n))
    {C E : Finset (Pt n)} (hne : C ≠ E) :
    Disjoint (translateCell A D C) (translateCell A D E) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  change D.filter (fun x => z ∈ A + {x}) = C at hz
  change D.filter (fun x => z ∈ A + {x}) = E at hz'
  exact hne (hz.symm.trans hz')

private noncomputable def lineCost {α : Type*}
    (D : Finset α) (w : Finset α → ℝ) (Z : Finset α) : ℝ :=
  ∑ C ∈ D.powerset, if (C ∩ Z).Nonempty then w C else 0

private noncomputable def partMass {α : Type*} (P : Finset (Finset α))
    (C : Finset α) : ℝ := if C ∈ P then 1 else 0

private theorem lineCost_part {α : Type*} {D : Finset α}
    {P : Finset (Finset α)} (hp : IsPartitionOn D P) (Z : Finset α) :
    lineCost D (partMass P) Z = (partitionClassCount P Z : ℝ) := by
  have hs : P ⊆ D.powerset := by
    intro C hc
    exact Finset.mem_powerset.mpr (hp.1 C hc).2
  let g := fun C : Finset α => if (C ∩ Z).Nonempty then partMass P C else 0
  have he : ∑ C ∈ P, g C = ∑ C ∈ D.powerset, g C := by
    apply Finset.sum_subset hs
    intro C _ hc
    simp [g, partMass, hc]
  change (∑ C ∈ D.powerset, g C) = _
  rw [← he]
  calc
    _ = ∑ C ∈ P, if (C ∩ Z).Nonempty then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro C hc
      simp [g, partMass, hc]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [partitionClassCount]

private theorem lineCost_cell {n : ℕ} {A : Set (Pt n)}
    (hA : IsConvexBody A) {D Z : Finset (Pt n)} (hz : Z ⊆ D) :
    lineCost D (cellMass A D) Z = volRatio A (Z : Set (Pt n)) := by
  let I := D.powerset.filter (fun C => (C ∩ Z).Nonempty)
  have hsub : ∀ C ∈ I, C ⊆ D :=
    fun C hc => Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1
  have he : A + (Z : Set (Pt n)) = ⋃ C ∈ I, translateCell A D C := by
    ext t
    constructor
    · rintro ⟨a, ha, x, hx, rfl⟩
      let C := D.filter (fun y => a + x ∈ A + {y})
      have hxc : x ∈ C :=
        Finset.mem_filter.mpr ⟨hz hx, ⟨a, ha, x, rfl, rfl⟩⟩
      have hci : C ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          x, Finset.mem_inter.mpr ⟨hxc, hx⟩⟩
      exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hci, rfl⟩⟩
    · intro ht
      obtain ⟨C, ht⟩ := Set.mem_iUnion.mp ht
      obtain ⟨hc, ht⟩ := Set.mem_iUnion.mp ht
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
      obtain ⟨hxc, hxz⟩ := Finset.mem_inter.mp hx
      have htx := ((mem_cell_iff (hsub C hc)).mp ht x (hz hxz)).mp hxc
      exact ⟨t - x, mem_translate.mp htx, x, hxz, sub_add_cancel _ _⟩
  have hdis : Set.PairwiseDisjoint (I : Set (Finset (Pt n)))
      (translateCell A D) := by
    intro C _ E _ hne
    exact cell_disjoint A D hne
  have hf : ∀ C ∈ I, volume (translateCell A D C) ≠ ⊤ := by
    intro C hc
    refine (lt_of_le_of_lt (measure_mono ?_)
      (hA.isCompact.add Z.finite_toSet.isCompact).measure_lt_top).ne
    rw [he]
    exact Set.subset_iUnion_of_subset C (Set.subset_iUnion_of_subset hc Set.Subset.rfl)
  unfold lineCost volRatio
  rw [← Finset.sum_filter, he, measure_biUnion_finset hdis
    (fun C hc => cell_measurable hA (hsub C hc)), ENNReal.toReal_sum hf,
    Finset.sum_div]
  rfl

private theorem positive_cell {n : ℕ} {A : Set (Pt n)}
    (hA : IsConvexBody A) {D : Finset (Pt n)}
    {x y : Pt n} (hx : x ∈ D) (hy : y ∈ D)
    (hxA : x ∈ A) (hyA : y ∈ A)
    (hc : x = y ∨ AreCompatible A x y) :
    ∃ C ∈ D.powerset, x ∈ C ∧ y ∈ C ∧ 0 < cellMass A D C := by
  let V := (A + {x}) ∩ (A + {y})
  have hp : 0 < volume V := by
    rcases hc with h | h
    · subst y
      simpa [V, translate_volume] using hA.volume_pos
    · have hpos := (overlap_pos_iff hA hxA hyA h.1).mpr h
      by_contra! hzero
      have he : volume V = 0 := le_antisymm hzero (by positivity)
      change 0 < (volume V).toReal / (volume A).toReal at hpos
      simp [he] at hpos
  let I := D.powerset.filter (fun C => x ∈ C ∧ y ∈ C)
  have hsub : V ⊆ ⋃ C ∈ I, translateCell A D C := by
    intro t ht
    let C := D.filter (fun a => t ∈ A + {a})
    have hCI : C ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_filter.mpr ⟨hx, ht.1⟩, Finset.mem_filter.mpr ⟨hy, ht.2⟩⟩
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hCI, rfl⟩⟩
  have hsum : 0 < ∑ C ∈ I, volume (translateCell A D C) :=
    hp.trans_le ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  have hex : ∃ C ∈ I, 0 < volume (translateCell A D C) := by
    by_contra! h
    have he : ∑ C ∈ I, volume (translateCell A D C) = 0 :=
      Finset.sum_eq_zero fun C hc => le_antisymm (h C hc) (by positivity)
    exact hsum.ne' he
  obtain ⟨C, hC, hpos⟩ := hex
  obtain ⟨hCD, hxC, hyC⟩ := Finset.mem_filter.mp hC
  have hf : volume (translateCell A D C) < ⊤ := by
    have hs : translateCell A D C ⊆ A + {x} := by
      intro t ht
      exact ((mem_cell_iff (Finset.mem_powerset.mp hCD)).mp ht x hx).mp hxC
    refine lt_of_le_of_lt (measure_mono hs) ?_
    rw [translate_volume]
    exact hA.volume_lt_top
  exact ⟨C, hCD, hxC, hyC,
    div_pos (ENNReal.toReal_pos hpos.ne' hf.ne) hA.volume_toReal_pos⟩

private noncomputable def boxScore
    (S : ∀ i, Finset (Pt (d i)))
    (Y : Finset (∀ i, Pt (d i)))
    (w : ∀ i, Finset (Pt (d i)) → ℝ) : ℝ :=
  ∑ C ∈ Fintype.piFinset (fun i => (S i).powerset),
    if ∃ y ∈ Y, ∀ i, y i ∈ C i then ∏ i, w i (C i) else 0

private theorem boxScore_partition
    {P : ∀ i, Finset (Finset (Pt (d i)))}
    (hp : ∀ i, IsPartitionOn (S i) (P i)) (Y : Finset (∀ i, Pt (d i))) :
    boxScore S Y (fun i => partMass (P i)) =
      (((Fintype.piFinset P).filter (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card : ℝ) := by
  let D := Fintype.piFinset (fun i => (S i).powerset)
  let g := fun C : ∀ i, Finset (Pt (d i)) =>
    if ∃ y ∈ Y, ∀ i, y i ∈ C i then ∏ i, partMass (P i) (C i) else 0
  have hsub : Fintype.piFinset P ⊆ D := by
    intro C hc
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_powerset.mpr ((hp i).1 _ (Fintype.mem_piFinset.mp hc i)).2
  have he : ∑ C ∈ Fintype.piFinset P, g C = ∑ C ∈ D, g C := by
    apply Finset.sum_subset hsub
    intro C _ hc
    have hn : ∃ i, C i ∉ P i := by
      by_contra! h
      exact hc (Fintype.mem_piFinset.mpr h)
    obtain ⟨i, hi⟩ := hn
    have hz : ∏ j, partMass (P j) (C j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [partMass, hi])
    simp [g, hz]
  change (∑ C ∈ D, g C) = _
  rw [← he]
  calc
    _ = ∑ C ∈ Fintype.piFinset P,
        if ∃ y ∈ Y, ∀ i, y i ∈ C i then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro C hc
      have hone : ∏ i, partMass (P i) (C i) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp [partMass, Fintype.mem_piFinset.mp hc i]
      simp only [g, hone]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private theorem boxScore_cells (hK : ∀ i, IsConvexBody (K i))
    {Y : Finset (∀ i, Pt (d i))} (hy : Y ⊆ Fintype.piFinset S) :
    boxScore S Y (fun i => cellMass (K i) (S i)) =
      volRatio (Set.univ.pi K) (Y : Set _) := by
  let D := Fintype.piFinset (fun i => (S i).powerset)
  let I := D.filter (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)
  let B := Set.univ.pi K
  let F := fun C : ∀ i, Finset (Pt (d i)) =>
    Set.univ.pi (fun i => translateCell (K i) (S i) (C i))
  have hsub : ∀ C ∈ I, ∀ i, C i ⊆ S i := by
    intro C hc i
    exact Finset.mem_powerset.mp
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1 i)
  have he : B + (Y : Set _) = ⋃ C ∈ I, F C := by
    ext z
    constructor
    · rintro ⟨a, ha, y, hy', rfl⟩
      let C := fun i => (S i).filter (fun x => a i + y i ∈ K i + {x})
      have hCD : C ∈ D := Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hyC : ∀ i, y i ∈ C i := by
        intro i
        exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hy hy') i,
          a i, ha i (Set.mem_univ _), y i, rfl, rfl⟩
      have hCI : C ∈ I := Finset.mem_filter.mpr ⟨hCD, y, hy', hyC⟩
      exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr
        ⟨hCI, fun i _ => rfl⟩⟩
    · intro hz
      obtain ⟨C, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hc, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨y, hy', hyC⟩ := (Finset.mem_filter.mp hc).2
      refine ⟨z - y, ?_, y, hy', sub_add_cancel _ _⟩
      intro i _
      have hzi := (mem_cell_iff (hsub C hc i)).mp (hz i (Set.mem_univ _))
      exact mem_translate.mp
        ((hzi _ (Fintype.mem_piFinset.mp (hy hy') i)).mp (hyC i))
  have hd : Set.PairwiseDisjoint (I : Set (∀ i, Finset (Pt (d i)))) F := by
    intro C _ E _ hne
    change Disjoint (F C) (F E)
    rw [Set.disjoint_left]
    intro z hC hE
    apply hne
    funext i
    by_contra hi
    exact Set.disjoint_left.mp (cell_disjoint (K i) (S i) hi)
      (hC i (Set.mem_univ _)) (hE i (Set.mem_univ _))
  have hm : ∀ C ∈ I, MeasurableSet (F C) := by
    intro C hc
    have heq : F C = ⋂ i, (fun z : ∀ j, Pt (d j) => z i) ⁻¹'
        translateCell (K i) (S i) (C i) := by
      ext z
      rw [Set.mem_iInter]
      exact ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    exact (cell_measurable (hK i) (hsub C hc i)).preimage (measurable_pi_apply i)
  have hf : ∀ C ∈ I, volume (F C) ≠ ⊤ := by
    intro C hc
    have hb : IsCompact B := (IsConvexBody.pi hK).isCompact
    refine (lt_of_le_of_lt (measure_mono ?_)
      (hb.add Y.finite_toSet.isCompact).measure_lt_top).ne
    rw [he]
    exact Set.subset_iUnion_of_subset C (Set.subset_iUnion_of_subset hc Set.Subset.rfl)
  have hvol : ∀ L : ∀ i, Set (Pt (d i)),
      (volume (Set.univ.pi L)).toReal = ∏ i, (volume (L i)).toReal := by
    intro L
    rw [volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
  unfold boxScore
  rw [← Finset.sum_filter]
  change (∑ C ∈ I, ∏ i, cellMass (K i) (S i) (C i)) =
    (volume (B + (Y : Set _))).toReal / (volume B).toReal
  rw [he, measure_biUnion_finset hd hm, ENNReal.toReal_sum hf, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro C _
  dsimp [cellMass, F, B]
  rw [hvol, hvol, Finset.prod_div_distrib]

private noncomputable def representatives (S : ∀ i, Finset (Pt (d i))) (i : ι) :=
  (Fintype.piFinset (fun j => (S j).powerset)).filter (fun C => C i = ∅)

private noncomputable def sliceTargets (Y : Finset (∀ i, Pt (d i))) (i : ι)
    (C : ∀ i, Finset (Pt (d i))) : Finset (Pt (d i)) :=
  (Y.filter (fun y => ∀ j, j ≠ i → y j ∈ C j)).image (fun y => y i)

private theorem sliceTargets_subset {Y : Finset (∀ i, Pt (d i))}
    (hy : Y ⊆ Fintype.piFinset S) (i : ι) (C : ∀ i, Finset (Pt (d i))) :
    sliceTargets Y i C ⊆ S i := by
  intro x hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hx
  exact Fintype.mem_piFinset.mp (hy (Finset.mem_filter.mp hy').1) i

private theorem slice_meets (Y : Finset (∀ i, Pt (d i))) (i : ι)
    (C : ∀ i, Finset (Pt (d i))) (A : Finset (Pt (d i))) :
    (∃ y ∈ Y, ∀ j, y j ∈ Function.update C i A j) ↔
      (A ∩ sliceTargets Y i C).Nonempty := by
  constructor
  · rintro ⟨y, hy, h⟩
    have hi : y i ∈ A := by simpa using h i
    have hj : ∀ j, j ≠ i → y j ∈ C j := by
      intro j hji
      simpa only [Function.update_of_ne hji] using h j
    exact ⟨y i, Finset.mem_inter.mpr ⟨hi,
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hj⟩, rfl⟩⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hxa, hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨hyY, hyC⟩ := Finset.mem_filter.mp hy
    refine ⟨y, hyY, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hxa
    · rw [Function.update_of_ne hji]
      exact hyC j hji

private theorem sum_over_coordinate (S : ∀ i, Finset (Pt (d i))) (i : ι)
    (g : (∀ i, Finset (Pt (d i))) → ℝ) :
    (∑ C ∈ Fintype.piFinset (fun j => (S j).powerset), g C) =
      ∑ C ∈ representatives S i, ∑ A ∈ (S i).powerset,
        g (Function.update C i A) := by
  let D := Fintype.piFinset (fun j => (S j).powerset)
  let R := representatives S i
  have hup : ∀ C ∈ D, ∀ A ∈ (S i).powerset, Function.update C i A ∈ D := by
    intro C hc A ha
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simpa using ha
    · rw [Function.update_of_ne hji]
      exact Fintype.mem_piFinset.mp hc j
  symm
  trans ∑ p ∈ R ×ˢ (S i).powerset, g (Function.update p.1 i p.2)
  · rw [Finset.sum_product]
  apply Finset.sum_bij
    (fun p _ => Function.update p.1 i p.2)
  · intro p hp
    obtain ⟨hC, hA⟩ := Finset.mem_product.mp hp
    exact hup _ (Finset.mem_filter.mp hC).1 _ hA
  · intro p hp q hq he
    obtain ⟨hpC, _⟩ := Finset.mem_product.mp hp
    obtain ⟨hqC, _⟩ := Finset.mem_product.mp hq
    apply Prod.ext
    · funext j
      by_cases hji : j = i
      · subst j
        exact (Finset.mem_filter.mp hpC).2.trans (Finset.mem_filter.mp hqC).2.symm
      · simpa only [Function.update_of_ne hji] using congrFun he j
    · simpa using congrFun he i
  · intro C hc
    have hem : (∅ : Finset (Pt (d i))) ∈ (S i).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hr : Function.update C i ∅ ∈ R :=
      Finset.mem_filter.mpr ⟨hup C hc _ hem, by simp⟩
    refine ⟨(Function.update C i ∅, C i),
      Finset.mem_product.mpr ⟨hr, Fintype.mem_piFinset.mp hc i⟩, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hji]
  · intro p _
    rfl

private noncomputable def otherMass
    (w : ∀ i, Finset (Pt (d i)) → ℝ) (i : ι)
    (C : ∀ i, Finset (Pt (d i))) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, w j (C j)

private theorem boxScore_split (S : ∀ i, Finset (Pt (d i)))
    (Y : Finset (∀ i, Pt (d i))) (w : ∀ i, Finset (Pt (d i)) → ℝ)
    (i : ι) (v : Finset (Pt (d i)) → ℝ) :
    boxScore S Y (Function.update w i v) =
      ∑ C ∈ representatives S i,
        otherMass w i C * lineCost (S i) v (sliceTargets Y i C) := by
  unfold boxScore
  rw [sum_over_coordinate S i]
  apply Finset.sum_congr rfl
  intro C _
  unfold lineCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  have hprod :
      (∏ j, Function.update w i v j (Function.update C i A j)) =
        otherMass w i C * v A := by
    let f := fun j => Function.update w i v j (Function.update C i A j)
    have he : (∏ j ∈ Finset.univ.erase i, f j) = otherMass w i C := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp only [f, Function.update_of_ne hji]
    change (∏ j, f j) = _
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), he]
    simp [f, mul_comm]
  simp only [slice_meets, hprod, mul_ite, mul_zero]

private theorem boxScore_replace (hK : ∀ i, IsConvexBody (K i))
    {Y : Finset (∀ i, Pt (d i))} (hy : Y ⊆ Fintype.piFinset S)
    (w : ∀ i, Finset (Pt (d i)) → ℝ)
    (hw : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ w i C)
    (i : ι) (hi : w i = cellMass (K i) (S i))
    (Ps : Finset (Finset (Finset (Pt (d i)))))
    (p : Finset (Finset (Pt (d i))) → ℝ)
    (hp : IsRandomIlluminablePartition (K i) (S i) Ps p)
    (hv : ∀ Z, Z ⊆ S i →
      expectedPartitionClassCount Ps p Z ≤ volRatio (K i) (Z : Set _)) :
    ∃ P ∈ Ps,
      boxScore S Y (Function.update w i (partMass P)) ≤ boxScore S Y w ∧
      ((∀ Z, Z ⊆ S i → (∃ a ∈ Z, ∃ b ∈ Z, AreCompatible (K i) a b) →
        expectedPartitionClassCount Ps p Z < volRatio (K i) (Z : Set _)) →
       (∃ C ∈ representatives S i, 0 < otherMass w i C ∧
         ∃ a ∈ sliceTargets Y i C, ∃ b ∈ sliceTargets Y i C,
           AreCompatible (K i) a b) →
       boxScore S Y (Function.update w i (partMass P)) < boxScore S Y w) := by
  let f := fun P => boxScore S Y (Function.update w i (partMass P))
  let R := representatives S i
  let Z := fun C => sliceTargets Y i C
  have hz : ∀ C, Z C ⊆ S i := sliceTargets_subset hy i
  have hn : ∀ C ∈ R, 0 ≤ otherMass w i C := by
    intro C hc
    apply Finset.prod_nonneg
    intro j _
    exact hw j _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1 j)
  have hleft : (∑ P ∈ Ps, p P * f P) =
      ∑ C ∈ R, otherMass w i C * expectedPartitionClassCount Ps p (Z C) := by
    have hrow : ∀ P ∈ Ps, p P * f P =
        ∑ C ∈ R, p P * (otherMass w i C * (partitionClassCount P (Z C) : ℝ)) := by
      intro P hP
      dsimp [f]
      rw [boxScore_split, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      rw [lineCost_part (hp.1 P hP).1]
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C _
    unfold expectedPartitionClassCount
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    ring
  have hright : boxScore S Y w =
      ∑ C ∈ R, otherMass w i C * volRatio (K i) (Z C : Set _) := by
    have he := boxScore_split S Y w i (w i)
    rw [Function.update_eq_self] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro C _
    rw [hi, lineCost_cell (hK i) (hz C)]
  obtain ⟨P, hP, _, hle⟩ := exists_le_average
    (p := p) (fun P hP => (hp.1 P hP).2.2) hp.2 f
  rw [hleft] at hle
  have hterm : ∀ C ∈ R, otherMass w i C * expectedPartitionClassCount Ps p (Z C) ≤
      otherMass w i C * volRatio (K i) (Z C : Set _) := by
    intro C hc
    exact mul_le_mul_of_nonneg_left (hv _ (hz C)) (hn C hc)
  refine ⟨P, hP, ?_, ?_⟩
  · rw [hright]
    exact hle.trans (Finset.sum_le_sum hterm)
  · intro hs hex
    obtain ⟨C, hc, hpos, hpair⟩ := hex
    rw [hright]
    apply lt_of_le_of_lt hle
    exact Finset.sum_lt_sum hterm
      ⟨C, hc, mul_lt_mul_of_pos_left (hs _ (hz C) hpair) hpos⟩

private theorem boxScore_round (hK : ∀ i, IsConvexBody (K i))
    {Y : Finset (∀ i, Pt (d i))} (hy : Y ⊆ Fintype.piFinset S)
    (Ps : ∀ i, Finset (Finset (Finset (Pt (d i)))))
    (p : ∀ i, Finset (Finset (Pt (d i))) → ℝ)
    (hp : ∀ i, IsRandomIlluminablePartition (K i) (S i) (Ps i) (p i))
    (hv : ∀ i, ∀ Z, Z ⊆ S i →
      expectedPartitionClassCount (Ps i) (p i) Z ≤ volRatio (K i) (Z : Set _))
    (I : Finset ι) (w : ∀ i, Finset (Pt (d i)) → ℝ)
    (hcell : ∀ i ∈ I, w i = cellMass (K i) (S i))
    (hpart : ∀ i ∉ I, ∃ P ∈ Ps i, w i = partMass P) :
    ∃ P : ∀ i, Finset (Finset (Pt (d i))),
      (∀ i, P i ∈ Ps i) ∧
      (((Fintype.piFinset P).filter
        (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card : ℝ) ≤ boxScore S Y w := by
  induction I using Finset.induction_on generalizing w with
  | empty =>
    have hex : ∀ i, ∃ P ∈ Ps i, w i = partMass P :=
      fun i => hpart i (by simp)
    choose P hP he using hex
    refine ⟨P, hP, ?_⟩
    have hw : w = fun i => partMass (P i) := funext he
    rw [hw, boxScore_partition (fun i => (hp i |>.1 _ (hP i)).1)]
  | @insert i I hi ih =>
    have hn : ∀ j, ∀ C ∈ (S j).powerset, 0 ≤ w j C := by
      intro j C _
      by_cases hj : j ∈ insert i I
      · rw [hcell j hj]
        exact cellMass_nonneg _ _ _
      · obtain ⟨P, _, he⟩ := hpart j hj
        rw [he]
        unfold partMass
        split <;> norm_num
    obtain ⟨P, hP, hle, _⟩ := boxScore_replace hK hy w hn i
      (hcell i (Finset.mem_insert_self _ _)) (Ps i) (p i) (hp i) (hv i)
    let w' := Function.update w i (partMass P)
    have hcell' : ∀ j ∈ I, w' j = cellMass (K j) (S j) := by
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      dsimp [w']
      rw [Function.update_of_ne hji]
      exact hcell j (Finset.mem_insert_of_mem hj)
    have hpart' : ∀ j ∉ I, ∃ Q ∈ Ps j, w' j = partMass Q := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact ⟨P, hP, by simp [w']⟩
      · dsimp [w']
        rw [Function.update_of_ne hji]
        exact hpart j (by simp [hji, hj])
    obtain ⟨Q, hQ, hb⟩ := ih w' hcell' hpart'
    exact ⟨Q, hQ, hb.trans hle⟩

private theorem strict_slice_exists (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Pt (d i))) ⊆ frontier (K i))
    {Y : Finset (∀ i, Pt (d i))} (hy : Y ⊆ Fintype.piFinset S)
    (i : ι) {x y : ∀ i, Pt (d i)} (hx : x ∈ Y) (hy' : y ∈ Y)
    (hne : x i ≠ y i) (hc : AreCompatible (Set.univ.pi K) x y) :
    ∃ C ∈ representatives S i,
      0 < otherMass (fun j => cellMass (K j) (S j)) i C ∧
      ∃ a ∈ sliceTargets Y i C, ∃ b ∈ sliceTargets Y i C,
        AreCompatible (K i) a b := by
  have hxS := Fintype.mem_piFinset.mp (hy hx)
  have hyS := Fintype.mem_piFinset.mp (hy hy')
  have hxK : x ∈ Set.univ.pi K :=
    fun j _ => (hK j).frontier_subset (hS j (hxS j))
  have hyK : y ∈ Set.univ.pi K :=
    fun j _ => (hK j).frontier_subset (hS j (hyS j))
  have hcomp : ∀ j, x j = y j ∨ AreCompatible (K j) (x j) (y j) := by
    intro j
    by_cases he : x j = y j
    · exact Or.inl he
    · exact Or.inr (product_compatible_coordinate hK hxK hyK hc he)
  have hex : ∀ j, ∃ C ∈ (S j).powerset,
      x j ∈ C ∧ y j ∈ C ∧ 0 < cellMass (K j) (S j) C := by
    intro j
    exact positive_cell (hK j) (hxS j) (hyS j)
      (hxK j (Set.mem_univ _)) (hyK j (Set.mem_univ _)) (hcomp j)
  choose C hC hxC hyC hpos using hex
  let E := Function.update C i ∅
  have he : ∀ j, j ≠ i → E j = C j := by
    intro j hji
    exact Function.update_of_ne hji _ _
  have hE : E ∈ representatives S i := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, by simp [E]⟩
    intro j
    by_cases hji : j = i
    · subst j
      simp [E]
    · rw [he j hji]
      exact hC j
  have hmass : 0 < otherMass (fun j => cellMass (K j) (S j)) i E := by
    apply Finset.prod_pos
    intro j hj
    rw [he j (Finset.mem_erase.mp hj).1]
    exact hpos j
  have hxs : x i ∈ sliceTargets Y i E := by
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
    intro j hji
    rw [he j hji]
    exact hxC j
  have hys : y i ∈ sliceTargets Y i E := by
    refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy', ?_⟩, rfl⟩
    intro j hji
    rw [he j hji]
    exact hyC j
  exact ⟨E, hE, hmass, x i, hxs, y i, hys,
    product_compatible_coordinate hK hxK hyK hc hne⟩

private theorem product_slicing_bound (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hy : Y ⊆ Fintype.piFinset S)
    (Ps : ∀ i, Finset (Finset (Finset (Fin (d i) → ℝ))))
    (p : ∀ i, Finset (Finset (Fin (d i) → ℝ)) → ℝ)
    (hp : ∀ i, IsRandomIlluminablePartition (K i) (S i) (Ps i) (p i))
    (hv : ∀ i, ∀ Z, Z ⊆ S i →
      expectedPartitionClassCount (Ps i) (p i) Z ≤ volRatio (K i) (Z : Set _)) :
    (∃ P : ∀ i, Finset (Finset (Fin (d i) → ℝ)),
      (∀ i, P i ∈ Ps i) ∧
      ((((Fintype.piFinset P).filter
        (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card : ℕ) : ℝ) ≤
          volRatio (Set.univ.pi K) (Y : Set _)) ∧
    (∀ i, (∀ Z, Z ⊆ S i → (∃ a ∈ Z, ∃ b ∈ Z, AreCompatible (K i) a b) →
        expectedPartitionClassCount (Ps i) (p i) Z < volRatio (K i) (Z : Set _)) →
      ∀ x ∈ Y, ∀ y ∈ Y, x i ≠ y i → AreCompatible (Set.univ.pi K) x y →
      ∃ P : ∀ j, Finset (Finset (Fin (d j) → ℝ)),
        (∀ j, P j ∈ Ps j) ∧
        ((((Fintype.piFinset P).filter
          (fun C => ∃ z ∈ Y, ∀ j, z j ∈ C j)).card : ℕ) : ℝ) <
            volRatio (Set.univ.pi K) (Y : Set _)) := by
  let w := fun i => cellMass (K i) (S i)
  have he : boxScore S Y w = volRatio (Set.univ.pi K) (Y : Set _) :=
    boxScore_cells hK hy
  constructor
  · obtain ⟨P, hP, hb⟩ := boxScore_round hK hy Ps p hp hv Finset.univ w
      (fun _ _ => rfl) (fun i hi => (hi (Finset.mem_univ _)).elim)
    exact ⟨P, hP, hb.trans_eq he⟩
  · intro i hs x hx y hy' hne hc
    have hn : ∀ j, ∀ C ∈ (S j).powerset, 0 ≤ w j C :=
      fun _ _ _ => cellMass_nonneg _ _ _
    obtain ⟨P, hP, _, hlt⟩ := boxScore_replace hK hy w hn i rfl
      (Ps i) (p i) (hp i) (hv i)
    have hstrict := hlt hs (strict_slice_exists hK hS hy i hx hy' hne hc)
    let w' := Function.update w i (partMass P)
    have hcell : ∀ j ∈ Finset.univ.erase i, w' j = cellMass (K j) (S j) := by
      intro j hj
      dsimp [w']
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hpart : ∀ j ∉ Finset.univ.erase i, ∃ Q ∈ Ps j, w' j = partMass Q := by
      intro j hj
      have hji : j = i := by
        by_contra h
        exact hj (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      subst j
      exact ⟨P, hP, by simp [w']⟩
    obtain ⟨Q, hQ, hb⟩ := boxScore_round hK hy Ps p hp hv
      (Finset.univ.erase i) w' hcell hpart
    exact ⟨Q, hQ, lt_of_le_of_lt hb (hstrict.trans_eq he)⟩

private theorem product_ratio_le_card (hK : ∀ i, IsConvexBody (K i))
    (Y : Finset (∀ i, Fin (d i) → ℝ)) :
    volRatio (Set.univ.pi K) (Y : Set _) ≤ (Y.card : ℝ) := by
  let B := Set.univ.pi K
  have hB : IsConvexBody B := IsConvexBody.pi hK
  have hp : 0 < volume B :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hB.interior_nonempty)
      (measure_mono interior_subset)
  have hf : volume B ≠ ⊤ := hB.isCompact.measure_lt_top.ne
  have hreal := ENNReal.toReal_pos hp.ne' hf
  have htranslate : ∀ x : ∀ i, Fin (d i) → ℝ, volume (B + {x}) = volume B := by
    intro x
    have he : B + {x} = (fun z => -x + z) ⁻¹' B := by
      ext z
      rw [mem_translate]
      simp [sub_eq_add_neg, add_comm]
    rw [he, measure_preimage_add]
  have he : B + (Y : Set _) = ⋃ x ∈ Y, B + {x} := by
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
        ⟨hb, ⟨a, ha, b, rfl, rfl⟩⟩⟩
    · intro h
      obtain ⟨x, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨hx, h⟩ := Set.mem_iUnion.mp h
      rw [add_singleton_image] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨a, ha, x, hx, rfl⟩
  have hle : volume (B + (Y : Set _)) ≤ ∑ x ∈ Y, volume (B + {x}) := by
    rw [he]
    exact measure_biUnion_finset_le _ _
  have hfinite : ∀ x ∈ Y, volume (B + {x}) ≠ ⊤ := by
    intro x _
    rw [htranslate]
    exact hf
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfinite) hle
  rw [ENNReal.toReal_sum hfinite] at hr
  simp only [htranslate, Finset.sum_const, nsmul_eq_mul] at hr
  exact (div_le_iff₀ hreal).mpr hr

private theorem product_partition_bound (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hy : Y ⊆ Fintype.piFinset S)
    (Ps : ∀ i, Finset (Finset (Finset (Fin (d i) → ℝ))))
    (p : ∀ i, Finset (Finset (Fin (d i) → ℝ)) → ℝ)
    (hp : ∀ i, IsRandomIlluminablePartition (K i) (S i) (Ps i) (p i))
    (hv : ∀ i, ∀ Z, Z ⊆ S i →
      expectedPartitionClassCount (Ps i) (p i) Z ≤ volRatio (K i) (Z : Set _)) :
    ((minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤
      volRatio (Set.univ.pi K) (Y : Set _)) ∧
    ((∀ i, ∀ Z, Z ⊆ S i → (∃ a ∈ Z, ∃ b ∈ Z, AreCompatible (K i) a b) →
        expectedPartitionClassCount (Ps i) (p i) Z < volRatio (K i) (Z : Set _)) →
      ∀ x ∈ Y, ∀ y ∈ Y, AreCompatible (Set.univ.pi K) x y →
        (minLights (Set.univ.pi K) (Y : Set _) : ℝ) <
          volRatio (Set.univ.pi K) (Y : Set _)) := by
  obtain ⟨hweak, hstrict⟩ := product_slicing_bound hK hS hy Ps p hp hv
  have hcount : ∀ P : ∀ i, Finset (Finset (Fin (d i) → ℝ)),
      (∀ i, P i ∈ Ps i) →
      (minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤
        ((((Fintype.piFinset P).filter
          (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card : ℕ) : ℝ) := by
    intro P hP
    have hpart : ∀ i, IsPartitionOn (S i) (P i) :=
      fun i => ((hp i).1 _ (hP i)).1
    have hlit : ∀ i, ∀ C ∈ P i, IsLitSet (K i) (C : Set (Fin (d i) → ℝ)) :=
      fun i => ((hp i).1 _ (hP i)).2.1
    exact_mod_cast product_partition_lights hK hS hpart hlit hy
  constructor
  · obtain ⟨P, hP, hle⟩ := hweak
    exact (hcount P hP).trans hle
  · intro hst x hx y hy' hxy
    have hne : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy.1 (funext h)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨P, hP, hlt⟩ := hstrict i (hst i) x hx y hy' hi hxy
    exact lt_of_le_of_lt (hcount P hP) hlt

end ProductAux

private theorem product_strict_bound (hd : ∀ i, 1 ≤ d i)
    (hK : ∀ i, IsConvexBody (K i))
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (hn : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ)))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hy : Y ⊆ Fintype.piFinset S)
    (he : ∀ i, ((Y.image (fun y => y i) : Finset _) : Set _) ⊆
      (K i).extremePoints ℝ)
    (ht : ∀ i, SatisfiesStrictReducedOddTests (K i) (Y.image (fun y => y i))) :
    ∀ x ∈ Y, ∀ y ∈ Y, AreCompatible (Set.univ.pi K) x y →
      (minLights (Set.univ.pi K) (Y : Set _) : ℝ) <
        volRatio (Set.univ.pi K) (Y : Set _) := by
  let R := fun i => Y.image (fun y => y i)
  have hrs : ∀ i, R i ⊆ S i := by
    intro i a ha
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp ha
    exact Fintype.mem_piFinset.mp (hy hy') i
  have hr : ∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i) :=
    fun i _ h => hS i (hrs i h)
  have hrn : ∀ i, NoLitTriple (K i) (R i : Set (Fin (d i) → ℝ)) :=
    fun i => noTriple_subset (hn i) (hrs i)
  have hyr : Y ⊆ Fintype.piFinset R := by
    intro y h
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ h
  have hlocal : ∀ i, ∃ (Ps : Finset (Finset (Finset (Fin (d i) → ℝ))))
      (p : Finset (Finset (Fin (d i) → ℝ)) → ℝ),
      IsRandomIlluminablePartition (K i) (R i) Ps p ∧
      (∀ Z, Z ⊆ R i → expectedPartitionClassCount Ps p Z ≤
        volRatio (K i) (Z : Set _)) ∧
      (∀ Z, Z ⊆ R i → (∃ a ∈ Z, ∃ b ∈ Z, AreCompatible (K i) a b) →
        expectedPartitionClassCount Ps p Z < volRatio (K i) (Z : Set _)) := by
    intro i
    obtain ⟨Ms, p, hm, _, hz, hw, hs⟩ :=
      (theorem_3_1_proof (hd i) (hK i) (hr i) (hrn i)).2.2.2 (he i) (ht i)
    have hc := matching_supported (hK i) (hr i) hm hz
    obtain ⟨Ps, q, hp, heq⟩ := partition_of_matching (hK i) (hr i) hm hc
    refine ⟨Ps, q, hp, ?_, ?_⟩
    · intro Z hz'
      rw [heq Z]
      exact hw Z hz'
    · intro Z hz' hpair
      rw [heq Z]
      exact hs Z hz' hpair
  choose Ps p hp hw hs using hlocal
  exact (product_partition_bound hK hr hyr Ps p hp hw).2 hs

end Product

theorem corollary_3_2_proof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (hNoT : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ)))
    (hTests : ∀ i, SatisfiesReducedOddTests (K i) (S i)) :
    let B : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
    (∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (minLights B (Y : Set _) : ℝ) ≤ volRatio B (Y : Set _)) ∧
    (∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (∀ i, ((Y.image (fun y => y i) : Finset _) : Set _) ⊆ (K i).extremePoints ℝ) →
      (∀ i, SatisfiesStrictReducedOddTests (K i) (Y.image (fun y => y i))) →
      ((minLights B (Y : Set _) : ℝ) = volRatio B (Y : Set _) ↔
        ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) := by
  let B : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
  have hB : IsConvexBody B := IsConvexBody.pi hK
  have hlocal : ∀ i, ∃ (Ps : Finset (Finset (Finset (Fin (d i) → ℝ))))
      (p : Finset (Finset (Fin (d i) → ℝ)) → ℝ),
      IsRandomIlluminablePartition (K i) (S i) Ps p ∧
      ∀ Z, Z ⊆ S i → expectedPartitionClassCount Ps p Z ≤
        volRatio (K i) (Z : Set _) := by
    intro i
    have h := theorem_3_1_proof (hd i) (hK i) (hS i) (hNoT i)
    exact h.1.mpr (h.2.1.mpr (hTests i))
  choose Ps p hp hv using hlocal
  have hweak : ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (minLights B (Y : Set _) : ℝ) ≤ volRatio B (Y : Set _) := by
    intro Y hy
    exact (product_partition_bound hK hS hy Ps p hp hv).1
  refine ⟨hweak, ?_⟩
  intro Y hy he ht
  have hfront : (Y : Set (∀ i, Fin (d i) → ℝ)) ⊆ frontier B :=
    product_frontier hK hS hy
  constructor
  · intro heq x hx y hy' hne
    apply (not_areCompatible_iff_areAntipodal hB (hfront hx) (hfront hy') hne).mp
    intro hc
    have hlt := product_strict_bound hd hK hS hNoT hy he ht x hx y hy' hc
    exact (ne_of_lt hlt) heq
  · intro ha
    haveI : ∀ i, Nonempty (Fin (d i)) :=
      fun i => ⟨⟨0, hd i⟩⟩
    have hdim : 1 ≤ Module.finrank ℝ (∀ i, Fin (d i) → ℝ) :=
      Module.finrank_pos
    have hm := minLights_eq_card_of_pairwise_antipodal hdim hB hfront ha
    apply le_antisymm (hweak Y hy)
    rw [hm]
    exact product_ratio_le_card hK Y

end PairOverlaps.MatchingCriterion
