-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.MatchingCriterion
public import PairOverlaps.Seven
public import PairOverlaps.Strict
public import PairOverlaps.Measures
public import Mathlib.Tactic

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Products

private theorem odd_card_le_seven {α : Type*} {S T : Finset α}
    (hS : S.card ≤ 8) (hTS : T ⊆ S) (hOdd : Odd T.card) :
    T.card ≤ 7 := by
  have h := Finset.card_le_card hTS
  obtain ⟨k, hk⟩ := hOdd
  omega

private theorem eight_tests {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hCard : S.card ≤ 8) (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) :
    SatisfiesReducedOddTests K S := by
  intro T hTS hOdd _ _ _ _
  exact Seven.theorem_1_2_part1_weak hd hK hS hNoT hTS hOdd
    (odd_card_le_seven hCard hTS hOdd)

private theorem eight_strict_tests {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hCard : S.card ≤ 8) (hNoT : NoLitTriple K (S : Set (Fin d → ℝ)))
    {U : Finset (Fin d → ℝ)} (hUS : U ⊆ S)
    (hExt : (U : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) :
    SatisfiesStrictReducedOddTests K U := by
  intro T hTU hOdd hFive _ _ _
  have hTS : T ⊆ S := fun _ hx => hUS (hTU hx)
  exact Strict.theorem_1_2_part1_strict hd hK hS hNoT hTS hOdd
    (odd_card_le_seven hCard hTS hOdd) (by omega)
    (fun _ hx => hExt (hTU hx))

theorem theorem_1_1_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hCard : S.card ≤ 8) (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) :
    (∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
      IsRandomMatching S Ms p ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → matchingEdgeProb Ms p i j = pairOverlap K i j) ∧
      (∀ M ∈ Ms, 0 < p M → ∀ x y, s(x, y) ∈ M → AreCompatible K x y) ∧
      ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Fin d → ℝ))) ∧
    ((S : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ →
      ∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
        IsRandomMatching S Ms p ∧
        (∀ i ∈ S, ∀ j ∈ S, AreCompatible K i j → pairOverlap K i j < matchingEdgeProb Ms p i j) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ AreCompatible K i j → matchingEdgeProb Ms p i j = 0) ∧
        (∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ volRatio K (Y : Set (Fin d → ℝ))) ∧
        (∀ Y, Y ⊆ S → (∃ x ∈ Y, ∃ y ∈ Y, AreCompatible K x y) →
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) := by
  have h := MatchingCriterion.theorem_3_1_proof hd hK hS hNoT
  refine ⟨h.2.2.1 (eight_tests hd hK hS hCard hNoT), ?_⟩
  intro hExt
  exact h.2.2.2 hExt
    (eight_strict_tests hd hK hS hCard hNoT (fun _ hx => hx) hExt)

theorem corollary_1_5_proof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (hCard : ∀ i, (S i).card ≤ 8)
    (hNoT : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ))) :
    let B : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
    (∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (minLights B (Y : Set _) : ℝ) ≤ volRatio B (Y : Set _)) ∧
    ((∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ (K i).extremePoints ℝ) →
      ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
        ((minLights B (Y : Set _) : ℝ) = volRatio B (Y : Set _) ↔
          ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) := by
  have hTests : ∀ i, SatisfiesReducedOddTests (K i) (S i) :=
    fun i => eight_tests (hd i) (hK i) (hS i) (hCard i) (hNoT i)
  have h := MatchingCriterion.corollary_3_2_proof hd hK hS hNoT hTests
  refine ⟨h.1, ?_⟩
  intro hExt Y hY
  have hsub : ∀ i, Y.image (fun y => y i) ⊆ S i := by
    intro i a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    exact Fintype.mem_piFinset.mp (hY hy) i
  have hE : ∀ i, ((Y.image (fun y => y i) : Finset _) : Set _) ⊆
      (K i).extremePoints ℝ := by
    intro i a ha
    exact hExt i (hsub i ha)
  exact h.2 Y hY hE (fun i =>
    eight_strict_tests (hd i) (hK i) (hS i) (hCard i) (hNoT i) (hsub i) (hE i))

section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*}

private theorem product_sum_weights (D : ∀ i, Finset (α i))
    (w : ∀ i, α i → ℝ) :
    (∑ a ∈ Fintype.piFinset D, ∏ i, w i (a i)) =
      ∏ i, ∑ b ∈ D i, w i b := by
  exact (Finset.prod_univ_sum (t := D) (f := w)).symm

private theorem product_sum_one (D : ∀ i, Finset (α i))
    (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ b ∈ D i, w i b = 1) :
    (∑ a ∈ Fintype.piFinset D, ∏ i, w i (a i)) = 1 := by
  rw [product_sum_weights]
  simp [hw]

private theorem product_sum_coordinate (D : ∀ i, Finset (α i))
    (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ b ∈ D i, w i b = 1)
    (k : ι) (Q : α k → Prop) :
    (∑ a ∈ Fintype.piFinset D, if Q (a k) then ∏ i, w i (a i) else 0) =
      ∑ b ∈ D k, if Q b then w k b else 0 := by
  let v : ∀ i, α i → ℝ :=
    Function.update w k (fun b => if Q b then w k b else 0)
  have hv : ∀ i, i ≠ k → v i = w i := by
    intro i hi
    simp [v, hi]
  have hvk : v k = (fun b => if Q b then w k b else 0) := by
    simp [v]
  calc
    _ = ∑ a ∈ Fintype.piFinset D, ∏ i, v i (a i) := by
      apply Finset.sum_congr rfl
      intro a _
      have he : (∏ i ∈ Finset.univ.erase k, v i (a i)) =
          ∏ i ∈ Finset.univ.erase k, w i (a i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hv i (Finset.mem_erase.mp hi).1]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
        ← Finset.prod_erase_mul _ (fun i => v i (a i)) (Finset.mem_univ k)]
      rw [he, hvk]
      split <;> simp_all
    _ = ∏ i, ∑ b ∈ D i, v i b := product_sum_weights D v
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      have he : (∏ i ∈ Finset.univ.erase k, ∑ b ∈ D i, v i b) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [hv i (Finset.mem_erase.mp hi).1, hw]
      rw [he, one_mul, hvk]

private theorem split_product_sum (D : ∀ i, Finset (α i))
    (w : ∀ i, α i → ℝ) (F : (∀ i, α i) → ℝ)
    (k : ι) (e : α k) (he : e ∈ D k) :
    (∑ a ∈ Fintype.piFinset D, (∏ i, w i (a i)) * F a) =
      ∑ a ∈ (Fintype.piFinset D).filter (fun a => a k = e),
        (∏ i ∈ Finset.univ.erase k, w i (a i)) *
          ∑ b ∈ D k, w k b * F (Function.update a k b) := by
  let T := (Fintype.piFinset D).filter (fun a => a k = e)
  have hmem : ∀ (a : ∀ i, α i), a ∈ Fintype.piFinset D →
      ∀ b ∈ D k, Function.update a k b ∈ Fintype.piFinset D := by
    intro a ha b hb
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simpa using hb
    · simpa [hi] using Fintype.mem_piFinset.mp ha i
  symm
  calc
    _ = ∑ z ∈ T ×ˢ D k,
        (∏ i ∈ Finset.univ.erase k, w i (z.1 i)) *
          (w k z.2 * F (Function.update z.1 k z.2)) := by
            rw [Finset.sum_product]
            simp only [Finset.mul_sum, T]
    _ = _ := by
      refine Finset.sum_bij (fun z _ => Function.update z.1 k z.2)
        ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
        exact hmem z.1 (Finset.mem_filter.mp ha).1 z.2 hb
      · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
        have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
        have ha' := (Finset.mem_filter.mp (Finset.mem_product.mp hab').1).2
        have hb : b = b' := by
          simpa using congrFun h k
        have haa : a = a' := by
          funext i
          by_cases hi : i = k
          · subst i
            exact ha.trans ha'.symm
          · simpa [hi] using congrFun h i
        exact Prod.ext haa hb
      · intro a ha
        refine ⟨(Function.update a k e, a k), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem a ha e he, by simp⟩,
              Fintype.mem_piFinset.mp ha k⟩
        · funext i
          by_cases hi : i = k
          · subst i
            simp
          · simp [hi]
      · rintro ⟨a, b⟩ _
        have hp : (∏ i ∈ Finset.univ.erase k,
            w i (Function.update a k b i)) =
            ∏ i ∈ Finset.univ.erase k, w i (a i) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [(Finset.mem_erase.mp hi).1]
        change _ = (∏ i, w i (Function.update a k b i)) *
          F (Function.update a k b)
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), hp]
        simp [mul_assoc]

private noncomputable def boxHit
    (Y : Finset (∀ i, α i)) (C : ∀ i, Finset (α i)) : ℝ :=
  if ∃ y ∈ Y, ∀ i, y i ∈ C i then 1 else 0

private noncomputable def classHit {β : Type*} (Z C : Finset β) : ℝ :=
  if (C ∩ Z).Nonempty then 1 else 0

private noncomputable def boxSlice (S : ∀ i, Finset (α i))
    (Y : Finset (∀ i, α i)) (k : ι) (C : ∀ i, Finset (α i)) :
    Finset (α k) :=
  (S k).filter (fun b => ∃ y ∈ Y, y k = b ∧ ∀ i, i ≠ k → y i ∈ C i)

private theorem boxSlice_subset (S : ∀ i, Finset (α i))
    (Y : Finset (∀ i, α i)) (k : ι) (C : ∀ i, Finset (α i)) :
    boxSlice S Y k C ⊆ S k := by
  exact Finset.filter_subset _ _

private theorem boxHit_update (S : ∀ i, Finset (α i))
    {Y : Finset (∀ i, α i)} (hY : Y ⊆ Fintype.piFinset S)
    (k : ι) (C : ∀ i, Finset (α i)) (A : Finset (α k)) :
    boxHit Y (Function.update C k A) = classHit (boxSlice S Y k C) A := by
  have hiff : (∃ y ∈ Y, ∀ i, y i ∈ Function.update C k A i) ↔
      (A ∩ boxSlice S Y k C).Nonempty := by
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y k, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simpa using h k
      · refine Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mp (hY hy) k, y, hy, rfl, ?_⟩
        intro i hi
        simpa [hi] using h i
    · rintro ⟨b, hb⟩
      obtain ⟨hbA, hbS⟩ := Finset.mem_inter.mp hb
      obtain ⟨_, y, hy, rfl, hrest⟩ := Finset.mem_filter.mp hbS
      refine ⟨y, hy, ?_⟩
      intro i
      by_cases hi : i = k
      · subst i
        simpa using hbA
      · simpa [hi] using hrest i hi
  unfold boxHit classHit
  simp only [hiff]

private noncomputable def boxSum (S : ∀ i, Finset (α i))
    (w : ∀ i, Finset (α i) → ℝ) (Y : Finset (∀ i, α i)) : ℝ :=
  ∑ C ∈ Fintype.piFinset (fun i => (S i).powerset),
    (∏ i, w i (C i)) * boxHit Y C

private theorem boxSum_replace (S : ∀ i, Finset (α i))
    {Y : Finset (∀ i, α i)} (hY : Y ⊆ Fintype.piFinset S)
    (w v : ∀ i, Finset (α i) → ℝ) (k : ι)
    (hw : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ w i C)
    (hoff : ∀ i, i ≠ k → w i = v i)
    (hk : ∀ Z, Z ⊆ S k →
      (∑ A ∈ (S k).powerset, w k A * classHit Z A) ≤
        ∑ A ∈ (S k).powerset, v k A * classHit Z A) :
    boxSum S w Y ≤ boxSum S v Y := by
  unfold boxSum
  have he : (∅ : Finset (α k)) ∈ (S k).powerset := by simp
  rw [split_product_sum _ w (boxHit Y) k ∅ he,
    split_product_sum _ v (boxHit Y) k ∅ he]
  refine Finset.sum_le_sum fun C hC => ?_
  have hmem : ∀ i, C i ∈ (S i).powerset := Fintype.mem_piFinset.mp (by simpa using hC : C ∈ _ ∧ _).1
  have hprod : (∏ i ∈ Finset.univ.erase k, w i (C i)) =
      ∏ i ∈ Finset.univ.erase k, v i (C i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hoff i (Finset.mem_erase.mp hi).1]
  rw [← hprod]
  apply mul_le_mul_of_nonneg_left
  · simp_rw [boxHit_update S hY k C]
    exact hk _ (boxSlice_subset S Y k C)
  · exact Finset.prod_nonneg (fun i _ => hw i _ (hmem i))

private theorem boxSum_replace_many (S : ∀ i, Finset (α i))
    {Y : Finset (∀ i, α i)} (hY : Y ⊆ Fintype.piFinset S)
    (w v : ∀ i, Finset (α i) → ℝ)
    (hw : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ w i C)
    (hv : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ v i C)
    (I : Finset ι)
    (hI : ∀ i ∈ I, ∀ Z, Z ⊆ S i →
      (∑ A ∈ (S i).powerset, w i A * classHit Z A) ≤
        ∑ A ∈ (S i).powerset, v i A * classHit Z A) :
    boxSum S w Y ≤ boxSum S (fun i => if i ∈ I then v i else w i) Y := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert k I hk ih =>
    have hprev := ih (fun i hi => hI i (Finset.mem_insert_of_mem hi))
    refine le_trans hprev ?_
    apply boxSum_replace S hY _ _ k
    · intro i C hC
      by_cases hi : i ∈ I
      · simpa [hi] using hv i C hC
      · simpa [hi] using hw i C hC
    · intro i hi
      simp [hi]
    · intro Z hZ
      simpa [hk] using hI k (Finset.mem_insert_self k I) Z hZ

end FiniteProducts

section Classes

private theorem partition_class_subset {α : Type*} {S : Finset α}
    {M : Finset (Sym2 α)} {C : Finset α}
    (hC : C ∈ matchingToPartition S M) : C ⊆ S := by
  unfold matchingToPartition at hC
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.filter_subset _ _
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact (Finset.mem_filter.mp ha).1

private theorem exists_matching_class {α : Type*} (S : Finset α)
    (M : Finset (Sym2 α)) {a : α} (ha : a ∈ S) :
    ∃ C ∈ matchingToPartition S M, a ∈ C := by
  unfold matchingToPartition
  by_cases h : ∃ e ∈ M, a ∈ e
  · obtain ⟨e, he, hae⟩ := h
    exact ⟨S.filter (fun x => x ∈ e),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩),
      Finset.mem_filter.mpr ⟨ha, hae⟩⟩
  · refine ⟨{a}, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩), by simp⟩
    intro e he hae
    exact h ⟨e, he, hae⟩

private theorem edge_of_common_class {α : Type*} {S : Finset α}
    {M : Finset (Sym2 α)} {C : Finset α}
    (hC : C ∈ matchingToPartition S M)
    {a b : α} (hab : a ≠ b) (ha : a ∈ C) (hb : b ∈ C) :
    s(a, b) ∈ M := by
  unfold matchingToPartition at hC
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    have hae := (Finset.mem_filter.mp ha).2
    have hbe := (Finset.mem_filter.mp hb).2
    have heq : e = s(a, b) := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Sym2.mem_iff] at hae hbe
        rcases hae with hax | hay <;> rcases hbe with hbx | hby
        · exact (hab (hax.trans hbx.symm)).elim
        · rw [hax, hby]
        · rw [hay, hbx]
          exact Sym2.eq_swap
        · exact (hab (hay.trans hby.symm)).elim
    exact heq ▸ he
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact (hab ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)).elim

private noncomputable def classWeight {α : Type*} (S : Finset α)
    (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ)
    (C : Finset α) : ℝ :=
  ∑ M ∈ Ms, if C ∈ matchingToPartition S M then p M else 0

private theorem classWeight_nonneg {α : Type*} {S : Finset α}
    {Ms : Finset (Finset (Sym2 α))} {p : Finset (Sym2 α) → ℝ}
    (h : IsRandomMatching S Ms p) (C : Finset α) :
    0 ≤ classWeight S Ms p C := by
  unfold classWeight
  apply Finset.sum_nonneg
  intro M hM
  split
  · exact (h.1 M hM).2
  · exact le_rfl

private theorem classWeight_sum {α : Type*} (S : Finset α)
    (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ)
    (Z : Finset α) :
    (∑ C ∈ S.powerset, classWeight S Ms p C * classHit Z C) =
      expectedMatchingClassCount S Ms p Z := by
  unfold classWeight expectedMatchingClassCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  have hsub : matchingToPartition S M ⊆ S.powerset := by
    intro C hC
    exact Finset.mem_powerset.mpr (partition_class_subset hC)
  calc
    _ = ∑ C ∈ matchingToPartition S M, p M * classHit Z C := by
      have he : S.powerset.filter (fun C => C ∈ matchingToPartition S M) =
          matchingToPartition S M := by
        ext C
        exact Finset.mem_filter.trans
          ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [← he, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C _
      split <;> simp_all
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp [classHit, matchingClassCount, partitionClassCount]

private theorem tuple_expectation_boxSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (S : ∀ i, Finset (α i))
    (Ms : ∀ i, Finset (Finset (Sym2 (α i))))
    (p : ∀ i, Finset (Sym2 (α i)) → ℝ)
    (Y : Finset (∀ i, α i)) :
    (∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) *
      (tupleClassCount S M Y : ℝ)) =
      boxSum S (fun i => classWeight (S i) (Ms i) (p i)) Y := by
  let D := fun i => (S i).powerset
  let P := fun (M : ∀ i, Finset (Sym2 (α i))) =>
    Fintype.piFinset (fun i => matchingToPartition (S i) (M i))
  have hsub : ∀ M, P M ⊆ Fintype.piFinset D := by
    intro M C hC
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_powerset.mpr
      (partition_class_subset (Fintype.mem_piFinset.mp hC i))
  have hcount : ∀ M, (tupleClassCount S M Y : ℝ) =
      ∑ C ∈ P M, boxHit Y C := by
    intro M
    unfold tupleClassCount boxHit
    rw [Finset.sum_boole]
    norm_cast
    congr 1
    ext C
    simp [P]
  have hprod : ∀ (C : ∀ i, Finset (α i)) (M : ∀ i, Finset (Sym2 (α i))),
      (∏ i, if C i ∈ matchingToPartition (S i) (M i) then p i (M i) else 0) =
        if C ∈ P M then ∏ i, p i (M i) else 0 := by
    intro C M
    by_cases hC : C ∈ P M
    · rw [if_pos hC]
      apply Finset.prod_congr rfl
      intro i _
      exact if_pos (Fintype.mem_piFinset.mp hC i)
    · rw [if_neg hC]
      have hn : ¬ ∀ i, C i ∈ matchingToPartition (S i) (M i) :=
        fun h => hC (Fintype.mem_piFinset.mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  symm
  unfold boxSum classWeight
  calc
    _ = ∑ C ∈ Fintype.piFinset D,
        (∑ M ∈ Fintype.piFinset Ms,
          ∏ i, if C i ∈ matchingToPartition (S i) (M i) then p i (M i) else 0) *
            boxHit Y C := by
      apply Finset.sum_congr rfl
      intro C _
      dsimp only
      rw [← product_sum_weights]
    _ = ∑ M ∈ Fintype.piFinset Ms, ∑ C ∈ Fintype.piFinset D,
        (if C ∈ P M then ∏ i, p i (M i) else 0) * boxHit Y C := by
      simp_rw [Finset.sum_mul, hprod]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro M _
      rw [hcount, Finset.mul_sum]
      have he : (Fintype.piFinset D).filter (fun C => C ∈ P M) = P M := by
        ext C
        exact Finset.mem_filter.trans
          ⟨fun h => h.2, fun h => ⟨hsub M h, h⟩⟩
      calc
        _ = ∑ C ∈ (Fintype.piFinset D).filter (fun C => C ∈ P M),
            (∏ i, p i (M i)) * boxHit Y C := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro C _
          by_cases h : C ∈ P M <;> simp [h]
        _ = _ := by rw [he]

end Classes

section Illumination

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {d : ι → ℕ}

private theorem product_illuminates
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {x u : ∀ i, Fin (d i) → ℝ} (hx : ∀ i, x i ∈ K i)
    (hu : ∀ i, Illuminates (K i) (u i) (x i)) :
    Illuminates (Set.univ.pi K) u x := by
  have hne : u ≠ 0 := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hu i).1 (congrFun he i)
  choose s hs hsx using fun i => (hu i).2
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_min_image (Finset.univ : Finset ι) s Finset.univ_nonempty
  refine ⟨hne, s j, hs j, ?_⟩
  let U : Set (∀ i, Fin (d i) → ℝ) :=
    ⋂ i, (fun z : ∀ i, Fin (d i) → ℝ => z i) ⁻¹' interior (K i)
  have hopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_interior.preimage (continuous_apply i)
  have hsub : U ⊆ Set.univ.pi K := by
    intro z hz i _
    exact interior_subset (Set.mem_iInter.mp hz i)
  apply interior_maximal hsub hopen
  apply Set.mem_iInter.mpr
  intro i
  exact Illuminates.mono (hK i).convex (hx i) (hs i) (hsx i)
    (hs j) (hj i (Finset.mem_univ i))

private theorem minLights_le_tuple
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (M : ∀ i, Finset (Sym2 (Fin (d i) → ℝ)))
    (hlit : ∀ i, ∀ C ∈ matchingToPartition (S i) (M i),
      IsLitSet (K i) (C : Set (Fin (d i) → ℝ)))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hY : Y ⊆ Fintype.piFinset S) :
    minLights (Set.univ.pi K) (Y : Set _) ≤ tupleClassCount S M Y := by
  let T := (Fintype.piFinset (fun i => matchingToPartition (S i) (M i))).filter
    (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)
  have hdirs : ∀ C ∈ T, ∃ u : ∀ i, Fin (d i) → ℝ,
      ∀ y ∈ Y, (∀ i, y i ∈ C i) → Illuminates (Set.univ.pi K) u y := by
    intro C hC
    have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hC).1
    choose u hu using fun i => hlit i (C i) (hmem i)
    refine ⟨u, ?_⟩
    intro y hy hyC
    apply product_illuminates hK
    · intro i
      exact (hK i).frontier_subset (hS i (Fintype.mem_piFinset.mp (hY hy) i))
    · intro i
      exact hu i (y i) (hyC i)
  choose! u hu using hdirs
  have hcover : IlluminatesSet (Set.univ.pi K) (T.image u) (Y : Set _) := by
    intro y hy
    have hym := Fintype.mem_piFinset.mp (hY hy)
    choose C hC hyC using fun i => exists_matching_class (S i) (M i) (hym i)
    have hCT : C ∈ T := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr hC, y, hy, hyC⟩
    exact ⟨u C, Finset.mem_image.mpr ⟨C, hCT, rfl⟩, hu C hCT y hy hyC⟩
  exact (minLights_le_of_illuminatesSet hcover).trans
    ((Finset.card_image_le).trans_eq (by
      unfold tupleClassCount T
      congr 1
      ext C
      simp))

private theorem minLights_le_independent_expectation
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    {Ms : ∀ i, Finset (Finset (Sym2 (Fin (d i) → ℝ)))}
    {p : ∀ i, Finset (Sym2 (Fin (d i) → ℝ)) → ℝ}
    (hr : ∀ i, IsRandomMatching (S i) (Ms i) (p i))
    (hlit : ∀ i, ∀ M ∈ Ms i, 0 < p i M →
      ∀ C ∈ matchingToPartition (S i) M, IsLitSet (K i) (C : Set (Fin (d i) → ℝ)))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hY : Y ⊆ Fintype.piFinset S) :
    (minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤
      ∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) * (tupleClassCount S M Y : ℝ) := by
  let n := (minLights (Set.univ.pi K) (Y : Set _) : ℝ)
  calc
    n = (∑ M ∈ Fintype.piFinset Ms, ∏ i, p i (M i)) * n := by
      rw [product_sum_one Ms p (fun i => (hr i).2), one_mul]
    _ = ∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) * n := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro M hM
      have hmem := Fintype.mem_piFinset.mp hM
      have hn : ∀ i, 0 ≤ p i (M i) := fun i => ((hr i).1 _ (hmem i)).2
      by_cases hz : (∏ i, p i (M i)) = 0
      · simp [hz]
      have hpos : ∀ i, 0 < p i (M i) := by
        intro i
        refine lt_of_le_of_ne (hn i) ?_
        intro he
        exact hz (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => hn i))
      have hle := minLights_le_tuple hK hS M
        (fun i => hlit i _ (hmem i) (hpos i)) hY
      change (minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤ (tupleClassCount S M Y : ℝ)
      exact_mod_cast hle

end Illumination

section Envelope

variable {E : Type*} [MeasurableSpace E] [Add E]

private theorem envelope_le_majorant (μ : Measure E) (Y : Finset E)
    (ν : Measure E) [IsFiniteMeasure ν]
    (hν : ∀ x ∈ Y, translateMeasure μ x ≤ ν) :
    translateEnvelope μ (Y : Set E) ≤ (ν Set.univ).toReal := by
  unfold translateEnvelope
  apply ENNReal.toReal_mono (measure_ne_top ν Set.univ)
  exact sInf_le ⟨ν, hν, rfl⟩

private theorem finite_sum_translates (μ : Measure E) [IsFiniteMeasure μ]
    (S : Finset E) : IsFiniteMeasure (sumTranslates μ S) := by
  unfold sumTranslates
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    letI := ih
    unfold translateMeasure
    infer_instance

private theorem translate_le_sum (μ : Measure E) (S : Finset E)
    {a : E} (ha : a ∈ S) :
    translateMeasure μ a ≤ sumTranslates μ S := by
  unfold sumTranslates
  exact Finset.single_le_sum (f := fun x => translateMeasure μ x)
    (fun _ _ => bot_le) ha

private theorem le_envelope_of_majorants (μ : Measure E) [IsFiniteMeasure μ]
    (Y : Finset E) (r : ℝ)
    (h : ∀ ν : Measure E, IsFiniteMeasure ν →
      (∀ x ∈ Y, translateMeasure μ x ≤ ν) → r ≤ (ν Set.univ).toReal) :
    r ≤ translateEnvelope μ (Y : Set E) := by
  let R := {t : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ x ∈ (Y : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = t}
  letI := finite_sum_translates μ Y
  have htop : sInf R ≠ ⊤ := by
    have hu : sumTranslates μ Y Set.univ ∈ R :=
      ⟨sumTranslates μ Y, fun _ hx => translate_le_sum μ Y hx, rfl⟩
    exact ne_of_lt (lt_of_le_of_lt (sInf_le hu) (measure_lt_top _ _))
  change r ≤ (sInf R).toReal
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
  apply le_sInf
  rintro t ⟨ν, hν, rfl⟩
  by_cases ht : ν Set.univ = ⊤
  · rw [ht]
    exact le_top
  · have hf : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr ht⟩
    exact (ENNReal.ofReal_le_iff_le_toReal ht).mpr (h ν hf hν)

private noncomputable def densityCell (μ : Measure E) (S C : Finset E) : Set E :=
  {u | ∀ a : S, (a.1 ∈ C ↔
    0 < (translateMeasure μ a.1).rnDeriv (sumTranslates μ S) u)}

private theorem densityCell_disjoint (μ : Measure E) (S : Finset E)
    {C D : Finset E} (hC : C ⊆ S) (hD : D ⊆ S) (hne : C ≠ D) :
    Disjoint (densityCell μ S C) (densityCell μ S D) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  apply hne
  ext a
  by_cases ha : a ∈ S
  · exact (hu ⟨a, ha⟩).trans (hv ⟨a, ha⟩).symm
  · exact iff_of_false (fun h => ha (hC h)) (fun h => ha (hD h))

private theorem densityCell_cover (μ : Measure E) (S : Finset E) :
    (⋃ C ∈ S.powerset, densityCell μ S C) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  let C := S.filter (fun a =>
    0 < (translateMeasure μ a).rnDeriv (sumTranslates μ S) u)
  refine Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
  intro a
  simp [C, a.property]

private theorem densityCell_measurable (μ : Measure E) (S C : Finset E) :
    MeasurableSet (densityCell μ S C) := by
  unfold densityCell
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro a
  have hm : MeasurableSet {u |
      0 < (translateMeasure μ a.1).rnDeriv (sumTranslates μ S) u} :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  by_cases ha : a.1 ∈ C
  · simpa [ha] using hm
  · simpa [ha, Set.compl_setOf] using hm.compl

private theorem densityCell_restrictions (μ : Measure E) [IsFiniteMeasure μ]
    (S : Finset E) (hEq : HasEqualPosTranslateDensities μ S)
    {C : Finset E} (hC : C ⊆ S) {a b : E} (ha : a ∈ C) (hb : b ∈ C) :
    (translateMeasure μ a).restrict (densityCell μ S C) =
      (translateMeasure μ b).restrict (densityCell μ S C) := by
  let L := sumTranslates μ S
  letI : IsFiniteMeasure L := finite_sum_translates μ S
  haveI : IsFiniteMeasure (translateMeasure μ a) := by unfold translateMeasure; infer_instance
  haveI : IsFiniteMeasure (translateMeasure μ b) := by unfold translateMeasure; infer_instance
  have hac : translateMeasure μ a ≪ L :=
    Measure.absolutelyContinuous_of_le (translate_le_sum μ S (hC ha))
  have hbc : translateMeasure μ b ≪ L :=
    Measure.absolutelyContinuous_of_le (translate_le_sum μ S (hC hb))
  have hma : L.withDensity ((translateMeasure μ a).rnDeriv L) =
      translateMeasure μ a := Measure.withDensity_rnDeriv_eq (translateMeasure μ a) L hac
  have hmb : L.withDensity ((translateMeasure μ b).rnDeriv L) =
      translateMeasure μ b := Measure.withDensity_rnDeriv_eq (translateMeasure μ b) L hbc
  have hmeas := densityCell_measurable μ S C
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  conv_lhs => rw [← hma, withDensity_apply _ (hs.inter hmeas)]
  conv_rhs => rw [← hmb, withDensity_apply _ (hs.inter hmeas)]
  apply lintegral_congr_ae
  change ∀ᵐ u ∂L.restrict (s ∩ densityCell μ S C), _
  have he : ∀ᵐ u ∂L, ∀ a ∈ S, ∀ b ∈ S,
      0 < (translateMeasure μ a).rnDeriv L u →
      0 < (translateMeasure μ b).rnDeriv L u →
      (translateMeasure μ a).rnDeriv L u = (translateMeasure μ b).rnDeriv L u :=
    hEq
  filter_upwards [ae_restrict_mem (hs.inter hmeas), ae_restrict_of_ae he] with u hu heq
  exact heq a (hC ha) b (hC hb)
    ((hu.2 ⟨a, hC ha⟩).mp ha) ((hu.2 ⟨b, hC hb⟩).mp hb)

private theorem densityCell_zero (μ : Measure E) [IsFiniteMeasure μ]
    (S C : Finset E) {a : E} (ha : a ∈ S) (hna : a ∉ C) :
    (translateMeasure μ a).restrict (densityCell μ S C) = 0 := by
  let L := sumTranslates μ S
  letI : IsFiniteMeasure L := finite_sum_translates μ S
  haveI : IsFiniteMeasure (translateMeasure μ a) := by unfold translateMeasure; infer_instance
  have hac : translateMeasure μ a ≪ L :=
    Measure.absolutelyContinuous_of_le (translate_le_sum μ S ha)
  have hma : L.withDensity ((translateMeasure μ a).rnDeriv L) =
      translateMeasure μ a := Measure.withDensity_rnDeriv_eq (translateMeasure μ a) L hac
  have hm := densityCell_measurable μ S C
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs]
  simp only [Measure.coe_zero, Pi.zero_apply]
  conv_lhs => rw [← hma, withDensity_apply _ (hs.inter hm)]
  have hzero : (fun u => (translateMeasure μ a).rnDeriv L u) =ᵐ[
      L.restrict (s ∩ densityCell μ S C)] (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem (hs.inter hm)] with u hu
    exact nonpos_iff_eq_zero.mp (le_of_not_gt
      (fun hp => hna ((hu.2 ⟨a, ha⟩).mpr hp)))
  rw [lintegral_congr_ae hzero]
  simp

private theorem densityCell_weight_representation
    (μ : Measure E) [IsProbabilityMeasure μ] (S : Finset E)
    (hEq : HasEqualPosTranslateDensities μ S) :
    ∃ w : Finset E → ℝ,
      (∀ C ∈ S.powerset, 0 ≤ w C) ∧
      (∀ C ∈ S.powerset, ∀ a ∈ C,
        (translateMeasure μ a) (densityCell μ S C) = ENNReal.ofReal (w C)) ∧
      ∀ Z : Finset E, Z ⊆ S →
        translateEnvelope μ (Z : Set E) ≤
          ∑ C ∈ S.powerset, w C * classHit Z C := by
  let w : Finset E → ℝ := fun C =>
    if h : C.Nonempty then ((translateMeasure μ h.choose) (densityCell μ S C)).toReal else 0
  have hw_nn : ∀ C ∈ S.powerset, 0 ≤ w C := by
    intro C _
    dsimp [w]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hw_mass : ∀ C ∈ S.powerset, ∀ a ∈ C,
      (translateMeasure μ a) (densityCell μ S C) = ENNReal.ofReal (w C) := by
    intro C hC a ha
    have hne : C.Nonempty := ⟨a, ha⟩
    have hrest := densityCell_restrictions μ S hEq (Finset.mem_powerset.mp hC) ha hne.choose_spec
    have h1 : (translateMeasure μ a) (densityCell μ S C) =
        (translateMeasure μ hne.choose) (densityCell μ S C) := by
      have := congr_arg (fun m : Measure E => m Set.univ) hrest
      simpa [Measure.restrict_apply_univ] using this
    have hfin : (translateMeasure μ hne.choose) (densityCell μ S C) ≠ ⊤ := by
      haveI : IsFiniteMeasure (translateMeasure μ hne.choose) := by
        unfold translateMeasure; infer_instance
      exact measure_ne_top _ _
    rw [h1]
    dsimp [w]
    rw [dif_pos hne, ENNReal.ofReal_toReal hfin]
  refine ⟨w, hw_nn, hw_mass, fun Z hZ => ?_⟩
  let cellMeas (C : Finset E) : Measure E :=
    if h : C.Nonempty then (translateMeasure μ h.choose).restrict (densityCell μ S C) else 0
  let F := S.powerset.filter (fun C => (C ∩ Z).Nonempty)
  let ν : Measure E := ∑ C ∈ F, cellMeas C
  have hν_apply : ∀ s : Set E, ν s = ∑ C ∈ F, cellMeas C s := fun s => by
    dsimp [ν]
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F' ha ih => simp [Finset.sum_insert ha, ih]
  have hcell_fin : ∀ C : Finset E, IsFiniteMeasure (cellMeas C) := fun C => by
    dsimp [cellMeas]
    split_ifs with h
    · haveI : IsFiniteMeasure (translateMeasure μ h.choose) := by
        unfold translateMeasure; infer_instance
      infer_instance
    · infer_instance
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [hν_apply]
    exact ENNReal.sum_lt_top.mpr fun C _ => (hcell_fin C).measure_univ_lt_top⟩
  have hmaj : ∀ a ∈ Z, translateMeasure μ a ≤ ν := by
    intro a haZ
    have haS : a ∈ S := hZ haZ
    refine Measure.le_iff.mpr fun s hs => ?_
    have hcover : s = ⋃ C ∈ S.powerset, (s ∩ densityCell μ S C) := by
      rw [← Set.inter_iUnion₂, densityCell_cover μ S, Set.inter_univ]
    have hdisj : (S.powerset : Set (Finset E)).PairwiseDisjoint (fun C => s ∩ densityCell μ S C) := by
      intro C hC D hD hne
      exact (densityCell_disjoint μ S (Finset.mem_powerset.mp (Finset.mem_coe.mp hC))
        (Finset.mem_powerset.mp (Finset.mem_coe.mp hD)) hne).mono
        Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ C ∈ S.powerset, MeasurableSet (s ∩ densityCell μ S C) := fun C _ =>
      hs.inter (densityCell_measurable μ S C)
    conv_lhs => rw [hcover]
    rw [measure_biUnion_finset hdisj hmeas, hν_apply]
    have hsub : F ⊆ S.powerset := Finset.filter_subset _ _
    have hle_sum : ∑ C ∈ S.powerset, translateMeasure μ a (s ∩ densityCell μ S C) ≤
        ∑ C ∈ S.powerset, if C ∈ F then cellMeas C s else 0 := by
      refine Finset.sum_le_sum fun C hC => ?_
      by_cases haC : a ∈ C
      · have hCF : C ∈ F := Finset.mem_filter.mpr ⟨hC, ⟨a, Finset.mem_inter.mpr ⟨haC, haZ⟩⟩⟩
        have hCne : C.Nonempty := ⟨a, haC⟩
        rw [if_pos hCF]
        dsimp [cellMeas]
        rw [dif_pos hCne, Measure.restrict_apply hs]
        have hrest := densityCell_restrictions μ S hEq (Finset.mem_powerset.mp hC) haC hCne.choose_spec
        have := congr_arg (fun m : Measure E => m s) hrest
        simpa [Measure.restrict_apply hs] using this.le
      · have h0 := densityCell_zero μ S C haS haC
        have hval : translateMeasure μ a (s ∩ densityCell μ S C) = 0 := by
          have := congr_arg (fun m : Measure E => m s) h0
          simpa [Measure.restrict_apply hs] using this
        rw [hval]
        exact bot_le
    refine hle_sum.trans_eq ?_
    rw [← Finset.sum_filter]
    have hfilt_eq : S.powerset.filter (fun C => C ∈ F) = F := by
      ext C; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [hfilt_eq]
  refine (envelope_le_majorant μ Z ν hmaj).trans_eq ?_
  rw [hν_apply]
  have hterm : ∀ C ∈ F, cellMeas C Set.univ = ENNReal.ofReal (w C) := by
    intro C hCF
    have hC : C ∈ S.powerset := (Finset.mem_filter.mp hCF).1
    obtain ⟨a, haCZ⟩ := (Finset.mem_filter.mp hCF).2
    have haC : a ∈ C := (Finset.mem_inter.mp haCZ).1
    have hCne : C.Nonempty := ⟨a, haC⟩
    dsimp [cellMeas]
    rw [dif_pos hCne, Measure.restrict_apply_univ]
    exact hw_mass C hC hCne.choose hCne.choose_spec
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun C hC => hw_nn C (Finset.mem_filter.mp hC).1),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun C hC => hw_nn C (Finset.mem_filter.mp hC).1)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold classHit
  by_cases h : (C ∩ Z).Nonempty <;> simp [h]

end Envelope

section ProductEnvelope

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℕ}

private theorem translateMeasure_pi
    (μ : ∀ i, Measure (Fin (d i) → ℝ)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (y : ∀ i, Fin (d i) → ℝ) :
    translateMeasure (Measure.pi μ) y =
      Measure.pi (fun i => translateMeasure (μ i) (y i)) := by
  haveI : ∀ i, IsProbabilityMeasure (μ i) := hμ
  haveI : ∀ i, IsProbabilityMeasure (translateMeasure (μ i) (y i)) := fun i => ⟨by
    unfold translateMeasure
    rw [Measure.map_apply (measurable_add_const (y i)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hcont : Continuous (fun t : ∀ i, Fin (d i) → ℝ => t + y) := continuous_id.add continuous_const
  rw [translateMeasure, Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (fun t : ∀ i, Fin (d i) → ℝ => t + y) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun t => t + y i) ⁻¹' s i) := by
    ext t; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Measure.map_apply (continuous_id.add continuous_const).measurable (hs i)).symm

private theorem product_envelope_slices
    (S : ∀ i, Finset (Fin (d i) → ℝ))
    (μ : ∀ i, Measure (Fin (d i) → ℝ))
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (k : ι) (w : ∀ i, Finset (Fin (d i) → ℝ) → ℝ)
    (hw : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ w i C)
    (hmass : ∀ i, i ≠ k → ∀ C ∈ (S i).powerset, ∀ a ∈ C,
      translateMeasure (μ i) a (densityCell (μ i) (S i) C) =
        ENNReal.ofReal (w i C))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hY : Y ⊆ Fintype.piFinset S) :
    (∑ C ∈ (Fintype.piFinset (fun i => (S i).powerset)).filter
        (fun C => C k = ∅),
      (∏ i ∈ Finset.univ.erase k, w i (C i)) *
        translateEnvelope (μ k) (boxSlice S Y k C : Set _)) ≤
      translateEnvelope (Measure.pi μ) (Y : Set _) := by
  haveI : ∀ i, IsProbabilityMeasure (μ i) := hμ
  refine le_envelope_of_majorants (Measure.pi μ) Y _ fun ν hν_fin hmaj => ?_
  let F := (Fintype.piFinset (fun i => (S i).powerset)).filter (fun C => C k = ∅)
  let cell (C : ∀ i, Finset (Fin (d i) → ℝ)) : Set (∀ i, Fin (d i) → ℝ) :=
    Set.univ.pi (fun i => if i = k then Set.univ else densityCell (μ i) (S i) (C i))
  have hcell_meas : ∀ C, MeasurableSet (cell C) := fun C =>
    MeasurableSet.univ_pi fun i => by
      split_ifs
      · exact MeasurableSet.univ
      · exact densityCell_measurable (μ i) (S i) (C i)
  have hcell_disj : (F : Set _).PairwiseDisjoint cell := by
    intro C₁ hC₁ C₂ hC₂ hne
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hC₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hC₂)
    have hex : ∃ i, C₁ i ≠ C₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hik : i ≠ k := fun h => hi (h ▸ h1.2.trans h2.2.symm)
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have h1i : x i ∈ densityCell (μ i) (S i) (C₁ i) := by
      have := hx₁ i (Set.mem_univ i); simpa [hik] using this
    have h2i : x i ∈ densityCell (μ i) (S i) (C₂ i) := by
      have := hx₂ i (Set.mem_univ i); simpa [hik] using this
    exact Set.disjoint_left.mp
      (densityCell_disjoint (μ i) (S i)
        (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp h1.1 i))
        (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp h2.1 i)) hi) h1i h2i
  have hterm : ∀ C ∈ F,
      (∏ i ∈ Finset.univ.erase k, w i (C i)) *
        translateEnvelope (μ k) (boxSlice S Y k C : Set _) ≤ (ν (cell C)).toReal := by
    intro C hCF
    have hCmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hCF).1
    let P : ℝ := ∏ i ∈ Finset.univ.erase k, w i (C i)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => hw i (C i) (hCmem i)
    by_cases hP0 : P = 0
    · rw [show (∏ i ∈ Finset.univ.erase k, w i (C i)) = P from rfl, hP0, zero_mul]
      exact ENNReal.toReal_nonneg
    · have hPpos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
      let η : Measure (Fin (d k) → ℝ) := (ENNReal.ofReal P)⁻¹ • (ν.restrict (cell C)).map (fun x => x k)
      have hη_fin : IsFiniteMeasure η := ⟨by
        dsimp [η]
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply (continuous_apply k).measurable MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hPpos))
          (measure_lt_top ν (cell C))⟩
      have hη_maj : ∀ a ∈ boxSlice S Y k C, translateMeasure (μ k) a ≤ η := by
        intro a ha
        have ha' : a ∈ S k ∧ ∃ y ∈ Y, y k = a ∧ ∀ i ≠ k, y i ∈ C i := by
          simpa [boxSlice] using ha
        obtain ⟨_, y, hyY, hyk, hyoff⟩ := ha'
        haveI : ∀ i, IsFiniteMeasure (translateMeasure (μ i) (y i)) := fun i => by
          unfold translateMeasure; infer_instance
        refine Measure.le_iff.mpr fun s hs => ?_
        dsimp [η]
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply (continuous_apply k).measurable hs,
          Measure.restrict_apply ((continuous_apply k).measurable hs)]
        let rect : Set (∀ i, Fin (d i) → ℝ) :=
          Set.univ.pi (fun i => if h : i = k then h.symm ▸ s else densityCell (μ i) (S i) (C i))
        have hrect_eq : (fun x : ∀ i, Fin (d i) → ℝ => x k) ⁻¹' s ∩ cell C = rect := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, cell, rect, Set.mem_pi, Set.mem_univ, true_implies]
          constructor
          · rintro ⟨hxk, hxc⟩ i
            by_cases hik : i = k
            · subst hik; simpa using hxk
            · simpa [hik] using hxc i
          · intro h
            refine ⟨by simpa using h k, fun i => ?_⟩
            by_cases hik : i = k
            · simp [hik]
            · simpa [hik] using h i
        rw [hrect_eq]
        have hle_y := hmaj y hyY rect
        rw [translateMeasure_pi μ hμ y, Measure.pi_pi] at hle_y
        have hprod_eq : (∏ i : ι, translateMeasure (μ i) (y i)
            (if h : i = k then h.symm ▸ s else densityCell (μ i) (S i) (C i))) =
            translateMeasure (μ k) a s * ENNReal.ofReal P := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [↓reduceDIte, hyk]
          congr 1
          have hfactors : ∀ i ∈ Finset.univ.erase k,
              translateMeasure (μ i) (y i) (if h : i = k then h.symm ▸ s else densityCell (μ i) (S i) (C i)) =
                ENNReal.ofReal (w i (C i)) := fun i hi => by
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            rw [dif_neg hik]
            exact hmass i hik (C i) (hCmem i) (y i) (hyoff i hik)
          rw [Finset.prod_congr rfl hfactors,
            ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i (C i) (hCmem i))]
        rw [hprod_eq] at hle_y
        have hinv_ne0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.mpr hPpos).ne'
        calc translateMeasure (μ k) a s
            = (ENNReal.ofReal P)⁻¹ * (translateMeasure (μ k) a s * ENNReal.ofReal P) := by
                rw [mul_comm (translateMeasure (μ k) a s), ← mul_assoc,
                  ENNReal.inv_mul_cancel hinv_ne0 ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal P)⁻¹ * ν rect := mul_le_mul_right hle_y _
      have henv := envelope_le_majorant (μ k) (boxSlice S Y k C) η hη_maj
      have hη_univ : (η Set.univ).toReal = (ν (cell C)).toReal / P := by
        dsimp [η]
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply (continuous_apply k).measurable MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hP_nn,
          inv_mul_eq_div]
      rw [hη_univ] at henv
      have := mul_le_mul_of_nonneg_left henv hP_nn
      rwa [mul_div_cancel₀ _ hPpos.ne'] at this
  calc (∑ C ∈ F, (∏ i ∈ Finset.univ.erase k, w i (C i)) *
          translateEnvelope (μ k) (boxSlice S Y k C : Set _))
      ≤ ∑ C ∈ F, (ν (cell C)).toReal := Finset.sum_le_sum hterm
    _ = (∑ C ∈ F, ν (cell C)).toReal :=
        (ENNReal.toReal_sum fun C _ => measure_ne_top ν (cell C)).symm
    _ = (ν (⋃ C ∈ F, cell C)).toReal := by
        rw [measure_biUnion_finset hcell_disj (fun C _ => hcell_meas C)]
    _ ≤ (ν Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))

private theorem independent_tensor_bound
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    {μ : ∀ i, Measure (Fin (d i) → ℝ)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (k : ι) (hEq : ∀ i, i ≠ k → HasEqualPosTranslateDensities (μ i) (S i))
    {Ms : ∀ i, Finset (Finset (Sym2 (Fin (d i) → ℝ)))}
    {p : ∀ i, Finset (Sym2 (Fin (d i) → ℝ)) → ℝ}
    (hr : ∀ i, IsRandomMatching (S i) (Ms i) (p i))
    (hbound : ∀ i, ∀ Z, Z ⊆ S i →
      expectedMatchingClassCount (S i) (Ms i) (p i) Z ≤
        translateEnvelope (μ i) (Z : Set _))
    {Y : Finset (∀ i, Fin (d i) → ℝ)} (hY : Y ⊆ Fintype.piFinset S) :
    (∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) *
      (tupleClassCount S M Y : ℝ)) ≤ translateEnvelope (Measure.pi μ) (Y : Set _) := by
  let w := fun i => classWeight (S i) (Ms i) (p i)
  have hw : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ w i C :=
    fun i C _ => classWeight_nonneg (hr i) C
  have hrep : ∀ i, ∃ v : Finset (Fin (d i) → ℝ) → ℝ,
      (∀ C ∈ (S i).powerset, 0 ≤ v C) ∧
      (i ≠ k → ∀ C ∈ (S i).powerset, ∀ a ∈ C,
        translateMeasure (μ i) a (densityCell (μ i) (S i) C) = ENNReal.ofReal (v C)) ∧
      (i ≠ k → ∀ Z : Finset (Fin (d i) → ℝ), Z ⊆ S i →
        translateEnvelope (μ i) (Z : Set _) ≤
          ∑ C ∈ (S i).powerset, v C * classHit Z C) := by
    intro i
    by_cases hi : i = k
    · exact ⟨w i, hw i, fun h => (h hi).elim, fun h => (h hi).elim⟩
    · letI := hμ i
      obtain ⟨v, hv, hm, hb⟩ :=
        densityCell_weight_representation (μ i) (S i) (hEq i hi)
      exact ⟨v, hv, fun _ => hm, fun _ => hb⟩
  choose v hv hmass henv using hrep
  let I := Finset.univ.erase k
  let t : ∀ i, Finset (Fin (d i) → ℝ) → ℝ :=
    fun i => if i ∈ I then v i else w i
  have ht : ∀ i, ∀ C ∈ (S i).powerset, 0 ≤ t i C := by
    intro i C hC
    by_cases hi : i ∈ I
    · simpa [t, hi] using hv i C hC
    · simpa [t, hi] using hw i C hC
  have htMass : ∀ i, i ≠ k → ∀ C ∈ (S i).powerset, ∀ a ∈ C,
      translateMeasure (μ i) a (densityCell (μ i) (S i) C) =
        ENNReal.ofReal (t i C) := by
    intro i hi C hC a ha
    simpa [t, I, hi] using hmass i hi C hC a ha
  rw [tuple_expectation_boxSum]
  change boxSum S w Y ≤ _
  have hcomp : boxSum S w Y ≤ boxSum S t Y := by
    apply boxSum_replace_many S hY w v hw hv I
    intro i hi Z hZ
    have hik := (Finset.mem_erase.mp hi).1
    change (∑ C ∈ (S i).powerset,
      classWeight (S i) (Ms i) (p i) C * classHit Z C) ≤ _
    rw [classWeight_sum]
    exact (hbound i Z hZ).trans (henv i hik Z hZ)
  refine hcomp.trans ?_
  unfold boxSum
  have he : (∅ : Finset (Fin (d k) → ℝ)) ∈ (S k).powerset := by simp
  rw [split_product_sum _ t (boxHit Y) k ∅ he]
  refine le_trans ?_ (product_envelope_slices S μ hμ k t ht htMass hY)
  have hfilt : (Fintype.piFinset fun i => (S i).powerset).filter (fun a => a k = ∅) =
      (Fintype.piFinset fun i => (S i).powerset).filter (fun C => C k = ∅) :=
    Finset.filter_congr_decidable _ _ _
  convert Finset.sum_le_sum (s := (Fintype.piFinset fun i => (S i).powerset).filter (fun C => C k = ∅))
    (f := fun a => (∏ i ∈ Finset.univ.erase k, t i (a i)) *
      ∑ b ∈ (S k).powerset, t k b * boxHit Y (Function.update a k b))
    (g := fun C => (∏ i ∈ Finset.univ.erase k, t i (C i)) *
      translateEnvelope (μ k) (boxSlice S Y k C : Set _)) fun C hC => ?_
  have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hC).1
  apply mul_le_mul_of_nonneg_left
  · simp_rw [boxHit_update S hY k C]
    have htk : t k = classWeight (S k) (Ms k) (p k) := by
      simp [t, I, w]
    rw [htk, classWeight_sum]
    exact hbound k _ (boxSlice_subset S Y k C)
  · exact Finset.prod_nonneg (fun i _ => ht i _ (hmem i))

end ProductEnvelope

section ThreeCorners

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*}

private theorem exists_tuple_class (S : ∀ i, Finset (α i))
    (M : ∀ i, Finset (Sym2 (α i)))
    {x : ∀ i, α i} (hx : x ∈ Fintype.piFinset S) :
    ∃ C ∈ Fintype.piFinset (fun i => matchingToPartition (S i) (M i)),
      ∀ i, x i ∈ C i := by
  choose C hC hxC using fun i =>
    exists_matching_class (S i) (M i) (Fintype.mem_piFinset.mp hx i)
  exact ⟨C, Fintype.mem_piFinset.mpr hC, hxC⟩

private theorem three_corner_count_lower (S : ∀ i, Finset (α i))
    (M : ∀ i, Finset (Sym2 (α i))) (i j : ι)
    {x y z : ∀ i, α i}
    (hx : x ∈ Fintype.piFinset S)
    (hy : y ∈ Fintype.piFinset S)
    (hz : z ∈ Fintype.piFinset S)
    (hxi : x i ≠ y i) (hxj : x j ≠ z j)
    (hzi : z i = x i) (hyj : y j = x j) :
    (3 : ℝ) - (if s(x i, y i) ∈ M i then 1 else 0) -
      (if s(x j, z j) ∈ M j then 1 else 0) ≤
      (tupleClassCount S M {x, y, z} : ℝ) := by
  let T := (Fintype.piFinset (fun l => matchingToPartition (S l) (M l))).filter
    (fun C => ∃ a ∈ ({x, y, z} : Finset (∀ i, α i)), ∀ l, a l ∈ C l)
  obtain ⟨A, hA, hxA⟩ := exists_tuple_class S M hx
  obtain ⟨B, hB, hyB⟩ := exists_tuple_class S M hy
  obtain ⟨C, hC, hzC⟩ := exists_tuple_class S M hz
  have ha : A ∈ T := Finset.mem_filter.mpr ⟨hA, x, by simp, hxA⟩
  have hb : B ∈ T := Finset.mem_filter.mpr ⟨hB, y, by simp, hyB⟩
  have hc : C ∈ T := Finset.mem_filter.mpr ⟨hC, z, by simp, hzC⟩
  have hab : s(x i, y i) ∉ M i → A ≠ B := by
    intro hn he
    apply hn
    apply edge_of_common_class (Fintype.mem_piFinset.mp hA i) hxi (hxA i)
    rw [he]
    exact hyB i
  have hac : s(x j, z j) ∉ M j → A ≠ C := by
    intro hn he
    apply hn
    apply edge_of_common_class (Fintype.mem_piFinset.mp hA j) hxj (hxA j)
    rw [he]
    exact hzC j
  have hbc : s(x i, y i) ∉ M i → B ≠ C := by
    intro hn he
    apply hn
    apply edge_of_common_class (Fintype.mem_piFinset.mp hB i) hxi _ (hyB i)
    rw [he, ← hzi]
    exact hzC i
  have hcb : s(x j, z j) ∉ M j → B ≠ C := by
    intro hn he
    apply hn
    apply edge_of_common_class (Fintype.mem_piFinset.mp hB j) hxj
    · rw [← hyj]
      exact hyB j
    · rw [he]
      exact hzC j
  have hcard_eq : tupleClassCount S M {x, y, z} = T.card := by
    unfold tupleClassCount T
    congr 1
    ext C
    simp
  rw [hcard_eq]
  by_cases hi : s(x i, y i) ∈ M i
  · by_cases hj : s(x j, z j) ∈ M j
    · have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨A, ha⟩
      have h1' : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h1
      simp only [if_pos hi, if_pos hj]
      linarith
    · have h2 : 2 ≤ T.card := by
        have hsub : ({A, C} : Finset _) ⊆ T := by
          intro a ha'
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          rcases ha' with rfl | rfl
          · exact ha
          · exact hc
        have hcard := Finset.card_le_card hsub
        simpa [hac hj] using hcard
      have h2' : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2
      simp only [if_pos hi, if_neg hj]
      linarith
  · by_cases hj : s(x j, z j) ∈ M j
    · have h2 : 2 ≤ T.card := by
        have hsub : ({A, B} : Finset _) ⊆ T := by
          intro a ha'
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          rcases ha' with rfl | rfl
          · exact ha
          · exact hb
        have hcard := Finset.card_le_card hsub
        simpa [hab hi] using hcard
      have h2' : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2
      simp only [if_neg hi, if_pos hj]
      linarith
    · have h3 : 3 ≤ T.card := by
        have hsub : ({A, B, C} : Finset _) ⊆ T := by
          intro a ha'
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
          rcases ha' with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        have hcard := Finset.card_le_card hsub
        simpa [hab hi, hac hj, hbc hi] using hcard
      have h3' : (3 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h3
      simpa [hi, hj] using h3'

private theorem three_corner_expectation_lower (S : ∀ i, Finset (α i))
    (J : Finset (∀ i, Finset (Sym2 (α i))))
    (P : (∀ i, Finset (Sym2 (α i))) → ℝ)
    (hn : ∀ M ∈ J, 0 ≤ P M) (h1 : ∑ M ∈ J, P M = 1)
    (i j : ι) {x y z : ∀ i, α i}
    (hx : x ∈ Fintype.piFinset S)
    (hy : y ∈ Fintype.piFinset S)
    (hz : z ∈ Fintype.piFinset S)
    (hxi : x i ≠ y i) (hxj : x j ≠ z j)
    (hzi : z i = x i) (hyj : y j = x j) :
    (3 : ℝ) - (∑ M ∈ J, if s(x i, y i) ∈ M i then P M else 0) -
      (∑ M ∈ J, if s(x j, z j) ∈ M j then P M else 0) ≤
      ∑ M ∈ J, P M * (tupleClassCount S M {x, y, z} : ℝ) := by
  have h3 : (3 : ℝ) = ∑ M ∈ J, P M * 3 := by
    rw [← Finset.sum_mul, h1, one_mul]
  conv_lhs => rw [h3]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro M hM
  have h := mul_le_mul_of_nonneg_left
    (three_corner_count_lower S M i j hx hy hz hxi hxj hzi hyj) (hn M hM)
  by_cases hi : s(x i, y i) ∈ M i <;>
    by_cases hj : s(x j, z j) ∈ M j <;>
    simpa [hi, hj, mul_sub] using h

private theorem three_corner_algebra (p q r : ℝ) :
    p + q + r - min p q - min p r - max p (max q r) =
      max 0 (min q r - p) := by
  rcases le_total p q with hpq | hpq <;>
    rcases le_total p r with hpr | hpr <;>
    rcases le_total q r with hqr | hqr <;>
    simp only [min_def, max_def] <;>
    split_ifs <;> linarith

private theorem three_corner_excess_nonneg (p q r : ℝ) :
    0 ≤ p + q + r - min p q - min p r - max p (max q r) := by
  rw [three_corner_algebra]
  exact le_max_left _ _

private theorem three_corner_excess_pos {p q r : ℝ} (hpq : p < q) (hpr : p < r) :
    0 < p + q + r - min p q - min p r - max p (max q r) := by
  rw [three_corner_algebra]
  exact lt_of_lt_of_le (sub_pos.mpr (lt_min hpq hpr)) (le_max_right _ _)

end ThreeCorners

section Necessity

private theorem unequal_density_pair {E : Type*} [MeasurableSpace E] [Add E]
    (μ : Measure E) (S : Finset E)
    (h : ¬ HasEqualPosTranslateDensities μ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ¬ (∀ᵐ u ∂sumTranslates μ S,
        0 < (translateMeasure μ a).rnDeriv (sumTranslates μ S) u →
        (translateMeasure μ a).rnDeriv (sumTranslates μ S) u <
          (translateMeasure μ b).rnDeriv (sumTranslates μ S) u → False) := by
  let L := sumTranslates μ S
  let f := fun a => (translateMeasure μ a).rnDeriv L
  by_contra hn
  apply h
  have hpair : ∀ a : S, ∀ b : S,
      ∀ᵐ u ∂L, 0 < f a.1 u → f a.1 u < f b.1 u → False := by
    intro a b
    by_cases he : a.1 = b.1
    · exact Filter.Eventually.of_forall
        (fun u _ hlt => (lt_irrefl _ (he ▸ hlt)))
    · by_contra hne
      exact hn ⟨a.1, a.2, b.1, b.2, he, hne⟩
  have hall : ∀ᵐ u ∂L, ∀ a : S, ∀ b : S,
      0 < f a.1 u → f a.1 u < f b.1 u → False := by
    apply ae_all_iff.mpr
    intro a
    exact ae_all_iff.mpr (hpair a)
  change ∀ᵐ u ∂L, ∀ a ∈ S, ∀ b ∈ S,
    0 < f a u → 0 < f b u → f a u = f b u
  filter_upwards [hall] with u hu
  intro a ha b hb hpa hpb
  exact le_antisymm
    (le_of_not_gt (hu ⟨b, hb⟩ ⟨a, ha⟩ hpb))
    (le_of_not_gt (hu ⟨a, ha⟩ ⟨b, hb⟩ hpa))

private theorem unequal_density_set {E : Type*} [MeasurableSpace E] [Add E]
    (μ : Measure E) (S : Finset E)
    (h : ¬ HasEqualPosTranslateDensities μ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∃ A : Set E, MeasurableSet A ∧ 0 < sumTranslates μ S A ∧
        ∀ u ∈ A, 0 < (translateMeasure μ a).rnDeriv (sumTranslates μ S) u ∧
          (translateMeasure μ a).rnDeriv (sumTranslates μ S) u <
            (translateMeasure μ b).rnDeriv (sumTranslates μ S) u := by
  obtain ⟨a, ha, b, hb, hab, hbad⟩ := unequal_density_pair μ S h
  let L := sumTranslates μ S
  let f := (translateMeasure μ a).rnDeriv L
  let g := (translateMeasure μ b).rnDeriv L
  let A := {u | 0 < f u ∧ f u < g u}
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hm : MeasurableSet A :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf hg)
  refine ⟨a, ha, b, hb, hab, A, hm, ?_, fun _ hu => hu⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  apply hbad
  change ∀ᵐ u ∂L, 0 < f u → f u < g u → False
  have hn : ∀ᵐ u ∂L, u ∉ A := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hz
  filter_upwards [hn] with u hu
  exact fun hp hlt => hu ⟨hp, hlt⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℕ}

private theorem lintegral_pi_prod_eq_prod
    {ι : Type u_1} [Fintype ι] [DecidableEq ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)]
    (L : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (L i)]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ u, ∏ i, f i (u i) ∂Measure.pi L) = ∏ i, ∫⁻ x, f i x ∂L i := by
  classical
  have haux : ∀ n : ℕ, ∀ {κ : Type u_1} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ {F : κ → Type} [∀ i, MeasurableSpace (F i)]
        (M : ∀ i, Measure (F i)) [∀ i, IsFiniteMeasure (M i)]
        (g : ∀ i, F i → ℝ≥0∞), (∀ i, Measurable (g i)) →
        (∫⁻ u, ∏ i, g i (u i) ∂Measure.pi M) = ∏ i, ∫⁻ x, g i x ∂M i := by
    intro n
    induction n with
    | zero =>
      intro κ _ _ hcard F _ M _ g _
      haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have huniv : (Set.univ : Set (∀ i : κ, F i)) = Set.univ.pi (fun _ => Set.univ) := by
        ext; simp
      rw [huniv, Measure.pi_pi]
      simp
    | succ n ih =>
      intro κ _ _ hcard F _ M _ g hg
      have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hne
      let p : κ → Prop := fun i => i = i₀
      have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd M p
      let e := MeasurableEquiv.piEquivPiSubtypeProd F p
      have hsplit : ∀ u : ∀ i, F i, (∏ i, g i (u i)) =
          (∏ a : {i // p i}, g a.1 ((e u).1 a)) * (∏ b : {i // ¬ p i}, g b.1 ((e u).2 b)) := fun u => by
        rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => g i (u i))]
        congr 1
        exact Finset.prod_congr (by ext x; simp) (fun _ _ => rfl)
      simp_rw [hsplit]
      have hmeas_l : Measurable (fun v : ∀ a : {i // p i}, F a.1 => ∏ a : {i // p i}, g a.1 (v a)) :=
        Finset.measurable_prod _ fun a _ => (hg a.1).comp (measurable_pi_apply a)
      have hmeas_r : Measurable (fun w : ∀ b : {i // ¬ p i}, F b.1 => ∏ b : {i // ¬ p i}, g b.1 (w b)) :=
        Finset.measurable_prod _ fun b _ => (hg b.1).comp (measurable_pi_apply b)
      have hcomp := hmp.lintegral_comp (f := fun z =>
        (∏ a : {i // p i}, g a.1 (z.1 a)) * (∏ b : {i // ¬ p i}, g b.1 (z.2 b)))
        ((hmeas_l.comp measurable_fst).mul (hmeas_r.comp measurable_snd))
      have hstep : (∫⁻ u, (∏ a : {i // p i}, g a.1 ((e u).1 a)) * (∏ b : {i // ¬ p i}, g b.1 ((e u).2 b)) ∂Measure.pi M) =
          (∫⁻ v, ∏ a : {i // p i}, g a.1 (v a) ∂Measure.pi (fun a : {i // p i} => M a.1)) *
          (∫⁻ w, ∏ b : {i // ¬ p i}, g b.1 (w b) ∂Measure.pi (fun b : {i // ¬ p i} => M b.1)) := by
        rw [← MeasureTheory.lintegral_prod_mul hmeas_l.aemeasurable hmeas_r.aemeasurable]
        convert hcomp
      rw [hstep]
      have hcard_l : Fintype.card {i // p i} = 1 := by
        have : Unique {i // p i} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨a, ha⟩ => Subtype.ext ha⟩
        exact Fintype.card_unique
      have hcard_r : Fintype.card {i // ¬ p i} = n := by
        have htot := Fintype.card_subtype_compl p
        omega
      have hr := ih hcard_r (fun b => M b.1) (fun b => g b.1) (fun b => hg b.1)
      have hl : (∫⁻ v, ∏ a : {i // p i}, g a.1 (v a) ∂Measure.pi (fun a : {i // p i} => M a.1)) =
          ∫⁻ x, g i₀ x ∂M i₀ := by
        let e₁ : (∀ a : {i // p i}, F a.1) ≃ᵐ F i₀ :=
          { toFun := fun v => v ⟨i₀, rfl⟩
            invFun := fun x a => a.2.symm ▸ x
            left_inv := fun v => by funext a; rcases a with ⟨a, ha⟩; change a = i₀ at ha; subst ha; rfl
            right_inv := fun _ => rfl
            measurable_toFun := measurable_pi_apply (⟨i₀, rfl⟩ : {i // p i})
            measurable_invFun := measurable_pi_iff.mpr fun a => by
              rcases a with ⟨a, ha⟩; change a = i₀ at ha; subst ha; exact measurable_id }
        have hmp₁ : MeasurePreserving e₁ (Measure.pi (fun a : {i // p i} => M a.1)) (M i₀) := by
          refine ⟨e₁.measurable, ?_⟩
          apply Measure.ext
          intro s hs
          rw [Measure.map_apply e₁.measurable hs]
          have hpre : e₁ ⁻¹' s = Set.univ.pi (fun a : {i // p i} => a.2.symm ▸ s) := by
            ext v; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
            constructor
            · intro hv a; rcases a with ⟨a, ha⟩; change a = i₀ at ha; subst ha; exact hv
            · intro hv; exact hv ⟨i₀, rfl⟩
          rw [hpre, Measure.pi_pi]
          have hu : (Finset.univ : Finset {i // p i}) = {⟨i₀, rfl⟩} := by
            ext ⟨a, ha⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext ha
          rw [hu, Finset.prod_singleton]
        have hprod_eq : (fun v : ∀ a : {i // p i}, F a.1 => ∏ a : {i // p i}, g a.1 (v a)) =
            fun v => g i₀ (e₁ v) := by
          ext v
          have hu : (Finset.univ : Finset {i // p i}) = {⟨i₀, rfl⟩} := by
            ext ⟨a, ha⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext ha
          rw [hu, Finset.prod_singleton]; rfl
        rw [hprod_eq]
        exact hmp₁.lintegral_comp (hg i₀)
      rw [hl, hr]
      have hprod_i : (∏ a : {i // p i}, ∫⁻ x, g a.1 x ∂M a.1) = ∫⁻ x, g i₀ x ∂M i₀ := by
        have hu : (Finset.univ : Finset {i // p i}) = {⟨i₀, rfl⟩} := by
          ext ⟨a, ha⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subtype.ext ha
        rw [hu, Finset.prod_singleton]
      rw [← hprod_i]
      have hsub_eq := Fintype.prod_subtype_mul_prod_subtype p (fun i => ∫⁻ x, g i x ∂M i)
      convert hsub_eq using 2
      exact Finset.prod_congr (by ext x; simp) (fun _ _ => rfl)
  exact haux (Fintype.card ι) rfl L f hf

private theorem three_corner_envelope_strict
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    {μ : ∀ i, Measure (Fin (d i) → ℝ)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (i j : ι) (hij : i ≠ j)
    {x y z : ∀ i, Fin (d i) → ℝ}
    (hx : x ∈ Fintype.piFinset S)
    (hy : y ∈ Fintype.piFinset S)
    (hz : z ∈ Fintype.piFinset S)
    (hyx : ∀ l, l ≠ i → y l = x l)
    (hzx : ∀ l, l ≠ j → z l = x l)
    (A : Set (Fin (d i) → ℝ)) (B : Set (Fin (d j) → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAp : 0 < sumTranslates (μ i) (S i) A)
    (hBp : 0 < sumTranslates (μ j) (S j) B)
    (hAi : ∀ u ∈ A,
      0 < (translateMeasure (μ i) (x i)).rnDeriv (sumTranslates (μ i) (S i)) u ∧
      (translateMeasure (μ i) (x i)).rnDeriv (sumTranslates (μ i) (S i)) u <
        (translateMeasure (μ i) (y i)).rnDeriv (sumTranslates (μ i) (S i)) u)
    (hBj : ∀ u ∈ B,
      0 < (translateMeasure (μ j) (x j)).rnDeriv (sumTranslates (μ j) (S j)) u ∧
      (translateMeasure (μ j) (x j)).rnDeriv (sumTranslates (μ j) (S j)) u <
        (translateMeasure (μ j) (z j)).rnDeriv (sumTranslates (μ j) (S j)) u) :
    translateEnvelope (Measure.pi μ) (({x, y, z} : Finset _) : Set _) <
      3 - commonMass (μ i) (S i) (x i) (y i) -
        commonMass (μ j) (S j) (x j) (z j) := by
  haveI : ∀ l, IsProbabilityMeasure (μ l) := hμ
  let L : ∀ l, Measure (Fin (d l) → ℝ) := fun l => sumTranslates (μ l) (S l)
  haveI : ∀ l, IsFiniteMeasure (L l) := fun l => finite_sum_translates (μ l) (S l)
  let Lpi : Measure (∀ l, Fin (d l) → ℝ) := Measure.pi L
  let f : ∀ l, (Fin (d l) → ℝ) → (Fin (d l) → ℝ) → ℝ≥0∞ :=
    fun l a => (translateMeasure (μ l) a).rnDeriv (L l)
  have hf_meas : ∀ l a, Measurable (f l a) := fun l a => Measure.measurable_rnDeriv _ _
  have hf_wd : ∀ l, ∀ a ∈ S l, (L l).withDensity (f l a) = translateMeasure (μ l) a := fun l a ha => by
    haveI : IsProbabilityMeasure (μ l) := hμ l
    haveI : IsFiniteMeasure (L l) := finite_sum_translates (μ l) (S l)
    haveI : IsFiniteMeasure (translateMeasure (μ l) a) := by unfold translateMeasure; infer_instance
    haveI : (translateMeasure (μ l) a).HaveLebesgueDecomposition (L l) :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite (translateMeasure (μ l) a) (L l)
    exact Measure.withDensity_rnDeriv_eq (translateMeasure (μ l) a) (L l)
      (Measure.absolutelyContinuous_of_le (translate_le_sum (μ l) (S l) ha))
  have hf_int : ∀ l, ∀ a ∈ S l, (∫⁻ t, f l a t ∂L l) = 1 := fun l a ha => by
    have h1 := congr_arg (fun m : Measure (Fin (d l) → ℝ) => m Set.univ) (hf_wd l a ha)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hprob : translateMeasure (μ l) a Set.univ = 1 := by
      unfold translateMeasure
      rw [Measure.map_apply (measurable_add_const a) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    exact h1.trans hprob
  let g (w : ∀ l, Fin (d l) → ℝ) (u : ∀ l, Fin (d l) → ℝ) : ℝ≥0∞ := ∏ l, f l (w l) (u l)
  have hg_meas : ∀ w, Measurable (g w) := fun w =>
    Finset.measurable_prod _ fun l _ => (hf_meas l (w l)).comp (measurable_pi_apply l)
  have hg_wd : ∀ w ∈ Fintype.piFinset S, Lpi.withDensity (g w) = translateMeasure (Measure.pi μ) w := by
    intro w hw
    haveI : ∀ l, IsFiniteMeasure (translateMeasure (μ l) (w l)) := fun l => by
      unfold translateMeasure; infer_instance
    rw [translateMeasure_pi μ hμ w]
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.univ.pi s).indicator (g w) =
        fun u => ∏ l, (s l).indicator (f l (w l)) (u l) := by
      ext u
      by_cases hu : u ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hu]
        refine Finset.prod_congr rfl fun l _ => (Set.indicator_of_mem (hu l (Set.mem_univ l)) _).symm
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hu
        obtain ⟨l, hl⟩ := hu
        exact (Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl _)).symm
    rw [hind, lintegral_pi_prod_eq_prod L _ (fun l => (hf_meas l (w l)).indicator (hs l))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [lintegral_indicator (hs l), ← withDensity_apply _ (hs l),
      hf_wd l (w l) (Fintype.mem_piFinset.mp hw l)]
  have hg_int : ∀ w ∈ Fintype.piFinset S, (∫⁻ u, g w u ∂Lpi) = 1 := fun w hw => by
    have h1 := congr_arg (fun m : Measure _ => m Set.univ) (hg_wd w hw)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hprob : translateMeasure (Measure.pi μ) w Set.univ = 1 := by
      unfold translateMeasure
      rw [Measure.map_apply (measurable_add_const w) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    exact h1.trans hprob
  let hmax : (∀ l, Fin (d l) → ℝ) → ℝ≥0∞ := fun u => max (g x u) (max (g y u) (g z u))
  let hmin_xy : (∀ l, Fin (d l) → ℝ) → ℝ≥0∞ := fun u => min (g x u) (g y u)
  let hmin_xz : (∀ l, Fin (d l) → ℝ) → ℝ≥0∞ := fun u => min (g x u) (g z u)
  let ν : Measure (∀ l, Fin (d l) → ℝ) := Lpi.withDensity hmax
  have hmax_le : ∀ u, hmax u ≤ g x u + g y u + g z u := fun u => by
    dsimp [hmax]
    exact max_le (le_trans le_self_add le_self_add)
      (max_le (le_trans le_add_self le_self_add) le_add_self)
  have hxyz_int : (∫⁻ u, (g x u + g y u + g z u) ∂Lpi) = 3 := by
    have h1 : Measurable (fun u => g x u + g y u) := (hg_meas x).add (hg_meas y)
    rw [lintegral_add_left h1 (g z), lintegral_add_left (hg_meas x) (g y),
      hg_int x hx, hg_int y hy, hg_int z hz]
    norm_num
  have hν_fin : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ u, hmax u ∂Lpi ≤ ∫⁻ u, (g x u + g y u + g z u) ∂Lpi := lintegral_mono hmax_le
      _ = 3 := hxyz_int
      _ < ⊤ := by norm_num⟩
  have hmaj : ∀ w ∈ ({x, y, z} : Finset _), translateMeasure (Measure.pi μ) w ≤ ν := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hwx | hwy | hwz
    · rw [hwx, ← hg_wd x hx]; exact withDensity_mono (Filter.Eventually.of_forall fun u => le_max_left _ _)
    · rw [hwy, ← hg_wd y hy]
      exact withDensity_mono (Filter.Eventually.of_forall fun u => le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hwz, ← hg_wd z hz]
      exact withDensity_mono (Filter.Eventually.of_forall fun u => le_trans (le_max_right _ _) (le_max_right _ _))
  have henv_le : translateEnvelope (Measure.pi μ) (({x, y, z} : Finset _) : Set _) ≤
      (∫⁻ u, hmax u ∂Lpi).toReal := by
    have h1 := envelope_le_majorant (Measure.pi μ) {x, y, z} ν hmaj
    dsimp [ν] at h1
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hmin_mul : ∀ a b c : ℝ≥0∞, min (a * c) (b * c) = min a b * c := fun a b c => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_left h c)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_left h c)]
  -- Compute `∫⁻ min(g x, g y) ∂Lpi` and `∫⁻ min(g x, g z) ∂Lpi` via `lintegral_pi_prod_eq_prod`.
  have hmin_xy_eq : (∫⁻ u, hmin_xy u ∂Lpi) = ∫⁻ t, min (f i (x i) t) (f i (y i) t) ∂L i := by
    have hpt : ∀ u, hmin_xy u =
        ∏ l, if l = i then min (f i (x i) (u i)) (f i (y i) (u i)) else f l (x l) (u l) := by
      intro u
      dsimp [hmin_xy, g]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (x l) (u l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun l => f l (y l) (u l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ l ∈ Finset.univ.erase i, f l (y l) (u l) =
          ∏ l ∈ Finset.univ.erase i, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => by rw [hyx l (Finset.ne_of_mem_erase hl)]
      have hrest2 : ∏ l ∈ Finset.univ.erase i,
          (if l = i then min (f i (x i) (u i)) (f i (y i) (u i)) else f l (x l) (u l)) =
          ∏ l ∈ Finset.univ.erase i, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
      rw [hrest, hrest2, if_pos rfl, hmin_mul]
    simp_rw [hpt]
    have hmeas_fac : ∀ l, Measurable (fun t : Fin (d l) → ℝ =>
        if h : l = i then min (f i (x i) (h ▸ t)) (f i (y i) (h ▸ t)) else f l (x l) t) := fun l => by
      by_cases h : l = i
      · subst h; simpa using (hf_meas l (x l)).min (hf_meas l (y l))
      · simpa [h] using hf_meas l (x l)
    have hprod_rewrite : (fun u : ∀ l, Fin (d l) → ℝ =>
        ∏ l, if l = i then min (f i (x i) (u i)) (f i (y i) (u i)) else f l (x l) (u l)) =
        fun u => ∏ l, if h : l = i then min (f i (x i) (h ▸ u l)) (f i (y i) (h ▸ u l)) else f l (x l) (u l) := by
      ext u; refine Finset.prod_congr rfl fun l _ => ?_
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    rw [hprod_rewrite, lintegral_pi_prod_eq_prod L _ hmeas_fac,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceDIte]
    have hones : ∏ l ∈ Finset.univ.erase i,
        ∫⁻ t, (if h : l = i then min (f i (x i) (h ▸ t)) (f i (y i) (h ▸ t)) else f l (x l) t) ∂L l = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hne : l ≠ i := Finset.ne_of_mem_erase hl
      simp only [hne, ↓reduceDIte]
      exact hf_int l (x l) (Fintype.mem_piFinset.mp hx l)
    rw [hones, mul_one]
  have hmin_xz_eq : (∫⁻ u, hmin_xz u ∂Lpi) = ∫⁻ t, min (f j (x j) t) (f j (z j) t) ∂L j := by
    have hpt : ∀ u, hmin_xz u =
        ∏ l, if l = j then min (f j (x j) (u j)) (f j (z j) (u j)) else f l (x l) (u l) := by
      intro u
      dsimp [hmin_xz, g]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (x l) (u l)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun l => f l (z l) (u l)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ l ∈ Finset.univ.erase j, f l (z l) (u l) =
          ∏ l ∈ Finset.univ.erase j, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => by rw [hzx l (Finset.ne_of_mem_erase hl)]
      have hrest2 : ∏ l ∈ Finset.univ.erase j,
          (if l = j then min (f j (x j) (u j)) (f j (z j) (u j)) else f l (x l) (u l)) =
          ∏ l ∈ Finset.univ.erase j, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
      rw [hrest, hrest2, if_pos rfl, hmin_mul]
    simp_rw [hpt]
    have hmeas_fac : ∀ l, Measurable (fun t : Fin (d l) → ℝ =>
        if h : l = j then min (f j (x j) (h ▸ t)) (f j (z j) (h ▸ t)) else f l (x l) t) := fun l => by
      by_cases h : l = j
      · subst h; simpa using (hf_meas l (x l)).min (hf_meas l (z l))
      · simpa [h] using hf_meas l (x l)
    have hprod_rewrite : (fun u : ∀ l, Fin (d l) → ℝ =>
        ∏ l, if l = j then min (f j (x j) (u j)) (f j (z j) (u j)) else f l (x l) (u l)) =
        fun u => ∏ l, if h : l = j then min (f j (x j) (h ▸ u l)) (f j (z j) (h ▸ u l)) else f l (x l) (u l) := by
      ext u; refine Finset.prod_congr rfl fun l _ => ?_
      by_cases h : l = j
      · subst h; simp
      · simp [h]
    rw [hprod_rewrite, lintegral_pi_prod_eq_prod L _ hmeas_fac,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceDIte]
    have hones : ∏ l ∈ Finset.univ.erase j,
        ∫⁻ t, (if h : l = j then min (f j (x j) (h ▸ t)) (f j (z j) (h ▸ t)) else f l (x l) t) ∂L l = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hne : l ≠ j := Finset.ne_of_mem_erase hl
      simp only [hne, ↓reduceDIte]
      exact hf_int l (x l) (Fintype.mem_piFinset.mp hx l)
    rw [hones, mul_one]
  -- Show strict inequality `∫⁻ (hmax + hmin_xy + hmin_xz) < ∫⁻ (g x + g y + g z) = 3` via the positive-measure witness set `E₀`.
  have hfin_x : ∀ᵐ u ∂Lpi, g x u ≠ ⊤ := ae_lt_top (hg_meas x) (by rw [hg_int x hx]; norm_num) |>.mono fun _ h => h.ne
  have hfin_y : ∀ᵐ u ∂Lpi, g y u ≠ ⊤ := ae_lt_top (hg_meas y) (by rw [hg_int y hy]; norm_num) |>.mono fun _ h => h.ne
  have hfin_z : ∀ᵐ u ∂Lpi, g z u ≠ ⊤ := ae_lt_top (hg_meas z) (by rw [hg_int z hz]; norm_num) |>.mono fun _ h => h.ne
  let exc (u : ∀ l, Fin (d l) → ℝ) : ℝ≥0∞ :=
    (g x u + g y u + g z u) - (hmax u + hmin_xy u + hmin_xz u)
  have hle_ae : ∀ᵐ u ∂Lpi, hmax u + hmin_xy u + hmin_xz u ≤ g x u + g y u + g z u := by
    filter_upwards [hfin_x, hfin_y, hfin_z] with u hfx hfy hfz
    have h1 := three_corner_excess_nonneg (g x u).toReal (g y u).toReal (g z u).toReal
    have hmax_ne : hmax u ≠ ⊤ := by
      dsimp [hmax]; exact max_ne_top hfx (max_ne_top hfy hfz)
    have hmin1_ne : hmin_xy u ≠ ⊤ := ne_top_of_le_ne_top hfx (min_le_left _ _)
    have hmin2_ne : hmin_xz u ≠ ⊤ := ne_top_of_le_ne_top hfx (min_le_left _ _)
    have hlhs_ne : hmax u + hmin_xy u + hmin_xz u ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hmax_ne, hmin1_ne⟩, hmin2_ne⟩
    have hrhs_ne : g x u + g y u + g z u ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfx, hfy⟩, hfz⟩
    rw [← ENNReal.toReal_le_toReal hlhs_ne hrhs_ne,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmax_ne, hmin1_ne⟩) hmin2_ne,
      ENNReal.toReal_add hmax_ne hmin1_ne,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfx, hfy⟩) hfz,
      ENNReal.toReal_add hfx hfy]
    have hmaxR : (hmax u).toReal = max (g x u).toReal (max (g y u).toReal (g z u).toReal) := by
      dsimp [hmax]
      rw [ENNReal.toReal_max hfx (max_ne_top hfy hfz), ENNReal.toReal_max hfy hfz]
    have hmin1R : (hmin_xy u).toReal = min (g x u).toReal (g y u).toReal := ENNReal.toReal_min hfx hfy
    have hmin2R : (hmin_xz u).toReal = min (g x u).toReal (g z u).toReal := ENNReal.toReal_min hfx hfz
    rw [hmaxR, hmin1R, hmin2R]
    linarith
  have heq_ae : ∀ᵐ u ∂Lpi, hmax u + hmin_xy u + hmin_xz u + exc u = g x u + g y u + g z u := by
    filter_upwards [hle_ae] with u hu
    exact add_tsub_cancel_of_le hu
  -- Witness positive-measure set `E₀` on which `exc u > 0` a.e.
  let E₀ : Set (∀ l, Fin (d l) → ℝ) :=
    Set.univ.pi (fun l => if h1 : l = i then h1.symm ▸ A else if h2 : l = j then h2.symm ▸ B else {t | 0 < f l (x l) t})
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun l => by
    by_cases h1 : l = i
    · subst h1; simpa using hA
    · by_cases h2 : l = j
      · subst h2; simpa [h1] using hB
      · simpa [h1, h2] using measurableSet_lt measurable_const (hf_meas l (x l))
  have hE₀_pos : 0 < Lpi E₀ := by
    dsimp [Lpi, E₀]
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun l _ => ne_of_gt ?_)
    by_cases h1 : l = i
    · subst h1; simpa using hAp
    · by_cases h2 : l = j
      · subst h2; simpa [h1] using hBp
      · simp only [h1, h2, ↓reduceDIte]
        apply pos_iff_ne_zero.mpr
        intro hz0
        have hzero : f l (x l) =ᵐ[L l] (fun _ => (0 : ℝ≥0∞)) := by
          rw [Filter.EventuallyEq, ae_iff]
          have : {t | ¬ f l (x l) t = 0} = {t | 0 < f l (x l) t} := by
            ext t; simp [pos_iff_ne_zero]
          rw [this]; exact hz0
        have h1 := hf_int l (x l) (Fintype.mem_piFinset.mp hx l)
        rw [lintegral_congr_ae hzero, lintegral_zero] at h1
        exact zero_ne_one h1
  have hexc_pos_ae : ∀ᵐ u ∂Lpi.restrict E₀, 0 < exc u := by
    filter_upwards [ae_restrict_mem hE₀_meas, ae_restrict_of_ae hfin_x,
      ae_restrict_of_ae hfin_y, ae_restrict_of_ae hfin_z] with u hu hfx hfy hfz
    have hui : u i ∈ A := by have := hu i (Set.mem_univ i); simpa using this
    have huj : u j ∈ B := by have := hu j (Set.mem_univ j); simpa [hij.symm] using this
    have huother : ∀ l, l ≠ i → l ≠ j → 0 < f l (x l) (u l) := fun l h1 h2 => by
      have := hu l (Set.mem_univ l); simpa [h1, h2] using this
    have hprod_ne0_i : (∏ l ∈ Finset.univ.erase i, f l (x l) (u l)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ne_of_gt ?_
      have h1 : l ≠ i := Finset.ne_of_mem_erase hl
      by_cases h2 : l = j
      · subst h2; exact (hBj (u l) huj).1
      · exact huother l h1 h2
    have hprod_neTop_i : (∏ l ∈ Finset.univ.erase i, f l (x l) (u l)) ≠ ⊤ := by
      intro htop
      have hgx_top : g x u = ⊤ := by
        dsimp [g]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), htop,
          ENNReal.mul_top (hAi (u i) hui).1.ne']
      exact hfx hgx_top
    have hprod_ne0_j : (∏ l ∈ Finset.univ.erase j, f l (x l) (u l)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ne_of_gt ?_
      have h2 : l ≠ j := Finset.ne_of_mem_erase hl
      by_cases h1 : l = i
      · subst h1; exact (hAi (u l) hui).1
      · exact huother l h1 h2
    have hprod_neTop_j : (∏ l ∈ Finset.univ.erase j, f l (x l) (u l)) ≠ ⊤ := by
      intro htop
      have hgx_top : g x u = ⊤ := by
        dsimp [g]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), htop,
          ENNReal.mul_top (hBj (u j) huj).1.ne']
      exact hfx hgx_top
    have hxy_lt : g x u < g y u := by
      dsimp [g]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (x l) (u l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun l => f l (y l) (u l)) (Finset.mem_univ i)]
      have hrest : ∏ l ∈ Finset.univ.erase i, f l (y l) (u l) =
          ∏ l ∈ Finset.univ.erase i, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => by rw [hyx l (Finset.ne_of_mem_erase hl)]
      rw [hrest, mul_comm (f i (x i) (u i)), mul_comm (f i (y i) (u i))]
      exact ENNReal.mul_lt_mul_right hprod_ne0_i hprod_neTop_i (hAi (u i) hui).2
    have hxz_lt : g x u < g z u := by
      dsimp [g]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (x l) (u l)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun l => f l (z l) (u l)) (Finset.mem_univ j)]
      have hrest : ∏ l ∈ Finset.univ.erase j, f l (z l) (u l) =
          ∏ l ∈ Finset.univ.erase j, f l (x l) (u l) :=
        Finset.prod_congr rfl fun l hl => by rw [hzx l (Finset.ne_of_mem_erase hl)]
      rw [hrest, mul_comm (f j (x j) (u j)), mul_comm (f j (z j) (u j))]
      exact ENNReal.mul_lt_mul_right hprod_ne0_j hprod_neTop_j (hBj (u j) huj).2
    have hxyR : (g x u).toReal < (g y u).toReal := (ENNReal.toReal_lt_toReal hfx hfy).mpr hxy_lt
    have hxzR : (g x u).toReal < (g z u).toReal := (ENNReal.toReal_lt_toReal hfx hfz).mpr hxz_lt
    have hposR := three_corner_excess_pos hxyR hxzR
    have hmax_ne : hmax u ≠ ⊤ := max_ne_top hfx (max_ne_top hfy hfz)
    have hmin1_ne : hmin_xy u ≠ ⊤ := ne_top_of_le_ne_top hfx (min_le_left _ _)
    have hmin2_ne : hmin_xz u ≠ ⊤ := ne_top_of_le_ne_top hfx (min_le_left _ _)
    have hlhs_ne : hmax u + hmin_xy u + hmin_xz u ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hmax_ne, hmin1_ne⟩, hmin2_ne⟩
    have hrhs_ne : g x u + g y u + g z u ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfx, hfy⟩, hfz⟩
    have hlt_enn : hmax u + hmin_xy u + hmin_xz u < g x u + g y u + g z u := by
      rw [← ENNReal.toReal_lt_toReal hlhs_ne hrhs_ne,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmax_ne, hmin1_ne⟩) hmin2_ne,
        ENNReal.toReal_add hmax_ne hmin1_ne,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfx, hfy⟩) hfz,
        ENNReal.toReal_add hfx hfy,
        show (hmax u).toReal = max (g x u).toReal (max (g y u).toReal (g z u).toReal) by
          dsimp [hmax]; rw [ENNReal.toReal_max hfx (max_ne_top hfy hfz), ENNReal.toReal_max hfy hfz],
        ENNReal.toReal_min hfx hfy, ENNReal.toReal_min hfx hfz]
      linarith
    exact tsub_pos_of_lt hlt_enn
  have hexc_meas : Measurable exc :=
    (((hg_meas x).add (hg_meas y)).add (hg_meas z)).sub
      ((((hg_meas x).max ((hg_meas y).max (hg_meas z))).add ((hg_meas x).min (hg_meas y))).add
        ((hg_meas x).min (hg_meas z)))
  have hexc_int_pos : 0 < ∫⁻ u, exc u ∂Lpi := by
    have h1 : 0 < ∫⁻ u in E₀, exc u ∂Lpi := by
      rw [lintegral_pos_iff_support hexc_meas]
      have hsub : Lpi.restrict E₀ (Function.support exc) = Lpi.restrict E₀ Set.univ := by
        refine measure_congr ?_
        filter_upwards [hexc_pos_ae] with u hu
        simp [Function.mem_support, hu.ne']
      rw [hsub, Measure.restrict_apply_univ]
      exact hE₀_pos
    exact lt_of_lt_of_le h1 (setLIntegral_le_lintegral E₀ exc)
  have hsum_int : (∫⁻ u, hmax u ∂Lpi) + (∫⁻ u, hmin_xy u ∂Lpi) + (∫⁻ u, hmin_xz u ∂Lpi) +
      (∫⁻ u, exc u ∂Lpi) = 3 := by
    have hmeas_max : Measurable hmax := (hg_meas x).max ((hg_meas y).max (hg_meas z))
    have hmeas_min1 : Measurable hmin_xy := (hg_meas x).min (hg_meas y)
    have hmeas_min2 : Measurable hmin_xz := (hg_meas x).min (hg_meas z)
    have hmeas_12 : Measurable (fun u => hmax u + hmin_xy u) := hmeas_max.add hmeas_min1
    have hmeas_123 : Measurable (fun u => hmax u + hmin_xy u + hmin_xz u) := hmeas_12.add hmeas_min2
    calc (∫⁻ u, hmax u ∂Lpi) + (∫⁻ u, hmin_xy u ∂Lpi) + (∫⁻ u, hmin_xz u ∂Lpi) + (∫⁻ u, exc u ∂Lpi)
        = ∫⁻ u, (hmax u + hmin_xy u + hmin_xz u + exc u) ∂Lpi := by
          rw [← lintegral_add_left hmeas_max hmin_xy, ← lintegral_add_left hmeas_12 hmin_xz,
            ← lintegral_add_left hmeas_123 exc]
      _ = ∫⁻ u, (g x u + g y u + g z u) ∂Lpi := lintegral_congr_ae heq_ae
      _ = 3 := hxyz_int
  have hfin_max : (∫⁻ u, hmax u ∂Lpi) ≠ ⊤ := by
    have := hν_fin.measure_univ_lt_top
    dsimp [ν] at this
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this.ne
  have hfin_min1 : (∫⁻ u, hmin_xy u ∂Lpi) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hg_int x hx]; norm_num) (lintegral_mono fun u => min_le_left _ _)
  have hfin_min2 : (∫⁻ u, hmin_xz u ∂Lpi) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hg_int x hx]; norm_num) (lintegral_mono fun u => min_le_left _ _)
  have hfin_exc : (∫⁻ u, exc u ∂Lpi) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum_int
    exact ENNReal.top_ne_ofNat hsum_int
  have hsum_R : (∫⁻ u, hmax u ∂Lpi).toReal + (∫⁻ u, hmin_xy u ∂Lpi).toReal +
      (∫⁻ u, hmin_xz u ∂Lpi).toReal + (∫⁻ u, exc u ∂Lpi).toReal = 3 := by
    have h1 := congr_arg ENNReal.toReal hsum_int
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin_max, hfin_min1⟩, hfin_min2⟩) hfin_exc,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_max, hfin_min1⟩) hfin_min2,
      ENNReal.toReal_add hfin_max hfin_min1] at h1
    simpa using h1
  have hexc_R_pos : 0 < (∫⁻ u, exc u ∂Lpi).toReal := ENNReal.toReal_pos hexc_int_pos.ne' hfin_exc
  have hcm_i : (∫⁻ u, hmin_xy u ∂Lpi).toReal = commonMass (μ i) (S i) (x i) (y i) := by
    rw [hmin_xy_eq]; rfl
  have hcm_j : (∫⁻ u, hmin_xz u ∂Lpi).toReal = commonMass (μ j) (S j) (x j) (z j) := by
    rw [hmin_xz_eq]; rfl
  rw [hcm_i, hcm_j] at hsum_R
  linarith

private theorem update_mem_product
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    {x : ∀ i, Fin (d i) → ℝ}
    (hx : x ∈ Fintype.piFinset S) (i : ι)
    {a : Fin (d i) → ℝ} (ha : a ∈ S i) :
    Function.update x i a ∈ Fintype.piFinset S := by
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa using ha
  · simpa [hj] using Fintype.mem_piFinset.mp hx j

private theorem no_two_bad_factors
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hSne : ∀ i, (S i).Nonempty)
    {μ : ∀ i, Measure (Fin (d i) → ℝ)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    {J : Finset (∀ i, Finset (Sym2 (Fin (d i) → ℝ)))}
    {P : (∀ i, Finset (Sym2 (Fin (d i) → ℝ))) → ℝ}
    (hn : ∀ M ∈ J, 0 ≤ P M) (h1 : ∑ M ∈ J, P M = 1)
    (hedge : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b →
      (∑ M ∈ J, if s(a, b) ∈ M i then P M else 0) = commonMass (μ i) (S i) a b)
    (hbound : ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (∑ M ∈ J, P M * (tupleClassCount S M Y : ℝ)) ≤
        translateEnvelope (Measure.pi μ) (Y : Set _))
    (i j : ι) (hij : i ≠ j)
    (hi : ¬ HasEqualPosTranslateDensities (μ i) (S i))
    (hj : ¬ HasEqualPosTranslateDensities (μ j) (S j)) : False := by
  obtain ⟨a, ha, a', ha', haa, A, hA, hAp, hAi⟩ :=
    unequal_density_set (μ i) (S i) hi
  obtain ⟨b, hb, b', hb', hbb, B, hB, hBp, hBj⟩ :=
    unequal_density_set (μ j) (S j) hj
  choose c hc using hSne
  have hc' : c ∈ Fintype.piFinset S := Fintype.mem_piFinset.mpr hc
  let x := Function.update (Function.update c i a) j b
  let y := Function.update x i a'
  let z := Function.update x j b'
  have hx : x ∈ Fintype.piFinset S :=
    update_mem_product (update_mem_product hc' i ha) j hb
  have hy : y ∈ Fintype.piFinset S := update_mem_product hx i ha'
  have hz : z ∈ Fintype.piFinset S := update_mem_product hx j hb'
  have hxi : x i = a := by simp [x, hij]
  have hxj : x j = b := by simp [x]
  have hyi : y i = a' := by simp [y]
  have hzj : z j = b' := by simp [z]
  have hyx : ∀ l, l ≠ i → y l = x l := by
    intro l hl
    simp [y, hl]
  have hzx : ∀ l, l ≠ j → z l = x l := by
    intro l hl
    simp [z, hl]
  have hne₁ : x i ≠ y i := by simpa [hxi, hyi] using haa
  have hne₂ : x j ≠ z j := by simpa [hxj, hzj] using hbb
  let Y : Finset (∀ i, Fin (d i) → ℝ) := {x, y, z}
  have hY : Y ⊆ Fintype.piFinset S := by
    intro t ht
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hl := three_corner_expectation_lower S J P hn h1 i j
    hx hy hz hne₁ hne₂ (hzx i hij) (hyx j hij.symm)
  have hedge_i : (∑ M ∈ J, if s(x i, y i) ∈ M i then P M else 0) = commonMass (μ i) (S i) (x i) (y i) := by
    convert hedge i _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i) hne₁
  have hedge_j : (∑ M ∈ J, if s(x j, z j) ∈ M j then P M else 0) = commonMass (μ j) (S j) (x j) (z j) := by
    convert hedge j _ (Fintype.mem_piFinset.mp hx j) _ (Fintype.mem_piFinset.mp hz j) hne₂
  have hl' : (3 : ℝ) - commonMass (μ i) (S i) (x i) (y i) - commonMass (μ j) (S j) (x j) (z j) ≤
      ∑ M ∈ J, P M * (tupleClassCount S M {x, y, z} : ℝ) := by
    rw [← hedge_i, ← hedge_j]
    convert hl
  have hu := three_corner_envelope_strict hμ i j hij hx hy hz hyx hzx
    A B hA hB hAp hBp
    (by simpa only [hxi, hyi] using hAi)
    (by simpa only [hxj, hzj] using hBj)
  exact (not_lt_of_ge (hl'.trans (hbound Y hY))) hu

private theorem tensor_necessity [Nonempty ι]
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hSne : ∀ i, (S i).Nonempty)
    {μ : ∀ i, Measure (Fin (d i) → ℝ)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    {J : Finset (∀ i, Finset (Sym2 (Fin (d i) → ℝ)))}
    {P : (∀ i, Finset (Sym2 (Fin (d i) → ℝ))) → ℝ}
    (hn : ∀ M ∈ J, 0 ≤ P M) (h1 : ∑ M ∈ J, P M = 1)
    (hedge : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b →
      (∑ M ∈ J, if s(a, b) ∈ M i then P M else 0) = commonMass (μ i) (S i) a b)
    (hbound : ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
      (∑ M ∈ J, P M * (tupleClassCount S M Y : ℝ)) ≤
        translateEnvelope (Measure.pi μ) (Y : Set _)) :
    ∃ i₀ : ι, ∀ i, i ≠ i₀ → HasEqualPosTranslateDensities (μ i) (S i) := by
  by_cases h : ∀ i, HasEqualPosTranslateDensities (μ i) (S i)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, fun i _ => h i⟩
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp h
    refine ⟨i₀, ?_⟩
    intro i hi
    by_contra hbad
    exact no_two_bad_factors hSne hμ hn h1 hedge hbound i i₀ hi hbad hi₀

end Necessity

theorem theorem_1_6_proof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)}
    (hSne : ∀ i, (S i).Nonempty)
    (hS : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (hNoT : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ)))
    (hCase : ∀ i, (S i).card ≤ 8 ∨ AtMostOneShortPair (K i) (S i : Set (Fin (d i) → ℝ)))
    {μ : ∀ i, Measure (Fin (d i) → ℝ)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hμint : ∀ i, μ i (interior (K i)) = 1) :
    let B : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
    ((∃ (J : Finset (∀ i, Finset (Sym2 (Fin (d i) → ℝ))))
        (P : (∀ i, Finset (Sym2 (Fin (d i) → ℝ))) → ℝ),
        (∀ M ∈ J, (∀ i, IsMatchingOn (S i) (M i)) ∧ 0 ≤ P M) ∧
        ∑ M ∈ J, P M = 1 ∧
        (∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b →
          (∑ M ∈ J, if s(a, b) ∈ M i then P M else 0) = commonMass (μ i) (S i) a b) ∧
        ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
          (∑ M ∈ J, P M * (tupleClassCount S M Y : ℝ)) ≤
            translateEnvelope (Measure.pi μ) (Y : Set _)) ↔
      (∃ i₀ : ι, ∀ i, i ≠ i₀ → HasEqualPosTranslateDensities (μ i) (S i))) ∧
    ((∃ i₀ : ι, ∀ i, i ≠ i₀ → HasEqualPosTranslateDensities (μ i) (S i)) →
      (∃ (Ms : ∀ i, Finset (Finset (Sym2 (Fin (d i) → ℝ))))
        (p : ∀ i, Finset (Sym2 (Fin (d i) → ℝ)) → ℝ),
        (∀ i, IsRandomMatching (S i) (Ms i) (p i)) ∧
        (∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b →
          matchingEdgeProb (Ms i) (p i) a b = commonMass (μ i) (S i) a b) ∧
        (∀ i, ∀ M ∈ Ms i, 0 < p i M →
          ∀ C ∈ matchingToPartition (S i) M, IsLitSet (K i) (C : Set (Fin (d i) → ℝ))) ∧
        ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
          (∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) * (tupleClassCount S M Y : ℝ)) ≤
            translateEnvelope (Measure.pi μ) (Y : Set _)) ∧
      (∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
        (minLights B (Y : Set _) : ℝ) ≤ translateEnvelope (Measure.pi μ) (Y : Set _))) := by
  choose Ms p hr hedge hlit hfactor using fun i =>
    Measures.theorem_1_4_proof (hd i) (hK i) (hS i) (hNoT i)
      (hμ i) (hμint i) (hCase i)
  have hind : (∃ i₀ : ι, ∀ i, i ≠ i₀ →
      HasEqualPosTranslateDensities (μ i) (S i)) →
      ∀ Y : Finset (∀ i, Fin (d i) → ℝ), Y ⊆ Fintype.piFinset S →
        (∑ M ∈ Fintype.piFinset Ms, (∏ i, p i (M i)) *
          (tupleClassCount S M Y : ℝ)) ≤
          translateEnvelope (Measure.pi μ) (Y : Set _) := by
    rintro ⟨k, hk⟩ Y hY
    exact independent_tensor_bound hμ k hk hr hfactor hY
  constructor
  · constructor
    · rintro ⟨J, P, hJ, h1, hm, hb⟩
      exact tensor_necessity hSne hμ (fun M hM => (hJ M hM).2) h1 hm hb
    · intro hEq
      refine ⟨Fintype.piFinset Ms, fun M => ∏ i, p i (M i), ?_, ?_, ?_, hind hEq⟩
      · intro M hM
        have hm := Fintype.mem_piFinset.mp hM
        exact ⟨fun i => ((hr i).1 _ (hm i)).1,
          Finset.prod_nonneg (fun i _ => ((hr i).1 _ (hm i)).2)⟩
      · exact product_sum_one Ms p (fun i => (hr i).2)
      · intro i a ha b hb hab
        dsimp only
        have hcoord := product_sum_coordinate Ms p (fun i => (hr i).2) i (fun M => s(a, b) ∈ M)
        have hhedge := hedge i a ha b hb hab
        unfold matchingEdgeProb at hhedge
        calc (∑ M ∈ Fintype.piFinset Ms, if s(a, b) ∈ M i then ∏ i, p i (M i) else 0)
            = ∑ b_1 ∈ Ms i, if s(a, b) ∈ b_1 then p i b_1 else 0 := by convert hcoord
          _ = commonMass (μ i) (S i) a b := by convert hhedge
  · intro hEq
    refine ⟨⟨Ms, p, hr, hedge, hlit, hind hEq⟩, ?_⟩
    intro Y hY
    exact (minLights_le_independent_expectation hK hS hr hlit hY).trans
      (hind hEq Y hY)

end PairOverlaps.Products
