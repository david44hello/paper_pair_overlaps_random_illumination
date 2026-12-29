-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
public import PairOverlaps.Basic
public import PairOverlaps.MeasurePass
public import PairOverlaps.Edmonds
public import PairOverlaps.ShortPair
public import PairOverlaps.Seven
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Section 6: Finite Sets and Arbitrary Measures (Lemma 6.1 and Theorem 1.4)

Proves Lemma 6.1 (`\label{L-pass}` for pair-minimum sums `w_μ`) and Theorem 1.4
(`\label{L-matching}`): exact random matching with edge probabilities `w_μ(x, y)` for arbitrary
Borel probability measures `μ(int K) = 1` when `#S ≤ 8` or `S` has at most one short pair.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Measures

section FiniteSums

variable {E : Type*}

private noncomputable def total (S : Finset E) (f : E → E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S.erase x, f x y

private theorem total_add (S : Finset E) (f g : E → E → ℝ) :
    total S (fun x y => f x y + g x y) = total S f + total S g := by
  simp only [total, Finset.sum_add_distrib, mul_add]

private theorem total_mul (S : Finset E) (f : E → E → ℝ) (c : ℝ) :
    total S (fun x y => f x y * c) = total S f * c := by
  simp only [total, ← Finset.sum_mul, mul_assoc]

private theorem total_congr {S : Finset E} {f g : E → E → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S.erase x, f x y = g x y) :
    total S f = total S g := by
  unfold total
  congr 1
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (h x hx)

private theorem total_mono {S : Finset E} {f g : E → E → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S.erase x, f x y ≤ g x y) :
    total S f ≤ total S g := by
  unfold total
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (h x hx)) (by norm_num)

private theorem total_sum {ι : Type*} (S : Finset E) (I : Finset ι)
    (f : ι → E → E → ℝ) :
    total S (fun x y => ∑ i ∈ I, f i x y) = ∑ i ∈ I, total S (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [total]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [total_add, ih]

private theorem total_row (S : Finset E) {a : E} (ha : a ∈ S)
    (f : E → E → ℝ) :
    total S (fun x y => (if x = a then (2 : ℝ) else 0) * f x y) =
      ∑ y ∈ S.erase a, f a y := by
  unfold total
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp only [if_true, ← Finset.mul_sum]
    ring
  · intro b _ hba
    simp [hba]

end FiniteSums

section WeightedFinite

variable {E : Type*} [AddCommGroup E]

private noncomputable def links (G : Finset E) (x y : E) : Finset E :=
  G.filter fun g => g + x - y ∈ G

private theorem mem_links {G : Finset E} {x y g : E} :
    g ∈ links G x y ↔ g ∈ G ∧ g + x - y ∈ G :=
  Finset.mem_filter

private theorem links_mono {G H : Finset E} (h : G ⊆ H) (x y : E) :
    links G x y ⊆ links H x y := by
  intro g hg
  obtain ⟨h₁, h₂⟩ := mem_links.mp hg
  exact mem_links.mpr ⟨h h₁, h h₂⟩

private theorem overlap_shift_card (G : Finset E) (u x y : E) :
    (((G.image (u + ·)).image (· + x)) ∩
      ((G.image (u + ·)).image (· + y))).card = (links G x y).card := by
  have he :
      ((G.image (u + ·)).image (· + x)) ∩
        ((G.image (u + ·)).image (· + y)) =
      (links G x y).image (fun g => u + g + x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      have hkg : g + x - y = k := by
        have h : k + y = g + x := by
          apply add_left_cancel (a := u)
          simpa only [add_assoc] using hb'
        rw [← h, add_sub_cancel_right]
      exact Finset.mem_image.mpr
        ⟨g, mem_links.mpr ⟨hg, hkg.symm ▸ hk⟩, rfl⟩
    · intro hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hg₁, hg₂⟩ := mem_links.mp hg
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr
          ⟨u + g, Finset.mem_image.mpr ⟨g, hg₁, rfl⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨u + (g + x - y), Finset.mem_image.mpr ⟨_, hg₂, rfl⟩, by abel⟩
  rw [he, Finset.card_image_of_injective]
  intro a b hab
  exact add_left_cancel (add_right_cancel hab)

private theorem overlap_card (G : Finset E) (x y : E) :
    ((G.image (· + x)) ∩ (G.image (· + y))).card = (links G x y).card := by
  simpa using overlap_shift_card G 0 x y

private theorem weighted_pairs {S : Finset E} {C : Set E}
    (α : E → E → ℝ) (A : ℝ)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ C →
      total S (fun x y => α x y *
        (((F.image (· + x)) ∩ (F.image (· + y))).card : ℝ)) ≤
          A * (F.card : ℝ))
    (u : E) (G : Finset E) :
    ∀ w : E → ℝ, (∀ g ∈ G, 0 ≤ w g) →
      (∀ g ∈ G, 0 < w g → u + g ∈ C) →
      total S (fun x y => α x y *
        (∑ g ∈ links G x y, min (w g) (w (g + x - y)))) ≤
        A * ∑ g ∈ G, w g := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    intro w hw hsupp
    by_cases hG : G.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image G w hG
      let H := G.erase a
      let v : E → ℝ := fun g => w g - w a
      have hHG : H ⊆ G := Finset.erase_subset _ _
      have hwa : 0 ≤ w a := hw a ha
      have hv : ∀ g ∈ G, 0 ≤ v g := fun g hg => sub_nonneg.mpr (hmin g hg)
      have hrec := ih H (Finset.erase_ssubset ha) v
        (fun g hg => hv g (hHG hg))
        (fun g hg hpos => hsupp g (hHG hg) (by
          dsimp [v] at hpos
          linarith))
      have he_v : ∑ g ∈ H, v g = ∑ g ∈ G, v g := by
        apply Finset.sum_subset hHG
        intro g hg hng
        have hga : g = a := by
          by_contra h
          exact hng (Finset.mem_erase.mpr ⟨h, hg⟩)
        simp [hga, v]
      have he_links (x y : E) :
          (∑ g ∈ links H x y, min (v g) (v (g + x - y))) =
            ∑ g ∈ links G x y, min (v g) (v (g + x - y)) := by
        apply Finset.sum_subset (links_mono hHG x y)
        intro g hg hng
        obtain ⟨hg₁, hg₂⟩ := mem_links.mp hg
        by_cases hga : g = a
        · subst g
          have h0 : v a = 0 := by simp [v]
          rw [h0, min_eq_left (hv _ hg₂)]
        · have he : g + x - y = a := by
            by_contra h
            exact hng (mem_links.mpr
              ⟨Finset.mem_erase.mpr ⟨hga, hg₁⟩, Finset.mem_erase.mpr ⟨h, hg₂⟩⟩)
          rw [he, show v a = 0 by simp [v], min_eq_right (hv _ hg₁)]
      have hrec' :
          total S (fun x y => α x y *
            (∑ g ∈ links G x y, min (v g) (v (g + x - y)))) ≤
            A * ∑ g ∈ G, v g := by
        simpa only [he_v, he_links] using hrec
      have hbase :
          total S (fun x y => α x y * ((links G x y).card : ℝ)) * w a ≤
            A * (G.card : ℝ) * w a := by
        by_cases hz : w a = 0
        · simp [hz]
        · have hp : 0 < w a := lt_of_le_of_ne hwa (Ne.symm hz)
          have hsub : ((G.image (u + ·)) : Set E) ⊆ C := by
            intro z hz'
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz'
            exact hsupp g hg (hp.trans_le (hmin g hg))
          have h := hfin (G.image (u + ·)) hsub
          have hcard : (G.image (u + ·)).card = G.card :=
            Finset.card_image_of_injective _ (fun _ _ he => add_left_cancel he)
          simp only [overlap_shift_card, hcard] at h
          exact mul_le_mul_of_nonneg_right h hwa
      have hw_sum :
          (∑ g ∈ G, w g) = (∑ g ∈ G, v g) + (G.card : ℝ) * w a := by
        calc
          _ = ∑ g ∈ G, (v g + w a) := by
            apply Finset.sum_congr rfl
            intro g _
            simp [v]
          _ = _ := by simp [Finset.sum_add_distrib]
      have hpair (x y : E) :
          α x y * (∑ g ∈ links G x y, min (w g) (w (g + x - y))) =
            α x y * (∑ g ∈ links G x y, min (v g) (v (g + x - y))) +
              (α x y * ((links G x y).card : ℝ)) * w a := by
        have hh (g k : E) : min (w g) (w k) = min (v g) (v k) + w a := by
          rcases le_total (w g) (w k) with h | h
          · rw [min_eq_left h, min_eq_left (show v g ≤ v k from sub_le_sub_right h _)]
            simp [v]
          · rw [min_eq_right h, min_eq_right (show v k ≤ v g from sub_le_sub_right h _)]
            simp [v]
        simp only [hh, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      simp only [hpair]
      rw [total_add, total_mul, hw_sum, mul_add, ← mul_assoc]
      exact add_le_add hrec' hbase
    · have he := Finset.not_nonempty_iff_eq_empty.mp hG
      subst G
      simp [total, links]

end WeightedFinite

section Folner

variable {E : Type*} [AddCommGroup E]

private theorem polynomial_boxes (D : Finset E) :
    ∃ B : ℕ → Finset E,
      (∀ n, (B n).Nonempty) ∧
      (∀ n, B n ⊆ B (n + 1)) ∧
      (∀ n, ∀ g ∈ B n, ∀ d ∈ D, g + d ∈ B (n + 1)) ∧
      (∀ n, ((B n).card : ℝ) ≤ ((n : ℝ) + 1) ^ D.card) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => {0}, ?_, ?_, ?_, ?_⟩
    · intro n
      simp
    · intro n
      exact Finset.Subset.refl _
    · intro n g hg d hd
      simp at hd
    · intro n
      simp
  | @insert d D hd ih =>
    obtain ⟨B, hne, hmono, hstep, hcard⟩ := ih
    let B' : ℕ → Finset E := fun n =>
      ((Finset.range (n + 1)) ×ˢ B n).image (fun p => p.1 • d + p.2)
    refine ⟨B', ?_, ?_, ?_, ?_⟩
    · intro n
      obtain ⟨g, hg⟩ := hne n
      exact ⟨_, Finset.mem_image.mpr
        ⟨(0, g), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hg⟩, rfl⟩⟩
    · intro n g hg
      obtain ⟨⟨k, b⟩, hkb, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hk, hb⟩ := Finset.mem_product.mp hkb
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      exact Finset.mem_image.mpr
        ⟨(k, b), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), hmono n hb⟩, rfl⟩
    · intro n g hg e he
      obtain ⟨⟨k, b⟩, hkb, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hk, hb⟩ := Finset.mem_product.mp hkb
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      rcases Finset.mem_insert.mp he with rfl | he
      · refine Finset.mem_image.mpr ⟨(k + 1, b), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), hmono n hb⟩, ?_⟩
        simp only [add_smul, one_smul]
        abel
      · refine Finset.mem_image.mpr ⟨(k, b + e), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), hstep n b hb e he⟩, ?_⟩
        simp [add_assoc]
    · intro n
      have hle : (B' n).card ≤ ((Finset.range (n + 1)) ×ˢ B n).card :=
        Finset.card_image_le
      rw [Finset.card_product, Finset.card_range] at hle
      have hle' : ((B' n).card : ℝ) ≤ ((n : ℝ) + 1) * ((B n).card : ℝ) := by
        exact_mod_cast hle
      rw [Finset.card_insert_of_notMem hd, pow_succ]
      exact hle'.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hcard n) (by positivity))

private theorem exp_beats_polynomial (c : ℝ) (hc : 1 < c) (d : ℕ) (A : ℝ) :
    ∃ n : ℕ, A * ((n : ℝ) + 1) ^ d < c ^ n := by
  have hc0 : 0 < c := by linarith
  induction d generalizing A with
  | zero =>
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A hc
    exact ⟨n, by simpa using hn⟩
  | succ d ih =>
    have hc1 : 0 < c - 1 := by linarith
    obtain ⟨n, hn⟩ := ih (A * 2 ^ (d + 1) / (c - 1))
    have hlin (k : ℕ) : 1 + (k : ℝ) * (c - 1) ≤ c ^ k := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, Nat.cast_succ]
        have hnon : 0 ≤ (k : ℝ) * (c - 1) * (c - 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right ihk hc0.le]
    have hl : ((n : ℝ) + 1) * (c - 1) ≤ c ^ (n + 1) := by
      have h := hlin (n + 1)
      rw [Nat.cast_succ] at h
      linarith
    have h₁ := mul_lt_mul_of_pos_right hn (show 0 < ((n : ℝ) + 1) * (c - 1) by
      positivity)
    have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ c ^ n by positivity)
    refine ⟨n + (n + 1), ?_⟩
    rw [pow_add c n (n + 1)]
    refine lt_of_eq_of_lt ?_ (h₁.trans_le h₂)
    rw [Nat.cast_add, Nat.cast_succ]
    rw [show (n : ℝ) + ((n : ℝ) + 1) + 1 = 2 * ((n : ℝ) + 1) by ring,
      mul_pow, pow_succ ((n : ℝ) + 1)]
    field_simp [hc1.ne']
    <;> ring

private theorem folner_links (S : Finset E) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset E, G.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S,
        (G.card : ℝ) - ((links G x y).card : ℝ) ≤ ε * (G.card : ℝ) := by
  let D := (S ×ˢ S).image (fun p => p.1 - p.2)
  obtain ⟨B, hne, hmono, hstep, hcard⟩ := polynomial_boxes D
  have hex : ∃ n : ℕ, ((B (n + 1)).card : ℝ) ≤ (1 + ε) * ((B n).card : ℝ) := by
    by_contra! h
    have hlow (n : ℕ) : (1 + ε) ^ n ≤ ((B n).card : ℝ) := by
      induction n with
      | zero =>
        rw [pow_zero]
        exact_mod_cast Finset.card_pos.mpr (hne 0)
      | succ n ihn =>
        rw [pow_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_left ihn (by positivity)).trans (h n).le
    obtain ⟨n, hn⟩ := exp_beats_polynomial (1 + ε) (by linarith) D.card 1
    rw [one_mul] at hn
    exact (not_lt_of_ge ((hlow n).trans (hcard n))) hn
  obtain ⟨n, hn⟩ := hex
  let G := B n
  let H := B (n + 1)
  refine ⟨G, hne n, ?_⟩
  intro x hx y hy
  have hxy : x - y ∈ D :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  let f : E → E := fun g => g + x - y
  have hfi : Function.Injective f := by
    intro a b hab
    exact add_right_cancel (sub_left_inj.mp hab)
  have hsub : G.image f ∪ G ⊆ H := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      simpa only [f, add_sub_assoc] using hstep n g hg (x - y) hxy
    · exact hmono n hz
  have hinter : G.image f ∩ G = (links G x y).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz₁
      exact Finset.mem_image.mpr ⟨g, mem_links.mpr ⟨hg, hz₂⟩, rfl⟩
    · intro hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hg₁, hg₂⟩ := mem_links.mp hg
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨g, hg₁, rfl⟩, hg₂⟩
  have he := Finset.card_union_add_card_inter (G.image f) G
  rw [hinter, Finset.card_image_of_injective _ hfi,
    Finset.card_image_of_injective _ hfi] at he
  have hnat : G.card + G.card ≤ H.card + (links G x y).card := by
    rw [← he]
    exact Nat.add_le_add_right (Finset.card_le_card hsub) _
  have hr : (G.card : ℝ) + G.card ≤ (H.card : ℝ) + (links G x y).card := by
    exact_mod_cast hnat
  change (H.card : ℝ) ≤ (1 + ε) * (G.card : ℝ) at hn
  linarith

end Folner

section Integrals

variable {X : Type*} [MeasurableSpace X]

private def HasInt (ρ : Measure X) (f : X → ℝ) (r : ℝ) : Prop :=
  Integrable f ρ ∧ (∫ u, f u ∂ρ) = r

private theorem HasInt.add {ρ : Measure X} {f g : X → ℝ} {r s : ℝ}
    (hf : HasInt ρ f r) (hg : HasInt ρ g s) :
    HasInt ρ (fun u => f u + g u) (r + s) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1, hf.2, hg.2]

private theorem HasInt.sub {ρ : Measure X} {f g : X → ℝ} {r s : ℝ}
    (hf : HasInt ρ f r) (hg : HasInt ρ g s) :
    HasInt ρ (fun u => f u - g u) (r - s) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2]

private theorem HasInt.mul {ρ : Measure X} {f : X → ℝ} {r : ℝ}
    (hf : HasInt ρ f r) (c : ℝ) :
    HasInt ρ (fun u => c * f u) (c * r) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul, hf.2]

private theorem HasInt.sum {ι : Type*} {ρ : Measure X}
    (I : Finset ι) {f : ι → X → ℝ} {r : ι → ℝ}
    (h : ∀ i ∈ I, HasInt ρ (f i) (r i)) :
    HasInt ρ (fun u => ∑ i ∈ I, f i u) (∑ i ∈ I, r i) := by
  induction I using Finset.induction_on with
  | empty => simp [HasInt]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem HasInt.total {E : Type*} {ρ : Measure X}
    (S : Finset E) {f : E → E → X → ℝ} {r : E → E → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S.erase x, HasInt ρ (f x y) (r x y)) :
    HasInt ρ (fun u => Measures.total S (fun x y => f x y u))
      (Measures.total S r) := by
  unfold Measures.total
  exact (HasInt.sum S (fun x hx => HasInt.sum (S.erase x) (h x hx))).mul (1 / 2)

private theorem HasInt.le {ρ : Measure X} {f g : X → ℝ} {r s : ℝ}
    (hf : HasInt ρ f r) (hg : HasInt ρ g s) (h : ∀ᵐ u ∂ρ, f u ≤ g u) :
    r ≤ s := by
  rw [← hf.2, ← hg.2]
  exact integral_mono_ae hf.1 hg.1 h

private theorem ae_finset {ι : Type*} {ρ : Measure X} (I : Finset ι)
    (P : ι → X → Prop) (h : ∀ i ∈ I, ∀ᵐ u ∂ρ, P i u) :
    ∀ᵐ u ∂ρ, ∀ i ∈ I, P i u := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    filter_upwards [h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))] with u hu huv
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hu
    · exact huv j hj

private theorem rn_set {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ν ≤ ρ) {D : Set X} (hD : MeasurableSet D) :
    (∫⁻ u in D, ν.rnDeriv ρ u ∂ρ) = ν D := by
  have he : ρ.withDensity (ν.rnDeriv ρ) = ν := by
    apply Measure.withDensity_rnDeriv_eq
    exact h.absolutelyContinuous
  rw [← withDensity_apply _ hD, he]

private theorem rn_univ {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : ν ≤ ρ) :
    (∫⁻ u, ν.rnDeriv ρ u ∂ρ) = ν Set.univ := by
  simpa using rn_set h MeasurableSet.univ

private noncomputable def overlap (ρ ν τ : Measure X) : ℝ≥0∞ :=
  ∫⁻ u, min (ν.rnDeriv ρ u) (τ.rnDeriv ρ u) ∂ρ

private theorem overlap_le_cut {ρ ν τ : Measure X}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hν : ν ≤ ρ) (hτ : τ ≤ ρ) {D : Set X} (hD : MeasurableSet D) :
    overlap ρ ν τ ≤ ν D + τ Dᶜ := by
  unfold overlap
  rw [← lintegral_add_compl _ hD, ← rn_set hν hD, ← rn_set hτ hD.compl]
  exact add_le_add (lintegral_mono fun _ => min_le_left _ _)
    (lintegral_mono fun _ => min_le_right _ _)

private theorem overlap_cut {ρ ν τ : Measure X}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hν : ν ≤ ρ) (hτ : τ ≤ ρ) :
    ∃ D : Set X, MeasurableSet D ∧ overlap ρ ν τ = ν D + τ Dᶜ := by
  let D := {u | ν.rnDeriv ρ u ≤ τ.rnDeriv ρ u}
  have hD : MeasurableSet D :=
    measurableSet_le (Measure.measurable_rnDeriv ν ρ) (Measure.measurable_rnDeriv τ ρ)
  refine ⟨D, hD, ?_⟩
  unfold overlap
  rw [← lintegral_add_compl _ hD, ← rn_set hν hD, ← rn_set hτ hD.compl]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hD] with u hu
    exact min_eq_left hu
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hD.compl] with u hu
    exact min_eq_right (le_of_not_ge hu)

private theorem density_hasInt {ν ρ : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (h : ν ≤ ρ) :
    HasInt ρ (fun u => (ν.rnDeriv ρ u).toReal) (ν Set.univ).toReal := by
  have hm := Measure.measurable_rnDeriv ν ρ
  have hf : (∫⁻ u, ν.rnDeriv ρ u ∂ρ) ≠ ⊤ := by
    rw [rn_univ h]
    exact measure_ne_top _ _
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun u => (ν.rnDeriv ρ u).toReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hi.aestronglyMeasurable]
  have he : (∫⁻ u, ENNReal.ofReal (ν.rnDeriv ρ u).toReal ∂ρ) =
      ∫⁻ u, ν.rnDeriv ρ u ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top ν ρ] with u hu
    exact ENNReal.ofReal_toReal hu.ne
  rw [he, rn_univ h]

private theorem min_density_hasInt {ν τ ρ : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure τ] [IsFiniteMeasure ρ]
    (hν : ν ≤ ρ) (hτ : τ ≤ ρ) :
    HasInt ρ (fun u => min (ν.rnDeriv ρ u).toReal (τ.rnDeriv ρ u).toReal)
      (overlap ρ ν τ).toReal := by
  let f := fun u => min (ν.rnDeriv ρ u).toReal (τ.rnDeriv ρ u).toReal
  have hm : Measurable f :=
    (Measure.measurable_rnDeriv ν ρ).ennreal_toReal.min
      (Measure.measurable_rnDeriv τ ρ).ennreal_toReal
  have hpos (u : X) : 0 ≤ f u :=
    le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hi : Integrable f ρ := by
    refine (density_hasInt hν).1.mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos u)]
      exact min_le_left _ _
  refine ⟨hi, ?_⟩
  change (∫ u, f u ∂ρ) = _
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hpos) hi.aestronglyMeasurable]
  unfold overlap
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν ρ, Measure.rnDeriv_lt_top τ ρ]
    with u hu hv
  dsimp [f]
  rcases le_total (ν.rnDeriv ρ u) (τ.rnDeriv ρ u) with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono hv.ne h),
      ENNReal.ofReal_toReal hu.ne]
  · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono hu.ne h),
      ENNReal.ofReal_toReal hv.ne]

private theorem density_zero_off {ν ρ : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ν ≤ ρ) {D : Set X} (hD : MeasurableSet D) (hz : ν D = 0) :
    ∀ᵐ u ∂ρ, u ∈ D → (ν.rnDeriv ρ u).toReal = 0 := by
  have hzero : (∫⁻ u in D, ν.rnDeriv ρ u ∂ρ) = 0 := (rn_set hν hD).trans hz
  have he := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν ρ)).mp hzero
  have he' : ∀ᵐ u ∂ρ.restrict D, ν.rnDeriv ρ u = 0 := he
  rw [ae_restrict_iff' hD] at he'
  filter_upwards [he'] with u hu
  intro huD
  rw [hu huD]
  simp

end Integrals

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private instance finite_translate (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    IsFiniteMeasure (translateMeasure μ x) := by
  unfold translateMeasure
  infer_instance

private instance finite_sum_translates (μ : Measure E) [IsFiniteMeasure μ] (S : Finset E) :
    IsFiniteMeasure (sumTranslates μ S) := by
  unfold sumTranslates
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    infer_instance
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx]
    letI := ih
    infer_instance

private theorem translate_apply (μ : Measure E) (x : E)
    {D : Set E} (hD : MeasurableSet D) :
    translateMeasure μ x D = μ ((fun z => z + x) ⁻¹' D) := by
  exact Measure.map_apply (by fun_prop) hD

private theorem translate_univ (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    translateMeasure μ x Set.univ = 1 := by
  rw [translate_apply μ x MeasurableSet.univ]
  simp

private theorem translate_le_sum (μ : Measure E) {S : Finset E} {x : E} (hx : x ∈ S) :
    translateMeasure μ x ≤ sumTranslates μ S := by
  unfold sumTranslates
  exact Finset.single_le_sum (fun _ _ => bot_le) hx

private theorem overlap_translate_le (μ : Measure E) [IsFiniteMeasure μ]
    {ρ σ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {a b c d : E}
    (ha : translateMeasure μ a ≤ ρ) (hb : translateMeasure μ b ≤ ρ)
    (hc : translateMeasure μ c ≤ σ) (hd : translateMeasure μ d ≤ σ)
    (he : a - b = c - d) :
    overlap ρ (translateMeasure μ a) (translateMeasure μ b) ≤
      overlap σ (translateMeasure μ c) (translateMeasure μ d) := by
  obtain ⟨D, hD, hcut⟩ := overlap_cut hc hd
  let U := (fun z => z + (c - a)) ⁻¹' D
  have hU : MeasurableSet U := hD.preimage (by fun_prop)
  have h₁ : translateMeasure μ a U = translateMeasure μ c D := by
    rw [translate_apply μ a hU, translate_apply μ c hD]
    congr 1
    ext z
    simp only [U, Set.mem_preimage]
    rw [show z + a + (c - a) = z + c by abel]
  have h₂ : translateMeasure μ b Uᶜ = translateMeasure μ d Dᶜ := by
    rw [translate_apply μ b hU.compl, translate_apply μ d hD.compl]
    congr 1
    ext z
    simp only [U, Set.mem_preimage, Set.mem_compl_iff]
    have hbd : b + (c - a) = d := by
      calc
        b + (c - a) = c - (a - b) := by abel
        _ = d := by rw [he]; abel
    rw [add_assoc, hbd]
  rw [hcut, ← h₁, ← h₂]
  exact overlap_le_cut ha hb hU

private theorem overlap_translate_eq (μ : Measure E) [IsFiniteMeasure μ]
    {ρ σ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {a b c d : E}
    (ha : translateMeasure μ a ≤ ρ) (hb : translateMeasure μ b ≤ ρ)
    (hc : translateMeasure μ c ≤ σ) (hd : translateMeasure μ d ≤ σ)
    (he : a - b = c - d) :
    overlap ρ (translateMeasure μ a) (translateMeasure μ b) =
      overlap σ (translateMeasure μ c) (translateMeasure μ d) :=
  le_antisymm (overlap_translate_le μ ha hb hc hd he)
    (overlap_translate_le μ hc hd ha hb he.symm)

private theorem mass_eq_overlap (μ : Measure E) (S : Finset E) (x y : E) :
    commonMass μ S x y =
      (overlap (sumTranslates μ S) (translateMeasure μ x) (translateMeasure μ y)).toReal :=
  rfl

private theorem commonMass_symm (μ : Measure E) (S : Finset E) (x y : E) :
    commonMass μ S x y = commonMass μ S y x := by
  unfold commonMass
  simp only [min_comm]

private theorem commonMass_nonneg (μ : Measure E) (S : Finset E) (x y : E) :
    0 ≤ commonMass μ S x y :=
  ENNReal.toReal_nonneg

private theorem translate_full (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC : MeasurableSet C) (hμ : μ C = 1) (x : E) :
    translateMeasure μ x {z | z - x ∉ C} = 0 := by
  have hm : MeasurableSet {z | z - x ∉ C} :=
    hC.compl.preimage (show Measurable (fun z : E => z - x) by fun_prop)
  rw [translate_apply μ x hm]
  have he : (fun z => z + x) ⁻¹' {z | z - x ∉ C} = Cᶜ := by
    ext z
    simp
  rw [he, measure_compl hC (measure_ne_top _ _), hμ]
  simp

private theorem positive_mass_inter (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC : MeasurableSet C) (hμ : μ C = 1)
    {S : Finset E} {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hp : 0 < commonMass μ S x y) :
    ((fun t => t + x) '' C ∩ (fun t => t + y) '' C).Nonempty := by
  by_contra he
  let D := {z | z - x ∉ C}
  have hD : MeasurableSet D :=
    hC.compl.preimage (show Measurable (fun z : E => z - x) by fun_prop)
  have hsub : Dᶜ ⊆ {z | z - y ∉ C} := by
    intro z hz hzy
    have hzx : z - x ∈ C := by
      by_contra h
      exact hz h
    exact he ⟨z, ⟨z - x, hzx, sub_add_cancel _ _⟩,
      ⟨z - y, hzy, sub_add_cancel _ _⟩⟩
  have hz₁ : translateMeasure μ x D = 0 := translate_full μ hC hμ x
  have hz₂ : translateMeasure μ y Dᶜ = 0 :=
    measure_mono_null hsub (translate_full μ hC hμ y)
  have h := overlap_le_cut (translate_le_sum μ hx) (translate_le_sum μ hy) hD
  rw [hz₁, hz₂, zero_add] at h
  have hz := le_antisymm h bot_le
  rw [mass_eq_overlap, hz] at hp
  simp at hp

private theorem weighted_integral (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC : MeasurableSet C) (hμ : μ C = 1)
    {S T : Finset E} (hTS : T ⊆ S)
    (α : E → E → ℝ) (A : ℝ)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ C →
      total T (fun x y => α x y *
        (((F.image (· + x)) ∩ (F.image (· + y))).card : ℝ)) ≤
          A * (F.card : ℝ))
    (G : Finset E) :
    total T (fun x y => α x y *
      (((links G x y).card : ℝ) * commonMass μ S x y)) ≤ A * (G.card : ℝ) := by
  let ρ := sumTranslates μ (G.image Neg.neg)
  let f : E → E → ℝ :=
    fun g u => ((translateMeasure μ (-g)).rnDeriv ρ u).toReal
  have hdom (g : E) (hg : g ∈ G) : translateMeasure μ (-g) ≤ ρ :=
    translate_le_sum μ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
  have hint (g : E) (hg : g ∈ G) : HasInt ρ (f g) 1 := by
    have h := density_hasInt (hdom g hg)
    rw [translate_univ] at h
    simpa [f] using h
  have hsupp : ∀ᵐ u ∂ρ, ∀ g ∈ G, 0 < f g u → u + g ∈ C := by
    apply ae_finset G (fun g u => 0 < f g u → u + g ∈ C)
    intro g hg
    have hm : MeasurableSet {z | z - (-g) ∉ C} :=
      hC.compl.preimage (show Measurable (fun z : E => z - (-g)) by fun_prop)
    filter_upwards [density_zero_off (hdom g hg) hm (translate_full μ hC hμ (-g))]
      with u hu
    intro hp
    by_contra hn
    have hz : f g u = 0 := hu (by simpa using hn)
    exact (ne_of_gt hp) hz
  have hright : HasInt ρ (fun u => A * ∑ g ∈ G, f g u) (A * (G.card : ℝ)) := by
    have h := (HasInt.sum G (f := f) (r := fun _ => (1 : ℝ)) hint).mul A
    simpa using h
  have hpair (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T.erase x) :
      HasInt ρ
        (fun u => α x y * ∑ g ∈ links G x y, min (f g u) (f (g + x - y) u))
        (α x y * (((links G x y).card : ℝ) * commonMass μ S x y)) := by
    have hyT := (Finset.mem_erase.mp hy).2
    have hterm (g : E) (hg : g ∈ links G x y) :
        HasInt ρ (fun u => min (f g u) (f (g + x - y) u)) (commonMass μ S x y) := by
      obtain ⟨hg₁, hg₂⟩ := mem_links.mp hg
      have he := overlap_translate_eq μ (hdom g hg₁) (hdom _ hg₂)
        (translate_le_sum μ (hTS hx)) (translate_le_sum μ (hTS hyT))
        (show -g - -(g + x - y) = x - y by abel)
      have h := min_density_hasInt (hdom g hg₁) (hdom _ hg₂)
      rw [he] at h
      exact h
    have h := (HasInt.sum (links G x y)
      (f := fun g u => min (f g u) (f (g + x - y) u))
      (r := fun _ => commonMass μ S x y) hterm).mul (α x y)
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hleft := HasInt.total T
    (f := fun x y u => α x y * ∑ g ∈ links G x y, min (f g u) (f (g + x - y) u))
    (r := fun x y => α x y * (((links G x y).card : ℝ) * commonMass μ S x y))
    hpair
  apply hleft.le hright
  filter_upwards [hsupp] with u hu
  exact weighted_pairs α A hfin u G (fun g => f g u)
    (fun _ _ => ENNReal.toReal_nonneg) hu

private theorem lemma_L_pass_pairs {S T : Finset E} (hTS : T ⊆ S)
    {C : Set E} (hC : MeasurableSet C) (α : E → E → ℝ) (A : ℝ)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ C →
      total T (fun x y => α x y *
        (((F.image (· + x)) ∩ (F.image (· + y))).card : ℝ)) ≤
          A * (F.card : ℝ))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ C = 1) :
    total T (fun x y => α x y * commonMass μ S x y) ≤ A := by
  let w : E → E → ℝ := fun x y => α x y * commonMass μ S x y
  let B := total T (fun x y => |w x y|)
  have happrox (ε : ℝ) (hε : 0 < ε) : total T w ≤ A + B * ε := by
    obtain ⟨G, hG, hlink⟩ := folner_links T hε
    have hpos : 0 < (G.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hG
    have hmain := weighted_integral μ hC hμ hTS α A hfin G
    have hcmp :
        total T w * (G.card : ℝ) ≤
          total T (fun x y => α x y *
            (((links G x y).card : ℝ) * commonMass μ S x y)) +
          B * (ε * (G.card : ℝ)) := by
      unfold B
      rw [← total_mul, ← total_mul, ← total_add]
      apply total_mono
      intro x hx y hy
      have hd := hlink x hx y (Finset.mem_erase.mp hy).2
      have hsub : links G x y ⊆ G := Finset.filter_subset _ _
      have hnon : 0 ≤ (G.card : ℝ) - ((links G x y).card : ℝ) := by
        exact sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub)
      have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (w x y)) hnon
      have h₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg (w x y))
      have h₃ := h₁.trans h₂
      change w x y * (G.card : ℝ) ≤
        α x y * (((links G x y).card : ℝ) * commonMass μ S x y) +
          |w x y| * (ε * (G.card : ℝ))
      have he : α x y * (((links G x y).card : ℝ) * commonMass μ S x y) =
          w x y * ((links G x y).card : ℝ) := by
        dsimp [w]
        ring
      rw [he]
      linarith
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      _ ≤ _ := hcmp
      _ ≤ A * (G.card : ℝ) + B * (ε * (G.card : ℝ)) :=
        add_le_add_left hmain _
      _ = _ := by ring
  by_contra! h
  change A < total T w at h
  let ε := (total T w - A) / (|B| + 1)
  have hden : 0 < |B| + 1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hden
  have he : ε * (|B| + 1) = total T w - A := div_mul_cancel₀ _ hden.ne'
  have hsmall : B * ε < total T w - A := by
    rw [← he, mul_comm ε]
    exact mul_lt_mul_of_pos_right (by linarith [le_abs_self B]) hε
  exact (not_lt_of_ge (happrox ε hε)) (by linarith)

end Translation

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem finite_degree {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E))
    {i : E} (hi : i ∈ S) {F : Finset E} (hF : (F : Set E) ⊆ interior K) :
    (∑ j ∈ S.erase i,
      (((F.image (· + i)) ∩ (F.image (· + j))).card : ℝ)) ≤ (F.card : ℝ) := by
  let L := fun j => links F j i
  have hdisj : ((S.erase i : Finset E) : Set E).PairwiseDisjoint L := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro t htj htk
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    obtain ⟨hki, hkS⟩ := Finset.mem_erase.mp hk
    obtain ⟨ht, htj'⟩ := mem_links.mp htj
    obtain ⟨_, htk'⟩ := mem_links.mp htk
    have hit : i ≠ t := by
      intro he
      have hfront := hS hi
      rw [hK.frontier_eq_sdiff] at hfront
      exact hfront.2 (he.symm ▸ hF ht)
    have hli := illuminates_sub_of_mem_interior hit (hF ht)
    have hlj : Illuminates K (t - i) j := by
      refine ⟨hli.1, 1, by norm_num, ?_⟩
      rw [one_smul, show j + (t - i) = t + j - i by abel]
      exact hF htj'
    have hlk : Illuminates K (t - i) k := by
      refine ⟨hli.1, 1, by norm_num, ?_⟩
      rw [one_smul, show k + (t - i) = t + k - i by abel]
      exact hF htk'
    rcases hNoT (t - i) i hi j hjS k hkS hli hlj hlk with h | h | h
    · exact hji h.symm
    · exact hki h.symm
    · exact hjk h
  have hsub : (S.erase i).biUnion L ⊆ F := by
    intro t ht
    obtain ⟨j, hj, htj⟩ := Finset.mem_biUnion.mp ht
    exact (mem_links.mp htj).1
  have hnat := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hnat
  have he (j : E) :
      ((F.image (· + i)) ∩ (F.image (· + j))).card = (L j).card := by
    rw [Finset.inter_comm, overlap_card]
  simp only [he]
  exact_mod_cast hnat

end Degree

section MatchingExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem mass_degree {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    {i : E} (hi : i ∈ S) :
    ∑ j ∈ S.erase i, commonMass μ S i j ≤ 1 := by
  let α : E → E → ℝ := fun x _ => if x = i then 2 else 0
  have h := lemma_L_pass_pairs (S := S) (T := S) (Finset.Subset.refl _)
    isOpen_interior.measurableSet α 1 (C := interior K)
    (fun F hF => by
      dsimp only [α]
      rw [total_row S hi, one_mul]
      exact finite_degree hK hS hNoT hi hF) μ hμ
  dsimp only [α] at h
  rw [total_row S hi] at h
  exact h

private theorem mass_odd {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hCase : S.card ≤ 8 ∨ AtMostOneShortPair K (S : Set E))
    {T : Finset E} (hTS : T ⊆ S) (hOdd : Odd T.card) :
    total T (commonMass μ S) ≤ ((T.card : ℝ) - 1) / 2 := by
  have hfin : ∀ F : Finset E, (F : Set E) ⊆ interior K →
      total T (fun x y => (1 : ℝ) *
        (((F.image (· + x)) ∩ (F.image (· + y))).card : ℝ)) ≤
        (((T.card : ℝ) - 1) / 2) * (F.card : ℝ) := by
    intro F hF
    simp only [total, one_mul]
    rcases hCase with hsmall | hshort
    · have hle : T.card ≤ 8 := (Finset.card_le_card hTS).trans hsmall
      have hle7 : T.card ≤ 7 := by
        obtain ⟨k, hk⟩ := hOdd
        omega
      exact Seven.finite_odd_bound_le_seven hK hS hNoT hTS hOdd hle7 hF
    · have hshort' : AtMostOneShortPair K (T : Set E) := by
        intro x hx y hy z hz w hw
        exact hshort x (hTS hx) y (hTS hy) z (hTS hz) w (hTS hw)
      exact ShortPair.finite_odd_bound_atMostOneShort hK hS hNoT hTS
        (Or.inl hOdd) hshort' hF
  have h := lemma_L_pass_pairs hTS isOpen_interior.measurableSet
    (fun _ _ => 1) (((T.card : ℝ) - 1) / 2) hfin μ hμ
  simpa only [one_mul] using h

private theorem matching_exists {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set E))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hCase : S.card ≤ 8 ∨ AtMostOneShortPair K (S : Set E)) :
    HasRandomMatching μ S := by
  let w : E → E → ℝ := fun x y => if x = y then 0 else commonMass μ S x y
  have hsym : ∀ x y, w x y = w y x := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    · simp only [w, if_neg h, if_neg (Ne.symm h)]
      exact commonMass_symm μ S x y
  have hdiag : ∀ x, w x x = 0 := by simp [w]
  have hw (x y : E) (h : x ≠ y) : w x y = commonMass μ S x y := if_neg h
  have he (T : Finset E) (x : E) :
      ∑ y ∈ T.erase x, w x y = ∑ y ∈ T.erase x, commonMass μ S x y := by
    apply Finset.sum_congr rfl
    intro y hy
    exact hw x y (Finset.mem_erase.mp hy).1.symm
  have hcond :
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 0 ≤ w a b) ∧
      (∀ a ∈ S, ∑ b ∈ S.erase a, w a b ≤ 1) ∧
      (∀ T : Finset E, T ⊆ S → Odd T.card →
        (1 / 2 : ℝ) * ∑ a ∈ T, ∑ b ∈ T.erase a, w a b ≤ ((T.card : ℝ) - 1) / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hw a b hab]
      exact commonMass_nonneg μ S a b
    · intro a ha
      rw [he]
      exact mass_degree hK hS hNoT μ hμ ha
    · intro T hTS hOdd
      simp only [he]
      exact mass_odd hK hS hNoT μ hμ hCase hTS hOdd
  obtain ⟨Ms, p, hM, hm⟩ := (Edmonds.lemma_3_3_edmonds S w hsym hdiag).mpr hcond
  refine ⟨Ms, p, hM, ?_⟩
  intro a ha b hb hab
  exact (hm a ha b hb hab).trans (hw a b hab)

private theorem matching_lit {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    {Ms : Finset (Finset (Sym2 E))} {p : Finset (Sym2 E) → ℝ}
    (hM : IsRandomMatching S Ms p)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      matchingEdgeProb Ms p x y = commonMass μ S x y)
    {M : Finset (Sym2 E)} (hmem : M ∈ Ms) (hp : 0 < p M)
    {C : Finset E} (hC : C ∈ matchingToPartition S M) :
    IsLitSet K (C : Set E) := by
  have hmatch := (hM.1 M hmem).1
  unfold matchingToPartition at hC
  rcases Finset.mem_union.mp hC with hC | hC
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hC
    revert he
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hx : x ∈ S := (hmatch.1 _ he).2 x (by simp)
      have hy : y ∈ S := (hmatch.1 _ he).2 y (by simp)
      have hxy : x ≠ y := by
        intro h
        subst y
        exact (hmatch.1 _ he).1 (by simp)
      have hprob : p M ≤ matchingEdgeProb Ms p x y := by
        unfold matchingEdgeProb
        calc
          p M = (if s(x, y) ∈ M then p M else 0) := by rw [if_pos he]
          _ ≤ ∑ N ∈ Ms, if s(x, y) ∈ N then p N else 0 := by
            apply Finset.single_le_sum _ hmem
            intro N hN
            split
            · exact (hM.1 N hN).2
            · exact le_rfl
      rw [hm x hx y hy hxy] at hprob
      have hinter := positive_mass_inter μ isOpen_interior.measurableSet hμ
        hx hy (hp.trans_le hprob)
      have hcomp := (areCompatible_iff_inter_interior_nonempty hK
        (hK.frontier_subset (hS hx)) (hK.frontier_subset (hS hy)) hxy).mpr hinter
      obtain ⟨u, hu, hv⟩ := hcomp.2
      refine ⟨u, ?_⟩
      intro z hz
      have hz' : z ∈ s(x, y) := (Finset.mem_filter.mp hz).2
      rcases Sym2.mem_iff.mp hz' with rfl | rfl
      · exact hu
      · exact hv
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hxS := (Finset.mem_filter.mp hx).1
    obtain ⟨t, ht⟩ := hK.interior_nonempty
    have hxt : x ≠ t := by
      intro he
      have hfront := hS hxS
      rw [hK.frontier_eq_sdiff] at hfront
      exact hfront.2 (he.symm ▸ ht)
    refine ⟨t - x, ?_⟩
    intro z hz
    have hzx : z = x := Finset.mem_singleton.mp hz
    subst z
    exact illuminates_sub_of_mem_interior hxt ht

end MatchingExistence

section ClassCount

variable {E : Type*}

private theorem class_at {S : Finset E} {M : Finset (Sym2 E)}
    (hM : IsMatchingOn S M) {C : Finset E} (hC : C ∈ matchingToPartition S M)
    {x : E} (hx : x ∈ C) :
    (∀ e ∈ M, x ∈ e → C = S.filter (fun z => z ∈ e)) ∧
    ((∀ e ∈ M, x ∉ e) → C = {x}) := by
  unfold matchingToPartition at hC
  rcases Finset.mem_union.mp hC with hC | hC
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hC
    have hxe := (Finset.mem_filter.mp hx).2
    constructor
    · intro f hf hxf
      have hef : e = f := by
        by_contra h
        exact hM.2 e he f hf h x hxe hxf
      rw [hef]
    · intro hn
      exact False.elim (hn e he hxe)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC
    have hxz := Finset.mem_singleton.mp hx
    subst z
    exact ⟨fun e he hxe => False.elim ((Finset.mem_filter.mp hz).2 e he hxe),
      fun _ => rfl⟩

private theorem class_unique {S : Finset E} {M : Finset (Sym2 E)}
    (hM : IsMatchingOn S M) {C D : Finset E}
    (hC : C ∈ matchingToPartition S M) (hD : D ∈ matchingToPartition S M)
    {x : E} (hx : x ∈ C) (hy : x ∈ D) : C = D := by
  have h₁ := class_at hM hC hx
  have h₂ := class_at hM hD hy
  by_cases h : ∃ e ∈ M, x ∈ e
  · obtain ⟨e, he, hxe⟩ := h
    exact (h₁.1 e he hxe).trans (h₂.1 e he hxe).symm
  · have hn : ∀ e ∈ M, x ∉ e := fun e he hxe => h ⟨e, he, hxe⟩
    exact (h₁.2 hn).trans (h₂.2 hn).symm

private noncomputable def edgeIndicator (M : Finset (Sym2 E)) (x y : E) : ℝ :=
  if s(x, y) ∈ M then 1 else 0

private theorem matching_count_bound {S Y : Finset E} (hYS : Y ⊆ S)
    {M : Finset (Sym2 E)} (hM : IsMatchingOn S M) :
    (matchingClassCount S M Y : ℝ) ≤ (Y.card : ℝ) - total Y (edgeIndicator M) := by
  let P := (matchingToPartition S M).filter fun C => (C ∩ Y).Nonempty
  let N := fun x => (Y.erase x).filter (fun y => s(x, y) ∈ M)
  let d : E → ℝ := fun x => 1 - (1 / 2 : ℝ) * ((N x).card : ℝ)
  have hN (x : E) : (N x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy', hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz', hxz⟩ := Finset.mem_filter.mp hz
    have he : s(x, y) = s(x, z) := by
      by_contra h
      exact hM.2 _ hxy _ hxz h x (by simp) (by simp)
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    · exact (Finset.mem_erase.mp hy').1.elim h.2
  have hd (x : E) : 1 / 2 ≤ d x := by
    have h : ((N x).card : ℝ) ≤ 1 := by exact_mod_cast hN x
    dsimp [d]
    linarith
  have hd0 (x : E) : 0 ≤ d x := by linarith [hd x]
  have hsum (x : E) :
      (∑ y ∈ Y.erase x, edgeIndicator M x y) = ((N x).card : ℝ) := by
    unfold edgeIndicator N
    rw [← Finset.sum_filter]
    simp
  have hcost :
      (∑ x ∈ Y, d x) = (Y.card : ℝ) - total Y (edgeIndicator M) := by
    simp only [d, total, hsum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.mul_sum]
  have hclass (C : Finset E) (hC : C ∈ P) :
      (1 : ℝ) ≤ ∑ x ∈ C ∩ Y, d x := by
    obtain ⟨hCP, hne⟩ := Finset.mem_filter.mp hC
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxC, hxY⟩ := Finset.mem_inter.mp hx
    by_cases hn : (N x).Nonempty
    · obtain ⟨y, hy⟩ := hn
      obtain ⟨hy', hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyx, hyY⟩ := Finset.mem_erase.mp hy'
      have hyC : y ∈ C := by
        rw [(class_at hM hCP hxC).1 _ hxy (by simp)]
        exact Finset.mem_filter.mpr ⟨hYS hyY, by simp⟩
      have hsub : ({x, y} : Finset E) ⊆ C ∩ Y := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · have hzy := Finset.mem_singleton.mp hz
          subst z
          exact Finset.mem_inter.mpr ⟨hyC, hyY⟩
      calc
        (1 : ℝ) ≤ d x + d y := by linarith [hd x, hd y]
        _ = ∑ z ∈ ({x, y} : Finset E), d z := by simp [hyx.symm]
        _ ≤ ∑ z ∈ C ∩ Y, d z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hd0 z)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have hdx : d x = 1 := by simp [d, he]
      rw [← hdx]
      exact Finset.single_le_sum (fun z _ => hd0 z) hx
  have hdisj : (P : Set (Finset E)).PairwiseDisjoint (fun C => C ∩ Y) := by
    intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (class_unique hM (Finset.mem_filter.mp hC).1
      (Finset.mem_filter.mp hD).1 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
  have hsub : P.biUnion (fun C => C ∩ Y) ⊆ Y := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxC).2
  change (P.card : ℝ) ≤ _
  rw [← hcost]
  calc
    (P.card : ℝ) = ∑ _C ∈ P, (1 : ℝ) := by simp
    _ ≤ ∑ C ∈ P, ∑ x ∈ C ∩ Y, d x := Finset.sum_le_sum hclass
    _ = ∑ x ∈ P.biUnion (fun C => C ∩ Y), d x := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Y, d x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hd0 x)

private theorem expected_count_bound {S Y : Finset E} (hYS : Y ⊆ S)
    {Ms : Finset (Finset (Sym2 E))} {p : Finset (Sym2 E) → ℝ}
    (hM : IsRandomMatching S Ms p) :
    expectedMatchingClassCount S Ms p Y ≤
      (Y.card : ℝ) - total Y (matchingEdgeProb Ms p) := by
  have he :
      total Y (matchingEdgeProb Ms p) =
        ∑ M ∈ Ms, p M * total Y (edgeIndicator M) := by
    calc
      _ = total Y (fun x y => ∑ M ∈ Ms, edgeIndicator M x y * p M) := by
        apply total_congr
        intro x hx y hy
        unfold matchingEdgeProb
        apply Finset.sum_congr rfl
        intro M hmem
        by_cases h : s(x, y) ∈ M <;> simp [edgeIndicator, h]
      _ = ∑ M ∈ Ms, total Y (fun x y => edgeIndicator M x y * p M) :=
        total_sum Y Ms (fun M x y => edgeIndicator M x y * p M)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro M _
        rw [total_mul, mul_comm]
  unfold expectedMatchingClassCount
  calc
    _ ≤ ∑ M ∈ Ms, p M * ((Y.card : ℝ) - total Y (edgeIndicator M)) := by
      apply Finset.sum_le_sum
      intro M hmem
      exact mul_le_mul_of_nonneg_left (matching_count_bound hYS (hM.1 M hmem).1)
        (hM.1 M hmem).2
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2, one_mul, he]

end ClassCount

section Envelope

variable {E : Type*}

private theorem pointwise_max_bound (Y : Finset E) (hY : Y.Nonempty)
    (f : E → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ a ∈ Y, (∑ x ∈ Y, f x) - total Y (fun x y => min (f x) (f y)) ≤ f a := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Y f hY
  let r : E → ℝ := fun x => ∑ y ∈ Y.erase x, min (f x) (f y)
  have hra : r a = ∑ y ∈ Y.erase a, f y := by
    apply Finset.sum_congr rfl
    intro y hy
    exact min_eq_right (hmax y (Finset.mem_erase.mp hy).2)
  have hr (x : E) (hx : x ∈ Y.erase a) : f x ≤ r x := by
    obtain ⟨hxa, hxY⟩ := Finset.mem_erase.mp hx
    have ha' : a ∈ Y.erase x := Finset.mem_erase.mpr ⟨hxa.symm, ha⟩
    calc
      f x = min (f x) (f a) := (min_eq_left (hmax x hxY)).symm
      _ ≤ r x := Finset.single_le_sum
        (fun y _ => le_min (hf x) (hf y)) ha'
  have hsum := Finset.sum_le_sum hr
  have h₁ := Finset.sum_erase_add Y f ha
  have h₂ := Finset.sum_erase_add Y r ha
  refine ⟨a, ha, ?_⟩
  change (∑ x ∈ Y, f x) - (1 / 2 : ℝ) * ∑ x ∈ Y, r x ≤ f a
  linarith

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem sup_lintegral_finite (μ : Measure E) [IsProbabilityMeasure μ]
    (Y : Finset E) :
    (∫⁻ u, Y.sup (fun x => (translateMeasure μ x).rnDeriv (sumTranslates μ Y) u)
      ∂sumTranslates μ Y) ≠ ⊤ := by
  let ρ := sumTranslates μ Y
  let f : E → E → ℝ≥0∞ := fun x => (translateMeasure μ x).rnDeriv ρ
  have hsum (I : Finset E) (hI : I ⊆ Y) :
      (∫⁻ u, ∑ x ∈ I, f x u ∂ρ) = (I.card : ℝ≥0∞) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert x I hx ih =>
      have hxY := hI (Finset.mem_insert_self x I)
      have hIY : I ⊆ Y := fun z hz => hI (Finset.mem_insert_of_mem hz)
      have hf : (∫⁻ u, f x u ∂ρ) = 1 := by
        exact (rn_univ (translate_le_sum μ hxY)).trans (translate_univ μ x)
      simp only [Finset.sum_insert hx]
      rw [lintegral_add_left (Measure.measurable_rnDeriv (translateMeasure μ x) ρ),
        hf, ih hIY, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_comm]
  have hle : (∫⁻ u, Y.sup (fun x => f x u) ∂ρ) ≤
      ∫⁻ u, ∑ x ∈ Y, f x u ∂ρ := by
    apply lintegral_mono
    intro u
    apply Finset.sup_le
    intro x hx
    have hnon (z : E) (_hz : z ∈ Y) : 0 ≤ f z u := bot_le
    exact Finset.single_le_sum hnon hx
  rw [hsum Y (Finset.Subset.refl _)] at hle
  exact ne_of_lt (hle.trans_lt (ENNReal.natCast_lt_top _))

private theorem envelope_count_bound (μ : Measure E) [IsProbabilityMeasure μ]
    {S Y : Finset E} (hYS : Y ⊆ S) :
    (Y.card : ℝ) - total Y (commonMass μ S) ≤ translateEnvelope μ (Y : Set E) := by
  by_cases hY : Y.Nonempty
  · let ρ := sumTranslates μ Y
    let f : E → E → ℝ := fun x u => ((translateMeasure μ x).rnDeriv ρ u).toReal
    let m : E → ℝ≥0∞ := fun u =>
      Y.sup (fun x => (translateMeasure μ x).rnDeriv ρ u)
    have hdom (x : E) (hx : x ∈ Y) : translateMeasure μ x ≤ ρ :=
      translate_le_sum μ hx
    have hf (x : E) (hx : x ∈ Y) : HasInt ρ (f x) 1 := by
      have h := density_hasInt (hdom x hx)
      rw [translate_univ] at h
      simpa [f] using h
    have hsum : HasInt ρ (fun u => ∑ x ∈ Y, f x u) (Y.card : ℝ) := by
      simpa using HasInt.sum Y (f := f) (r := fun _ => (1 : ℝ)) hf
    have hpair (x : E) (hx : x ∈ Y) (y : E) (hy : y ∈ Y.erase x) :
        HasInt ρ (fun u => min (f x u) (f y u)) (commonMass μ S x y) := by
      have hyY := (Finset.mem_erase.mp hy).2
      have he := overlap_translate_eq μ (hdom x hx) (hdom y hyY)
        (translate_le_sum μ (hYS hx)) (translate_le_sum μ (hYS hyY)) rfl
      have h := min_density_hasInt (hdom x hx) (hdom y hyY)
      rw [he] at h
      exact h
    have hp := HasInt.total Y
      (f := fun x y u => min (f x u) (f y u))
      (r := commonMass μ S) hpair
    let F : E → ℝ := fun u =>
      (∑ x ∈ Y, f x u) - total Y (fun x y => min (f x u) (f y u))
    have hF : HasInt ρ F ((Y.card : ℝ) - total Y (commonMass μ S)) := hsum.sub hp
    have hpoint (u : E) : ENNReal.ofReal (max (F u) 0) ≤ m u := by
      obtain ⟨a, ha, hle⟩ := pointwise_max_bound Y hY (fun x => f x u)
        (fun _ => ENNReal.toReal_nonneg)
      have hmax : max (F u) 0 ≤ f a u := max_le hle ENNReal.toReal_nonneg
      calc
        _ ≤ ENNReal.ofReal (f a u) := ENNReal.ofReal_le_ofReal hmax
        _ ≤ (translateMeasure μ a).rnDeriv ρ u := ENNReal.ofReal_toReal_le
        _ ≤ m u := Finset.le_sup
          (f := fun x => (translateMeasure μ x).rnDeriv ρ u) ha
    have hmaxint : Integrable (fun u => max (F u) 0) ρ := by
      have hc : Continuous (fun t : ℝ => max t 0) :=
        continuous_id.max continuous_const
      have hm : AEStronglyMeasurable (fun u => max (F u) 0) ρ :=
        hc.comp_aestronglyMeasurable hF.1.aestronglyMeasurable
      refine hF.1.abs.mono' hm ?_
      exact Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    have htop : (∫⁻ u, m u ∂ρ) ≠ ⊤ := sup_lintegral_finite μ Y
    rw [translateEnvelope_eq_lintegral_sup μ Y]
    change _ ≤ (∫⁻ u, m u ∂ρ).toReal
    calc
      _ = ∫ u, F u ∂ρ := hF.2.symm
      _ ≤ ∫ u, max (F u) 0 ∂ρ :=
        integral_mono_ae hF.1 hmaxint
          (Filter.Eventually.of_forall fun _ => le_max_left _ _)
      _ = (∫⁻ u, ENNReal.ofReal (max (F u) 0) ∂ρ).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ => le_max_right _ _)
          hmaxint.aestronglyMeasurable
      _ ≤ _ := ENNReal.toReal_mono htop (lintegral_mono hpoint)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hY
    subst Y
    simp [total, translateEnvelope_empty]

private theorem expected_envelope (μ : Measure E) [IsProbabilityMeasure μ]
    {S : Finset E} {Ms : Finset (Finset (Sym2 E))} {p : Finset (Sym2 E) → ℝ}
    (hM : IsRandomMatching S Ms p)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      matchingEdgeProb Ms p x y = commonMass μ S x y)
    {Y : Finset E} (hYS : Y ⊆ S) :
    expectedMatchingClassCount S Ms p Y ≤ translateEnvelope μ (Y : Set E) := by
  have he : total Y (matchingEdgeProb Ms p) = total Y (commonMass μ S) := by
    apply total_congr
    intro x hx y hy
    obtain ⟨hyx, hyY⟩ := Finset.mem_erase.mp hy
    exact hm x (hYS hx) y (hYS hyY) hyx.symm
  have h := expected_count_bound hYS hM
  rw [he] at h
  exact h.trans (envelope_count_bound μ hYS)

end Envelope

theorem theorem_1_4_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ)))
    {μ : Measure (Fin d → ℝ)} (hμ : IsProbabilityMeasure μ) (hμint : μ (interior K) = 1)
    (hCase : S.card ≤ 8 ∨ AtMostOneShortPair K (S : Set (Fin d → ℝ))) :
    ∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
      IsRandomMatching S Ms p ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → matchingEdgeProb Ms p x y = commonMass μ S x y) ∧
      (∀ M ∈ Ms, 0 < p M → ∀ C ∈ matchingToPartition S M, IsLitSet K (C : Set (Fin d → ℝ))) ∧
      ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ translateEnvelope μ (Y : Set (Fin d → ℝ)) := by
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨Ms, p, hM, hm⟩ := matching_exists hK hS hNoT μ hμint hCase
  refine ⟨Ms, p, hM, hm, ?_, ?_⟩
  · intro M hmem hp C hC
    exact matching_lit hK hS μ hμint hM hm hmem hp hC
  · intro Y hYS
    exact expected_envelope μ hM hm hYS

end PairOverlaps.Measures
