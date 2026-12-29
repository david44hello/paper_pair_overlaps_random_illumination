-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PairOverlaps.Defs
import PairOverlaps.Triple
import PairOverlaps.Stability
import PairOverlaps.MatchingCriterion
import PairOverlaps.ShortPair
import PairOverlaps.Seven
import PairOverlaps.Large
import PairOverlaps.Strict
import PairOverlaps.Measures
import PairOverlaps.Products

/-!
# Formal Statements of All 9 Main Results and Appendix A Companions (Version 1)

All theorem numbers match version 1 (`pair_overlaps_random_illumination_v1.tex`, Zenodo 25725111):
* `theorem_1_1` (`\label{eight}`): Exact and strict random matching on `≤ 8` boundary points.
* `theorem_1_2` (`\label{J-main}`): Odd pair-overlap bound `w(T) ≤ (n-1)/2` under `n ≤ 7`,
  at most one short pair (`n ≥ 4` may be even), or `n ≤ 19` / `< 10`-fold multiplicity with
  displacement condition, plus extreme-point strictness in parts (1) and (2).
* `theorem_1_3` (`\label{H-triple}`): Sharp three-translate inequality `w₁₂ + w₁₃ + w₂₃ + a ≤ 1`,
  strict noncollinear pair sum, and exact affine equality classification.
* `theorem_1_4` (`\label{L-matching}`): Exact random matching with pair-minimum probabilities
  `w_μ(x, y)` for arbitrary interior Borel probability measures `μ(int K) = 1`.
* `corollary_1_5` (`\label{eightproduct}`): Product illumination bound `m_B(Y) ≤ V_B(Y)` and
  antipodal equality on finite products of `≤ 8`-point boundary families.
* `theorem_1_6` (`\label{L-tensor}`): Exact a.e. positive translate-density agreement criterion
  for simultaneous product bounds under arbitrary interior probability measures.
* `theorem_2_3` (`\label{H-stability}`): Quantitative triangle-product stability with
  `≤ (4ε + ε²) a ≤ ε + ε²/4` symmetric difference and `ε/2` barycentric center error
  (plus Appendix A companions `appendix_A_linear_sharpness` and `appendix_A_collinear_stability`).
* `theorem_3_1` (`\label{H-match}`): Reduced odd-set characterization of random illumination by
  matchings (2-connected factor-critical odd sets of size `≥ 5` containing a marked triple) and
  extreme-point strictness.
* `corollary_3_2` (`\label{H-product}`): Product illumination bound and antipodal equality under
  the reduced odd-set tests of Theorem 3.1.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace PairOverlaps.Paper

/-- **Theorem 1.1 (`\label{eight}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a convex body and `S ⊆ ∂K`
have at most 8 points such that no light serves three of them.
(1) There is a random matching on `S` matching every distinct pair `{i, j}` with probability
    exactly `w_{ij}`, whose matched points almost surely share a light and such that
    `𝔼 N(Y) ≤ V_K(Y)` for every `Y ⊆ S`.
(2) If `S ⊆ ext(K)`, there is also a random matching matching every compatible pair with
    probability strictly larger than `w_{ij}` and every incompatible pair with probability `0`,
    satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S` and `𝔼 N(Y) < V_K(Y)` for every `Y ⊆ S`
    containing a compatible pair. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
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
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) :=
  Products.theorem_1_1_proof hd hK hS hCard hNoT

/-- **Theorem 1.2 (`\label{J-main}`):** Suppose no light serves three points of `S ⊆ ∂K`
(`K ⊆ ℝ^d` convex body, `d ≥ 1`) and `T ⊆ S` has size `n`. Then `w(T) ≤ (n - 1) / 2` under any
of the following conditions:
(1) `n` is odd and `n ≤ 7` (strict for `n ≥ 3` when `T ⊆ ext(K)`);
(2) `n` is odd or `n ≥ 4`, and `T` contains at most one short pair
    (strict for `n ≥ 3` when `T ⊆ ext(K)`);
(3) `n` is odd, either `n ≤ 19` or no point lies in 10 sets `int K + i` (`i ∈ T`), and there is
    `z ∈ T` on no short pair in `T` such that every marked triple in `T` avoiding `z` satisfies
    `3(i - j) ∉ int K - int K` for all its pairs. -/
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S T : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ))) (hTS : T ⊆ S) :
    (Odd T.card → T.card ≤ 7 →
      pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 ∧
      (3 ≤ T.card → (T : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ →
        pairOverlapSum K T < ((T.card : ℝ) - 1) / 2)) ∧
    ((Odd T.card ∨ 4 ≤ T.card) → AtMostOneShortPair K (T : Set (Fin d → ℝ)) →
      pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2 ∧
      (3 ≤ T.card → (T : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ →
        pairOverlapSum K T < ((T.card : ℝ) - 1) / 2)) ∧
    (Odd T.card →
      (T.card ≤ 19 ∨ ∀ x : Fin d → ℝ, (T.filter (fun i => x ∈ interior K + {i})).card < 10) →
      (∃ z ∈ T, (∀ y ∈ T, ¬ IsShortPair K z y) ∧
        ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ z → j ≠ z → k ≠ z →
          IsMarkedTriple K i j k → (3 : ℝ) • (i - j) ∉ interior K - interior K) →
      pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2) :=
  ⟨fun hOdd hLe7 =>
    ⟨Seven.theorem_1_2_part1_weak hd hK hS hNoT hTS hOdd hLe7,
     fun hGe3 hExt => Strict.theorem_1_2_part1_strict hd hK hS hNoT hTS hOdd hLe7 hGe3 hExt⟩,
   fun hSize hShort => ShortPair.theorem_1_2_part2 hd hK hS hNoT hTS hSize hShort,
   fun hOdd hMult hDisp => Large.theorem_1_2_part3 hd hK hS hNoT hTS hOdd hMult hDisp⟩

/-- **Theorem 1.3 (`\label{H-triple}`):** For any convex body `K ⊆ ℝ^d` (`d ≥ 1`) and three
distinct points `x₁, x₂, x₃ ∈ ℝ^d` such that no translate of `{x₁, x₂, x₃}` lies in `int K`:
(1) `w₁₂ + w₁₃ + w₂₃ + a ≤ 1`;
(2) if `{x₁, x₂, x₃}` is noncollinear, `w₁₂ + w₁₃ + w₂₃ < 1`;
(3) for noncollinear `{x₁, x₂, x₃}`, equality holds iff up to an invertible affine isomorphism
    and a common translation of the points, `K = Δ × D` for a triangle `Δ` and convex body `D`
    (possibly a singleton when `d = 2`) and the points are the three edge midpoints at a common
    `D`-coordinate;
(4) for collinear `{x₁, x₂, x₃}`, equality holds iff up to an invertible affine isomorphism and
    a common translation of the points, `K = [0, 1] × D` for a convex body `D` (possibly a
    singleton when `d = 1`) and the points are `{0, α, 1} × {z₀}` with `0 < α < 1`, `z₀ ∈ D`. -/
theorem theorem_1_3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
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
            {(0, z₀), (α, z₀), (1, z₀)})) :=
  Triple.theorem_1_3_proof hd hK h12 h13 h23 hNoTrans

/-- **Theorem 1.4 (`\label{L-matching}`):** Suppose no light serves three points of `S ⊆ ∂K`
(`K ⊆ ℝ^d` convex body, `d ≥ 1`) and `μ` is a Borel probability measure with `μ(int K) = 1`.
If `#S ≤ 8` or `S` contains at most one short pair, there exists a random matching of `S` with
edge probabilities `w_μ(x, y)` whose classes almost surely share common lights and such that
`𝔼 N(Y) ≤ V_μ(Y)` simultaneously for all `Y ⊆ S`. -/
theorem theorem_1_4 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hS : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoT : NoLitTriple K (S : Set (Fin d → ℝ)))
    {μ : Measure (Fin d → ℝ)} (hμ : IsProbabilityMeasure μ) (hμint : μ (interior K) = 1)
    (hCase : S.card ≤ 8 ∨ AtMostOneShortPair K (S : Set (Fin d → ℝ))) :
    ∃ (Ms : Finset (Finset (Sym2 (Fin d → ℝ)))) (p : Finset (Sym2 (Fin d → ℝ)) → ℝ),
      IsRandomMatching S Ms p ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → matchingEdgeProb Ms p x y = commonMass μ S x y) ∧
      (∀ M ∈ Ms, 0 < p M → ∀ C ∈ matchingToPartition S M, IsLitSet K (C : Set (Fin d → ℝ))) ∧
      ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ translateEnvelope μ (Y : Set (Fin d → ℝ)) :=
  Measures.theorem_1_4_proof hd hK hS hNoT hμ hμint hCase

/-- **Corollary 1.5 (`\label{eightproduct}`):** Let `B = ∏_i K_i` be a nonempty finite product
of convex bodies (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`), and let `S_i ⊆ ∂K_i` have at most 8 points with
no three sharing a light in `K_i`. Then `m_B(Y) ≤ V_B(Y)` for every `Y ⊆ ∏_i S_i`. If each `S_i`
consists of extreme points of `K_i`, equality holds iff `Y` is pairwise antipodal in `B`. -/
theorem corollary_1_5 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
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
          ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) :=
  Products.corollary_1_5_proof hd hK hS hCard hNoT

/-- **Theorem 1.6 (`\label{L-tensor}`):** Consider a nonempty finite product of convex bodies
`K_i ⊆ ℝ^{d_i}` (`d_i ≥ 1`), nonempty sets `S_i ⊆ ∂K_i` with no lit triple and either `#S_i ≤ 8`
or at most one short pair, and interior Borel probability measures `μ^{(i)}(int K_i) = 1`.
(1) There exists a joint law of factor matchings with marginal edge probabilities
    `w_{μ^{(i)}}(a, b)` such that `𝔼 N(Y) ≤ V_{⊗ μ^{(i)}}(Y)` for every `Y ⊆ ∏_i S_i`
    iff in all but at most one factor the positive translate densities agree a.e.
(2) In that case independent factor matchings (with a.s. lit classes) suffice, and
    `m_B(Y) ≤ V_{⊗ μ^{(i)}}(Y)` holds for every `Y ⊆ ∏_i S_i`. -/
theorem theorem_1_6 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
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
        (minLights B (Y : Set _) : ℝ) ≤ translateEnvelope (Measure.pi μ) (Y : Set _))) :=
  Products.theorem_1_6_proof hd hK hSne hS hNoT hCase hμ hμint

/-- **Theorem 2.3 (`\label{H-stability}`):** Under the hypotheses of Theorem 1.3, assume `a > 0`
and `1 - (w₁₂ + w₁₃ + w₂₃) ≤ (1 + ε) a` with `0 ≤ ε ≤ 1`. Then there exist an invertible affine
isomorphism `Φ`, a convex body `B ⊆ ℝ^{d-2}` (allowing a singleton when `d = 2`), and a common
translation `v` such that:
(1) `|Φ(K) △ (Δ × B)| / |Φ(K)| ≤ (4ε + ε²) a ≤ ε + ε² / 4`;
(2) the translated center images `Φ(x_j) + v` share identical transverse coordinates and each of
    their three barycentric coordinates differs by at most `ε / 2` from the corresponding entry
    of the respective edge midpoint of `Δ`. -/
theorem theorem_2_3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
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
        ∀ k : Fin 3, |baryCoords (Φ (xs j) + v).1 k - triangleEdgeMidpoint j k| ≤ ε / 2 :=
  Stability.theorem_2_1_proof hd hK h12 h13 h23 hNoTrans ha hε0 hε1 hSlack

/-- **Appendix A (Linear sharpness of Theorem 2.3):** For `0 < η ≤ 1/4`, the truncated triangle
`K_η = truncatedTriangle2D η` with the three edge midpoints satisfies `IsConvexBody K_η`, no
translate of the three midpoints in `int K_η`, `a > 0`, `ε = 2η² / (1/4 - η²)`, and for every
triangle `Δ' = convexHull ℝ {v₀, v₁, v₂} ⊆ ℝ²`,
`|K_η △ Δ'| / |K_η| ≥ η² / 400 ≥ 3ε / 12800`. -/
theorem appendix_A_linear_sharpness {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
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
      η ^ 2 / 400 ≤ (volume (symmDiff K T)).toReal / (volume K).toReal :=
  Stability.appendix_A_linear_sharpness_proof hη0 hη1

/-- **Appendix A (Collinear stability with fixed endpoint displacement):** For a convex body
`K ⊆ ℝ^d` (`d ≥ 1`) and three collinear points `x₁, x₂, x₃` with `x₂ = (1 - α) • x₁ + α • x₃`
(`0 < α < 1`), `v = x₃ - x₁ ≠ 0`, no translate of `{x₁, x₂, x₃}` in `int K`, `β = min α (1 - α)`,
and `W = w₁₂ + w₁₃ + w₂₃` satisfying `1 - W < 2β`, there exist an invertible affine isomorphism
`Φ : ℝ^d ≃ᵃ[ℝ] ℝ × ℝ^{d-1}` with `Φ.linear v = (1, 0)` and a convex body `B ⊆ ℝ^{d-1}` such that
`|Φ(K) △ ([0, 1] × B)| / |Φ(K)| ≤ (1 - W) / (2β)`. -/
theorem appendix_A_collinear_stability {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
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
          (2 * min α (1 - α)) :=
  Stability.appendix_A_collinear_stability_proof hd hK hα0 hα1 hx₂ h13 hNoTrans hSmall

/-- **Theorem 3.1 (`\label{H-match}`):** Under the lighting hypothesis (`NoLitTriple K S` for
`S ⊆ ∂K` of a convex body `K ⊆ ℝ^d`, `d ≥ 1`):
(1) A random illuminable partition of `S` satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S` exists
    iff every odd `T ⊆ S` satisfies `w(T) ≤ (#T - 1) / 2`.
(2) This odd-set condition is equivalent to the reduced test on odd sets `T ⊆ S` of size `≥ 5`
    containing a marked triple whose induced compatibility graph is 2-connected and
    factor-critical.
(3) Whenever these tests hold, there is a random matching on `S` with edge probabilities `w_{ij}`
    and compatible matched pairs satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S`.
(4) If `S ⊆ ext(K)` and all reduced tests are strict, there is a random matching with edge
    probabilities strictly larger than `w_{ij}` on every compatible pair and `0` on incompatible
    pairs, achieving `𝔼 N(Y) < V_K(Y)` on every `Y ⊆ S` containing a compatible pair. -/
theorem theorem_3_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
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
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) :=
  MatchingCriterion.theorem_3_1_proof hd hK hS hNoT

/-- **Corollary 3.2 (`\label{H-product}`):** Let `B = ∏_i K_i` be a nonempty finite product of
convex bodies (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`). For each factor let `S_i ⊆ ∂K_i` have no lit triple
and satisfy the reduced odd-set tests of Theorem 3.1.
(1) For every `Y ⊆ ∏_i S_i`, `m_B(Y) ≤ V_B(Y)`.
(2) If the factor projections of `Y` consist of extreme points and satisfy all reduced tests
    strictly, then `m_B(Y) = V_B(Y)` iff `Y` is pairwise antipodal in `B`. -/
theorem corollary_3_2 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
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
        ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) :=
  MatchingCriterion.corollary_3_2_proof hd hK hS hNoT hTests

end PairOverlaps.Paper
