-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Pair Overlaps and Random Illumination (Version 1)

All definitions referenced by the 9 numbered main statements (Theorems 1.1, 1.2, 1.3, 1.4, 1.6,
2.3, 3.1 and Corollaries 1.5, 3.2) and the Appendix A companions live in this single file:
- Convex bodies (`IsConvexBody`), illumination (`Illuminates`, `IlluminatesSet`, `minLights`,
  `IsLitSet`), compatibility (`AreCompatible`, `compatGraph`), antipodality (`AreAntipodal`),
  no-lit-triple sets (`NoLitTriple`), short pairs (`IsShortPair`, `AtMostOneShortPair`),
  and marked triples (`IsMarkedTriple`).
- Volume ratios and translate overlaps (`volRatio`, `pairOverlap`, `pairOverlapSum`,
  `tripleOverlap`), the standard triangle (`stdTriangle2D`, `baryCoords`, `triangleEdgeMidpoint`,
  `triangleEdgeMidpoint2D`, `truncatedTriangle2D`).
- Matchings, partitions, expected class counts, reduced odd-set tests (`IsMatchingOn`,
  `matchingToPartition`, `IsPartitionOn`, `partitionClassCount`, `matchingClassCount`,
  `IsRandomMatching`, `matchingEdgeProb`, `expectedMatchingClassCount`,
  `IsRandomIlluminablePartition`, `expectedPartitionClassCount`, `IsTwoConnected`,
  `IsFactorCritical`, `SatisfiesReducedOddTests`, `SatisfiesStrictReducedOddTests`,
  `tupleClassCount`).
- Measure-theoretic translate envelopes and common masses (`measureSupport`, `translateMeasure`,
  `translateEnvelope`, `sumTranslates`, `commonMass`, `HasRandomMatching`,
  `HasEqualPosTranslateDensities`).
-/

open MeasureTheory Set
open scoped Pointwise ENNReal BigOperators

@[expose] public section

namespace PairOverlaps

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body in a real normed space: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `u` illuminates `x` in `K` when `x + s • u ∈ interior K` for some `s > 0`.
For `x ∈ interior K`, every nonzero vector automatically illuminates `x`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A finite set of directions `U` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

/-- Minimum number `m_K(X)` of lights needed to illuminate all points of `X` in `K`.
Vanishes for `X = ∅`, and equals the true minimum whenever `X` admits a finite cover. -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}

/-- A set `T` of targets is lit if a single direction illuminates every point of `T`. -/
def IsLitSet (K : Set E) (T : Set E) : Prop :=
  ∃ u : E, ∀ x ∈ T, Illuminates K u x

/-- Two distinct targets `x, y` are compatible if some direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y

/-- Two points `x, y ∈ K` are antipodal in `K` if some linear functional attains its minimum
on `K` at one and its strictly larger maximum on `K` at the other. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ x < ℓ y ∧ ∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y

/-- No direction illuminates three distinct points of `X` in `K`. -/
def NoLitTriple (K : Set E) (X : Set E) : Prop :=
  ∀ u : E, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    Illuminates K u x → Illuminates K u y → Illuminates K u z →
      x = y ∨ x = z ∨ y = z

/-- The compatibility graph on a finite target set `S`: distinct points are adjacent when
they share a common light in `K`. -/
def compatGraph (K : Set E) (S : Finset E) : SimpleGraph S where
  Adj x y := AreCompatible K x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two distinct points `x, y` form a short pair for `K` if `2(x - y) ∈ int K - int K`. -/
def IsShortPair (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ (2 : ℝ) • (x - y) ∈ interior K - interior K

/-- `T` contains at most one unordered short pair for `K`. -/
def AtMostOneShortPair (K : Set E) (T : Set E) : Prop :=
  ∀ x₁ ∈ T, ∀ y₁ ∈ T, ∀ x₂ ∈ T, ∀ y₂ ∈ T,
    IsShortPair K x₁ y₁ → IsShortPair K x₂ y₂ →
      ({x₁, y₁} : Set E) = {x₂, y₂}

/-- Three pairwise distinct points form a marked triple for `K` if the interiors of their three
translates of `K` have a common point. -/
def IsMarkedTriple (K : Set E) (x y z : E) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ((interior K + {x}) ∩ (interior K + {y}) ∩ (interior K + {z})).Nonempty

end Geometry

section VolumeAndOverlaps

/-- The volume ratio `V_K(X) = |K + X| / |K|` (works in `ℝ^d` and finite products of `ℝ^{d_i}`).
Vanishes for `X = ∅`. -/
noncomputable def volRatio {E : Type*} [Add E] [MeasureSpace E] (K X : Set E) : ℝ :=
  (volume (K + X)).toReal / (volume K).toReal

/-- The normalized pair overlap `w_{xy} = |(K + x) ∩ (K + y)| / |K|` in `ℝ^d`. -/
noncomputable def pairOverlap {d : ℕ} (K : Set (Fin d → ℝ)) (x y : Fin d → ℝ) : ℝ :=
  (volume ((K + {x}) ∩ (K + {y}))).toReal / (volume K).toReal

open scoped Classical in
/-- The sum `w(T) = ∑_{{i,j} ⊆ T} w_{ij}` of pair overlaps over all unordered distinct pairs
in a finite set `T ⊆ ℝ^d`. -/
noncomputable def pairOverlapSum {d : ℕ} (K : Set (Fin d → ℝ)) (T : Finset (Fin d → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T.erase i, pairOverlap K i j

/-- The normalized triple overlap `a = |(K + x₁) ∩ (K + x₂) ∩ (K + x₃)| / |K|` in `ℝ^d`. -/
noncomputable def tripleOverlap {d : ℕ} (K : Set (Fin d → ℝ))
    (x₁ x₂ x₃ : Fin d → ℝ) : ℝ :=
  (volume ((K + {x₁}) ∩ (K + {x₂}) ∩ (K + {x₃}))).toReal / (volume K).toReal

/-- The standard 2-dimensional triangle `{(p₀, p₁) : p₀ ≥ 0, p₁ ≥ 0, p₀ + p₁ ≤ 1}`,
affinely isomorphic to the probability triangle `Δ = {ξ ∈ ℝ³ : ξᵢ ≥ 0, ∑ ξᵢ = 1}`. -/
def stdTriangle2D : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

/-- The three barycentric coordinates `(p₀, p₁, 1 - p₀ - p₁)` of `p ∈ ℝ²` relative to
`stdTriangle2D`. -/
def baryCoords (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1, 1 - p 0 - p 1]

/-- The three edge midpoints of the probability triangle `Δ` in barycentric coordinates:
`(0, 1/2, 1/2)`, `(1/2, 0, 1/2)`, `(1/2, 1/2, 0)`. -/
noncomputable def triangleEdgeMidpoint : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0]]

/-- The three edge midpoints of `stdTriangle2D` in `ℝ²`: `(0, 1/2)`, `(1/2, 0)`, `(1/2, 1/2)`. -/
noncomputable def triangleEdgeMidpoint2D : Fin 3 → Fin 2 → ℝ :=
  ![![0, 1 / 2], ![1 / 2, 0], ![1 / 2, 1 / 2]]

/-- The truncated triangle `{p ∈ stdTriangle2D | p 0 ≤ 1 - η}` used for linear-order
stability sharpness in Appendix A. -/
def truncatedTriangle2D (η : ℝ) : Set (Fin 2 → ℝ) :=
  {p ∈ stdTriangle2D | p 0 ≤ 1 - η}

end VolumeAndOverlaps

section MatchingAndPartitions

/-- A matching on a finite set `S` is a finite set of pairwise disjoint unordered pairs of
distinct elements of `S`. -/
def IsMatchingOn {α : Type*} (S : Finset α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x, x ∈ e₁ → x ∉ e₂)

/-- A finite simple graph `G` is 2-connected if it is connected and remains connected after
deleting any single vertex. -/
def IsTwoConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- A finite simple graph `G` is factor-critical if after deleting any single vertex `v`,
the remaining graph admits a perfect matching. -/
def IsFactorCritical {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : Finset (Sym2 V),
    IsMatchingOn (Finset.univ.erase v) M ∧
    (∀ e ∈ M, ∀ a b : V, e = s(a, b) → G.Adj a b) ∧
    (∀ u : V, u ≠ v → ∃ e ∈ M, u ∈ e)

open scoped Classical in
/-- The partition of `S` induced by a matching `M` on `S`: each matched pair becomes a
2-element class and each unmatched element becomes a singleton class. -/
noncomputable def matchingToPartition {α : Type*} (S : Finset α) (M : Finset (Sym2 α)) :
    Finset (Finset α) :=
  M.image (fun e => S.filter (fun x => x ∈ e)) ∪
    (S.filter (fun x => ∀ e ∈ M, x ∉ e)).image (fun x => {x})

/-- `P` is a partition of a finite set `S` into nonempty pairwise disjoint subsets. -/
def IsPartitionOn {α : Type*} [DecidableEq α] (S : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ C ∈ P, C.Nonempty ∧ C ⊆ S) ∧
  (∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  P.biUnion id = S

open scoped Classical in
/-- Number of classes in a partition `P` that meet `Y`. -/
noncomputable def partitionClassCount {α : Type*} (P : Finset (Finset α)) (Y : Finset α) : ℕ :=
  (P.filter (fun C => (C ∩ Y).Nonempty)).card

open scoped Classical in
/-- Number of classes of the matching `M` on `S` (matched pairs and unmatched singletons)
that meet `Y`. -/
noncomputable def matchingClassCount {α : Type*} (S : Finset α) (M : Finset (Sym2 α))
    (Y : Finset α) : ℕ :=
  partitionClassCount (matchingToPartition S M) Y

/-- A finite probability distribution `(Ms, p)` over matchings on `S`. -/
def IsRandomMatching {α : Type*} (S : Finset α)
    (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ) : Prop :=
  (∀ M ∈ Ms, IsMatchingOn S M ∧ 0 ≤ p M) ∧ ∑ M ∈ Ms, p M = 1

open scoped Classical in
/-- Marginal probability that `{a, b}` is matched under a random matching `(Ms, p)`. -/
noncomputable def matchingEdgeProb {α : Type*}
    (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ) (a b : α) : ℝ :=
  ∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0

open scoped Classical in
/-- Expected number `𝔼 N(Y)` of classes of a random matching `(Ms, p)` on `S` meeting `Y`. -/
noncomputable def expectedMatchingClassCount {α : Type*} (S : Finset α)
    (Ms : Finset (Finset (Sym2 α))) (p : Finset (Sym2 α) → ℝ) (Y : Finset α) : ℝ :=
  ∑ M ∈ Ms, p M * (matchingClassCount S M Y : ℝ)

open scoped Classical in
/-- A finite probability distribution `(Ps, p)` over partitions of `S` whose classes each have
a common light in `K`. -/
def IsRandomIlluminablePartition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (S : Finset E)
    (Ps : Finset (Finset (Finset E))) (p : Finset (Finset E) → ℝ) : Prop :=
  (∀ P ∈ Ps, IsPartitionOn S P ∧ (∀ C ∈ P, IsLitSet K (C : Set E)) ∧ 0 ≤ p P) ∧
    ∑ P ∈ Ps, p P = 1

open scoped Classical in
/-- Expected number `𝔼 N(Y)` of classes of a random partition `(Ps, p)` meeting `Y`. -/
noncomputable def expectedPartitionClassCount {α : Type*}
    (Ps : Finset (Finset (Finset α))) (p : Finset (Finset α) → ℝ) (Y : Finset α) : ℝ :=
  ∑ P ∈ Ps, p P * (partitionClassCount P Y : ℝ)

open scoped Classical in
/-- The reduced odd-set test of Theorem 3.1: every odd subset `T ⊆ S` of size at least 5
containing a marked triple whose induced compatibility graph is 2-connected and factor-critical
satisfies `w(T) ≤ (#T - 1) / 2`. -/
def SatisfiesReducedOddTests {d : ℕ} (K : Set (Fin d → ℝ)) (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ T : Finset (Fin d → ℝ), T ⊆ S → Odd T.card → 5 ≤ T.card →
    (∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, IsMarkedTriple K x y z) →
    IsTwoConnected (compatGraph K T) →
    IsFactorCritical (compatGraph K T) →
    pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2

open scoped Classical in
/-- The strict reduced odd-set test of Theorem 3.1 / Corollary 3.2: every reduced test set `T`
satisfies `w(T) < (#T - 1) / 2`. -/
def SatisfiesStrictReducedOddTests {d : ℕ} (K : Set (Fin d → ℝ))
    (S : Finset (Fin d → ℝ)) : Prop :=
  ∀ T : Finset (Fin d → ℝ), T ⊆ S → Odd T.card → 5 ≤ T.card →
    (∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, IsMarkedTriple K x y z) →
    IsTwoConnected (compatGraph K T) →
    IsFactorCritical (compatGraph K T) →
    pairOverlapSum K T < ((T.card : ℝ) - 1) / 2

open scoped Classical in
/-- Number of class tuples in the product of matching partitions `(M i)` meeting `Y ⊆ ∏_i S_i`. -/
noncomputable def tupleClassCount {ι : Type*} [Fintype ι] {α : ι → Type*}
    (S : ∀ i, Finset (α i))
    (M : ∀ i, Finset (Sym2 (α i)))
    (Y : Finset (∀ i, α i)) : ℕ :=
  ((Fintype.piFinset (fun i => matchingToPartition (S i) (M i))).filter
    (fun C => ∃ y ∈ Y, ∀ i, y i ∈ C i)).card

end MatchingAndPartitions

section MeasureDefs

variable {E : Type*} [MeasurableSpace E] [Add E]

/-- Topological support of a measure `μ`: points whose every open neighborhood has positive
`μ`-measure. -/
def measureSupport {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (μ : Measure E) : Set E :=
  {x | ∀ U : Set E, IsOpen U → x ∈ U → 0 < μ U}

/-- The translate `μ_x` of a measure `μ` by `x`, i.e., the pushforward of `μ` under `t ↦ t + x`. -/
noncomputable def translateMeasure (μ : Measure E) (x : E) : Measure E :=
  μ.map (fun t => t + x)

/-- For a finite target set `Y` and a probability measure `μ`, the sum of the translates
provides a finite majorant. Here `V_μ(Y)` is the infimum of the masses of all majorants.
The general definition applies `toReal` to this infimum, sending infinity to zero. -/
noncomputable def translateEnvelope (μ : Measure E) (Y : Set E) : ℝ :=
  (sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}).toReal

/-- Sum of the translates `∑_{x ∈ S} μ_x`. -/
noncomputable def sumTranslates (μ : Measure E) (S : Finset E) : Measure E :=
  ∑ x ∈ S, translateMeasure μ x

/-- For a Borel probability measure on Euclidean space and `a, b ∈ S`, the sum
`λ = ∑_{x ∈ S} μ_x` dominates both translates. Integrating the minimum of their
Radon–Nikodym densities against `λ` gives their common mass `w_μ(a, b)`. -/
noncomputable def commonMass (μ : Measure E) (S : Finset E) (a b : E) : ℝ :=
  let lam := sumTranslates μ S
  (∫⁻ u, min ((translateMeasure μ a).rnDeriv lam u)
             ((translateMeasure μ b).rnDeriv lam u) ∂lam).toReal

open scoped Classical in
/-- A finite set `S` admits a random matching matching pairwise common masses of `μ`-translates. -/
def HasRandomMatching (μ : Measure E) (S : Finset E) : Prop :=
  ∃ (Ms : Finset (Finset (Sym2 E))) (p : Finset (Sym2 E) → ℝ),
    IsRandomMatching S Ms p ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      matchingEdgeProb Ms p a b = commonMass μ S a b

/-- Almost everywhere with respect to `λ = ∑_{x ∈ S} μ_x`, all translate densities
`dμ_a / dλ` (`a ∈ S`) that are positive at `u` are equal. -/
def HasEqualPosTranslateDensities (μ : Measure E) (S : Finset E) : Prop :=
  let lam := sumTranslates μ S
  ∀ᵐ u ∂lam, ∀ a ∈ S, ∀ b ∈ S,
    0 < (translateMeasure μ a).rnDeriv lam u →
    0 < (translateMeasure μ b).rnDeriv lam u →
    (translateMeasure μ a).rnDeriv lam u = (translateMeasure μ b).rnDeriv lam u

end MeasureDefs

end PairOverlaps

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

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
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) := by sorry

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
      pairOverlapSum K T ≤ ((T.card : ℝ) - 1) / 2) := by sorry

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
            {(0, z₀), (α, z₀), (1, z₀)})) := by sorry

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
      ∀ Y, Y ⊆ S → expectedMatchingClassCount S Ms p Y ≤ translateEnvelope μ (Y : Set (Fin d → ℝ)) := by sorry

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
          ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) := by sorry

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
        (minLights B (Y : Set _) : ℝ) ≤ translateEnvelope (Measure.pi μ) (Y : Set _))) := by sorry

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
        ∀ k : Fin 3, |baryCoords (Φ (xs j) + v).1 k - triangleEdgeMidpoint j k| ≤ ε / 2 := by sorry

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
      η ^ 2 / 400 ≤ (volume (symmDiff K T)).toReal / (volume K).toReal := by sorry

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
          (2 * min α (1 - α)) := by sorry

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
          expectedMatchingClassCount S Ms p Y < volRatio K (Y : Set (Fin d → ℝ)))) := by sorry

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
        ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal B x y)) := by sorry

end PairOverlaps.Paper
