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
