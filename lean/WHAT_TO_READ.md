# Guide to the Pair Overlaps and Random Illumination Proof

The [11 main statements](PairOverlaps/Paper/Statements.lean) correspond to all 9 numbered main results (Theorems 1.1, 1.2, 1.3, 1.4, 1.6, 2.3, 3.1 and Corollaries 1.5, 3.2) and 2 Appendix A stability companions in [version 1 of the paper](https://doi.org/10.5281/zenodo.25725111). This registry package compares the 7 core unconditional main results (Theorems 1.1, 1.2, 1.3, 1.4, 1.6, 2.3 and Corollary 1.5) in `RegistryChallenge.lean`; Theorem 3.1, Corollary 3.2, and the two Appendix A companions remain proved unconditionally in `PairOverlaps.Paper.Statements` and are omitted from `RegistryChallenge.lean`. All definitions appearing in those statements live in a single module, [Defs.lean](PairOverlaps/Defs.lean). The [claim map](CLAIM_MAP.tsv) aligns each printed statement with its Lean declaration and LaTeX line range. In Appendix A, `appendix_A_linear_sharpness` proves the lower bound and slack ratio formula without separately stating the intermediate formulas for `W` and `a` (lines 1242–1243), and `appendix_A_collinear_stability` formalizes the collinear stability upper bound without the concluding optimality and sharpness remark (lines 1291–1296).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Definitions and conventions

The ambient Euclidean space `ℝ^d` is represented as `Fin d → ℝ` equipped with standard Lebesgue measure (`MeasureTheory.volume`). Every main theorem that works in `ℝ^d` (`d ≥ 1`) states `1 ≤ d` explicitly, matching Section 1 of the paper.

- `IsConvexBody K`: `Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty`. In zero-dimensional complementary factors (`d = 1` for collinear equality/stability and `d = 2` for triangle-product equality/stability), `Fin 0 → ℝ` is a singleton and `IsConvexBody` holds for the singleton set, matching the paper's convention.
- `Illuminates K u x`: `u ≠ 0 ∧ ∃ s > 0, x + s • u ∈ interior K`.
- `minLights K X`: the infimum `sInf` in `ℕ` of cardinalities of finite direction sets illuminating `X` (`0` for `X = ∅`, and the true minimum whenever `X` admits a finite cover, which holds for every `X ⊆ K` of a convex body `K` in `ℝ^d`, `d ≥ 1`, as proved in `Basic.lean`).
- `AreCompatible K x y`, `AreAntipodal K x y`, `NoLitTriple K X`, `compatGraph K S`, `IsShortPair K x y`, `AtMostOneShortPair K T`, `IsMarkedTriple K x y z`: exact translations of the paper's lighting and overlap predicates.
- `volRatio K X`, `pairOverlap K x y`, `pairOverlapSum K T`, `tripleOverlap K x₁ x₂ x₃`: normalized volume ratio `|K + X| / |K|`, pair overlap `|(K + x) ∩ (K + y)| / |K|`, unordered sum `w(T) = (1/2) ∑_{i ∈ T} ∑_{j ∈ T \ {i}} w_{ij}`, and triple overlap `|(K + x₁) ∩ (K + x₂) ∩ (K + x₃)| / |K|`. Because `IsConvexBody K` guarantees `0 < volume K < ∞` and finite unions of translates have finite measure (proved in `Basic.lean`), all `.toReal` conversions are exact.
- `stdTriangle2D`, `baryCoords`, `triangleEdgeMidpoint`, `triangleEdgeMidpoint2D`, `truncatedTriangle2D`: the standard planar triangle `{(p₀, p₁) : p₀ ≥ 0, p₁ ≥ 0, p₀ + p₁ ≤ 1}` (affinely isomorphic to the probability triangle `Δ`), barycentric coordinates, edge midpoints, and the Appendix A truncated triangle.
- `IsMatchingOn`, `matchingToPartition`, `IsPartitionOn`, `partitionClassCount`, `matchingClassCount`, `IsRandomMatching`, `matchingEdgeProb`, `expectedMatchingClassCount`, `IsRandomIlluminablePartition`, `expectedPartitionClassCount`, `IsTwoConnected`, `IsFactorCritical`, `SatisfiesReducedOddTests`, `SatisfiesStrictReducedOddTests`, `tupleClassCount`: finite matchings, partitions, expected class counts, and the reduced odd-set test predicates of Theorem 3.1.
- `translateMeasure`, `translateEnvelope`, `sumTranslates`, `commonMass`, `HasEqualPosTranslateDensities`: translate pushforwards `μ_x`, least dominating mass `V_μ(Y)` (proved equal to the density-maximum integral of the paper in `Basic.lean`), pairwise common mass `w_μ(a, b)` via Radon–Nikodym densities with respect to `λ = ∑_{x ∈ S} μ_x`, and a.e. positive translate-density agreement. (`measureSupport` and `HasRandomMatching` in `Defs.lean` are internal helpers used by proof modules.)

## Proof structure across modules

For at most eight boundary points with no lit triple, each odd subset has size at most seven.
The local transfers in `Seven.lean` yield its overlap inequality. The matching polytope then
gives one random matching with those overlaps as edge probabilities. For every subset `Y`,
a matched edge inside `Y` reduces the count of classes meeting `Y` by one. The expected count
is therefore `#Y - w(Y)`, which inclusion-exclusion bounds by the normalized union volume.

1. **[Defs.lean](PairOverlaps/Defs.lean)** — Definitions for all 11 library statements, including the 7 selected for comparison.
2. **[Witnesses.lean](PairOverlaps/Witnesses.lean)** — Concrete compiled non-vacuity checks on `stdTriangle2D` and its three edge midpoints (`IsConvexBody`, `baryCoords`, no interior translate, `IsMarkedTriple`).
3. **[Basic.lean](PairOverlaps/Basic.lean)** — Convex geometry, illumination monotonicity, compactness of boundary covers, finiteness of no-lit-triple sets, volume positivity and finiteness, and density-maximum representation of `translateEnvelope`.
4. **[Comb.lean](PairOverlaps/Comb.lean)** — Finite combinatorics, pair-averaging, the Tutte–Berge matching formula, and odd-component decomposition.
5. **[MeasurePass.lean](PairOverlaps/MeasurePass.lean)** — Finite-set approximation and passage from finite sumset bounds to arbitrary interior Borel probability measures.
6. **[FiniteCount.lean](PairOverlaps/FiniteCount.lean)** — Finite-set counting bounds and lower bounds for no-lit-triple boundary families.
7. **[Edmonds.lean](PairOverlaps/Edmonds.lean)** — Section 3 (`Lemma 3.3`): self-contained proof of Edmonds' matching polytope theorem by doubling and tight-odd-cut contraction.
8. **[Triple.lean](PairOverlaps/Triple.lean)** — Section 2 (**Theorem 1.3**, `Lemma 2.1`): diagonal separation, anchor area bound `|C| ≤ 1/2`, planar analogue of `Lemma 2.2` via bounding triangles, row-tip/row-link packing, transverse Fubini, strictness for noncollinear triples, and full noncollinear and collinear affine equality classifications.
9. **[Stability.lean](PairOverlaps/Stability.lean)** — Section 2 and Appendix A (**Theorem 2.3**, `appendix_A_linear_sharpness`, `appendix_A_collinear_stability`): improved determinant bound, planar triple-overlap bound from Theorem 1.3 and grid-tip/bridge slice multiplicity at most `4`, symmetric-difference bound `(4ε + ε²) a ≤ ε + ε² / 4`, `ε / 2` barycentric center stability, truncated-triangle linear sharpness lower bound, and collinear stability upper bound.
10. **[MatchingCriterion.lean](PairOverlaps/MatchingCriterion.lean)** — Section 3 (**Theorem 3.1**, **Corollary 3.2**): equivalence between random illuminable partitions, odd-set inequalities, and reduced tests on 2-connected factor-critical odd sets of size at least `5` containing a marked triple; exact and strict random matchings; product illumination bound and extreme-point antipodal equality.
11. **[Steps.lean](PairOverlaps/Steps.lean)** — Section 4 (`Lemma 4.1`): directed-step bijection and translate-neighborhood transfer lemma.
12. **[ShortPair.lean](PairOverlaps/ShortPair.lean)** — Section 5 (**Theorem 1.2(2)**): odd-set and even `n ≥ 4` pair-overlap bound under at most one short pair, plus strictness for extreme points (`n ≥ 3`).
13. **[Seven.lean](PairOverlaps/Seven.lean)** — Appendices B, C, and F (**Theorem 1.2(1)** weak bound): one-step transfers, finite-set incidence check, and the `n ≤ 7` odd pair-overlap bound `w(T) ≤ (n - 1) / 2` (including the Appendix E local-graph base-rule structure and arrival-classification exports).
14. **[Large.lean](PairOverlaps/Large.lean)** — Appendix D (**Theorem 1.2(3)**): odd pair-overlap bound under the displacement condition with `n ≤ 19` or `< 10`-fold multiplicity.
15. **[Strict.lean](PairOverlaps/Strict.lean)** — Appendix E (**Theorem 1.2(1)** extreme-point strictness): finite-set surplus via the Appendix E local graph and disjoint-orbit modification, yielding `w(T) < (n - 1) / 2` for extreme points of odd size `3 ≤ n ≤ 7`.
16. **[Measures.lean](PairOverlaps/Measures.lean)** — Section 6 (**Theorem 1.4**, `Lemma 6.1`): finite-set passage from finite-set counting overlaps to arbitrary interior Borel probability measures (`card(S) ≤ 8` or at most one short pair).
17. **[Products.lean](PairOverlaps/Products.lean)** — Theorem 1.1 gives the simultaneous matching for up to eight boundary points with no lit triple. Corollary 1.5 gives the volume bound in products. Extreme points give strict matchings and the antipodal equality criterion. For nonempty families as in Theorem 1.4, Theorem 1.6 uses density cells and three-corner sets to characterize when a joint law with the prescribed edge probabilities meets every expected class-count bound. The condition suffices for the illumination bound. Necessity concerns the matching law alone.
18. **[Statements.lean](PairOverlaps/Paper/Statements.lean)** — All 11 library statements delegate to proofs in the modules above. [Comparator](comparator.json) selects seven.

## What the checks mean

- **Lean 4 kernel (`lake build` and `scripts/check.sh`):** Type-checks every module in `PairOverlaps` and `RegistrySolution`, verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean files for forbidden constructs (allowing only the 7 open `:= by sorry` theorem bodies in `RegistryChallenge.lean`), and audits `#print axioms` for every declaration in `CLAIM_MAP.tsv`.
- **Axiom probe (`PrintAxioms.lean`):** Prints the type and logical axiom dependencies of all 11 declarations in `PairOverlaps.Paper`. All 11 depend only on Lean's three standard axioms.
- **Comparator (`lake comparator`):** Independently checks that the 7 selected declarations in `RegistrySolution` match the declarations in `RegistryChallenge.lean` (whose definitions are verbatim copies of `PairOverlaps/Defs.lean`) and use only the permitted axioms. Comparator checks Lean declarations against each other; it does not compare Lean syntax against English prose in the paper.
- **nanoda:** An independent proof checker that re-verifies the exported proof terms of the 7 compared declarations (run both inside `lake comparator` with `enable_nanoda: true` and as a standalone check).

## Reproducing the checks

From the `lean/` directory, after installing Lean via `elan`:

```sh
lake exe cache get
scripts/check.sh
lake env lean PrintAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

The project pins Lean and Mathlib to `v4.37.1`. See `lake-manifest.json` for the full dependency list.
