<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of all 11 compared theorems. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pair_overlaps_random_illumination/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# One Random Pairing Meets Every Volume Bound at Once When No Direction Illuminates Three of Eight Boundary Points

Dave Goel · [Version 1 of the paper](https://doi.org/10.5281/zenodo.25725111)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pair_overlaps_random_illumination).

**Unconditional proofs.** All 9 numbered main theorems and corollaries of version 1 of the paper, together with 2 Appendix A stability companions (11 compared declarations in total), are proved unconditionally in Lean 4 using only Lean's three standard axioms, with no external hypotheses, no custom axioms, no unverified computations, and no third-party Lean libraries beyond Mathlib. In Appendix A, `appendix_A_linear_sharpness` proves the lower bound and slack formula without separately stating the intermediate formulas for `W` and `a` (lines 1242–1243), and `appendix_A_collinear_stability` formalizes the collinear stability upper bound without the concluding optimality and sharpness remark (lines 1291–1296).

## Read the statements

[Definitions](PairOverlaps/Defs.lean) · [Main statements](PairOverlaps/Paper/Statements.lean) · [Comparison statements](RegistryChallenge.lean) · [Claim map](CLAIM_MAP.tsv) · [Proof guide](WHAT_TO_READ.md) · [Axiom probe](PrintAxioms.lean)

All 11 compared declarations live in `PairOverlaps.Paper`:

- **Theorem 1.1** (`theorem_1_1`): For any convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `S ⊆ ∂K` with `card(S) ≤ 8` and no direction illuminating three distinct points of `S`: (1) there exists a random matching on `S` matching every distinct pair `{i, j}` with probability exactly `w_{ij}`, with almost surely compatible matched pairs and `𝔼 N(Y) ≤ V_K(Y)` for every `Y ⊆ S`; (2) if `S ⊆ ext(K)`, there exists a random matching matching every compatible pair with probability strictly above `w_{ij}` and every incompatible pair with probability `0`, satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S` and `𝔼 N(Y) < V_K(Y)` whenever `Y` contains a compatible pair.
- **Theorem 1.2** (`theorem_1_2`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), `S ⊆ ∂K` with no lit triple, and `T ⊆ S` of size `n`, `w(T) ≤ (n - 1) / 2` holds under: (1) odd `n ≤ 7` (strict for `n ≥ 3` when `T ⊆ ext(K)`); (2) odd `n` or even `n ≥ 4` with at most one short pair in `T` (strict for `n ≥ 3` when `T ⊆ ext(K)`); or (3) odd `n` with either `n ≤ 19` or `< 10`-fold multiplicity of `int K + i` (`i ∈ T`) and a point `z ∈ T` on no short pair such that every marked triple avoiding `z` has `3(i - j) ∉ int K - int K` for all its pairs.
- **Theorem 1.3** (`theorem_1_3`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and three distinct points `x₁, x₂, x₃ ∈ ℝ^d` with no translate of `{x₁, x₂, x₃}` in `int K`, `w₁₂ + w₁₃ + w₂₃ + a ≤ 1`, the pair sum is strictly less than `1` when the three points are noncollinear, and equality holds if and only if (up to an invertible affine isomorphism and common translation of the centers) `K = Δ × D` with the three edge midpoints at a common `D`-coordinate (noncollinear case) or `K = [0, 1] × D` with `{0, α, 1} × {z₀}` (`0 < α < 1`, `z₀ ∈ D`, collinear case).
- **Theorem 1.4** (`theorem_1_4`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), `S ⊆ ∂K` with no lit triple, and any Borel probability measure `μ` with `μ(int K) = 1`, if `card(S) ≤ 8` or `S` has at most one short pair, there exists a random matching of `S` with edge probabilities `w_μ(x, y)`, almost surely lit classes, and `𝔼 N(Y) ≤ V_μ(Y)` simultaneously for all `Y ⊆ S`.
- **Corollary 1.5** (`corollary_1_5`): For any nonempty finite product `B = ∏_i K_i` of convex bodies (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`) and boundary sets `S_i ⊆ ∂K_i` of size at most `8` with no lit triple, `m_B(Y) ≤ V_B(Y)` for every `Y ⊆ ∏_i S_i`, and if each `S_i ⊆ ext(K_i)` then equality holds if and only if `Y` is pairwise antipodal in `B`.
- **Theorem 1.6** (`theorem_1_6`): In a nonempty finite product of convex bodies `K_i ⊆ ℝ^{d_i}` (`d_i ≥ 1`), nonempty boundary sets `S_i ⊆ ∂K_i` with no lit triple and either `card(S_i) ≤ 8` or at most one short pair, and interior Borel probability measures `μ^{(i)}(int K_i) = 1`: a joint law of factor matchings with marginal edge probabilities `w_{μ^{(i)}}(a, b)` satisfying `𝔼 N(Y) ≤ V_{⊗ μ^{(i)}}(Y)` for every `Y ⊆ ∏_i S_i` exists if and only if in all but at most one factor the positive translate densities agree almost everywhere; in that case independent factor matchings with almost surely lit classes suffice, and `m_B(Y) ≤ V_{⊗ μ^{(i)}}(Y)` for all `Y ⊆ ∏_i S_i`.
- **Theorem 2.3** (`theorem_2_3`): Under Theorem 1.3 with `a > 0`, `0 ≤ ε ≤ 1`, and `1 - (w₁₂ + w₁₃ + w₂₃) ≤ (1 + ε) a`, there exist an invertible affine isomorphism `Φ`, a convex body `B ⊆ ℝ^{d-2}`, and a common translation `v` such that the relative symmetric difference between `Φ(K)` and `Δ × B` is at most `(4ε + ε²) a ≤ ε + ε² / 4`, the translated center images share identical transverse coordinates, and each of their three barycentric coordinates differs by at most `ε / 2` from the corresponding entry of the respective edge midpoint of `Δ`.
- **Appendix A — Linear Sharpness** (`appendix_A_linear_sharpness`): For `0 < η ≤ 1/4`, the truncated triangle `K_η` with the three edge midpoints is a convex body with no interior translate of the midpoints, `a > 0`, slack ratio `ε := (1 - W - a) / a` equal to `2η² / (1/4 - η²)`, and relative symmetric difference at least `η² / 400 ≥ 3ε / 12800` from every planar triangle.
- **Appendix A — Collinear Stability** (`appendix_A_collinear_stability`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and points `x₁ ≠ x₃`, `x₂ = (1 - α) x₁ + α x₃` (`0 < α < 1`), such that no translate of `{x₁, x₂, x₃}` lies in `int K`, with `β = min(α, 1 - α)` and `1 - W < 2β`, there exist an invertible affine isomorphism `Φ` sending `x₃ - x₁` to `(1, 0)` and a convex body `B ⊆ ℝ^{d-1}` such that the relative symmetric difference between `Φ(K)` and `[0, 1] × B` is at most `(1 - W) / (2β)`.
- **Theorem 3.1** (`theorem_3_1`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `S ⊆ ∂K` with no lit triple: (1) a random illuminable partition satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S` exists if and only if every odd `T ⊆ S` satisfies `w(T) ≤ (card(T) - 1) / 2`; (2) this is equivalent to the reduced tests on 2-connected factor-critical odd subsets `T ⊆ S` of size at least `5` containing a marked triple; (3) when these tests hold, there is a compatible random matching with edge probabilities `w_{ij}` and `𝔼 N(Y) ≤ V_K(Y)`; (4) for `S ⊆ ext(K)` with strict reduced tests, there is a strict random matching with edge probabilities strictly exceeding `w_{ij}` on compatible pairs and `0` on incompatible pairs, giving `𝔼 N(Y) < V_K(Y)` on every subset with a compatible pair.
- **Corollary 3.2** (`corollary_3_2`): On a nonempty finite product `B = ∏_i K_i` of convex bodies (`d_i ≥ 1`) and boundary sets `S_i ⊆ ∂K_i` with no lit triple satisfying Theorem 3.1's reduced odd-set tests, `m_B(Y) ≤ V_B(Y)` for every `Y ⊆ ∏_i S_i`, and whenever the coordinate projections of `Y` are extreme points passing all reduced tests strictly, equality holds if and only if `Y` is pairwise antipodal in `B`.

## How to verify

Install Lean 4 via `elan` (the package pins Lean `v4.37.1` and Mathlib `v4.37.1` in `lean-toolchain` and `lake-manifest.json`). From this `lean/` directory, run:

```sh
lake exe cache get
scripts/check.sh
lake env lean PrintAxioms.lean
```

Expected final output of `scripts/check.sh`:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the proved declarations against `RegistryChallenge.lean` with `lake comparator` (including bundled `nanoda`):

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

Expected final line: `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
