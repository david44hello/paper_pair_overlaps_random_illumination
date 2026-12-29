<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of the 7 compared theorems. | Passed |
| Comparator | The proved theorems match the 7 Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pair_overlaps_random_illumination/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# One Random Pairing Meets Every Volume Bound at Once When No Direction Illuminates Three of Eight Boundary Points

Dave Goel · [Version 1 of the paper](https://doi.org/10.5281/zenodo.25725111)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pair_overlaps_random_illumination).

**Unconditional proofs.** All 9 numbered main theorems and corollaries of version 1 of the paper, together with 2 Appendix A stability companions (11 declarations in `PairOverlaps.Paper.Statements`), are proved unconditionally in Lean 4 using only Lean's three standard axioms, with no external hypotheses, no custom axioms, no unverified computations, and no third-party Lean libraries beyond Mathlib. This registry package compares the **7 core unconditional main theorems and corollaries** (Theorems 1.1, 1.2, 1.3, 1.4, 1.6, 2.3 and Corollary 1.5) in `RegistryChallenge.lean`; Theorem 3.1, Corollary 3.2, and the two Appendix A companions remain proved unconditionally in `PairOverlaps.Paper.Statements` and are omitted from `RegistryChallenge.lean`.

## Read the statements

[Definitions](PairOverlaps/Defs.lean) · [Main statements](PairOverlaps/Paper/Statements.lean) · [Comparison statements](RegistryChallenge.lean) · [Claim map](CLAIM_MAP.tsv) · [Proof guide](WHAT_TO_READ.md) · [Axiom probe](PrintAxioms.lean)

The 7 compared declarations in `RegistryChallenge.lean` (`PairOverlaps.Paper`):

- **Theorem 1.1** (`theorem_1_1`): For any convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `S ⊆ ∂K` with `card(S) ≤ 8` and no direction illuminating three distinct points of `S`: (1) there exists a random matching on `S` matching every distinct pair `{i, j}` with probability exactly `w_{ij}`, with almost surely compatible matched pairs and `𝔼 N(Y) ≤ V_K(Y)` for every `Y ⊆ S`; (2) if `S ⊆ ext(K)`, there exists a random matching matching every compatible pair with probability strictly above `w_{ij}` and every incompatible pair with probability `0`, satisfying `𝔼 N(Y) ≤ V_K(Y)` for all `Y ⊆ S` and `𝔼 N(Y) < V_K(Y)` whenever `Y` contains a compatible pair.
- **Theorem 1.2** (`theorem_1_2`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), `S ⊆ ∂K` with no lit triple, and `T ⊆ S` of size `n`, `w(T) ≤ (n - 1) / 2` holds under: (1) odd `n ≤ 7` (strict for `n ≥ 3` when `T ⊆ ext(K)`); (2) odd `n` or even `n ≥ 4` with at most one short pair in `T` (strict for `n ≥ 3` when `T ⊆ ext(K)`); or (3) odd `n` with either `n ≤ 19` or `< 10`-fold multiplicity of `int K + i` (`i ∈ T`) and a point `z ∈ T` on no short pair such that every marked triple avoiding `z` has `3(i - j) ∉ int K - int K` for all its pairs.
- **Theorem 1.3** (`theorem_1_3`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and three distinct points `x₁, x₂, x₃ ∈ ℝ^d` with no translate of `{x₁, x₂, x₃}` in `int K`, `w₁₂ + w₁₃ + w₂₃ + a ≤ 1`, the pair sum is strictly less than `1` when the three points are noncollinear, and equality holds if and only if (up to an invertible affine isomorphism and common translation of the centers) `K = Δ × D` with the three edge midpoints at a common `D`-coordinate (noncollinear case) or `K = [0, 1] × D` with `{0, α, 1} × {z₀}` (`0 < α < 1`, `z₀ ∈ D`, collinear case).
- **Theorem 1.4** (`theorem_1_4`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), `S ⊆ ∂K` with no lit triple, and any Borel probability measure `μ` with `μ(int K) = 1`, if `card(S) ≤ 8` or `S` has at most one short pair, there exists a random matching of `S` with edge probabilities `w_μ(x, y)`, almost surely lit classes, and `𝔼 N(Y) ≤ V_μ(Y)` simultaneously for all `Y ⊆ S`.
- **Corollary 1.5** (`corollary_1_5`): For any nonempty finite product `B = ∏_i K_i` of convex bodies (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`) and boundary sets `S_i ⊆ ∂K_i` of size at most `8` with no lit triple, `m_B(Y) ≤ V_B(Y)` for every `Y ⊆ ∏_i S_i`, and if each `S_i ⊆ ext(K_i)` then equality holds if and only if `Y` is pairwise antipodal in `B`.
- **Theorem 1.6** (`theorem_1_6`): In a nonempty finite product of convex bodies `K_i ⊆ ℝ^{d_i}` (`d_i ≥ 1`), nonempty boundary sets `S_i ⊆ ∂K_i` with no lit triple and either `card(S_i) ≤ 8` or at most one short pair, and interior Borel probability measures `μ^{(i)}(int K_i) = 1`: there exists a joint law of factor matchings with marginal edge probabilities `w_{μ^{(i)}}(a, b)` satisfying `𝔼 N(Y) ≤ V_{⊗ μ^{(i)}}(Y)` for every `Y ⊆ ∏_i S_i` if and only if in all but at most one factor the positive translate densities agree almost everywhere; in that case independent factor matchings with almost surely lit classes suffice, and `m_B(Y) ≤ V_{⊗ μ^{(i)}}(Y)` for all `Y ⊆ ∏_i S_i`.
- **Theorem 2.3** (`theorem_2_3`): Under Theorem 1.3 with `a > 0`, `0 ≤ ε ≤ 1`, and `1 - (w₁₂ + w₁₃ + w₂₃) ≤ (1 + ε) a`, there exist an invertible affine isomorphism `Φ`, a convex body `B ⊆ ℝ^{d-2}`, and a common translation `v` such that the relative symmetric difference between `Φ(K)` and `Δ × B` is at most `(4ε + ε²) a ≤ ε + ε² / 4`, the translated center images share identical transverse coordinates, and each of their three barycentric coordinates differs by at most `ε / 2` from the corresponding entry of the respective edge midpoint of `Δ`.

Additional declarations proved unconditionally in `PairOverlaps.Paper.Statements` (not compared in `RegistryChallenge.lean`): `theorem_3_1` (Theorem 3.1), `corollary_3_2` (Corollary 3.2), `appendix_A_linear_sharpness` (Appendix A linear sharpness, omitting the intermediate formulas for `W` and `a` in lines 1242–1243), and `appendix_A_collinear_stability` (Appendix A collinear stability upper bound, omitting the concluding optimality and sharpness remark in lines 1291–1296).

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

To compare the 7 selected declarations against `RegistryChallenge.lean` with `lake comparator` (including bundled `nanoda`):

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

Expected final line: `Your solution is okay!`

Licensed under [CC-BY-NC-SA-4.0](../LICENSE). Copyright (C) Dave Goel 2026–now.
