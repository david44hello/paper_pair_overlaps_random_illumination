# One Random Pairing Meets Every Volume Bound at Once When No Direction Illuminates Three of Eight Boundary Points

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/KWRDJ.KHLNT  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25725111  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25725110

## Abstract

Let $K$ be a convex body in $\mathbb{R}^d$ and let $S$ be a set of at most eight boundary points of $K$ such that no direction illuminates three of them. We prove that there is one random pairing of $S$ that satisfies all volume bounds for illumination at once: any two points are paired with probability exactly equal to the volume of the intersection of the two corresponding translates of $K$, divided by the volume of $K$, paired points are always illuminated by a common direction, and for every subset $Y$ of $S$ the expected number of pairs and single points that meet $Y$ is at most the volume of $K+Y$ divided by the volume of $K$. The main step is an inequality for these overlaps: on every odd number $n\le7$ of the points, the sum of all pair overlaps is at most $(n-1)/2$, and it is strictly smaller for $n\ge3$ if the points are extreme points of $K$. For three distinct translates of $K$ we prove a sharp form: if no translate of the three centers lies in the interior of $K$, then the three pair overlaps and the common overlap add up to at most one. We determine all equality cases and prove stability. The random pairing exists for every probability measure on the interior of $K$ in place of normalized volume. In finite products of such families, every set of target points can be illuminated by at most as many directions as its volume ratio, and for extreme points equality holds exactly when no direction illuminates two of the targets.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_pair_overlaps_random_illumination/tree/main/lean

Complete formalization for version 1 of the paper: Lean proves all 9 numbered main theorems and corollaries of version 1 together with 2 Appendix A stability companions in 11 comparison statements (11 direct, 0 conditional) using only Lean's three standard axioms, verified against their stated Lean declarations with `lake comparator` and independently checked with `nanoda`. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. In Appendix A, `appendix_A_linear_sharpness` proves the lower bound and slack formula without separately stating the intermediate formulas for `W` and `a`, and `appendix_A_collinear_stability` formalizes the collinear stability upper bound without the concluding optimality and sharpness remark. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pair_overlaps_random_illumination/

## Contents

- `paper/pair_overlaps_random_illumination_v1.pdf`: the paper (v1, 28 pages).
- `paper/pair_overlaps_random_illumination_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pair_overlaps_random_illumination/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pair_overlaps_random_illumination/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 18:25:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982046** (`2026-12-28 18:41:45 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_pair_overlaps_random_illumination/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_pair_overlaps_random_illumination/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (33 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 16:05:13 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
