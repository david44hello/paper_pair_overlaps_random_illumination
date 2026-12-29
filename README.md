# One Random Pairing Meets Every Volume Bound at Once When No Direction Illuminates Three of Eight Boundary Points

Dave Goel

[Version 1 of the paper](https://doi.org/10.5281/zenodo.25725111) proves that for any convex body `K` in `ℝ^d` (`d ≥ 1`) and any set `S` of at most eight boundary points with no direction illuminating three of them, there exists a single random pairing matching every pair with probability equal to its normalized translate overlap `w_{ij}`, with almost surely compatible matched pairs and simultaneous expected class-count bounds `𝔼 N(Y) ≤ V_K(Y)` for all subsets `Y ⊆ S` (and for extreme points, a strict random pairing). The paper also establishes odd pair-overlap inequalities, the sharp three-translate inequality with full equality classification and quantitative stability, arbitrary interior probability measure extensions, the reduced odd-set criterion via 2-connected factor-critical sets, and finite-product illumination bounds with antipodal equality characterization for extreme points.

What is in this repository:

- [lean/](lean/README.md) — Lean 4 formalization of all 9 numbered main results and 2 Appendix A stability companions (with the 7 core unconditional main theorems compared in `RegistryChallenge.lean`), claim map, and verification scripts.

Licensed under [CC-BY-NC-SA-4.0](LICENSE). Copyright (C) Dave Goel 2026–now.
