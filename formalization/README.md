# Lean 4 proof of Theorem 1.1

[Paper (Zenodo)](https://doi.org/10.5281/zenodo.24778732) · [Formal statement](Waterdrop/Statement.lean) · [Kernel-checked theorem](Waterdrop/MainTheorem.lean)

`Waterdrop.main_theorem : Waterdrop.MainStatement` was matched to Theorem 1.1 of the original public 17-page manuscript, revision [`c35d58e`](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/tree/c35d58e86336b4bda6ddd2a51f179f2bb269cd9e). That PDF has SHA-256 `cbb07c0a5e040f76bf5283475ecd59f4c1863eb73100ce679e6552faa0e3fd2e`. The [22-page v1.0.0 manuscript](../paper.pdf) keeps the source text of Theorem 1.1 and equation (1.1) unchanged. Its PDF has SHA-256 `415f08f2010058ab64e822a6e97df70c152ec68e58c9b519bffd0f1a96c6437c`. No Lean proof code changed in this release.

- [Whole-plane positivity](Waterdrop/Dynamics/PlaneRealization.lean): for each degree $D\ge12$, the constructed family realizes the specified nested hyperbolic limit cycles for every sufficiently small positive perturbation. The plane has exactly three equilibria: one inside all the selected cycles and two exterior saddles.
- [Closed-lens positivity](Waterdrop/Dynamics/EquilibriumWitness.lean): the corresponding realization has between three and $D^2$ equilibria in the plane. In both cases, the selected cycles tend to distinct regular energy ovals.
- [Quartic asymptotics](Waterdrop/Allocation/QuarticGrowth.lean): both integer guarantees equal $C_\star D^4+O(D^3)$ with a common remainder bound and the exact algebraic $C_\star$ in the paper.

## Replay

With Elan, Git, curl, patch, ripgrep, Python 3 and GNU coreutils, run from the repository root:

```sh
bash formalization/check.sh --clean
```

The script pins Lean 4.36.0 and the upstream sources, fetches the corresponding Mathlib cache, builds the proof, audits its axiom dependencies and replays the checked modules. The [axiom audit](Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions runs this check only when manually requested.

## Dependency provenance

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) supply analysis, winding and polynomial facts.
- The pinned [quartic companion](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/73b99b9b0e9de810eb5eb2ce2385637cd2f86519/formalization) and [ODE library](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/tree/45c42d03ac134216ecc9f448831e73edfd129331) supply first-return and dynamical tools. The checked [compatibility patch and upstream license](vendor/quartic/) are included.
- The [vendored interval evaluator](vendor/sparse/SparseLienard/Interval.lean) exactly matches the [public Sparse Liénard formalization](https://github.com/h-lu/sparse-lienard-limit-cycles-public/tree/604f283a7bb5ab75711f6515ce12a416950fe45e/formalization) and retains its [Apache-2.0 license](vendor/sparse/LICENSE).
