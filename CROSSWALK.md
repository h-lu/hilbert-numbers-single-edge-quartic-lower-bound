# Theorem 1.1 and the Lean statement

## Source and scope

Haibo Lu, *A quartic lower bound for nested hyperbolic limit cycles from a single polynomial edge*. The references below use the [22-page paper](paper.pdf) and its [supplement](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/blob/809b2aa90d4c921990599f9c3944183c4d275117/supplement.tex), [DOI 10.5281/zenodo.24818843](https://doi.org/10.5281/zenodo.24818843). The public [baseline](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/tree/809b2aa90d4c921990599f9c3944183c4d275117) contains both this text and the full proof. The earlier [17-page text](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/tree/c35d58e86336b4bda6ddd2a51f179f2bb269cd9e), [DOI 10.5281/zenodo.24778732](https://doi.org/10.5281/zenodo.24778732), supplied the original formal target.

| Item | SHA-256 |
|---|---|
| 17-page PDF | `cbb07c0a5e040f76bf5283475ecd59f4c1863eb73100ce679e6552faa0e3fd2e` |
| 22-page PDF | `415f08f2010058ab64e822a6e97df70c152ec68e58c9b519bffd0f1a96c6437c` |
| Both TeX sources, th:main | `dd77a21392a04b8d11040519e238a0ec0c62873118bc84723ca1d95aeeb4eff9` |
| Both, eq:cubic | `564350e517220bf95c079615f8bcd539e004cf484b97e54a5c7d49458b714607` |
| Both, eq:rowcount | `e526a7582083cf2d4e44c9716e60098fb0081772a4ddfb73de43013b5794ce6c` |
| Both, eq:integer | `948451da266365f079ebd7c441781edb3852dd78ace11ec33faabee217b49556` |

The TeX hashes include the named environment from its opening backslash through the closing brace of its end command, without a final newline. The environments agree byte for byte. The new (4.3) counts crossings in one window. The sum formerly numbered (4.3) is now **(4.4)**. Source comments with the former number refer to the same sum.

## Independent comparison

[Challenge.lean](Challenge.lean) imports Mathlib alone. It includes the definitions needed to read the claims, including the definitions from the first-return libraries. [Solution.lean](Solution.lean) exports the original proved declarations under the same names. Every statement slot in the Challenge is named in [comparator.json](comparator.json). There are no unspecified definition values. Names in both tables below have the prefix `Waterdrop.` unless another namespace is indicated.

| Paper | Compared theorem | Content |
|---|---|---|
| Theorem 1.1 in full | [main_theorem](Waterdrop/MainTheorem.lean) | Unconditional `MainStatement`, with both constructions and the uniform quartic estimate. |
| Hyperbolicity following Theorem 1.1 | [HyperbolicReturn.limitCycle](Waterdrop/Statement.lean) | The signed return criterion implies an isolated periodic orbit with nonzero divergence integral. |
| §5, (5.4) | [Allocation.guarantee_isGreatest](Waterdrop/Allocation/Feasible.lean) | The computed natural number attains and bounds all admissible integer row counts, without a cutoff in the asserted maximum. |
| §5, feasibility | [Allocation.two_le_guarantee](Waterdrop/Allocation/Feasible.lean) | Both maxima are at least two for every degree from 12 on. |
| (1.1), sign analysis after (5.6) | [Allocation.cubic_isolation](Waterdrop/Allocation/Coefficient.lean) | Existence in a rational interval of width 10⁻²⁰ and the signs on either side of that root. |
| (1.1), root interval | [Allocation.zStar_interval](Waterdrop/Allocation/Coefficient.lean) | The chosen root belongs to (1/6, 1/5). |
| (1.1), uniqueness | [Allocation.cubic_unique](Waterdrop/Allocation/Coefficient.lean) | On [1/6, 1/5], vanishing of the cubic is equivalent to equality with this root. |

## Quantifiers and definitions

* [MainStatement](Waterdrop/Statement.lean) quantifies over natural degrees D ≥ 12, hence all integers in the specified range. The two constructors of `Region` exhaust ν = 2 (plane) and ν = 1 (closed lens). Each pair (D, ν) has its own witnesses.
* [Family](Waterdrop/Dynamics/Field.lean) consists of four bivariate rational polynomials H, S, U, V. The vector field is S(Hᵧ, −Hₓ) + ε(U,V) after extending coefficients to ℝ. `Realization` fixes the family, lower graph, center, positive threshold, distinct energy labels and a family of cycles before varying ε over the entire open real interval. `FieldDegree` takes the maximum total degree and requires equality to D.
* `PeriodLens` uses a C² bottom graph on [−1,1] below the open chord with common endpoints. The open lens is homeomorphic to an open rectangle by normalizing each vertical fiber. Removing the center gives an annulus. The center is a fixed point with strict maximum energy. Positivity in the lens and the strict maximum put every other point on an intermediate level. Each such full level is a periodic Jordan oval with nonzero gradient. `SpeedPositive` includes the boundary in the closed-lens case.
* `Fin (Allocation.guarantee D r)` labels a selection. Injective orbit sets guarantee at least that many cycles. Distinct fixed energies lie strictly between zero and the maximum, and the Hausdorff distances of corresponding cycles to their regular levels tend to zero from the right. These are nonempty compact sets on the relevant interval.
* `Hilbert16.SeparatrixGap.SignedSection` has a smooth inverse coordinate on its image. `QuarticCompanion.IsSignedReturn` imposes transversality, an open domain, C¹ hit times and endpoints and the actual ODE throughout each closed flight. `PlanarDynamics.IsFirstReturn` excludes earlier positive hits. At a fixed point of the coordinate return, `HyperbolicReturn` requires multiplier modulus different from one and specifies the complete one-turn image.
* `PlanarDynamics.OneNest` requires pairwise disjointness and strict comparability by inclusion of the unique bounded complementary components containing q. `NestAt` intersects each component with the entire real equilibrium set and gets exactly {q}. The two other specified points are distinct equilibria with negative Jacobian determinant outside both the curves and their interiors. For ν = 2 these three points exhaust the equilibrium set. For ν = 1 the set is finite with cardinality in [3,D²]. The three points may depend on ε.
* [Integer.lean](Waterdrop/Allocation/Integer.lean) computes the bounds using signed budgets. `traceBudget` includes the triangular deficit in (5.1). `parameters` uses capped multiplicities 2 and 3 and moment multiplicities 3 and 4, the correction indicator, degree loss and the ceiling and parity adjustment in (5.2). `admissible` checks all exclusions and (5.3), including the speed tests at 0, 1, 2 and trace tests from 1 through L. `marked` and `rowCount` implement (4.4). The condition νm ≤ r forces m ≤ D. `guarantee_isGreatest` and `two_le_guarantee` rule out a spurious maximum from truncation, an empty list or the initial zero.
* `Allocation.zStar` uses the witness of the compared isolation theorem. Horner evaluation of `cubic` gives 12377z³ − 6213z² + 1006z − 52. Evaluating `triple` at that root gives (12377z⁴ − 8284z³ + 2012z² − 208z + 8)/64 exactly. `UniformQuarticGrowth` chooses K > 0 and D₀ before quantifying over D ≥ D₀ and both regions. It bounds the absolute error by KD³. The equivalence with separate constants is `uniformQuarticGrowth_iff`.

## Proof correspondence

These entries locate the existing proof steps used for Theorem 1.1. The six supporting comparisons above make key definitions auditable. The remaining intermediate declarations are available in the source and the project audit.

| Passage | Lean declarations | What the proof uses |
|---|---|---|
| (2.1)–(2.2), Lemma 2.1, A.1 | `Pencil.contour_eq`, `Pencil.uniform_configuration`, `Pencil.admissible_pole_windows` | Separated root locations on common windows, with simplicity and exhaustion. |
| (3.1)–(3.3), Proposition 3.1 | `Pencil.actual_projection`, `Projection.highest_eq_top`, `Projection.highest_degree_iff`, `Pencil.WindowRoots.logarithmic_period` | Hermite projection, top principal parts and the logarithmic correction. |
| Lemma 3.2, (3.4)–(3.6), A.2 | `SeparatedMoments.separated_real_nodes`, `Pencil.signedWeight_separation`, `Pencil.admissible_degree_saving` | The centered system, separated weights and the degree saving for the actual rows. |
| (4.1)–(4.2), B | `Pencil.WindowRoots.residue_sum`, `Pencil.movingResidue_normalization`, `Pencil.admissible_dominant_period` | The differentiated residue limit on the chosen windows. |
| (4.3)–(4.4) | `Pencil.admissible_period_crossings`, `Pencil.windowOrder_accounting`, `Pencil.admissible_crossing_card`, `Pencil.guarantee_period_crossings` | Simple zeros in disjoint brackets, summation and specialization to a maximizing row. |
| (4.5), Lemmas C.1–C.2 | `Pencil.axisRemainder_decay`, `Pencil.WindowRoots.axis_integral_eq_contour`, `ChordKernel.momentMatrix_det_limit`, `ChordKernel.rational_chord`, `Pencil.guarantee_two_edge_comparison` | A common real-axis cutoff and polynomial, with the oriented chord contribution. |
| Proposition 4.1, (4.6)–(4.7), D.1–D.4 | `Lens.energy_geometry`, `Lens.EnergyGeometry.periodLens`, `TracePowers.card_eq_traceBudget`, `Pencil.admissible_bottom_numerator`, `Lens.SpeedBarrier.graph_speed`, `Lens.SpeedBarrier.regional_positive`, `Pencil.guarantee_boundary_witness` | Period lens, trace and speed construction including Lemmas D.1–D.2 and the boundary comparison for the selected data. |
| §4, passage to positive levels and correction | `Lens.ChordExtension.uniform_stokes`, `Pencil.guarantee_variation_witness`, `Pencil.guarantee_correction_witness` | Lifting signs and derivative bounds to positive energy, preserving them under the rational corrections. |
| §4, Lemma E.1 | `Lens.Parameters.energy_degrees`, `Lens.SpeedBarrier.substituted_speed_degrees`, `Pencil.allocated_raw_degrees`, `Pencil.guarantee_exact_degree_witness` | Degree control through substitution and exact degree on a common interval. |
| §4, returns and nesting | `Lens.EnergyGeometry.compact_first_returns`, `Lens.SectionReturns.uniform_first_variation`, `Lens.SectionReturns.CycleBranches.oneNest`, `Pencil.guarantee_return_witness` | Genuine first hits, uniform first variation and nested hyperbolic branches. |
| §4, closed-lens count | `Family.equilibria_bezout`, `EquilibriumContinuation.place_cycles`, `Pencil.guarantee_equilibrium_witness`, `closedLens_realization` | A degree-product bound, continuation and placement of the equilibria. |
| §4, Lemma E.2 and plane count | `Lens.plane_global_critical`, `Lens.Parameters.power_direction_gap`, `Pencil.RawDegrees.plane_exterior`, `Pencil.plane_global_witness`, `plane_realization` | Exclusion at infinity and exact global equality for the same perturbed field. |
| (5.1)–(5.4) | `Allocation.uniform_two_admissible`, `Allocation.admissible_m_le`, `Allocation.guarantee_isGreatest`, `Allocation.finite_guarantees` | Feasibility for every degree, the finite search and checks at 12 and 28. |
| (5.5)–(5.6), F | `Allocation.BudgetPoint.count_error`, `Allocation.objective_le`, `Allocation.maximum_upper`, `Allocation.Rounded.eventually_admissible`, `Allocation.maximum_lower`, `uniform_quartic_growth` | Uniform discrete error, upper bound over all four rules and a matching rounded lower bound. |
| Theorem 1.1 | `main_theorem` | Combines both realizations with the uniform estimate. |

The comparison covers the entire numbered main theorem. Rational specialization and the two counting consequences are also present in [Consequences.lean](Waterdrop/Dynamics/Consequences.lean), as `Realization.rational_witness` and `counting_corollaries` using the realization or main statement. They are outside the seven selected declarations. The proof uses uniform C¹ convergence to obtain a common threshold. It does not need a specific linear error rate or a formula for the threshold. No independent claim is made for every auxiliary estimate, the topological identification of the auxiliary contour interior, the separate small-γ tail-root expansion, the supplementary rounded slope 5/28 construction, or any numerical script. The construction uses one curved edge and a chord internally. Theorem 1.1 states the existence and counting properties of the resulting fields.
