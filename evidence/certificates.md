# Finite certificates

Section 5 of the paper defines the integer guarantee. In the transcript, **uniform** means the allocations with multiplicities 2 and 3 and no moment correction. **Combined** takes the maximum of the uniform and moment allocations. G denotes positivity on the plane and L positivity on the closed lens. These columns refer to the same degree budgets as the theorem.

## What each calculation checks

| $D$ | Speed region | $m,n,L$ | $q_\star,k,\iota$ | Number of windows | Crossings for this allocation |
|---:|---|---|---|---:|---:|
| 28 | Plane | 4, 23, 3 | 87, 10, 1 | 24 | 2611 |
| 28 | Closed lens | 4, 23, 3 | 96, 3, 1 | 24 | 2946 |
| 25 | Closed lens | 2, 14, 4 | 37, 4, 1 | 15 | 882 |

The degree-25 entry exercises the fifth input coefficient. The maximum over all the degree-25 lens allocations is 1752.

1. [Integer budgets and rational moments](../checks/verify.py). SymPy polynomial identities and rational Sturm counts check the cubic defining $C_\star$, the competing allocations and the rational value at $5/28$. The two node-count rules are evaluated at the tabulated degrees. A rational linear solve constructs the monic numerator. An independent cardinal-interpolation calculation verifies the solution. The Hermite divisibility, real highest remainder, individual moments, first surviving moment, and full highest coefficient are checked coefficient by coefficient.
2. [Finite complex pencils](../checks/pencil.py). Here $\eta=2^{-4096}$, $\gamma=2^{-16384}$, $\tau=2^{-16000000}$ and $K=2^{8700}$. For every window, inequalities on the complex parameter strip $|\Re u|\le257,\ |\Im u|\le1/2$ put a scaled moving root in a disk of radius $2^{-8000000}$ about its linear limit. The side tests and the remaining lower roots are controlled on the real windows, also at zero input. Arb enclosures bound the norm of the centered moment system and the polynomial ratio on the root disks. The product estimates in the scaled residue formula and a Cauchy derivative bound give errors below $2^{-2200}$ and $2^{-2197}$ for the normalized sum and its derivative. In addition, the code evaluates the differentiated rational pencil at $u=1/4$ in every window. Floating-point cotangents propose dyadic brackets. Gaussian-integer powers test their endpoint signs, and rational inequalities bound the derivative on each entire bracket. Arb also checks invertibility of the chord kernel at $\xi=1$ for orders 20, 25 and 24. The very large exponents printed for the sign margin and real-axis cutoff record conservative choices in the integral estimates.
3. [Physical polynomial checks](../checks/physical.py). Separate exact assemblies use moderate rational parameters $\tau=1/2,\ \eta=1/64,\ \gamma=1/256,\ M=2,\ \alpha=1/16,\ \theta=2^{-20}$. They test each lifted one-form modulo the actual edge equation, the speed blocks, two transverse chord intersections, the relevant critical-point counts and the displacement identity after energy substitution. The degrees $(\deg H,\deg S,\deg X)$ are $(5,24,28),(5,24,28),(3,22,25)$. The sample uses $t=8H$ and evaluates the assembled field at $\varepsilon=1$ for these algebra tests. The existence proof chooses the later physical parameters in order, then one $\sigma$ and one $\varepsilon_0$ for the entire selected nest.

The analytical proof in the PDF covers all admissible allocations. The programs do not integrate trajectories, compute individual return multipliers, or provide a numerical value of the final perturbation threshold. [Full recorded output](replay.txt)
