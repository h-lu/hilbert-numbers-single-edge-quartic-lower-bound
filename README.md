# A quartic lower bound for nested hyperbolic limit cycles from a single polynomial edge

**Haibo Lu**

This repository contains the paper and reproducibility materials for a single-edge construction of nested hyperbolic limit cycles in planar polynomial vector fields. The result concerns the second part of Hilbert’s sixteenth problem.

## Main result

For every integer $D\ge 12$, the paper constructs rational-coefficient polynomial vector fields $X_0$ and $Z$ such that, for every sufficiently small positive $\varepsilon$, the field $X_0+\varepsilon Z$ has total degree exactly $D$ and at least $N(D)$ hyperbolic limit cycles in a single nest, where

$$
N(D)=\frac{57}{20000}D^4+O(D^3).
$$

The bound guarantees 25 cycles at degree 12 and 1,173 at degree 28. All the selected cycles surround the same equilibrium, and the only other equilibria are two exterior saddles.

The construction uses an auxiliary complex contour to compute residues from the curved edge of a lens-shaped period annulus. The resulting simple zeros are transferred to positive-energy ovals and then to fixed points of the actual first-return map.

- [Paper (PDF)](paper.pdf)
- [LaTeX source](paper.tex) and [bibliography](references.bib)
- [Reproducibility scripts and recorded outputs](checks/)

## Reproduce the checks

Install Python 3 with `sympy`, `python-flint`, `numpy`, and `matplotlib`. To rebuild the figures and paper, also install GNU Make, `latexmk`, pdfLaTeX and BibTeX (for example through TeX Live).

```sh
python3 -m pip install sympy python-flint numpy matplotlib
make check
make -B replay
```

`make check` runs the exact algebra and interval checks and compares their output with the checked-in transcripts. `make -B replay` also regenerates the figures and PDF. To check the integrity of the archived files before rebuilding, run `make hashes`. PDF bytes after rebuilding can differ with toolchain versions.

The general lower bound, including the guarantee at degree 28, is established by the analytical proof. The scripts check selected algebraic steps, the counting formula and a finite residue certificate; they do not numerically integrate or certify all 1,173 actual limit cycles.

**Keywords:** Hilbert numbers, Hilbert’s sixteenth problem, planar polynomial vector fields, nested limit cycles, quartic lower bound, first-return maps, residue calculus.
