# A quartic lower bound for nested hyperbolic limit cycles from a single polynomial edge

**Haibo Lu · Shanghai Institute of Technology**

[GitHub paper snapshot (PDF, 22 pages)](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24818843) · [Lean 4 formalization](formalization/README.md) · [Source and certificates](artifacts/waterdrop-source.tar.gz)

**Waterdrop construction:** one curved polynomial edge gives a quartic lower bound for nested hyperbolic limit cycles that all enclose the same equilibrium. Theorem 1.1 is checked in Lean 4.

For each integer $D\ge12$, the paper gives rational polynomial fields $X_0,Z$ and one threshold for each constructed pair. Every sufficiently small positive $\varepsilon$ gives a field $X_0+\varepsilon Z$ of exact degree $D$ with a nest of hyperbolic limit cycles. Every selected cycle encloses the same single equilibrium.

A speed positive on the whole plane gives exactly three equilibria, including two exterior saddles. A speed positive on the closed period lens gives between three and $D^2$ equilibria, again with two exterior saddles. Both integer guarantees have leading coefficient $C_\star=0.0067108967366808\ldots$ at order $D^4$. Equation (1.1) defines it algebraically. Section 5 gives the integer formula and proves feasibility for every degree in the theorem.

The construction uses separated root scales and a single curved polynomial edge. A different moving pole dominates on each input window. The straight chord approximates the negative of one common polynomial in the return integral. The introduction compares this mechanism with Lundberg’s moving disk root and polynomial shear, and distinguishes their equilibrium hypotheses.

## Paper and reproduction materials

- [English paper, including the proof supplement](paper.pdf)
- [Main LaTeX source](paper.tex), [supplement](supplement.tex) and [BibTeX](references.bib)
- [Figure source](figures.py) and vector diagrams of the [lens and contour](figures/geometry.pdf) and [moving roots](figures/crossings.pdf)
- [Certificate guide](evidence/certificates.md), [recorded output](evidence/replay.txt) and [checks](checks/)

## Lean 4 formalization

[Theorem 1.1](formalization/Waterdrop/MainTheorem.lean) has been formalized and kernel-checked in Lean 4 for both positivity classes, including the shared quartic coefficient and cubic-order remainder. Theorem 1.1 and the defining equation for $C_\star$ are unchanged from the manuscript revision used for the Lean statement. See the [formal statement, version mapping and replay instructions](formalization/README.md). The badge follows the latest manually triggered Lean run on `main`; it does not request a new run.

[![Lean proofs (latest manual run on main)](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/actions/workflows/lean.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/h-lu/hilbert-numbers-single-edge-quartic-lower-bound/actions/workflows/lean.yml?query=branch%3Amain+event%3Aworkflow_dispatch)

## Build and replay

The checked environment used 64-bit CPython 3.14.4. The Python dependencies, including the font-subsetting library used by the vector plots, are pinned in [requirements.txt](requirements.txt). The paper uses pdfLaTeX, BibTeX, AMS-LaTeX, Latin Modern, geometry, graphicx and hyperref. The commands below also use pip 22.3 or later, GNU Make 4.3 or later, latexmk, diff and sha256sum. Building the archive uses GNU tar and gzip.

Run in the extracted `waterdrop` directory. The archive contains the sources and recorded certificate output. The build creates the paper and both diagrams. A virtual environment keeps the Python packages local.

```sh
python3 -m venv --without-pip .venv
python3 -m pip --python .venv/bin/python install -r requirements.txt
make source-hashes
make -B replay PYTHON=.venv/bin/python
make hashes
```

`make source-hashes` checks the supplied sources. `make -B replay` regenerates both vector figures, builds `paper.pdf` with BibTeX, runs the rational and Arb checks, and compares their full output with the transcript. `make hashes` then checks all source and output hashes. Build intermediates go in `build/`. `make check` runs the certificates alone. `make package` creates `artifacts/waterdrop-source.tar.gz` from the sources, certificate materials and manifest. The rebuild uses relative paths and requires no Git checkout. Matching PDF bytes also depends on the TeX, font and plotting versions.

The proof constructs cycles by continuing simple zeros to fixed points of genuine first returns. The separate finite certificates check polynomial identities, root enclosures, window counts and sample degree calculations.
