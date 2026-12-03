PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE := 1
export SOURCE_DATE_EPOCH := 1796256000
export FORCE_SOURCE_DATE := 1
export TZ := UTC
export MPLCONFIGDIR := $(CURDIR)/build/mpl-cache

FIGURES := figures/geometry.pdf figures/crossings.pdf
SOURCES := Makefile README.md requirements.txt paper.tex supplement.tex references.bib figures.py
CHECKS := checks/verify.py checks/pencil.py checks/physical.py evidence/certificates.md evidence/replay.txt
PACKAGE := artifacts/waterdrop-source.tar.gz

.PHONY: all pdf figures check replay source-hashes hashes package
all: replay
pdf: paper.pdf
figures: $(FIGURES)

build:
	mkdir -p build

$(FIGURES) &: figures.py | build
	$(PYTHON) -B figures.py

paper.pdf: paper.tex supplement.tex references.bib $(FIGURES) | build
	latexmk -norc -g -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex
	cp build/paper.pdf paper.pdf

check: | build
	$(PYTHON) -B -W error checks/verify.py > build/replay.txt
	diff -u evidence/replay.txt build/replay.txt

replay: pdf check

source-hashes: $(SOURCES) $(CHECKS) SHA256SUMS
	awk '$$2 !~ /[.]pdf$$/' SHA256SUMS | sha256sum --check --strict

hashes:
	sha256sum --check --strict SHA256SUMS

package: source-hashes
	mkdir -p artifacts
	tar --sort=name --mtime=@$(SOURCE_DATE_EPOCH) --owner=0 --group=0 --numeric-owner --mode=0644 \
		--transform='s,^,waterdrop/,' -czf $(PACKAGE) \
		$(SOURCES) $(CHECKS) SHA256SUMS
