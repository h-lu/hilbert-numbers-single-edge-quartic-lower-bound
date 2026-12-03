PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE := 1
export SOURCE_DATE_EPOCH := 1796256000
export TZ := UTC
export MPLCONFIGDIR := $(CURDIR)/build/mpl-cache

.PHONY: all pdf figures check replay hashes
all: replay
pdf: paper.pdf
figures: figures/geometry.pdf figures/phase.pdf

build:
	mkdir -p build

figures/geometry.pdf figures/phase.pdf &: figures.py | build
	$(PYTHON) -B figures.py

paper.pdf: paper.tex references.bib figures/geometry.pdf figures/phase.pdf | build
	latexmk -norc -g -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex
	cp build/paper.pdf paper.pdf

check: | build
	$(PYTHON) -B checks/verify.py > build/replay.txt
	diff -u checks/replay.txt build/replay.txt
	$(PYTHON) -B checks/manuscript.py > build/manuscript.txt
	diff -u checks/manuscript.txt build/manuscript.txt

replay: pdf check

hashes:
	sha256sum --check --strict SHA256SUMS
