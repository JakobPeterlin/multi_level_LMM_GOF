# Asymptotic calibration of projected residual processes in multilevel linear mixed models

Jakob Peterlin, Institute for Biostatistics and Medical Informatics, Faculty of Medicine, University of Ljubljana

This repository holds the sources of the paper and of its Supplementary Information, the code and stored results of its simulations and data application, and the Lean 4 project that checks its proofs.

The paper studies cumulative residual tests for linear mixed models with nested or crossed random effects. Residuals are projected off all fixed and random design columns and summed in the order of a fitted prediction, and the path is compared with paths simulated under the model. The paper gives the conditions under which fresh draws, Gaussian draws and unit multipliers calibrate the Kolmogorov–Smirnov and Cramér–von Mises tests, examines them in simulations with nested and crossed factors, and applies them to crossed lexical-decision data.

The exact rotation test, which is the benchmark for Gaussian draws in this paper, is the subject of the companion paper, "Exact conditional calibration of residual processes in linear mixed models" ([arXiv:2611.40832](https://arxiv.org/abs/2611.40832)), whose repository is <https://github.com/JakobPeterlin/exact_LMM_GOF>.

## Layout

| Path | Content |
| --- | --- |
| `main.tex`, `supplement.tex`, `sections/`, `tables/`, `figures/`, `refs.bib` | LaTeX sources of the paper and the Supplementary Information |
| `main.pdf`, `supplement.pdf` | the compiled documents |
| `Makefile`, `scripts/` | build and check scripts for the documents |
| `simulations/` | Julia project: the implementation of the tests (package `GOFLMM` 0.1.0 in `simulations/GOFLMM/`), the pinned Julia 1.12 environment, the scripts, the stored summaries of the runs and the application data |
| `lean/` | Lean 4 project with its check script; `lean/MANUSCRIPT_AUDIT.md` lists the Lean declarations for each numbered statement and `lean/PROOF_MAP.md` records how they correspond |

## Building the documents

```sh
make all
```

This runs `latexmk` (pdfLaTeX and BibTeX) on both documents and then `scripts/check_build.py`, which reports unresolved references, page counts and the numbering of the statements. It needs a TeX distribution with `latexmk`, Python 3 and `pdftotext`.

## Simulations and application

`simulations/README.md` describes the scripts, the stored results and the commands that rerun each study. The environment is installed with

```sh
cd simulations
julia +1.12 --project=. -e 'using Pkg; Pkg.instantiate()'
```

From the root of the repository:

- `make figures` rebuilds every generated table and figure from the stored CSV files, without simulating or fitting (needs R and Julia 1.12);
- `make fixed-reference` and `make profile-dependence` rerun the fixed-reference and the profile-dependence experiments (base R).

Simulated data are reproducible from the seeds recorded in the scripts. Raw simulation output is not stored; the summaries in `simulations/data/exp_pro/` are.

## Checking the Lean proofs

The project uses the toolchain `leanprover/lean4:v4.35.0-rc2` (file `lean/lean-toolchain`) and Mathlib at revision `c7765f47afb820bd2999764f62969e3fb42d7214` (file `lean/lake-manifest.json`). Lake downloads Mathlib and its dependencies; `lake exe cache get` fetches the compiled Mathlib files so that Mathlib is not rebuilt.

```sh
cd lean && lake exe cache get && lake build
cd .. && python3 lean/check.py
```

`make lean` runs `lake build` and the check. The check rejects `sorry`, `admit` and `axiom` declarations, compiles the modules written for this paper, audits the axioms of every declaration and verifies that every statement label of the manuscript is in the proof map. The section "Formal verification and its scope" of the Supplementary Information describes what is verified.

## Data

The lexical decision data `lexdec` are distributed in the R package `languageR`, version 1.6, under the GNU General Public License. The files read by the analysis are in `simulations/data/exp_raw/languageR/`, with checksums and the source address in `simulations/data/exp_raw/languageR/SOURCE.txt`.

## How to cite

Peterlin, J. (2026). *Asymptotic calibration of projected residual processes in multilevel linear mixed models*. arXiv:2611.40802. <https://arxiv.org/abs/2611.40802>. Code and Lean proofs: <https://github.com/JakobPeterlin/multi_level_LMM_GOF>.

## Licence

The code is licensed under the MIT licence (`LICENSE`). The text of the manuscript, the figures and the PDFs are licensed under CC BY 4.0 (`LICENSE-text.md`). The Springer Nature template files and the third-party data and packages included for reproducibility keep their own licences.
