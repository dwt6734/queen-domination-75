# Reproducing the proof

[Project home](../README.md) · [Paper](../paper/README.md) · [Proof guide](proof-guide.md) · [Recorded Lean output](../logs/verification.txt)

Use a clean checkout. The commands below start at the root of the repository unless a directory change is shown. The wrapper requires Python 3.10 or later. The formal proof itself requires only Lean 4.19.0 and Lake.

## Choose a check

| Command | Requirements beyond Python | What it establishes |
| --- | --- | --- |
| `python3 verify.py integrity` | None | Recomputes the hashes in [SHA256SUMS](../SHA256SUMS) and checks the list of Lean library sources. |
| `python3 verify.py witness` | None | Compares the 39 pairs in the TeX manuscript with the Lean witness. Checks distinctness, bounds and coverage of every square. |
| `python3 verify.py formal` | Lean 4.19.0 and Lake | Builds the library, audits the dependencies and checks alternate formulations. |
| `python3 verify.py arithmetic` | SymPy 1.14.0 | Runs the witness check and seven supplementary programs, then compares selected tables with the paper. |
| `python3 verify.py all` | Both toolchains | Runs the arithmetic and formal suites. |

Every wrapper command begins with the integrity check. The manifest covers the files of this distribution except itself. Local edits to a listed file will fail this check. To experiment with the Lean proofs, use the direct Lake commands below in a separate checkout.

## Check the upper bound first

```sh
python3 verify.py witness
```

The coverage lines should read

```text
38 queens: 5,623/5,625 covered. Uncovered: [(16, 0), (58, 0)]
39 queens: 5,625/5,625 covered. Uncovered: []
```

Coordinates start at zero, with the column first. This computation checks the construction only. The universal statement about 38 queens needs the lower-bound proof.

To regenerate the [diagram](cover.svg) from [Witness.lean](../lean/Queen75/Witness.lean), run `python3 docs/diagram.py` from the root. This step is optional.

## Build with Lean

The pinned [toolchain](../lean/lean-toolchain) is `leanprover/lean4:v4.19.0`. With [elan](https://github.com/leanprover/elan) on the executable search path, the following commands install the toolchain and verify it inside the Lean project.

```sh
elan toolchain install leanprover/lean4:v4.19.0
(cd lean && lean --version && lake --version)
python3 verify.py formal
```

The first build is computationally intensive. The wrapper defaults to two Lean threads. On a machine with limited memory, try `LEAN_NUM_THREADS=1 python3 verify.py formal`. Keep the build directory to resume an interrupted build. The library uses Lean's bundled packages and includes all certificate data. There is no Mathlib dependency.

The direct alternative, in a POSIX shell, is

```sh
(
  set -e
  cd lean
  export LEAN_NUM_THREADS=2
  lake build
  lake env lean Check.lean
  lake env lean AuditPath.lean
  lake env lean Audit.lean
  lake env lean Map.lean
  lake env lean BoardCheck.lean
  lake env lean Distinct.lean
)
```

For just the indexed result, run `lake build Queen75.Problem` from `lean/`. The full procedure additionally checks the following files.

| File | Purpose |
| --- | --- |
| [Check.lean](../lean/Check.lean) | Prints definitions and theorems, including conditional intermediate lemmas. |
| [AuditPath.lean](../lean/AuditPath.lean) | Traverses the dependencies of `Queen75.exact39` and checks the upper bound, reductions and three certificate families. |
| [Audit.lean](../lean/Audit.lean) | Checks the axiom dependencies of all project theorems and safe library declarations, including private ones. |
| [Map.lean](../lean/Map.lean) | Locates the declarations discussed in §9 and checks which the indexed theorem uses. |
| [BoardCheck.lean](../lean/BoardCheck.lean) | Derives the one-based formulation using addition for both diagonal tests. |
| [Distinct.lean](../lean/Distinct.lean) | Derives the exact size range for placements on distinct squares. |

In the [reference run](../logs/verification.txt), the audit counted 20,278 declarations in 526 declaring modules, including 16,153 theorems. The only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The indexed theorem reached 518 project modules. These counts describe the size of the dependency graph.

## Supplementary calculations

```sh
python3 -m venv .venv
.venv/bin/python -m pip install sympy==1.14.0
.venv/bin/python verify.py arithmetic
```

Keep Python assertions enabled. On Windows use the interpreter under `.venv\Scripts`. The [programs](../lean/tools) check selected arithmetic independently of the Lean executable. Some read integer tables directly from Lean sources. The wrapper also compares the 14 radius rows of §5 and the two final tables of §8 with values computed from the sources. The [logs](../logs) are reference output for comparison. Lean consumes none of those logs.

## Rebuild the paper

Use a full TeX Live installation with AMS and Latin Modern fonts. The bibliography is part of the source. Three passes resolve the references and contents.

```sh
(
  set -e
  cd paper
  for pass in 1 2 3
  do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex
  done
)
```

Compare `paper/main.pdf` with the [preprint PDF](../Queen75.pdf). Timestamps and local TeX versions may affect PDF bytes.

## Report a discrepancy

Include the commit from `git rev-parse HEAD`, your operating system, the output of `lean --version` inside `lean/`, the command run and the first failing declaration or check. For an issue in the mathematical exposition, identify the page and formula and give the relevant calculation.
