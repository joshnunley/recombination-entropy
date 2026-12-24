# Reproduction and trust boundary

From a clean checkout use Bash, Python 3.10 or later, Git, standard utilities including cmp, and elan with the selected Lean and Lake available. Python uses the standard library. Run from the repository root.

```sh
python3 -B verify.py
```

A successful replay ends with `Fresh Lean and exact checks passed.` The proof output is buffered between `BEGIN LEAN` and `END LEAN`. Allow about ten minutes once dependencies are in place.

| Faster check | What it does |
|---|---|
| `python3 -B verify.py tests` | Check the source inventory and run the exact examples |
| `python3 -B verify.py records` | Audit both inventories, the saved transcript and rejection of altered reports. No fresh examples, proofs or kernel replay |

## Dependencies

[lean-toolchain](lean/lean-toolchain) pins Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [Lake](lean/lakefile.toml) and the [manifest](lean/lake-manifest.json) pin mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and eight other Git dependencies. Use the committed manifest without updating it. If the compiled cache is absent, [verify.py](verify.py) calls `lake exe cache get` in lean/. First-time provisioning requires network and disk space.

The supplied run used Python 3.12.6 and the offline route on x86-64 Linux. Set `MATHLIB_PACKAGES` to the absolute path of the folder holding the nine pinned Git checkouts and their compiled libraries. Use the matching Lean on PATH or set `LEAN_BIN` to the executable. The toolchain must include leanchecker. The recorded run used a local copy of the compiler and compiled libraries to limit shared filesystem traffic. [mirror.py](evidence/mirror.py) and [mirror.log](evidence/mirror.log) document byte comparison of copied files. Leave `LEAN_BINARY_MIRROR` unset for ordinary use. No network provisioning was tested here.

## Proof replay

1. The driver checks [source hashes](evidence/sources.sha256), the [module list](lean/modules.txt), import order and names of the requested reports.
2. [check.sh](lean/check.sh) clears the ambient Lean import path, checks the compiler version and commit, compares the Git HEADs with all nine pins via [dependencies.py](lean/dependencies.py) and compiles all 82 project modules from source into a fresh temporary directory. Warnings are errors.
3. The [route check](lean/Routes.lean.in) follows references in the bodies of project declarations, including proofs. Thirty-eight selected roots require specific dependencies and absences. For example `finite_gap` must be reached from `marginal_gap`, together with `charge` and `quantitative`. There should be no route there to `witness`. A missing route implies no claim of logical independence.
4. The supplied Lean distribution’s checker replays each module in the environment of its imports. Every log must give the expected module name in order. [inspect_reports.py](lean/inspect_reports.py) checks the exact ordered inventory of 347 `#print axioms` results and permits only `propext`, `Classical.choice` and `Quot.sound`. Temporary variants test rejection of a forbidden dependency and renamed, missing and duplicated reports. The driver checks the source hashes again.

Read [the recorded proof run](evidence/clean.log) with the [paper correspondence](PROOFS.md). The [records manifest](evidence/records.sha256) also covers the documentation and source inventory. These digests detect accidental changes relative to the stored values. They provide no external authentication. This process trusts the toolchain, imported libraries and system. Checking the pinned HEADs and mirrored binaries leaves the build history and cleanliness of the dependency trees trusted. The rechecker uses Lean’s kernel. An incorrect mathematical statement can still be a valid formal theorem.

## Exact rational diagnostics

[profiles.py](profiles.py) groups the terms of (9) by survival probability. For positive generations it removes zero bases and certifies eventual dominance by the leading nonzero term in every pairwise difference. For continuous time it clears denominators in the exponents, builds a square-free union of comparison roots excluding 0 and 1, then uses Sturm variations to isolate the interior roots. A polynomial gcd detects ties at each such root. Winner sets are evaluated separately on the intervening open cells, at the roots and at time zero. The algorithm is intended for small examples.

[tests/exact.py](tests/exact.py) independently propagates the entire partition distribution by sampling a fresh split for each existing block. It compares all subsets and winners in generations zero through four for seven laws. Another check verifies the initial condition and each exponential coefficient in the first-ring equation by summing the restricted candidates over the blocks of the first split. Further cases enumerate leaf choices, isolate distinct rational roots, test the square crossing including its quadratic factor, exercise degeneracies and refute naive powering and pair-only selection. The input checks reject eleven malformed laws or generations. These tests supply no lemma to Lean and give no general certificate for the root-isolation implementation.
