# Checking the Formal Conjectures statement

15 December 2026

## What is being checked

`Official595.lean` proves `Erdos595.erdos_595`. It uses Mathlib's `SimpleGraph`, `Infinite`, `CliqueFree` and supremum of graphs. The definition of `IsCountableUnionOfTriangleFree` and the full theorem signature were extracted from the [pinned public file](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/595.lean). The file in `upstream` is an unmodified text snapshot for comparison. Its open proof and unrelated variants are excluded from the build. Only the two required Mathlib imports and the completed standalone proof are loaded directly.

| Input | Exact revision |
|---|---|
| Formal Conjectures | `4e127f6ac19a4dab364af1e8d6cb43a23d47067a` |
| Git blob of the public problem | `f3ba298fc9ad2a2d8d0d1f767e5449d574627ca8` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Lean | `4.34.1` |
| SHA-256 of the standalone source | `3f51e6147c5b7288177e6fa312f613fd42276346be76801566db667421326a38` |

This is a local proof against the exact target. The upstream module also has project-specific imports, metadata and separate questions. No upstream repository was changed or submitted for publication.

## Reading the evidence

The strict build passed on 15 December 2026. The kernel replay of all three local modules returned exit code 0. See `evidence/replay.log`. The additional `--fresh` replay of the standalone proof using Lean 4.34.1 is recorded in `evidence/fresh4341.log`. The Mathlib replay uses its imported environment. It does not recheck all of Mathlib from an empty environment.

The actual build and the deliberately broken control are separate invocations. In `evidence/strict-build.log`, read the reports for `Official595.lean` and `CheckStatement.lean` above the first PASS line. They list the three standard axioms. The last invocation compiles `BadProof.lean`. Its type error and Lean's recovery placeholder `sorryAx` are expected **only in that rejected control**. A run without `--control` skips this example. The files `official.log` and `claim.log` show only successful manual compilations. 

## The mathematical translation

1. Use the relation supplied by the standalone theorem. Lift the vertex type to the universe requested by the public theorem and supply the proved symmetry and looplessness to Mathlib.
2. Finiteness would number the lifted vertices by a finite ordinal. Reading these indices as natural numbers would inject the original vertices into the natural numbers. The standalone theorem excludes such an injection.
3. Given a four-clique in Mathlib, enumerate its finset by `Fin 4`. Its pairwise adjacency contradicts the standalone four-clique exclusion.
4. Given a union by triangle-free graphs, pull back each adjacency relation along the lift. The union covers every edge by `iSup_adj`. Any triangle in one such relation gives a three-clique in that graph by `is3Clique_triple_iff`. This contradicts the countable-cover conclusion.
5. The second module, `CheckStatement.lean`, explicitly expands the cover definition and checks the theorem at an arbitrary universe. Both results request their own transitive axiom reports.

## Reproduce the check

Use Git, Python 3.10 or later, and Lean 4.34.1 with Lake. Start in the **Mathlib** directory of this release. The Lean version manager can select the right version from the included toolchain file. The commands below fetch an isolated upstream checkout. Skip the first four commands if you already have this exact revision in a subdirectory named formal-595.

```sh
git init formal-595
git -C formal-595 remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C formal-595 fetch --depth 1 origin 4e127f6ac19a4dab364af1e8d6cb43a23d47067a
git -C formal-595 checkout --detach FETCH_HEAD
cd formal-595
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Data.Fintype.EquivFin
cd ..
python Check-Official.py --checkout formal-595 --control --replay
```

If your interpreter is named python3, substitute that command for python. You can also use an existing checkout and pass its directory to the script. The optional --lean-bin argument points to a directory containing Lean 4.34.1 and Lake. The cache and toolchains are external dependencies.

The Python script checks the Git revision, source blob, project settings, pinned package commits, standalone hash and exact statement text. It compiles the three modules from scratch with warnings treated as errors. It requires the complete axiom reports to contain only `propext`, `Classical.choice` and `Quot.sound`. With `--control` it tries to prove the same theorem with `True.intro` in a temporary file. The control must fail with a type mismatch for the script to return zero.

See [the standalone checks](../Standalone/README.md) for the separate 4.36.0 export. The verified source has the same SHA-256 hash in both directories.
