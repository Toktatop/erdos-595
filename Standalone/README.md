# Erdős problem 595 • Verification package

Standalone check · toktatop · 15 December 2026

Start with the final theorem `erdos_595` in `Erdos595.lean`. Its statement uses only built-in notions. It gives an uncountable set with a symmetric irreflexive relation, excludes every four-clique and rules out any countable cover by triangle-free relations. Taking the relations to be the adjacencies of simple graphs gives the desired exclusion even for overlapping covers.

The companion `AuditUniverse.lean` checks the passage to simple graphs with injective cliques and exact union in any universe. These are local definitions. The public [Formal Conjectures declaration](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB595%C2%BB/) uses Mathlib. The [companion check](../Mathlib/README.md) compiles its exact signature with the supplied proof. The paper presents the set-theoretic argument. Lean checks the encoded results in its own type theory. External review of the statement and argument is welcome.

## Reproduce the checks

Use Lean 4.36.0. The only import of the main file is `Init`. No project cache, Mathlib or external theorem package is needed. From the Standalone directory, check the main file with

```sh
lean -DwarningAsError=true -t0 Erdos595.lean
```

With Python 3 and Lean on PATH, check the standalone proof and the graph translation together in a fresh temporary directory with

```sh
python verify.py
```

The full run additionally needs `leanchecker`, `leanexport` and `nanoda_bin` on PATH. It rebuilds from source and saves the log and accepted export in a new results directory.

```sh
python verify.py --full --control --logs
```

The last two rejections in that log are **expected**. In a separate temporary export the script substitutes the type of `erdos_595` for its proof. Both verifiers must reject this invalid term. The control file is discarded. The accepted export is unchanged.

A separate fresh replay of the main proof also passed. To reproduce it, set LEAN_PATH to the absolute path of the Standalone directory, then run

```sh
lean -DwarningAsError=true -t0 -o Erdos595.olean Erdos595.lean
leanchecker --fresh --verbose Erdos595
```

This last check can take several minutes. As an optional extra check, the available Lean4Lean executable was tried but could not read the 4.36.0 binary header. It is not counted among the successful checks.

## Where to audit the argument

The line numbers refer to the unmodified main Lean file. The paper numbers its sections separately.

| Paper | Proof step | Lean declarations and starting lines |
|---|---|---|
| §2 | Last-coordinate argument and arity four | `uniformLast` 1217, `erFour` 1340 |
| §§3–4 | Diagonal argument and construction of the auxiliary graph | `rowDiagonal` 575, `spaces` 1387, `select` 1429, `makeLayers` 1489 |
| §§4–5 | No accidental adjacencies, exact shift graph and its chromatic obstruction | `noBits` 652, `exactTrace` 664, `induced` 764, `high` 813, `thinning` 1826 |
| §6 | Shrinking regions and preserving all records | `stabilize` 135, `unionLimit` 1908, `history` 1931 |
| §§7–8 | No four-clique, simultaneous realization, construction | `noFour` 924, `transfer` 1007, `frequent` 2017, `liftGraph` 2044 |
| §8 | Arbitrary ordering and covers | `eachOrder` 2175, `noCover` 2207 |
| §1 | Closed conclusions | `erdos595_arrow` 2239, `erdos595_theorem_one` 2250, `erdos_595` 2265 |

For the local theorem, the order and edge labels are arbitrary. A single center and color are chosen **before** the universal quantifier over vertex colorings. A function on ordered pairs can encode any ordinary undirected edge coloring by using the same value in both directions and filling nonedges arbitrarily. The final countable-cover statement does not require the reader to rely on this interpretation.

## Evidence included

- `evidence/audit.log` records compilation, axiom reports, module replay, export checks and the separate negative control.
- `evidence/fresh.log` records the independent fresh replay of the main module by Lean.
- `evidence/proof.ndjson` is the accepted export for `erdos_595` and `erdos595_theorem_one`, including dependencies. The graph translation is compiled and replayed separately. Nanoda checked 1,985 declarations in the export. An underscore in its printed theorem display hides a proof body. The export contains the proof terms.
- `SHA256SUMS` covers the standalone files and evidence. The root manifest also covers the manuscript and Mathlib check. The main file SHA-256 is `3f51e6147c5b7288177e6fa312f613fd42276346be76801566db667421326a38`.

All three main results and the translation report only `propext`, `Classical.choice` and `Quot.sound`. No assumption asserting the existence of the auxiliary graph, no additional cardinal hypothesis and no proof placeholder is needed.
