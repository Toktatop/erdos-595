# A candidate solution to Erdős problem 595

**toktatop** · Review draft 1 · 15 December 2026

[Read the paper (PDF)](Paper/Erdos595-toktatop.pdf) · [Read online](Paper/Erdos595-toktatop.md) · [Lean proof](Standalone/Erdos595.lean) · [Mathlib theorem](Mathlib/Official595.lean)

[Erdős problem 595](https://www.erdosproblems.com/595) asks whether there is an infinite graph with no four mutually adjacent vertices whose edges cannot be covered by countably many triangle-free graphs.

This draft proposes a positive answer. It constructs a graph in which every coloring of the edges by natural numbers produces a monochromatic triangle. A countable cover by triangle-free graphs would give a coloring that avoids such a triangle, by assigning each edge the first index that covers it.

**Independent human review requested.** Please check that the formal statement matches the question and that the written argument, especially the auxiliary graph and the stabilization argument in sections 4–6, is sound. This release makes no claim of priority or external acceptance.

## Reproduce the result

With Lean 4.36.0 available, run the following from the root of this release.

```sh
cd Standalone
lean -DwarningAsError=true -t0 Erdos595.lean
```

The main file imports only `Init`. The axiom reports for its three main theorems list exactly `propext`, `Classical.choice` and `Quot.sound`. The proofs use no project-specific axioms or admitted steps.

| Review question | Where to start |
| --- | --- |
| How does the construction work? | [Manuscript](Paper/Erdos595-toktatop.pdf) and [TeX source](Paper/Erdos595-toktatop.tex) |
| How do I rerun the standalone checks? | [Instructions, theorem map and export checks](Standalone/README.md) |
| Does this prove the public graph statement? | [Mathlib instructions](Mathlib/README.md) and [expanded theorem](Mathlib/CheckStatement.lean) |
| Which axioms does the Mathlib theorem use? | [Lean output](Mathlib/evidence/official.log) |
| How do I verify file integrity? | Run `sha256sum -c SHA256SUMS` at the root on systems with GNU coreutils. |

The Mathlib check uses Lean 4.34.1 and the main theorem signature from [Formal Conjectures at revision 4e127f6](https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/595.lean). The file in `Mathlib/upstream` is a comparison copy containing the upstream placeholders. It is excluded from compilation. Some logs also show deliberately invalid proofs being rejected in separate tests. Both checks use identical copies of the standalone proof.

## Contributions and contact

toktatop directed the project and selected the research questions. OpenAI’s ChatGPT and Codex developed the mathematical argument, drafted the paper, and wrote and tested the Lean proofs.

Please send corrections or reproduction reports to **erdos595sebastian@gmail.com**. Include the relevant section or Lean declaration, and the toolchain version for build issues.
