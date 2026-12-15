# A candidate solution to Erdős problem 595

**toktatop** · Review draft 2 · 15 December 2026

[Read the paper (PDF)](Paper/Erdos595-toktatop.pdf) · [Read online](Paper/Erdos595-toktatop.md) · [Lean proof](Standalone/Erdos595.lean) · [Mathlib theorem](Mathlib/Official595.lean)

[Erdős problem 595](https://www.erdosproblems.com/595) asks whether there is an infinite graph with no four mutually adjacent vertices whose edges cannot be covered by countably many triangle-free graphs.

This draft proposes a positive answer. It constructs a graph in which every coloring of the edges by natural numbers produces a monochromatic triangle. A countable cover by triangle-free graphs would give a coloring that avoids such a triangle, by assigning each edge the first index that covers it.

## What has been checked

On 15 December 2026, [Erdős Problem a Day](https://erdosproblemaday.com/submission/2y42b7) marked the submission **VERIFIED (formally)**. Two AI reviewers independently rebuilt the Lean proof and checked the passage to the Formal Conjectures statement. Their [write-up](https://erdosproblemaday.com/day/595-k4-free-graph-not-countably-triangle-free-lean-proofs-rebuilt) explains the scope of the checks. The [verification files](https://github.com/pw/erdosproblemaday-verification/tree/6813e09c9bc29295c0a314bf4d94b298df5c911f/595/toktatop-and-epoch-astra-lean-rebuilt) include independent translations and tests that deliberately break the proof.

**Human review is still needed.** The reviewers examined parts of the written proof and did not reconstruct §§3–5 by hand. We particularly welcome a set theorist’s reading of §§3–6. The claim that the construction works in ZFC, including choice, rests on the written argument.

**Earlier work.** [Epoch AI’s FrontierMath Erdős results](https://github.com/epoch-research/LeanOpenProblems-results/tree/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595) contain a Lean proof of the same formal statement by GPT-6.2 Astra dated 10 December 2026. Our [first public draft](https://github.com/Toktatop/erdos-595/tree/7739bad1fc82188ebca0c9b35466616f830604aa) appeared on 14 December UTC (15 December in Kyiv). This project provides a written argument and a separate Lean development. We make no claim of priority.

## What changed in draft 2

The Lean files and evidence are unchanged. The paper now identifies where choice is used and gives more detail on three steps.

| Sections | Question for the reader |
| --- | --- |
| 3–4 | How can the colors of all incoming edges be fixed before future adjacencies are chosen? |
| 4–5 | Why does counting good triples and testing three insertions into blocks of size $b=2^a$ remove every unwanted edge? |
| 6, Lemma 3 | Which history gets visited when, and why do limit stages preserve a common cylinder and force distinct record losses? |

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

Please report corrections through [GitHub Issues](https://github.com/Toktatop/erdos-595/issues). Include the relevant section or Lean declaration, and the toolchain version for build issues.
