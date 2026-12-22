# Perfect powers in homogeneous prime cyclotomic forms

**Chang Liu** · Lean 4.35.0 · mathlib v4.35.0

This repository contains the formal proof and verification tools. The [versioned release](https://github.com/liuchangmath/perfect-powers/releases/tag/lean-v1.0.0) provides the Lean source archive and its SHA-256 checksum. The paper and TeX sources will be added after the paper appears on Hexagon.

## Read the theorem

Start with [the definitions](CyclotomicFormsLean/CyclotomicForms/Defs.lean) and [the classification statement](CyclotomicFormsLean/CyclotomicForms/Section12/Main.lean). The proof in [Aligned.lean](CyclotomicFormsLean/CyclotomicForms/Aligned.lean) concludes with

```lean
CyclotomicForms.Aligned.classification : CyclotomicForms.ClassificationTheorem
```

[VerifyStatement.lean](CyclotomicFormsLean/VerifyStatement.lean) expands the hypotheses and alternatives of the classification and checks the supporting results. The [project guide](CyclotomicFormsLean/README.md) maps the results to their declarations and explains the scope of the checks.

## Run the checks

Clone this repository or extract [CyclotomicFormsLean.zip](https://github.com/liuchangmath/perfect-powers/releases/download/lean-v1.0.0/CyclotomicFormsLean.zip). From the directory containing `CyclotomicFormsLean`, run the following commands with elan, Lake, Git and network access. Building the finite certificates for the first time can take considerable time.

```sh
cd CyclotomicFormsLean
lake exe cache get
sh verify_aligned.sh
lake env lean VerifyStatement.lean
```

These checks run independently of the manuscript. The optional comparison with the paper via `check_sources.py` requires the matching TeX archive. Lean checks the formal statements and proofs. The correspondence with the prose and the attribution of prior work require separate review.

## Provenance

Chang Liu posed the problem and directed the investigation. AI generated the mathematical arguments and verification programs. Chang Liu used OpenAI Codex for the formalization, computational checks and revisions.

The [source notes](CyclotomicFormsLean/OAI-SOURCE.md), [Apache 2.0 license](CyclotomicFormsLean/OAI-LICENSE) and [patch](CyclotomicFormsLean/OAI-4.35.patch) document the external Lean files under `CyclotomicFormsLean/OAI` and their adaptations. That license applies to those files. This release adds no license for the rest of the project.
