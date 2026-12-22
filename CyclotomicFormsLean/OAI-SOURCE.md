# External Lean dependency for Section 2

The `OAI/` tree is a selection of the Lean files in [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), commit `d8a83e95f2784780115951f4e26343f0de305676`. The Apache 2.0 license for these files is reproduced in `OAI-LICENSE`. Original file paths relative to the upstream Lean directory are preserved. This is the dependency closure of the spectral bound, local estimate and cyclic bridge. It is not the whole upstream project.

The following files were adapted for Lean and mathlib 4.35.0. The exact diff from the upstream version is included in `OAI-4.35.patch`.

- `OAI/NumberTheory/Beal/Cone/Geometry.lean`
- `OAI/NumberTheory/Beal/Jets/FontaineWitt.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean`
- `OAI/NumberTheory/Beal/PrimeEstimate/Right.lean`
- `OAI/NumberTheory/Beal/Segre/Grid.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`
- `OAI/NumberTheory/Transcendence/Shared/Batcher.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`
