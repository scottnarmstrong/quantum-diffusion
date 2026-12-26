import Lake
open Lake DSL

/-! Lean formalization of the paper *Quantum diffusion in Wegner's orbital model* (`../paper`).
Mathlib is pinned to an exact commit. -/

package «QD» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

@[default_target]
lean_lib «QD» where
  globs := #[.andSubmodules `QD]

/-! Unbounded self-adjoint operators. This library imports Mathlib only. -/
@[default_target]
lean_lib «UnboundedSpectral» where
  globs := #[.andSubmodules `UnboundedSpectral]

/-! The main theorems stated in one file which imports only Mathlib, and their proof from the library. -/
@[default_target]
lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
