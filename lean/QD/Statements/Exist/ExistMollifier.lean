module

public import QD.Defs.M9.Tests

/-!
# Claim `ExistMollifier` (a mollifier kernel exists): the exact statement

The existence of the kernel `κ` that Lemma 14.15 quantifies over (`∀ κ, IsMollifierKernel κ → …`), named in its
docstring
("existence statements for the partition, cutoffs and kernel").
-/

@[expose] public section

open scoped ContDiff

namespace QD.ExistMollifier

/-- **Claim `ExistMollifier`**, §14.10 ("convolve with the rescaling to radius `a/(10q^{2/3})` of a
fixed nonnegative smooth kernel of mass one supported in `[-1,1]`", read by C4 as `QD.IsMollifierKernel`).

Clause map: "a fixed nonnegative smooth kernel of mass one supported in `[-1,1]`": `∃ κ, QD.IsMollifierKernel κ` (`ContDiff ℝ ∞`,
`κ ≥ 0`, `∫ κ = 1`, `κ t ≠ 0 → |t| ≤ 1`). No difference.

Uses: Lemma 14.15 (the kernel of the smoothed triangle wave `QD.smoothedTriangle`): its users must exhibit one kernel.

Words of the justification: the normalized smooth bump (`ContDiffBump`, `ContDiffBump.normed`). -/
def Stmt : Prop :=
  ∃ κ : ℝ → ℝ, IsMollifierKernel κ

end QD.ExistMollifier
