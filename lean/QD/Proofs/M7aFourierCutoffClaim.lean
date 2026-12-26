module

public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Lib.FourierCutoff

/-!
# Proof of claim `M7aFourierCutoffClaim`: displacement times a smooth cutoff

The argument (a smooth compactly supported function is a Fourier integral of an integrable function) now lives in the library,
`QD.Lib.FourierCutoff` (moved there unchanged, since Lemma 7.13 needs it too).
-/

public section

namespace QD.M7aFourierCutoffClaim

theorem proof : QD.M7aFourierCutoffClaim.Stmt :=
  QD.Lib.FourierCutoff.proof

end QD.M7aFourierCutoffClaim
