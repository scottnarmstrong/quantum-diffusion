module

public import QD.Proofs.M9Transport.Assembly
public import QD.Statements.M9.M9Selection
public import QD.Statements.M6.Short
public import QD.Statements.M9.Induction
public import QD.Statements.M2.M2HermitianLawClaim
public import QD.Statements.M9.M9PrecedingClaim

/-!
# Lemma 14.8

`QD.M9Transport.proof` below is proved completely.

Structure of the proof (`M9Transport/Assembly.lean`, `assembly`):
* constants: the maxima/minima of those of Lemma 14.7, Lemma 14.4, (14.5) and the first step; `c, C` of
  Proposition 13.2 give `c_tr = c`, `C_tr = C_diag = C`; `C_p = 3 + 4/log B`;
* the chain of lengths (`Levels`, `ChainFacts.level_facts`): from `x = b₀ log T`, `T = max(Θ, M^{0.9})`, the levels
  `M^{0.9}B^i`, `i < j`, then `η_*` on `Λ`; at most `1 + 2 log Θ/log B` steps (`Arith.steps_le`);
* the box start (`BoxDevice.box_device`): Proposition 13.2 at `Θ' = T`, `c_box' = c_box κ/max(κ, 1)` (`Device.box_params`),
  with the
  grid of Lemma 14.4 (first case) or the singleton grid (second case), on an interval `[-b', b'] ⊂ (-2, 2)`
  (`Device.bulk_interval`);
* the deterministic chain and the union bound (`ChainDet`, `Core.core_bound`, using Lemma 9.12), the scalar error
  (`ArithLarge.ε_arith`) and the trace loss (`ArithTrace.trace_arith`), the exceptions (`Arith.prob_arith`);
* `GoodMeas.prob_not_good_scaled`: from `s_J^{-1/2}H_{s_J}` to `H₁`.

Inputs not used: `QD.M9Selection.Stmt`, `QD.Short.Stmt`, `QD.Induction.Stmt`, `QD.M2HermitianLawClaim.Stmt`,
`QD.M9PrecedingClaim.Stmt`.
-/

@[expose] public section

/-- **Lemma 14.8**, from the inputs it uses. -/
theorem QD.M9Transport.proof_core : QD.M1Grid.Stmt → QD.M5Clipping.Stmt → QD.M9Imaginary.Stmt →
    QD.M9Start.Stmt → QD.Box.Stmt → QD.Everylength.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt →
    QD.M7aBlockNetsClaim.Stmt → QD.M7aExpConjClaim.Stmt → QD.M9NormalizedClaim.Stmt → QD.M9Transport.Stmt :=
  fun hGrid hClip hImag hStart hBox hEvery hInit hLP hNets hExpC hNorm =>
    QD.M9Transport.assembly hGrid hClip hImag hStart hBox hEvery hInit hLP hNets hExpC hNorm

/-- **Lemma 14.8**. The five inputs listed above are unused. -/
theorem QD.M9Transport.proof : QD.M1Grid.Stmt → QD.M5Clipping.Stmt → QD.M9Imaginary.Stmt → QD.M9Selection.Stmt →
    QD.M9Start.Stmt → QD.Box.Stmt → QD.Everylength.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt → QD.Short.Stmt →
    QD.Induction.Stmt → QD.M2HermitianLawClaim.Stmt → QD.M7aBlockNetsClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.M9NormalizedClaim.Stmt → QD.M9PrecedingClaim.Stmt → QD.M9Transport.Stmt :=
  fun hGrid hClip hImag _ hStart hBox hEvery hInit hLP _ _ _ hNets hExpC hNorm _ =>
    QD.M9Transport.proof_core hGrid hClip hImag hStart hBox hEvery hInit hLP hNets hExpC hNorm
