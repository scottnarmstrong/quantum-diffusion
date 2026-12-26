module

public import QD.Lib.M6Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchRegularity.Closed
public import QD.Defs.M6.Stopping
public import QD.Lib.BlockRunGood

/-!
# Lemma 10.10: the closed set of good unknowns for one block

Up to the stopping time the proof of the pole level reads, for the block `(x, y)`: the moment bound of the stopping time (for
`‖Q‖₁₆`), the scalar test bound and the drift bound of (10.36), and the *operator-norm* bracket bounds
`‖∑ B B^*‖, ‖∑ B^* B‖` of (10.34) (before the end `T_f` of the far interval) and of (10.35) (after it)
(`PoleBounds`). On the closed set where the Jacobian equation holds, all the quantities are continuous in the unknowns, so the
good set is closed (`QD.Lib.BlockRun.isClosed_good_bounds` with the operator norm, applied in `M6Pole.lean`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Pole

open QD.Lib.BlockRun QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds read by the proof of the pole level, at the time `t` with the resolvent `G`. -/
structure PoleBounds (D : Setup Λ M) (K : Consts) (x y : Λ) (t : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  mom : M6.blockMoment G x y ≤ K.Cmom * prof D K t x y
  scalar : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
    ∑ ι, ‖star ψ ⬝ᵥ (noise D.S t G x y ι *ᵥ ψ')‖ ^ 2 ≤
      K.CB * K.Cop ^ 4 / M * ∑ w : Λ, prof D K t x w * prof D K t w y
  drift : matOpNorm (∑ b : Root Λ, block (rootDrift D.S t G b) x y) ≤
    K.CqB / (M : ℝ) ^ 2 * min (D.len t ^ (3 / 2 : ℝ)) (D.len t ^ 2 * profile K.Cpr K.q (D.len t) x.1 y.1)
  far : K.Tf ≤ t ∨
    (matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * D.len t ^ 2 * prof D K t x y ∧
      matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ 2 * D.len t ^ 2 * prof D K t x y)
  near : t ≤ K.Tf ∨
    (matOpNorm (brL (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * D.len t ∧
      matOpNorm (brR (noise D.S t G x y)) ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * D.len t)

/-- The good unknowns of the block `(x, y)` for the pole level. -/
def goodP (D : Setup Λ M) (K : Consts) (x y : Λ) : Set (Unknowns Λ M) :=
  jacSet D ∩ {u | PoleBounds D K x y u.1 u.2.2.2.1}

end QD.M6Pole
