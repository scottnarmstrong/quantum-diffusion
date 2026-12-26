module

public import QD.Statements.M1.M1RealChain
public import QD.Statements.M1.M1Exit
public import QD.Statements.M1.M1Inverse
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Two
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M3Moment
public import QD.Statements.M7.ContinuationInitial
public import QD.Statements.M7.FContinuation
public import QD.Statements.M1.Continuation
public import QD.Statements.M4.Persist
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M3.M3MomentconsClaim
public import QD.Statements.Exist.AugmentBrownian
public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.Propagation.Bridge

/-!
# Proposition 11.1: the frame of the. The inputs of the proof as one bundle; the standing constants
`c_*, I, C_pr, C_grid, C_emp`;
the initial event `Init` of the statement at an input; the step of Proposition 11.5 (a), (b) between two times of one doubling
interval; and `Tracked T`, everything the proof establishes along one path up to a time `T`: the state is in the set of the
common stop, Proposition 11.5 (a), (b) hold on the doubling intervals, the displacement errors of Step 2, the tests with the
factor `3/4` of Step 3 and the path norms below `R²/2`. The trace fields are the branches of Proposition 5.1 (`branchOf`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

/-- The inputs of the proof. -/
structure Hyps : Prop where
  realChain : QD.M1RealChain.Stmt
  exit : QD.M1Exit.Stmt
  inverse : QD.M1Inverse.Stmt
  recov : QD.M1Recover.Stmt
  two : QD.M1Two.Stmt
  ito : QD.M2Ito.Stmt
  moment : QD.M3Moment.Stmt
  contInitial : QD.ContinuationInitial.Stmt
  fCont : QD.FContinuation.Stmt
  cont : QD.Continuation.Stmt
  persist : QD.Persist.Stmt
  stability : QD.Stability.Stmt
  contClaim : QD.M1ContinuationClaim.Stmt
  momentcons : QD.M3MomentconsClaim.Stmt
  augment : QD.AugmentBrownian.Stmt
  damped : QD.ExistDampedMoment.Stmt
  exitStopping : QD.ExitStopping.Stmt
  rightCont : QD.BrownianRightCont.Stmt
  itoFormula : QD.ItoFormula.Stmt
  itoExists : QD.ItoIntegralExists.Stmt

/-- The standing constants `c_*`, `I = [a, b]`, `C_pr`, `C_grid`, `C_emp` of the statement. -/
structure Base where
  cstar : ℝ
  a : ℝ
  b : ℝ
  Cpr : ℝ
  Cgrid : ℝ
  Cemp : ℝ
  hc0 : 0 < cstar
  hc1 : cstar ≤ 1 / 12
  ha : -2 < a
  hab : a ≤ b
  hb : b < 2
  hCpr : 1 ≤ Cpr
  hCgrid : 0 < Cgrid
  hCemp : 0 < Cemp

/-- The standing hypotheses of the statement on the cube, the field, the grid, the parameters and the times. -/
structure Standing (B : Base) (c : Cond) (Λ : Finset (Fin 3 → ℤ)) (n M : ℕ) (J ν₀ η : ℝ) (U : List ℂ)
    (𝒢 : Finpartition Λ) (sJ sF : ℝ≥0) : Prop where
  setup : M6.IsInitialSetup ν₀ J n M
  cube : IsCubeOfSide Λ n
  hc : ∀ x j, B.cstar ≤ c x j
  hdeg : ∀ x, c.degree x ≤ 1 / 2
  grid : (M3.gridDiameter 𝒢 : ℝ) ≤ B.Cgrid * J
  params : (η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)
  re : ∀ z ∈ U, z.re ∈ Set.Icc B.a B.b
  timeJ : (sJ : ℝ) = timeOf J
  timeF : (sF : ℝ) = M7.finalTime n η

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The initial event `Init` of the statement at the input `H` (at `s_J`). -/
def initAt (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp : ℝ) (q₀ : ℕ) (J μ : ℝ) (𝒢 : Finpartition Λ) (η : ℝ) (U : List ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  if η = 0 then ∃ E : ℝ, U = [(E : ℂ)] ∧ M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H
  else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H

/-- The state `(t, H_t, H_{s_J})` of the common stop along a path. -/
def pathState (sJ t : ℝ≥0) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : State (Λ × Fin M) :=
  ((t : ℝ), (H t : Λ × Fin M → Λ × Fin M → ℂ), (H sJ : Λ × Fin M → Λ × Fin M → ℂ))

/-- The resolvent of the branch of Proposition 5.1 at `(t, H)`. -/
noncomputable def resOf (S : Matrix Λ Λ ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (z : ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent H S t z (branchOf S H t z)

/-- Proposition 11.5 (a) and (b) between `s₁ ≤ s₂` in the doubling interval starting at `s_a`, along the path `H`. -/
def FCStep (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (U : List ℂ) (η J : ℝ) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (sa s₁ s₂ : ℝ≥0) : Prop :=
  let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
  let g : ℂ → ℝ≥0 → Λ → ℂ := fun z t => branchOf S (H t) t z
  let G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z t => resOf S (H t) t z
  (∀ z ∈ U, ∀ x y : Λ, matOpNorm (block (G z s₂ - G z s₁) x y) ≤ J ^ (0.00003 : ℝ) * hgt sa ^ (-(1 / 2 : ℝ))) ∧
  ∀ z₁ ∈ U, ∀ z₂ ∈ U,
    let Xo := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)ᴴ
    let Xs := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)
    let v := fun t : ℝ≥0 => traceGap (g z₁ t) fun x => conj (g z₂ t x)
    IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xo s₁ * cplx S)) ∧ IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xs s₁ * cplx S)) ∧
    M7.contErrorSame S s₂ s₁ η (Xs s₂) (Xs s₁) ≤ hgt sa ^ (-0.2 : ℝ) ∧
    M7.contErrorOpp S 𝒬 s₂ s₁ (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (mscOf z₁) (mscLowOf z₂))
        (v s₂) (Xo s₂) (v s₁) (Xo s₁) ≤ ENNReal.ofReal (hgt sa ^ (-0.2 : ℝ)) ∧
    (η = 0 →
      IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (Xo s₂ * (1 - cplx S))) ∧
      IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (continuation S (s₂ - s₁) (Xo s₁) * (1 - cplx S))) ∧
      M7.realDataDiff S 𝒬 (1 - s₂) (vStarPair (mscOf z₁) (mscLowOf z₂)) (v s₂) (Xo s₂) (v s₁)
          (continuation S (s₂ - s₁) (Xo s₁)) ≤ ENNReal.ofReal (hgt sa ^ (-0.2 : ℝ)))

/-- **Everything the proof establishes along the path `H` up to the time `T`.** -/
def Tracked (c : Cond) (U : List ℂ) (η : ℝ) (n : ℕ) (J R R' ε₂ εd μ : ℝ) (𝒢 : Finpartition Λ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (δ M₁ : ℝ → ℝ) (sJ T sF : ℝ≥0) (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let S := walkMatrix c Λ
  let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
  let G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z t => resOf S (H t) t z
  let disp : ℂ → ℝ≥0 → Fin 3 → ℝ := fun z t i =>
    displacementError (1 - t) η i (twoRes (G z t) (G z t)ᴴ) (walkKernel S t (mscOf z) (mscLowOf z))
  -- (i) the state is in the set of the common stop
  (∀ t : ℝ≥0, sJ ≤ t → t ≤ T → pathState sJ t H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) ∧
  -- (ii) Proposition 11.5 (a), (b) on the doubling intervals
  (∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → hgt sa = 2 ^ k * hgt sJ → hgt sb = min (2 * hgt sa) (hgt sF) →
    ∀ s₁ s₂ : ℝ≥0, sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sb → s₂ ≤ T → FCStep S (cellAverage 𝒢) U η J H sa s₁ s₂) ∧
  -- (iii) the displacement errors (Step 2)
  (∀ t : ℝ≥0, sJ ≤ t → t ≤ T → ∀ z ∈ U, ∀ i : Fin 3, disp z t i < 1 / 2) ∧
  (∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → ∀ t : ℝ≥0, sJ ≤ t → t ≤ T → J ^ (40 : ℝ) ≤ hgt t →
    ∀ z ∈ U, ∀ i : Fin 3, disp z t i ≤ ε) ∧
  -- (iv) the tests with the factor `3/4` (Step 3)
  (∀ t : ℝ≥0, sJ ≤ t → t ≤ T → ∀ z ∈ U,
    M4.ContinuationTests (3 / 4) S (branchOf S (H sJ) sJ z) (G z sJ) (G z t) n J η t sJ sF qStar Cd further) ∧
  -- (v) the path norms below `R²/2`
  (∀ t : ℝ≥0, sJ ≤ t → t ≤ T →
    matOpNorm (H t) ≤ R ^ 2 / 2 ∧ matOpNorm (H t - ∑ x, siteProj M x * H t * siteProj M x) ≤ R ^ 2 / 2)

end QD.Propagation
