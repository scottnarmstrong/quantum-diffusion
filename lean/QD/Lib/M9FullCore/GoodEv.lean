module

public import QD.Statements.M9.M9Corrected
public import QD.Statements.M9.M9Directions

/-!
# Lemma 14.20: the good event on the full cube

Source: ("Take the events of Lemma 14.9 and Lemma 14.16 for the at most `n³`
subcubes, and the Gaussian nets for the full cube and the subcubes"). For the cube `cube a₀ n` at level `j`, with a grid
`𝒢s x` on each inward subcube `Λₓ` of side `⌈J^{80}⌉`, the event `GoodEv` at `ω`: the inputs `H = H^Λ_{s_J}` and
`Hₓ = H^{Λₓ}_{s_J}` have norm at most `J^{ν₀/2}`, and at every site `x` the conclusions `DirEvP` of Lemma 14.9 and
`CorrEvP` of Lemma 14.16 (for some correction `V` and branch `gt`) hold for `Hₓ`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Lemma 14.16 for the input `H`, the correction `V` and the branch `gt` of `H - V`, on the grid `𝒢`
(the event `CorrEv` of `QD.M9Corrected.Stmt`). -/
def CorrEvP (p : M9.Params) (Cpr Cemp Ca Ce Ccor ε q₁ : ℝ) (c : Cond) (j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gt : Λ → ℂ) : Prop :=
  let S := walkMatrix c Λ
  let J := lengthJ M p.B j
  let Jm := lengthJ M p.B (j - 1)
  let s := timeOf J
  let τ := tauOf J
  let 𝒬 := cellAverage 𝒢
  let m := mscBoundary E
  let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
  let Xp := twoRes Gt Gtᴴ
  let a' := errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ)
  IsSmallCorrection p.Bs Jm V ∧ IsPositiveBranch (H - V) S s E gt ∧
  IsUnit (1 + (τ : ℂ) • (Xp * (1 - cplx S))) ∧
  relNorm (realU S 𝒬 s E gt) (realC S 𝒬 s E gt Gt - realU S 𝒬 s E gt) ≤
    ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ (j - 1) + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) ∧
  matOpNorm (transfer S τ Xp - (transfer S τ Xp)ᵀ) ≤ Ccor * (J ^ (-p.γ₂) + Jm ^ (-0.1 : ℝ)) ∧
  τ * matOpNorm (Xp - walkKernel S s m (conj m)) ≤ ε ∧
  τ * matOpNorm (twoRes Gt Gt - walkKernel S s m m) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ∧
  (∀ k : Fin 3, displacementError τ 0 k Xp (walkKernel S s m (conj m)) ≤ ε) ∧
  (∀ x y : Λ, matOpNorm (block Gt x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) ∧
  ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q gt m ≤ a' ∧ ExcessesAtMost Cemp a' Q Gt gt

/-- The conclusions of Lemma 14.9 at every site of `Λ` for the input `H` (the event `DirEv` of Lemma 14.17). -/
def DirEvP (p : M9.Params) (j : ℕ) (E : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x : Λ, (∀ y : Λ, matOpNorm (block (scalarResolvent (lengthJ M p.B j) E H) x y) ≤ lengthJ M p.B j ^ p.γ) ∧
    Matrix.PosSemidef (block (matImPart (scalarResolvent (lengthJ M p.B j) E H)) x x -
      ((lengthJ M p.B j ^ (-p.γ) : ℝ) : ℂ) • 1)

/-- The input on the inward subcube of side `⌈J^{80}⌉` at `x`, at the time `s_J`. -/
noncomputable def subInput {Ω : Type*} (p : M9.Params) (c : Cond) (j : ℕ) (a₀ : Fin 3 → ℤ) (n : ℕ) (x : Fin 3 → ℤ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Matrix (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ × Fin M)
      (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊ × Fin M) ℂ :=
  hermitianBM (walkMatrix c (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊)) W
    (timeOf (lengthJ M p.B j)).toNNReal ω

/-- **The good event** on the cube `cube a₀ n` at `ω`. -/
def GoodEv {Ω : Type*} (p : M9.Params) (Cpr Cemp Ca Ce Ccor ε q₁ : ℝ) (c : Cond) (j : ℕ) (a₀ : Fin 3 → ℤ) (n : ℕ)
    (E : ℝ) (𝒢s : ∀ x : Fin 3 → ℤ, Finpartition (inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊))
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  matOpNorm (hermitianBM (walkMatrix c (cube a₀ n)) W (timeOf (lengthJ M p.B j)).toNNReal ω) ≤
      lengthJ M p.B j ^ (p.ν₀ / 2) ∧
  ∀ x ∈ cube a₀ n, matOpNorm (subInput p c j a₀ n x W ω) ≤ lengthJ M p.B j ^ (p.ν₀ / 2) ∧
    DirEvP p j E (subInput p c j a₀ n x W ω) ∧
    ∃ V gt, CorrEvP p Cpr Cemp Ca Ce Ccor ε q₁ c j E (𝒢s x) (subInput p c j a₀ n x W ω) V gt

end QD.Lib.M9FullCore
