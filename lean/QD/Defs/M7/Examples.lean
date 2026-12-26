module

public import QD.Defs.M7.Continuation
public import QD.Defs.M7.Columns

/-!
# Examples for the definitions of §§11–12 (`QD/Defs/M7`)

Each definition is exhibited on a small object.

* `s_fin` in both cases; the continuation errors at `s = s_a` (the continuation from `s_a` to itself is the identity, so the
  continuation error is the distance between the two data at `s_a`; equal data at equal signs give `0`).
* The orders of (11.5) at `q_* = 10^{15}`, `C_d = 100`, `q₀ = 10^{29}`, `c_w = 10^{-8}`.
* The path bounds for `H = 0`, (11.8) for `X⁺ = K⁺`, `X⁺⁺ = K⁺⁺`; the radii at `h₀ = 1, 2`; membership in `𝒜`.
* Column weights for `G = 0`, `S = 0` (`u = 1`, `W = 2`); the zero extension; the ball `Q_r`.
* The trial resolvent at `z' = z`, `b = 0` and `G = 1` is `1`; the trace iteration with `𝓘 = 0` is the identity; the profile-
  normalized change of `G` from itself is `0`.

Weak examples: `QD.M7.remainderDrift` is exhibited only by its defining sum (`rfl`); `QD.M7.contErrorOpp`, `QD.M7.realDataDiff`,
`QD.M7.contErrorReal` by their reduction at `s = s_a` (the values of `QD.relNorm` are not computed).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M7

/-- The one-site cube `{0}`. -/
abbrev Pt : Finset (Fin 3 → ℤ) := {0}

/-! ### Times and continuation errors -/

example : finalTime 1 0 = 0 := by simp [finalTime]
example (n : ℕ) : finalTime n (1 / 2) = 1 := by norm_num [finalTime]

example (S : Matrix Pt Pt ℝ) (s η : ℝ) (X : Matrix Pt Pt ℂ) : contErrorSame S s s η X X = 0 := by
  simp [contErrorSame, continuation, distSame, matOpNorm]

example (S : Matrix Pt Pt ℝ) (𝒬 : Matrix Pt Pt ℂ) (s : ℝ) (Δ vStar : ℂ) (v va : Pt → ℂ) (X Xa : Matrix Pt Pt ℂ) :
    contErrorOpp S 𝒬 s s Δ vStar v X va Xa = distOpp S 𝒬 (1 - s) Δ vStar v X va Xa := by
  simp [contErrorOpp, continuation]

example (S : Matrix Pt Pt ℝ) (𝒬 : Matrix Pt Pt ℂ) (s : ℝ) (vStar : ℂ) (v va : Pt → ℂ) (X Xa : Matrix Pt Pt ℂ) :
    contErrorReal S 𝒬 s s vStar v X va Xa =
      distOpp S 𝒬 (1 - s) 0 vStar v X va Xa + realDataDiff S 𝒬 (1 - s) vStar v X va Xa := by
  simp [contErrorReal, contErrorOpp, continuation]

/-! ### Orders and bounds -/

example : ContinuationOrders (10 ^ 15) 100 (10 ^ 29) ((10 : ℝ) ^ (-8 : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

example (R : ℝ) : PathNormBound (M := 2) R (0 : Matrix (Pt × Fin 2) (Pt × Fin 2) ℂ) := by
  constructor <;> simp [QD.M4.OffDiagonalBound, matOpNorm, sq_nonneg]

example (G : Matrix (Pt × Fin 2) (Pt × Fin 2) ℂ) : BlockChangeBound 0 G G := by
  intro x y
  have : block (0 : Matrix (Pt × Fin 2) (Pt × Fin 2) ℂ) x y = 0 := rfl
  simp [this, matOpNorm]

example (h : ℝ) (Xp Xpp : Matrix Pt Pt ℂ) : ContinuationSmall 0 h Xp Xp Xpp Xpp := by
  simp [ContinuationSmall, matOpNorm]

example : radiusNear 1 = 1 := by simp [radiusNear]
example : radiusFar 2 = 128 := by norm_num [radiusFar]

example (r : Root Pt) (ι : CubeDirection Pt 2) : ι ∈ directionSet r ↔ ι.root = r := by
  simp [directionSet]

/-- Weak: the defining sum. -/
example (S : Matrix Pt Pt ℝ) (s : ℝ) (G₁ G₂ : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) :
    remainderDrift S s G₁ G₂ = ∑ b : Root Pt, pairRootDrift S s G₁ G₂ b := rfl

/-! ### Column weights and balls -/

private theorem block_zero (x y : Pt) : block (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) x y = 0 := rfl

example (x : Pt) : columnWeightU (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) x = 1 := by
  simp [columnWeightU, matImPart, block_zero, matOpNorm]

example (x : Pt) (g : Pt → ℂ) : columnWeightW (0 : Matrix Pt Pt ℝ) g (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) x = 2 := by
  norm_num [columnWeightW, columnWeightU, matImPart, block_zero, matOpNorm]

example (f : Pt → ℝ) : extendZero f 0 = f ⟨0, by simp⟩ := by simp [extendZero]
example (f : Pt → ℝ) : extendZero f (fun _ => 1) = 0 := by
  simp [extendZero, funext_iff]

example (x : Pt) (g : Pt → ℂ) (b : Fin 3 → ℤ) :
    columnWeightShift (0 : Matrix Pt Pt ℝ) g (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) b x =
      1 + extendZero (columnWeightU (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ)) (x.1 + b) := by
  simp [columnWeightShift]

example (x : Pt) (g : Pt → ℂ) (b b' : Fin 3 → ℤ) :
    columnWeightShift₂ (0 : Matrix Pt Pt ℝ) g (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) b b' x =
      1 + extendZero (columnWeightU (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ)) (x.1 + b) +
        extendZero ((0 : Matrix Pt Pt ℝ) *ᵥ columnWeightU (0 : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ)) (x.1 + b') := by
  simp [columnWeightShift₂]

example : (0 : Fin 3 → ℤ) ∈ supBall Pt 0 1 := by simp [supBall, supDist]

/-! ### Change of the spectral parameter -/

example (S : Matrix Pt Pt ℝ) (τ : ℝ) : trialResolvent (M := 1) S τ 0 1 0 = 1 := by
  simp [trialResolvent, orbDiag]

example (S : Matrix Pt Pt ℝ) (τ : ℝ) (δz : ℂ) (G : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) (g b : Pt → ℂ) :
    traceIteration S τ δz 0 G g b = b := by
  simp [traceIteration]

example (Cpr q J : ℝ) (G : Matrix (Pt × Fin 1) (Pt × Fin 1) ℂ) : profileNormalizedChange Cpr q J G G = 0 := by
  simp [profileNormalizedChange, block_zero, matOpNorm]

end QD.M7
