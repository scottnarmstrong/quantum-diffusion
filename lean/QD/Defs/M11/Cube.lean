module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# The sliding averages, the transform, the mass and the comparison matrix of §16 on a cube; clipping

Sources: ("`𝒞_s := ½(𝒞 + 𝒞ᵗ)`, `𝒞 := Tᵗ ℱ T`"), §16.1 ("On a cube `Λ`, let `𝒬` average at `x`
over the sites `y ∈ Λ` with `|y - x|_∞ ≤ ℓ_J = ⌈J^{0.6}⌉`, dividing by their number. … At `z = E + i0`, when the positive branch
exists, let `υ := Im g/v_*`, `T := Id + diag(υ - 𝟙)𝒬`, `ϖ := Tᵗ𝟙` (16.1) … `ℱ := Id - (Id + τX⁺_{s_J}(Id - S))⁻¹ τX⁺_{s_J}`
(16.2) whenever the inverse exists. For local computations we use (16.1) and (16.2) also at
`z = E + iJ^{-10}`, changing `g` and `X⁺_{s_J}` and keeping `v_*(E)` and `τ`.") (the clipping interval of the mass), §16.2
(`𝓡 := 𝒞_s - ℰ_τ`), §16.3 (radial clipping of a block, (16.17)).

All matrices are complex site matrices `Matrix Λ Λ ℂ` (the transpose never conjugates); at a real energy on the positive
branch, and at `E + iJ^{-10}` with the upper solution, the entries are real (`Im g` real, `X⁺_{xy} = M⁻¹‖G_{xy}‖²_HS`). The transfer
matrix is `QD.transfer S τ X` (defined where `1 + τX(1 - S)` is invertible: statements assert it), with `X = X⁺ =
QD.twoRes G Gᴴ`; the energy is `QD.energyForm S τ 0`.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {Λ : Finset Site}

/-- The value at a site `x ∈ ℤ³` of a function on the sites of `Λ`, extended by zero outside `Λ`. -/
def siteValue {α : Type*} [Zero α] (f : Λ → α) (x : Site) : α :=
  if h : x ∈ Λ then f ⟨x, h⟩ else 0

/-- The sliding average `𝒬` on `Λ` with radius `ℓ` (§16.1): `𝒬_{xy} = 1/#{y' ∈ Λ : |y' - x|_∞ ≤ ℓ}` if `|y - x|_∞ ≤ ℓ`, and
`0` otherwise. In §§16-17, `ℓ = ℓ_J = QD.ellOf J`. -/
noncomputable def slidingAverage (Λ : Finset Site) (ℓ : ℕ) : Matrix Λ Λ ℂ :=
  fun x y => if supDist y.1 x.1 ≤ ℓ then (((Λ.filter fun y' => supDist y' x.1 ≤ ℓ).card : ℂ))⁻¹ else 0

/-- `υ = Im g/v_*` ((16.1), §16.1), for the trace field `g` and `v_* = v_*(E)`. -/
noncomputable def massRatio (g : Λ → ℂ) (vstar : ℝ) : Λ → ℝ :=
  fun x => (g x).im / vstar

/-- The transform `T = Id + diag(υ - 𝟙)𝒬` ((16.1), §16.1), for an averaging matrix `𝒬` (the sliding average of §16, or
the cell average `T_g` of a grid, proof of Lemma 16.5). -/
def slidingTransform (𝒬 : Matrix Λ Λ ℂ) (υ : Λ → ℝ) : Matrix Λ Λ ℂ :=
  1 + Matrix.diagonal (fun x => ((υ x : ℝ) : ℂ) - 1) * 𝒬

/-- The transpose sum `Tᵗ𝟙` of a site matrix; for the transform it is the mass `ϖ` ((16.1), §16.1). -/
def transposeSum (T : Matrix Λ Λ ℂ) : Λ → ℂ :=
  Tᵀ *ᵥ fun _ => 1

/-- The comparison matrix `𝒞 = Tᵗ ℱ T` of §16 (§16.1) for the walk `S`, the averaging matrix `𝒬`, `τ`, `v_* = v_*(E)`,
the trace field `g` and the shifted resolvent `G` (`g` the positive branch at `E`, or the upper solution at `E + iJ^{-10}`):
`T = QD.slidingTransform 𝒬 (Im g/v_*)` and `ℱ = QD.transfer S τ X⁺` with `X⁺ = QD.twoRes G Gᴴ`. Defined (by the paper) where
`1 + τX⁺(1 - S)` is invertible: statements assert it. -/
noncomputable def slidingComparison {M : ℕ} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ vstar : ℝ) (g : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  comparisonC (slidingTransform 𝒬 (massRatio g vstar)) (transfer S τ (twoRes G Gᴴ))

/-- The symmetric part `𝒞_s = ½(𝒞 + 𝒞ᵗ)` (§16). -/
noncomputable def symPart (C : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  (1 / 2 : ℂ) • (C + Cᵀ)

/-- The remainder `𝓡 = 𝒞_s - ℰ_τ` (§16.2), with energy `ℰ_τ = QD.energyForm S τ 0`, from the symmetric part `Cs = 𝒞_s`. -/
noncomputable def formRemainder (S : Matrix Λ Λ ℝ) (τ : ℝ) (Cs : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Cs - energyForm S τ 0

/-- Clipping of a real number to the interval `[lo, hi]` (§16.1, "the result clipped to the interval"); meaningful for
`lo ≤ hi`. -/
def clipTo (lo hi t : ℝ) : ℝ :=
  max lo (min hi t)

/-- The radius `M^{-0.40} log(eM)` of the clipping interval of the mass about one (§16.1). -/
noncomputable def massClipRadius (M : ℕ) : ℝ :=
  (M : ℝ) ^ (-(0.40 : ℝ)) * Real.log (Real.exp 1 * M)

/-- Radial clipping of a matrix in operator norm at the bound `b` (§16.3): "This multiplies a block exceeding the indicated
bound by the ratio of the bound to its norm." -/
noncomputable def radialClip {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if matOpNorm A ≤ b then A else (b / matOpNorm A) • A

/-- The clipping bound `log(eM) min{M^{-0.40}, (1 + |k|)^{-200}}` of a block at the offset `k` ((16.17), §16.3), with the
Euclidean norm `|k|`. -/
noncomputable def blockClipBound (M : ℕ) (k : Site) : ℝ :=
  Real.log (Real.exp 1 * M) * min ((M : ℝ) ^ (-(0.40 : ℝ))) ((1 + Site.norm k) ^ (-(200 : ℝ)))

end QD
