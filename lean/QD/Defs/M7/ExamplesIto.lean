module

public import QD.Defs.M7.ContinuationIto

/-!
# Examples for the Itô coefficients of `C°_{τ'}` and `𝒞_{τ'}` (`QD/Defs/M7/ContinuationIto.lean`)

* `QD.M7.itoNoise` and `QD.M7.itoRootDrift` of the identity: the noise is passed on and the root drift is the state drift (the
  second derivative vanishes); for `x ↦ x²` the root drift is `2pd + q²` (the Itô correction).
* At the horizon (`s = s'`) the continuation factors are `1`: the coefficients of `𝒴` are those of `X` (`N_ι` and `Ψ_b`), and the
  state is `(v, X)`.
* Equal resolvents give a zero trace gap and zero noise of `v`.

Weak examples: `QD.M7.centredCircNoise`, `QD.M7.centredCircRootDrift`, `QD.M7.comparisonNoise`, `QD.M7.comparisonRootDrift` are
exhibited by their unfolding only (the `fderiv` of the cubic map are not computed here).
-/

@[expose] public section

open scoped Matrix

namespace QD.M7

/-- The one-site cube `{0}`. -/
abbrev PtI : Finset (Fin 3 → ℤ) := {0}

example (p q : ℝ) : itoNoise (id : ℝ → ℝ) p q = q := by
  simp [itoNoise, fderiv_id]

example {κ : Type*} (p d : ℝ) (A : Finset κ) (q : κ → ℝ) : itoRootDrift (id : ℝ → ℝ) p d A q = d := by
  have h : fderiv ℝ (id : ℝ → ℝ) = fun _ => ContinuousLinearMap.id ℝ ℝ := funext fun _ => fderiv_id
  simp [itoRootDrift, h, fderiv_id]

/-- The Itô correction of a square: for `Φ(x) = x²` with drift `d` and one direction of noise `q`, the drift of `Φ(p)` is
`2pd + q²`. -/
example (p d q : ℝ) :
    itoRootDrift (fun x : ℝ => x * x) p d ({()} : Finset Unit) (fun _ => q) = 2 * p * d + q * q := by
  have h1 : ∀ x : ℝ, fderiv ℝ (fun x : ℝ => x * x) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    intro x
    ext
    simp
    ring
  have h2 : fderiv ℝ (fderiv ℝ fun x : ℝ => x * x) p =
      ContinuousLinearMap.smulRight ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
    rw [show (fderiv ℝ fun x : ℝ => x * x) = fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ from funext h1]
    exact (((hasFDerivAt_id (𝕜 := ℝ) p).const_mul 2).smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv
  simp [itoRootDrift, h1, h2]
  ring

example (S : Matrix PtI PtI ℝ) (s : ℝ) (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (ι : CubeDirection PtI 2) :
    contNoise S s s G₁ G₂ ι = pairNoise S s G₁ G₂ ι := by
  simp [contNoise, contFactorLeft, contFactorRight]

example (S : Matrix PtI PtI ℝ) (s : ℝ) (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (b : Root PtI) :
    contRootDrift S s s G₁ G₂ b = pairRootDrift S s G₁ G₂ b := by
  simp [contRootDrift, contFactorLeft, contFactorRight]

example (S : Matrix PtI PtI ℝ) (s : ℝ) (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) :
    contPoint S s s G₁ G₂ = (traceGap (siteTraces G₁) (siteTraces G₂), Matrix.of.symm (twoRes G₁ G₂)) := by
  simp [contPoint, continuation]

example (S : Matrix PtI PtI ℝ) (s : ℝ) (G : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (ι : CubeDirection PtI 2) :
    traceGapNoise S s G G ι = 0 := by
  funext x
  simp [traceGapNoise, traceGap]

example (S : Matrix PtI PtI ℝ) (𝒬 : Matrix PtI PtI ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (ι : CubeDirection PtI 2) :
    centredCircNoise S 𝒬 Δ vStar s s' G₁ G₂ ι =
      Matrix.of (fderiv ℝ (centredCircMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂) (contPointNoise S s s' G₁ G₂ ι)) :=
  rfl

example (S : Matrix PtI PtI ℝ) (𝒬 : Matrix PtI PtI ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (b : Root PtI) :
    comparisonRootDrift S 𝒬 Δ vStar s s' G₁ G₂ b =
      Matrix.of (itoRootDrift (comparisonMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂)
        (contPointRootDrift S s s' G₁ G₂ b) (directionSet b) (contPointNoise S s s' G₁ G₂)) :=
  rfl

example (S : Matrix PtI PtI ℝ) (𝒬 : Matrix PtI PtI ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (b : Root PtI) :
    centredCircRootDrift S 𝒬 Δ vStar s s' G₁ G₂ b =
      Matrix.of (itoRootDrift (centredCircMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂)
        (contPointRootDrift S s s' G₁ G₂ b) (directionSet b) (contPointNoise S s s' G₁ G₂)) :=
  rfl

example (S : Matrix PtI PtI ℝ) (𝒬 : Matrix PtI PtI ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (PtI × Fin 2) (PtI × Fin 2) ℂ) (ι : CubeDirection PtI 2) :
    comparisonNoise S 𝒬 Δ vStar s s' G₁ G₂ ι =
      Matrix.of (itoNoise (comparisonMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂) (contPointNoise S s s' G₁ G₂ ι)) :=
  rfl

end QD.M7
