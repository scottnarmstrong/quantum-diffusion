module

public import QD.Defs.M7.Continuation
public import QD.Defs.M1.Transforms
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The Itô coefficients of `C°_{τ'}` and `𝒞_{τ'}` along the path, per direction and per root (§11.3)

Source: §11.2 ("Fix a doubling interval … For a deterministic final time `s'` in it, consider
(11.1) as a function of `s ≤ s'`, and form `C°_{τ'}` and, at a real parameter, `𝒞_{τ'}` from `v_s, 𝒴`, with
`τ' = 1 - s'`. We need the spatial dependence of their Itô coefficients"), Lemma 11.3 ("each noise coefficient
and each contribution of one root to the drift of `C°_{τ'}` and `𝒞_{τ'}`"), proof of Lemma 11.3 (Step 1: the root generator
`∂_u + ½∑_{ι∈𝒜}∂²_{V_ι}`, "Differentiating the transforms includes their products with the noise of `𝒴` and with one another").

**Construction.** The state is the pair `(v, 𝒴)` in the real normed space `(Λ → ℂ) × (Λ → Λ → ℂ)` (matrices read in the Pi type
with `Matrix.of.symm`), as in the statement of Lemma 6.3 (`QD/Statements/M2/M2Cancellation.lean`):
* `v = (g(z₁) - g(z₂))/(2i)` with `g = ⟨G⟩` the normalized site traces (`QD.traceGap`, `QD.siteTraces`);
* `𝒴 = (1 - (s' - s)XS)⁻¹X`, `X = 𝒳(G₁, G₂)` (`QD.continuation`).
Their Itô coefficients are those of Lemma 6.1 and Lemma 6.2 (§6.1): the noise of `v` in the
direction `ι` is `(f_ι(G₁) - f_ι(G₂))/(2i)` (`QD.traceCoeff`), its drift at the root `b` is `(f^dr_b(G₁) - f^dr_b(G₂))/(2i)`
(`QD.rootTraceDrift`); the noise of `𝒴` is `𝓡 N_ι 𝓡'` and its drift at `b` is `𝓡(Ψ_b + (s'-s)∑_{ι∈b} N_ι S 𝓡 N_ι)𝓡'`
((6.9)). For a lower parameter the resolvent passed is `G(z̄)^*`; the formulas of `QD.traceCoeff`, `QD.rootTraceDrift`
then give the conjugated trace coefficients themselves, since `𝒳(A^*, A^*) = conj 𝒳(A, A)`.
`C°_{τ'}` and `𝒞_{τ'}` are maps `Φ` of `(v, 𝒴)` ((6.10), (6.11) at the fixed `τ'`, `Δ`, `v_*`, `𝒬`). By Itô's
formula their noise coefficient in the direction `ι` is `DΦ(p)[q_ι]` and the contribution of the root `b` to their drift is
`DΦ(p)[d_b] + ½∑_{ι∈𝒜(b)} D²Φ(p)[q_ι, q_ι]` (`QD.M7.itoNoise`, `QD.M7.itoRootDrift`), with `p`, `q_ι`, `d_b` the value, noise
and root drift of `(v, 𝒴)`. The sum over the roots is the full drift (proof of Lemma 11.3 "The sum of the root generators is the
full
generator").

Side conditions (statements assert them): `IsUnit (1 - τX⁺⁺S)` at each parameter (`QD.traceSolve`), `IsUnit (1 - (s'-s)XS)`
(the factors `𝓡`, `𝓡'`), `|Δ| + τ' > 0` (the transform), and for `𝒞_{τ'}` `IsUnit (1 + τ'𝒴(1 - S))` (the transfer; then the map
is smooth at `p`, so the `fderiv` are the derivatives). The map of `C°_{τ'}` is polynomial in `(v, 𝒴)`: no condition.
-/

@[expose] public section

open scoped Matrix

namespace QD.M7

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Itô coefficients of a `C²` function of an Itô state -/

/-- The noise coefficient of `Φ(p_s)` in one real Brownian direction, for a state with value `p` and noise coefficient `q` in that
direction: `DΦ(p)[q]` (Itô's formula). -/
noncomputable def itoNoise {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (p q : E) : F :=
  fderiv ℝ Φ p q

/-- The contribution of one root to the drift of `Φ(p_s)` (the root generator `∂_u + ½∑_{ι∈𝒜}∂²_{V_ι}`, proof of Lemma 11.3),
for a
state with value `p`, root drift `d` and noise coefficients `q ι` in the directions `ι ∈ A` of the root:
`DΦ(p)[d] + ½∑_{ι∈A} D²Φ(p)[q_ι, q_ι]`. -/
noncomputable def itoRootDrift {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : E → F) (p d : E) (A : Finset κ) (q : κ → E) : F :=
  fderiv ℝ Φ p d + (1 / 2 : ℝ) • ∑ ι ∈ A, fderiv ℝ (fderiv ℝ Φ) p (q ι) (q ι)

/-! ### The coefficients of `v` and `𝒴` (Lemma 6.1, Lemma 6.2, §6.1) -/

/-- The noise coefficient of `v = (g(z₁) - g(z₂))/(2i)` in the direction `ι`: `(f_ι(G₁) - f_ι(G₂))/(2i)` ((6.3)), with
`G₁` the resolvent at the first parameter and `G₂` that at the second (`G(z̄)^*` for a lower parameter). -/
noncomputable def traceGapNoise (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) : Λ → ℂ :=
  traceGap (traceCoeff S s G₁ (direction S ι)) (traceCoeff S s G₂ (direction S ι))

/-- The drift of `v` at the root `b`: `(f^dr_b(G₁) - f^dr_b(G₂))/(2i)` ((6.4)). -/
noncomputable def traceGapRootDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Λ → ℂ :=
  traceGap (rootTraceDrift S s G₁ b) (rootTraceDrift S s G₂ b)

/-- The noise coefficient of the continuation `𝒴 = (1 - (s' - s)XS)⁻¹X` in the direction `ι`, `𝓡 N_ι 𝓡'` ((6.9),
Lemma 6.2), with `X = 𝒳(G₁, G₂)`, `N_ι = QD.pairNoise`. -/
noncomputable def contNoise (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) : Matrix Λ Λ ℂ :=
  contFactorLeft S (s' - s) (twoRes G₁ G₂) * pairNoise S s G₁ G₂ ι * contFactorRight S (s' - s) (twoRes G₁ G₂)

/-- The drift of `𝒴` at the root `b`, `𝓡(Ψ_b + (s' - s)∑_{ι∈b} N_ι S 𝓡 N_ι)𝓡'` ((6.9), Lemma 6.2;
proof of Lemma 11.3), with `Ψ_b = QD.pairRootDrift`. -/
noncomputable def contRootDrift (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) :
    Matrix Λ Λ ℂ :=
  contFactorLeft S (s' - s) (twoRes G₁ G₂) *
      (pairRootDrift S s G₁ G₂ b + ((s' - s : ℝ) : ℂ) • ∑ ι ∈ directionSet b,
        pairNoise S s G₁ G₂ ι * cplx S * contFactorLeft S (s' - s) (twoRes G₁ G₂) * pairNoise S s G₁ G₂ ι) *
    contFactorRight S (s' - s) (twoRes G₁ G₂)

/-- The state `(v, 𝒴)` at the time `s` for the horizon `s'`: `v = (⟨G₁⟩ - ⟨G₂⟩)/(2i)` and `𝒴` the continuation of
`X = 𝒳(G₁, G₂)` from `s` to `s'` (§11.2). -/
noncomputable def contPoint (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGap (siteTraces G₁) (siteTraces G₂), Matrix.of.symm (continuation S (s' - s) (twoRes G₁ G₂)))

/-- The noise coefficient of the state `(v, 𝒴)` in the direction `ι`. -/
noncomputable def contPointNoise (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGapNoise S s G₁ G₂ ι, Matrix.of.symm (contNoise S s s' G₁ G₂ ι))

/-- The drift of the state `(v, 𝒴)` at the root `b`. -/
noncomputable def contPointRootDrift (S : Matrix Λ Λ ℝ) (s s' : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (b : Root Λ) : (Λ → ℂ) × (Λ → Λ → ℂ) :=
  (traceGapRootDrift S s G₁ G₂ b, Matrix.of.symm (contRootDrift S s s' G₁ G₂ b))

/-! ### `C°_{τ'}` and `𝒞_{τ'}` as maps of `(v, 𝒴)` ((11.2), (11.3); (6.10), (6.11)) -/

/-- `C°_{τ'}` as a function of `(v, 𝒴)` at fixed `τ'`, `Δ`, `v_*` and grid average `𝒬` (§11.1, §6.2):
`(v, 𝒴) ↦ 𝒮ᵗ(1 - τ'𝒴S)T - α_{τ'} diag(Tᵗ𝟙)` with `T = QD.transformT 𝒬 τ' Δ v_* v`. -/
noncomputable def centredCircMap (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ' : ℝ) (Δ vStar : ℂ) :
    (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ) :=
  fun p => Matrix.of.symm (centredCirc S τ' Δ vStar (Matrix.of p.2) (transformT 𝒬 τ' Δ vStar p.1))

/-- `𝒞_{τ'} = Tᵗ 𝓕 T` as a function of `(v, 𝒴)`, with `𝓕 = 1 - (1 + τ'𝒴(1 - S))⁻¹ τ'𝒴` (§11.1, §6.2). At a
real parameter `Δ = 0`. -/
noncomputable def comparisonMap (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ' : ℝ) (Δ vStar : ℂ) :
    (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ) :=
  fun p => Matrix.of.symm (comparisonC (transformT 𝒬 τ' Δ vStar p.1) (transfer S τ' (Matrix.of p.2)))

/-! ### The coefficients of `C°_{τ'}` and `𝒞_{τ'}` along the path (Lemma 11.3) -/

/-- The noise coefficient of `C°_{τ'}` (`τ' = 1 - s'`) in the real Brownian direction `ι`, at the time `s` with resolvents
`G₁`, `G₂` of the opposite-sign pair (upper first). -/
noncomputable def centredCircNoise (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) : Matrix Λ Λ ℂ :=
  Matrix.of (itoNoise (centredCircMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂) (contPointNoise S s s' G₁ G₂ ι))

/-- The contribution of the root `b` to the drift of `C°_{τ'}` (`τ' = 1 - s'`) at the time `s`. -/
noncomputable def centredCircRootDrift (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : Matrix Λ Λ ℂ :=
  Matrix.of (itoRootDrift (centredCircMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂)
    (contPointRootDrift S s s' G₁ G₂ b) (directionSet b) (contPointNoise S s s' G₁ G₂))

/-- The noise coefficient of `𝒞_{τ'}` (`τ' = 1 - s'`) in the direction `ι` at the time `s` (at a real parameter: `Δ = 0`,
`G₂ = G₁^*`, `v_* = v_*(E)`). -/
noncomputable def comparisonNoise (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) : Matrix Λ Λ ℂ :=
  Matrix.of (itoNoise (comparisonMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂) (contPointNoise S s s' G₁ G₂ ι))

/-- The contribution of the root `b` to the drift of `𝒞_{τ'}` (`τ' = 1 - s'`) at the time `s`. -/
noncomputable def comparisonRootDrift (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Δ vStar : ℂ) (s s' : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) : Matrix Λ Λ ℂ :=
  Matrix.of (itoRootDrift (comparisonMap S 𝒬 (1 - s') Δ vStar) (contPoint S s s' G₁ G₂)
    (contPointRootDrift S s s' G₁ G₂ b) (directionSet b) (contPointNoise S s s' G₁ G₂))

end QD.M7
