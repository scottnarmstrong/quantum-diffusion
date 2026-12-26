module

public import QD.Defs.M3.Columns
public import QD.Defs.M2.Ito

/-!
# Drifts over a set of roots, the residual drift of the two-resolvent matrix, the products `Φ(f)` and the box quantities (§7)

Sources: §7.2 (sums over a set `𝒮` of roots; the coefficients `g'_ι`, `V'_ι`, `G'_ι` of (7.9)
are `QD.traceCoeff`, `QD.modDirection` and `QD.resolventNoise`) (`𝒲 = GΥG`, (7.12), (7.13)),
§7.3 (`X'_ι`, `X_res`, (7.20)) (`Φ(f)`, `Φ̃(f)`, `u_f`, (7.22)).

The resolvent `G` is an orbital matrix on the cube `Λ`, the walk `S : Matrix Λ Λ ℝ` gives the directions `V_ι = QD.direction S ι`,
`s` is the time and `τ = 1 - s`. A set of roots is `𝒮 : Finset (QD.Root Λ)`; "`ι ∈ 𝗋`" is `ι.root = 𝗋` (`QD.CubeDirection.root`). For a
lower parameter the paper's coefficients are adjointed and conjugated: pass the
adjoint resolvent, as in the definitions (`QD/Defs/M2/Ito.lean`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M3

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Υ⁰` summed over the roots of `𝒮` (§7.2, (7.12)):
`Υ⁰ = -τ ∑_ι (V_ι G diag(S g'_ι) + diag(S g'_ι) G V_ι) + τ² ∑_ι diag(S g'_ι) G diag(S g'_ι)`, the sums over the directions of `𝒮`;
it is `∑_{b ∈ 𝒮} Υ⁰_b` of (6.4) (`QD.upsilonZero`, `Υ⁰_b = ∑_{ι ∈ b} (V'_ι G V'_ι - V_ι G V_ι)`). -/
noncomputable def upsilonZeroOn (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ b ∈ 𝒮, upsilonZero S s G b

/-- The drift `g_d = 𝓘 ⟨G Υ⁰ G⟩` of the trace field over `𝒮` (§7.2, (7.13)), with `𝓘 = (1 - τ X⁺⁺ S)⁻¹`
(`QD.traceSolve`; statements assert its invertibility). -/
noncomputable def traceDriftOn (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    Λ → ℂ :=
  traceSolve S s G *ᵥ siteTraces (G * upsilonZeroOn S s G 𝒮 * G)

/-- `Υ = Υ⁰ + τ diag(S g_d)` over `𝒮` (§7.2, (7.13)). -/
noncomputable def upsilonOn (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  upsilonZeroOn S s G 𝒮 + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceDriftOn S s G 𝒮)

/-- The drift of `G` summed over `𝒮`, `𝒲 = G Υ G` (§7.2). With all roots it is `QD.resolventDrift`. -/
noncomputable def resolventDriftOn (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  G * upsilonOn S s G 𝒮 * G

/-- The drift of the two-resolvent matrix `X = 𝒳(G₁, G₂)` summed over `𝒮` (§7.3, by the product formula
(6.8)): the two terms with the drift `𝒲` of one resolvent in one position, plus, for every direction `ι` of `𝒮`, the product of
the two noise coefficients `G'_ι = -G V'_ι G` (`QD.resolventNoise`) with the same `ι`, each at the parameter of its
place. -/
noncomputable def pairDriftOn (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒮 : Finset (Root Λ)) :
    Matrix Λ Λ ℂ :=
  twoRes (resolventDriftOn S s G₁ 𝒮) G₂ + twoRes G₁ (resolventDriftOn S s G₂ 𝒮) +
    ∑ b ∈ 𝒮, ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
      twoRes (resolventNoise S s G₁ ι) (resolventNoise S s G₂ ι)

/-- The residual drift `X_res` over `𝒮` (§7.3): the drift of `X = 𝒳(G₁, G₂)` summed over `𝒮` after subtracting
`∑_{𝗋 ∈ 𝒮} X S_𝗋 X`, where `S_𝗋` is the part of `S` on the site or the two orientations of the bond `𝗋` (`QD.rootMatrix`).
With all roots, `dX = ∑_ι X'_ι dW_ι + (XSX + X_res) ds` ((7.20), a claim of the paper); the noise
coefficient `X'_ι` is `QD.pairNoise`. -/
noncomputable def residualDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (𝒮 : Finset (Root Λ)) : Matrix Λ Λ ℂ :=
  pairDriftOn S s G₁ G₂ 𝒮 - ∑ b ∈ 𝒮, twoRes G₁ G₂ * cplx (rootMatrix S b) * twoRes G₁ G₂

/-- `Φ(f) = G_s(z₁) diag(f) G_s(z₂)` for a site vector `f` (§7.3, (7.21)); `Φ̃(f) = G_s(z₂) diag(f) G_s(z₁)` is
`productPhi G₂ G₁ f`. -/
def productPhi (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  G₁ * orbDiag f * G₂

/-- `u_f` (§7.3): the sum, over the distinct upper parameters `z ∈ U` underlying the pair, of `X⁺|f| + (X⁺)ᵗ|f|`, where
`Xp z = X⁺_s(z) = 𝒳(G_s(z), G_s(z)^*)`. The entries of `X⁺` are real and nonnegative (a fact), so `u_f` is real; the real part is
taken. -/
noncomputable def uWeight (U : Finset ℂ) (Xp : ℂ → Matrix Λ Λ ℂ) (f : Λ → ℂ) : Λ → ℝ :=
  fun x => ∑ z ∈ U, ((Xp z *ᵥ fun y => (‖f y‖ : ℂ)) x + ((Xp z)ᵀ *ᵥ fun y => (‖f y‖ : ℂ)) x).re

/-- The mass `b_f = fᵗ X⁺ f` of (7.22) (§7.3), for the indicator `f = 𝟙_𝒜` (`QD.indicator`); real since the
entries of `X⁺` are real. -/
noncomputable def boxMass (Xp : Matrix Λ Λ ℂ) (f : Λ → ℂ) : ℝ :=
  (f ⬝ᵥ (Xp *ᵥ f)).re

/-- The quantity `𝖰_f = h⁻² (‖u₁‖₂² + ‖u₂‖₂²)` of (7.22) (§7.3), with the two images `u₁ = X⁺ f`, `u₂ = (X⁺)ᵗ f`. -/
noncomputable def boxQ (h : ℝ) (Xp : Matrix Λ Λ ℂ) (f : Λ → ℂ) : ℝ :=
  (h ^ 2)⁻¹ * (euclidNormSq (Xp *ᵥ f) + euclidNormSq (Xpᵀ *ᵥ f))

end QD.M3
