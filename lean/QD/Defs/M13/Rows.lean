module

public import QD.Defs.M2.Ito
public import QD.Defs.Observables.Laws
public import QD.Defs.M4.Tests
public import QD.Defs.M7.Columns

/-!
# The row of §18 and its coefficients, on the cube

Paper. Matrices are orbital matrices on a cube `Λ` (conventions: `Matrix (Λ × Fin M) (Λ × Fin M) ℂ`,
vectors `Λ × Fin M → ℂ`, the walk `S : Matrix Λ Λ ℝ`); the resolvents `G` are parameters (the paper's `G_s(z)` for an upper
parameter, `G_s(z̄)^*` for a lower one, §18.1), so every object here is a literal formula in them.

* `rowForm J G ψ` ((18.2) ): `U(ψ) = ⟨ψ, Im G ψ⟩ + J^{-10^{-10}} ‖ψ‖²`, with `G = G_{s_J}(E)` (the cube resolvent at
  the positive branch "The form … is evaluated on the cube").
* The weights are earlier objects, not redefined: `w^z = S Im g_{s_J}(z)` is C1's `QD.M4.weightField S g`
  (Definition 8.3); `u^z_x = 1 + ‖Im(G_{s_J}(z))_{xx}‖` is C3's `QD.M7.columnWeightU G` and `w = 𝟙 + w^E + u^E + S u^E` is C3's
  `QD.M7.columnWeightW S g G` (`u_x`, `W_x` of §11.4, the same formulas), with `g`, `G` at `z = E`.
* The test `f_r` at the sites is D1's `sampleScaled r f` (first defined at §16.1).
* `rowVector G₂ G₁ ψ₂ ψ₁` ((18.6), §18.2): `Y_s(x) = ⟨ψ₂, G_s(z₂) P_x G_s(z₁) ψ₁⟩`.
* `rowNoise S s G₂ G₁ ψ₂ ψ₁ ι` (Lemma 18.5): `Y^m_{s,ι}`, "the sum of the two rows obtained by inserting the noise coefficient of
  (6.5) into one of the two factors": the noise coefficient `G'_ι = -G V'_ι G` of `G` (Lemma 6.1) is `QD.resolventNoise`, so
  `Y^m_{s,ι}(x) = ⟨ψ₂, G'₂ P_x G₁ ψ₁⟩ + ⟨ψ₂, G₂ P_x G'₁ ψ₁⟩`, each at its own parameter.
* `rowDrift S s G₂ G₁ ψ₂ ψ₁`: `Y^d_s`, "the drift remaining after subtracting `Y_s S X_s`": the drift of
  `G₂ P_x G₁` by Itô's product rule (the two insertions of `𝒲 = G Υ G` and the covariation `∑_ι G'₂ P_x G'₁` of the noise
  coefficients `QD.resolventNoise`), paired
  with the inputs, minus `(Y_s S X_s)_x` with `X_s = X_s(z₂, z₁) = 𝒳(G₂, G₁)` (`twoRes`).
* `lastLength r J ν₂`, `lastTau`, `lastTime` (§18.3): `h_b = r J^{-ν₂}`, `τ_b = h_b^{-2} - η`, `s_b = 1 - τ_b`.
* `adaptedTest S τ X f` ((18.13), proof of Lemma 18.6): `f̃_s = f_r + τ S X̄₁ f_r`, with `τ = 1 - s`.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The regularized initial form `U(ψ) = ⟨ψ, Im G ψ⟩ + J^{-10^{-10}} ‖ψ‖²` ((18.2), §18), for `G = G_{s_J}(E)`. -/
noncomputable def rowForm (J : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Λ × Fin M → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (matImPart G *ᵥ ψ)).re + J ^ (-(1 / 10 ^ 10 : ℝ)) * (star ψ ⬝ᵥ ψ).re

/-- **The row** `Y_s(x) = ⟨ψ₂, G_s(z₂) P_x G_s(z₁) ψ₁⟩` ((18.6), §18.2), with `G₂ = G_s(z₂)`, `G₁ = G_s(z₁)`. -/
def rowVector (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) : Λ → ℂ :=
  fun x => star ψ₂ ⬝ᵥ ((G₂ * siteProj M x * G₁) *ᵥ ψ₁)

/-- The martingale coefficient `Y^m_{s,ι}` of the row (Lemma 18.5): the noise coefficient `G'_ι = -G V'_ι G` of (6.5)
(`QD.resolventNoise`) inserted into one factor, summed over the two factors. -/
noncomputable def rowNoise (S : Matrix Λ Λ ℝ) (s : ℝ) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ)
    (ι : CubeDirection Λ M) : Λ → ℂ :=
  fun x => star ψ₂ ⬝ᵥ
    ((resolventNoise S s G₂ ι * siteProj M x * G₁ + G₂ * siteProj M x * resolventNoise S s G₁ ι) *ᵥ ψ₁)

/-- The drift `Y^d_s` of the row (Lemma 18.5): the drift of `⟨ψ₂, G₂ P_x G₁ ψ₁⟩` by Itô's product rule with (6.5) (the drifts
`𝒲 = QD.resolventDrift` and the covariation of the noise coefficients `QD.resolventNoise`), minus `(Y_s S X_s)_x`,
`X_s = X_s(z₂, z₁)`. -/
noncomputable def rowDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    Λ → ℂ :=
  fun x => star ψ₂ ⬝ᵥ
      ((resolventDrift S s G₂ * siteProj M x * G₁ + G₂ * siteProj M x * resolventDrift S s G₁ +
        ∑ ι : CubeDirection Λ M, resolventNoise S s G₂ ι * siteProj M x * resolventNoise S s G₁ ι) *ᵥ ψ₁) -
    (rowVector G₂ G₁ ψ₂ ψ₁ ᵥ* cplx S ᵥ* twoRes G₂ G₁) x

/-- The length `h_b = r J^{-ν₂}` of the last interval (§18.3). -/
noncomputable def lastLength (r J ν₂ : ℝ) : ℝ :=
  r * J ^ (-ν₂)

/-- `τ_b = h_b^{-2} - η` (§18.3). -/
noncomputable def lastTau (r J ν₂ η : ℝ) : ℝ :=
  lastLength r J ν₂ ^ (-2 : ℝ) - η

/-- The start `s_b = 1 - τ_b` of the last interval (§18.3). -/
noncomputable def lastTime (r J ν₂ η : ℝ) : ℝ :=
  1 - lastTau r J ν₂ η

/-- The adapted test `f̃_s = f_r + τ S X̄₁ f_r` ((18.13), proof of Lemma 18.6), with `τ = 1 - s` and `X = X̄₁`.
-/
def adaptedTest (S : Matrix Λ Λ ℝ) (τ : ℝ) (X : Matrix Λ Λ ℂ) (f : Λ → ℂ) : Λ → ℂ :=
  f + (τ : ℂ) • ((cplx S * X) *ᵥ f)

end QD
