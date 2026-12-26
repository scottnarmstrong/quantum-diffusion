module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M2.Ito

/-!
# Column weights and balls for the column tests (§11.4), and the trace iteration of a change of parameter (§12)

Source: (`u_x`, `W_x`, zero extension), Proposition 11.7 (the shifted weights) (`Q_{r'}`);
proof of Proposition 12.1 ((12.2)), §12.2 (the profile-normalized change).

The column masses `p_x` and the quadratic form `U(ψ)` are those of (8.1) (Definition 8.3, of §8) with `s₀ = s_J`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M7

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Column weights (Proposition 11.7) -/

/-- The extension by zero of a site function on `Λ` to all of `ℤ³` (§11.4 "We extend `u` and `Su` by zero outside `Λ`
when translating them"). -/
noncomputable def extendZero (f : Λ → ℝ) : (Fin 3 → ℤ) → ℝ :=
  fun y => if h : y ∈ Λ then f ⟨y, h⟩ else 0

/-- The site weight `u_x = 1 + ‖Im (G_{s_J})_{xx}‖` (§11.4), from the shifted resolvent `G = G_{s_J}` of the prescribed
upper parameter. -/
noncomputable def columnWeightU (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℝ :=
  fun x => 1 + matOpNorm (matImPart (block G x x))

/-- The column weight `W_x = 1 + (S Im g_{s_J})_x + u_x + (S u)_x` (§11.4), from the trace field `g = g_{s_J}` and the
resolvent `G = G_{s_J}`. -/
noncomputable def columnWeightW (S : Matrix Λ Λ ℝ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℝ :=
  fun x => 1 + (S *ᵥ fun y => (g y).im) x + columnWeightU G x + (S *ᵥ columnWeightU G) x

/-- The first shifted column weight of Proposition 11.7, with `u + Su` replaced by `u(· + b) + S(u(· + b))`, `u` extended by
zero
outside `Λ`: `1 + (S Im g)_x + u(x + b) + (S u(· + b))_x`. -/
noncomputable def columnWeightShift (S : Matrix Λ Λ ℝ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (b : Fin 3 → ℤ) : Λ → ℝ :=
  fun x => 1 + (S *ᵥ fun y => (g y).im) x + extendZero (columnWeightU G) (x.1 + b) +
    (S *ᵥ fun y : Λ => extendZero (columnWeightU G) (y.1 + b)) x

/-- The second shifted column weight of Proposition 11.7, with `u + Su` replaced by `u(· + b) + (Su)(· + b')`, both extended
by
zero outside `Λ`: `1 + (S Im g)_x + u(x + b) + (Su)(x + b')`. -/
noncomputable def columnWeightShift₂ (S : Matrix Λ Λ ℝ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (b b' : Fin 3 → ℤ) : Λ → ℝ :=
  fun x => 1 + (S *ᵥ fun y => (g y).im) x + extendZero (columnWeightU G) (x.1 + b) +
    extendZero (S *ᵥ columnWeightU G) (x.1 + b')

/-- The ball `Q_{r'} = {x ∈ Λ : |x - x₀|_∞ < r'}` (proof of Proposition 11.7). -/
noncomputable def supBall (Λ : Finset (Fin 3 → ℤ)) (x₀ : Fin 3 → ℤ) (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Λ.filter fun x => (supDist x x₀ : ℝ) < r

/-! ### Change of the spectral parameter (proof of Proposition 12.1, §12.2) -/

/-- The trial resolvent `G(b) = (G⁻¹ - (z' - z) - τ diag(S b))⁻¹` of (12.2) (proof of Proposition 12.1), for the old resolvent
`G`, the change `δz = z' - z` of the parameter and a trace change `b`. Lean's inverse is `0` on singular matrices: statements
assert `G` invertible and `u ‖G‖ ≤ 1/2` with `u = |z' - z| + τ ‖b‖_∞`, which makes the inverse exist. -/
noncomputable def trialResolvent (S : Matrix Λ Λ ℝ) (τ : ℝ) (δz : ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Λ → ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  (G⁻¹ - δz • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - (τ : ℂ) • orbDiag (cplx S *ᵥ b))⁻¹

/-- The map `b ↦ b + 𝓘(⟨G(b)⟩ - g - b)` of (12.2) (proof of Proposition 12.1), with the frozen inverse Jacobian
`𝓘 = (1 - τ X⁺⁺ S)⁻¹` (`QD.traceSolve`), the old trace field `g` and the vector `⟨G(b)⟩` of normalized site traces. -/
noncomputable def traceIteration (S : Matrix Λ Λ ℝ) (τ : ℝ) (δz : ℂ) (𝓘 : Matrix Λ Λ ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (b : Λ → ℂ) : Λ → ℂ :=
  b + 𝓘 *ᵥ (siteTraces (trialResolvent S τ δz G b) - g - b)

/-- The change of the blocks measured after division by the profile (§12.2 "For the profile the change is measured after
division by `p_J`"): `max_{x,y} ‖G'_{xy} - G_{xy}‖ / p_J(x, y)` with `p_J` of order `q` (`QD.profile`). The maximum is over the
finite set `Λ × Λ` (`0` on the empty cube). -/
noncomputable def profileNormalizedChange (Cpr q J : ℝ) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  ⨆ x : Λ, ⨆ y : Λ, matOpNorm (block (G' - G) x y) / profile Cpr q J x.1 y.1

end QD.M7
