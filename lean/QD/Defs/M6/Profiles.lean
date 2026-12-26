module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M2.Displacement

/-!
# Profiles and block quantities of §10 (short lengths)

* `M6.sqProfile C_pr q h x y = f_h(x,y)`, the squared profile of order `q` ((10.1), §10.1). The profile
  `p_h = √f_h` is `QD.profile C_pr q h` (the same formula as `p_J` of §3.1): for
  `C_pr q h > 0` both factors of `f_h` are positive and `√f_h = (1 + |x-y|_∞)^{-1/2}(1 + |x-y|_∞/(C_pr q h))^{-q/2}`.
* `M6.singletonGrid Λ`: the grid whose cells are single sites.
* `M6.IsFarTime C_pr q η x y s`: `s` lies in the far interval of `(x, y)`, `|x-y|_∞ ≥ C_pr q² h(s)` (§10.2); the near interval
  is its complement.
* The doubling intervals of §10.4 are those of Definition 8.4 with `s_in = 0` (C1's `QD.M4.doublingIndex`, `QD.M4.doublingStart`).
* `M6.blockMoment G x y = Y_{xy} = M^{-1/8} ‖G_{xy}‖₁₆²` and `M6.scaledDilation C_pr q h G x y = 𝒦_{xy}` ((10.8) ).
* `M6.IsPoleLevel C_op K λ`: `λ > ‖K‖` solves `(2M)⁻¹ Tr(λ - K)⁻² = (C_op/16)⁻²` ((10.9) ). Characterized,
  so a predicate.

The length is `h(s) = (1 - s + η)^{-1/2}` (`QD.heightLength (1 - s) η`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M6

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared profile of order `q` at the length `h` ((10.1), §10.1):
`f_h(x,y) = (1 + |x-y|_∞)⁻¹ (1 + |x-y|_∞/(C_pr q h))^{-q}`. The paper takes `C_pr ≥ 1`, `q ≥ 1`, `h > 0`; statements assert them
(otherwise the base of the power may be negative). The profile `p_h = √f_h` is `QD.profile C_pr q h`. -/
noncomputable def sqProfile (Cpr q h : ℝ) (x y : Fin 3 → ℤ) : ℝ :=
  (1 + (supDist x y : ℝ))⁻¹ * (1 + (supDist x y : ℝ) / (Cpr * q * h)) ^ (-q)

/-- The singleton grid on `Λ`, in which every cell consists of one site (§10.1): the finest partition of `Λ`. Its averaging
matrix `QD.cellAverage` is the identity. -/
def singletonGrid (Λ : Finset (Fin 3 → ℤ)) : Finpartition Λ :=
  ⊥

/-- The time `s` lies in the far interval of the pair of sites `(x, y)`: `|x-y|_∞ ≥ C_pr q² h(s)` with `h(s) = (1 - s + η)^{-1/2}`
(§10.2). The near interval is the set of times where this fails. -/
def IsFarTime (Cpr q η : ℝ) (x y : Fin 3 → ℤ) (s : ℝ) : Prop :=
  Cpr * q ^ 2 * heightLength (1 - s) η ≤ supDist x y

/-- `Y_{xy} = M^{-1/8} ‖G_{xy}‖₁₆²`, the square of the normalized Schatten norm of order `16` of the block ((10.8),
§10.2; `‖·‖₁₆` is unnormalized `QD.schattenNorm 16`). -/
noncomputable def blockMoment (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ℝ :=
  (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (block G x y) ^ 2

/-- `𝒦_{xy} = p(x,y)⁻¹ [[0, G_{xy}], [G_{xy}^*, 0]]`, the Hermitian dilation of the block divided by the profile `p = p_h` of
order `q` at the length `h` ((10.8), §10.2; the dilation is `QD.dilation`). -/
noncomputable def scaledDilation (Cpr q h : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  (((profile Cpr q h x.1 y.1)⁻¹ : ℝ) : ℂ) • dilation (block G x y)

/-- `λ` is the level `λ_{xy}` of (10.9) (§10.2) for the Hermitian `2M × 2M` matrix `K = 𝒦_{xy}`: `λ > ‖K‖` and
`(2M)⁻¹ Tr(λ Id - K)⁻² = (C_op/16)⁻²`. The paper takes `C_op > 16` and `M ≥ 1`; then the left side decreases strictly from `∞` to
`0` on `(‖K‖, ∞)`, so `λ` exists and is unique (a statement of its own). -/
def IsPoleLevel (Cop : ℝ) (K : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) (lam : ℝ) : Prop :=
  matOpNorm K < lam ∧
    ((2 * M : ℂ))⁻¹ * (((lam : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - K)⁻¹ ^ 2).trace =
      (((Cop / 16) ^ 2)⁻¹ : ℝ)

end QD.M6
