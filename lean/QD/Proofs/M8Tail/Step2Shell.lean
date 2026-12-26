module

public import QD.Proofs.M8Tail.Step2
public import QD.Lib.MatrixNorms

/-!
# Step 2 of Lemma 13.9: the inner part against a shell

"Cover each dyadic shell at radius `r'' ≥ r'` by six boxes at distance at least `r''/2` from the inner ball. By (8.13)
the mass sent from the inner part of `ξ_m` to this shell, divided by `h(s')²`, is bounded by
`CR⁴h(s₁)^{-3/2}(r'')^{3/2}(h(s')/r'')^{200}`."

The mass sent from a row vector `ξ` through `X̄` to a set of columns is a pairing `∑_z ξ_z (Z𝟙)_z` with `Z = P'X̄P''`; by
Cauchy–Schwarz and the operator norm it is at most `‖Z‖‖ξ‖₂√|Λ''|` (`sum_mul_mulVec_le`; `matOpNorm Z = ‖Z‖` in the `L²`
operator norm, `QD.Lib.Moment.matOpNorm_eq_norm` is `rfl`). The factor `‖P'X̄P''‖` is the left side of `QD.M3Separated.Stmt`
for `X̄`, whose hypotheses are `‖X̄‖ ≤ 4h²` (`QD.Continuation.Stmt`) and (8.10) (`QD.M8DetdampingClaim.Stmt`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cauchy–Schwarz with the operator norm: `‖∑_z u_z (Zv)_z‖ ≤ ‖Z‖ √(∑‖u‖²) √(∑‖v‖²)`. -/
lemma sum_mul_mulVec_le (Z : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ‖∑ z, u z * (Z *ᵥ v) z‖ ≤ ‖Z‖ * Real.sqrt (∑ z, ‖u z‖ ^ 2) * Real.sqrt (∑ z, ‖v z‖ ^ 2) := by
  have h1 : ‖∑ z, u z * (Z *ᵥ v) z‖ ≤ ∑ z, ‖u z‖ * ‖(Z *ᵥ v) z‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_mul _ _).le)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖u z‖) (fun z => ‖(Z *ᵥ v) z‖)
  have h3 : Real.sqrt (∑ z, ‖(Z *ᵥ v) z‖ ^ 2) ≤ ‖Z‖ * Real.sqrt (∑ z, ‖v z‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg Z), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (Lib.MatrixNorms.sum_norm_sq_mulVec_le Z v)
  calc ‖∑ z, u z * (Z *ᵥ v) z‖ ≤ Real.sqrt (∑ z, ‖u z‖ ^ 2) * Real.sqrt (∑ z, ‖(Z *ᵥ v) z‖ ^ 2) := h1.trans h2
    _ ≤ Real.sqrt (∑ z, ‖u z‖ ^ 2) * (‖Z‖ * Real.sqrt (∑ z, ‖v z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = ‖Z‖ * Real.sqrt (∑ z, ‖u z‖ ^ 2) * Real.sqrt (∑ z, ‖v z‖ ^ 2) := by ring

/-- The mass sent from `ξ` on `Λ'` to the columns `Λ''` through `X`: with `P' = diag 𝟙_{Λ'}`, `P'' = diag 𝟙_{Λ''}`,
`‖∑_z ξ_z (P'XP''𝟙)_z‖ ≤ ‖P'XP''‖ √(∑‖ξ‖²) √|Λ''|`, and `(P'XP''𝟙)_z = 𝟙_{Λ'}(z) ∑_{x ∈ Λ''} X_{zx}`. -/
lemma shell_pairing_le {Λ : Finset (Fin 3 → ℤ)} (X : Matrix Λ Λ ℂ) (Λ' Λ'' : Finset (Fin 3 → ℤ)) (ξ : Λ → ℂ) :
    ‖∑ z, ξ z * ((Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')) *ᵥ fun _ => 1) z‖ ≤
      ‖Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')‖ * Real.sqrt (∑ z, ‖ξ z‖ ^ 2) *
        Real.sqrt (∑ z : Λ, ‖(indicator Λ'' z : ℂ)‖ ^ 2) := by
  have h := sum_mul_mulVec_le (Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')) ξ (indicator Λ'')
  have e : (Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')) *ᵥ (fun _ => (1 : ℂ)) =
      (Matrix.diagonal (indicator Λ') * X * Matrix.diagonal (indicator Λ'')) *ᵥ indicator Λ'' := by
    have hd : Matrix.diagonal (indicator Λ'') *ᵥ (fun _ => (1 : ℂ)) =
        Matrix.diagonal (indicator (Λ := Λ) Λ'') *ᵥ indicator Λ'' := by
      funext x
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      unfold indicator
      split_ifs <;> simp
    rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_mulVec]
  rw [e]
  exact h

end QD.M8Tail
