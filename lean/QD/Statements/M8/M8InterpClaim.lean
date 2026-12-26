module

public import QD.Defs.M8.Count

/-!
# Claim `M8InterpClaim` (the interpolation row and its derivative in a diagonal entry): the exact
statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M8InterpClaim

/-- **Claim `M8InterpClaim`**, §13.7 ((13.32), (13.33)).

"On the set where `Φ'_{·𝓔₀}` is invertible let `w = w' - w'_{𝓔₀}(Φ'_{·𝓔₀})⁻¹Φ'`, `G' = G - G_{·𝓔₀}(Φ'_{·𝓔₀})⁻¹Φ'` ... For a real
diagonal entry `u_b = (H^Λ_1)_{bb}` at a single orbital coordinate `b`, we have `∂_{u_b} w_i = -w_b G'_{bi}`. Indeed, differentiating
`Φ` contributes `-w_b G_{b·}` to the derivative of `w`. The derivative of the interpolation coefficient is
`-w_b G_{b𝓔₀}(Φ'_{·𝓔₀})⁻¹` since `w_{𝓔₀} = 0` identically."

Clause map (paper clause; Lean form; difference and reason):

* Data: a Hermitian `H` on the orbitals of a finite set of sites, `z = E + iη` with `η > 0`, `G = matResolvent H z`,
  `Φ = √η G`, `p + 1` rows `A` (independent of `H`: held fixed while `u_b` varies), a list `𝓔₀` of `p` coordinates,
  `w = M8.interpRow`, `G' = M8.interpResolvent`; hypothesis: `Φ'_{·𝓔₀}` invertible.
* "`w_{𝓔₀} = 0`": `w(𝓔₀ j) = 0` for every `j`.
* (13.33): with `H(u) = H + u E_{bb}` (the real diagonal entry at `b` shifted by `u`), `u ↦ w_i(H(u))` has derivative
  `-w_b G'_{bi}` at `u = 0` (every `u_b` is of this form for a shifted `H`).

Uses: Lemma 13.12.

Not vacuous: `p = 0` (then `w = A₀ Φ` and the identity is the derivative of the resolvent).

Words of the proof: `∂G = -G E_{bb} G`; the derivative of `(Φ'_{·𝓔₀})⁻¹`; `w_{𝓔₀} = 0`. -/
def Stmt : Prop :=
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η : ℝ), H.IsHermitian → 0 < η →
  ∀ (p : ℕ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔₀ : Fin p → Λ × Fin M),
    let z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
    let G := matResolvent H z
    IsUnit (((A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id).submatrix id 𝓔₀) →
    let w := M8.interpRow η G A 𝓔₀
    (∀ j, w (𝓔₀ j) = 0) ∧
    ∀ b i : Λ × Fin M,
      HasDerivAt (fun u : ℝ =>
          M8.interpRow η (matResolvent (H + Matrix.diagonal (fun q => if q = b then (u : ℂ) else 0)) z) A 𝓔₀ i)
        (-(w b * M8.interpResolvent η G A 𝓔₀ b i)) 0

end QD.M8InterpClaim
