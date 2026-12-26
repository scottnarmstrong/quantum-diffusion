module

public import QD.Proofs.Rowslattice.CubeDif
public import QD.Lib.HermitianResolvent
public import QD.Lib.M9CellsTools

/-!
# Proposition 18.2, piece (a): the resolvents at signed parameters, on the lattice and on the cube

proof of Proposition 18.2 ("using the adjoint of the reversed block for the lower parameter"). Lemma 18.7 reads
the resolvent at a signed parameter as `G(z)` for the upper sign and `G(z)^*` for the lower one (`M13.signedRes`); on the
lattice, `Φ((s - z̄)⁻¹) = Φ((s - z)⁻¹)^*` (`adjoint_res` of `CubeAdjoint`, a hypothesis here). So the two clauses of (15.1) of Proposition
15.1 at
the upper parameter give both approximations that `matOpNorm_siteBlock_comp_sub_le` needs, for every sign (`cut_signed`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Rowslattice

variable {M : ℕ}

/-- **(15.1) at a signed parameter**: from the two clauses at the upper parameter `z`, the approximations of the resolvent at
`signedParam up z` and of its adjoint by the cube resolvent `signedRes up G` and its adjoint. -/
lemma cut_signed {Λ : Finset Site} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {z : ℂ}
    (hΦ : ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹) = Φ fun s => ((s : ℂ) - conj z)⁻¹) (up : Bool)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {P : Hil M → Prop} {K : ℝ}
    (hdir : ∀ ψ, P ψ → ‖Φ (fun s => ((s : ℂ) - z)⁻¹) ψ - extendCubeVec (G *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖)
    (hadj : ∀ ψ, P ψ → ‖ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹) ψ -
      extendCubeVec (Gᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) :
    (∀ ψ, P ψ → ‖Φ (fun s => ((s : ℂ) - M13.signedParam up z)⁻¹) ψ -
      extendCubeVec (M13.signedRes up G *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) ∧
    (∀ ψ, P ψ → ‖ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - M13.signedParam up z)⁻¹) ψ -
      extendCubeVec ((M13.signedRes up G)ᴴ *ᵥ restrictToCube Λ ψ)‖ ≤ K * ‖ψ‖) := by
  cases up
  · have e : (Φ fun s => ((s : ℂ) - M13.signedParam false z)⁻¹) =
        ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹) := by
      rw [hΦ]
      rfl
    have e2 : M13.signedRes false G = Gᴴ := rfl
    refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
    · rw [e, e2]
      exact hadj ψ hψ
    · rw [e, e2, ContinuousLinearMap.adjoint_adjoint, Matrix.conjTranspose_conjTranspose]
      exact hdir ψ hψ
  · exact ⟨hdir, hadj⟩

/-- The cube resolvent at a signed parameter has norm at most `|Im z|⁻¹`. -/
lemma norm_signedRes_le {Λ : Finset Site} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) (up : Bool) :
    ‖M13.signedRes up ((H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)‖ ≤ |z.im|⁻¹ := by
  have k := QD.Lib.HermitianResolvent.norm_inv_sub_smul_one_le hH hz
  cases up
  · change ‖((H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ‖ ≤ _
    rw [← Matrix.star_eq_conjTranspose, norm_star]
    exact k
  · exact k

/-- The shifted resolvent at time one is the resolvent of the cube matrix (any branch). -/
lemma shiftedResolvent_one' {Λ : Finset Site} (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (z : ℂ)
    (g : Λ → ℂ) : shiftedResolvent H S ((1 : NNReal) : ℝ) z g = (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ := by
  rw [NNReal.coe_one, QD.Lib.M9CellsTools.shiftedResolvent_one]
  rfl

end QD.Rowslattice
