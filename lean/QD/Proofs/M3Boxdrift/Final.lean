module

public import QD.Proofs.M3Boxdrift.Stoch
public import QD.Lib.HeightLength
public import QD.Defs.M4.Setting

/-!
# Lemma 7.9: the bounds in the variables of the statement

With `h_t² = (1 - t + η)⁻¹` (`QD.Lib.HeightLength.heightLength_sq`; `1 - t + η > 0` on a stability branch), `𝖰_f =
(1 + η - t) B_f(X⁺, X⁺)` and the drift `driftQ` of (7.35) is `h_t⁻² (B(X, D) + B(D, X) + ∑ B(N, N)) - B(X, X)`; the
deterministic bounds `QD.M3Boxdrift.point_bounds` then give both lines of (7.34)
.
-/

public section

open scoped Matrix

namespace QD.M3Boxdrift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On a stability branch at time `t ≤ 1`, `1 - t + η > 0`. -/
lemma height_pos {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {t E η : ℝ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S t ⟨E, η⟩ g) (hη : 0 ≤ η) (ht : t ≤ 1) : 0 < 1 - t + η := by
  rcases h with h | ⟨-, h⟩
  · have : 0 < η := h.1
    linarith
  · have : t < 1 := h.1
    linarith

/-- `𝖰_f = (1 + η - t) B_f(X, X)` with `h = h_t`. -/
lemma boxQ_eq (X : Matrix Λ Λ ℂ) (f : Λ → ℂ) {t η : ℝ} (hτ : 0 < 1 - t + η) :
    M3.boxQ (heightLength (1 - t) η) X f = (1 + η - t) * boxForm f (Matrix.of.symm X) (Matrix.of.symm X) := by
  rw [M3.boxQ, QD.Lib.HeightLength.heightLength_sq hτ, inv_inv, boxForm_self]
  rw [Equiv.apply_symm_apply]
  ring

/-- **Both lines of (7.34) at a live time**, for the drift `driftQ` and the coefficients `κ_ι`. -/
theorem final_point (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒜 : Finset (Fin 3 → ℤ)) {s η : ℝ} (m : ℂ) {R CV CV₁ CP υ : ℝ}
    (hτ : 0 < 1 - s + η) (hR : 1 ≤ R) (hCV₁ : 0 < CV₁) (hCV : CV₁ ≤ CV) (hCP : 0 < CP) (hυ : 0 < υ)
    (hcol : ∀ y, ∑ x, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * heightLength (1 - s) η ^ 2)
    (hrow : ∀ x, ∑ y, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * heightLength (1 - s) η ^ 2)
    (hres : √(M3.euclidNormSq (M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ *ᵥ indicator 𝒜)) +
        √(M3.euclidNormSq ((M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)ᵀ *ᵥ indicator 𝒜)) ≤
      CV₁ * R ^ 154 * υ * heightLength (1 - s) η ^ 3 *
        √(M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ (heightLength (1 - s) η) (twoRes G Gᴴ) (indicator 𝒜)))
    (hnoise : ∑ ι, (M3.euclidNormSq (pairNoise (walkMatrix c Λ) s G Gᴴ ι *ᵥ indicator 𝒜) +
        M3.euclidNormSq ((pairNoise (walkMatrix c Λ) s G Gᴴ ι)ᵀ *ᵥ indicator 𝒜)) ≤
      CV₁ * R ^ 8 * υ * heightLength (1 - s) η ^ 4 *
        (M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ (heightLength (1 - s) η) (twoRes G Gᴴ) (indicator 𝒜)))
    (hXK : matOpNorm (twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s m (starRingEnd ℂ m)) ≤
      heightLength (1 - s) η ^ 2 / 16)
    (hKcol : ∀ y : Λ, √(∑ x : Λ, ‖walkKernel (walkMatrix c Λ) s m (starRingEnd ℂ m) x y‖ ^ 2) ≤
      CP * √(heightLength (1 - s) η))
    (hsmall : 32 * CV * R ^ 1000 * υ ≤ 1) :
    driftQ (walkMatrix c Λ) (indicator 𝒜) (1 + η) s G ≤
      -(1 / 2) * heightLength (1 - s) η ^ 2 * M3.boxQ (heightLength (1 - s) η) (twoRes G Gᴴ) (indicator 𝒜) +
        32 * CP ^ 2 * R ^ 8 * heightLength (1 - s) η * (𝒜.card : ℝ) ^ 2 +
        4 * CV * R ^ 1000 * υ * heightLength (1 - s) η ^ 2 * M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) ∧
    ∑ ι : CubeDirection Λ M, ((1 + η - s) *
        (boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι)) +
          boxForm (indicator 𝒜) (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι))
            (Matrix.of.symm (twoRes G Gᴴ)))) ^ 2 ≤
      8 * CV * R ^ 1000 * υ * heightLength (1 - s) η ^ 2 *
        M3.boxQ (heightLength (1 - s) η) (twoRes G Gᴴ) (indicator 𝒜) *
        (M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ (heightLength (1 - s) η) (twoRes G Gᴴ) (indicator 𝒜)) := by
  have hh : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hτ _
  have e : (heightLength (1 - s) η ^ 2)⁻¹ = 1 + η - s := by
    rw [QD.Lib.HeightLength.heightLength_sq hτ, inv_inv]
    ring
  have pb := point_bounds c hc hdeg G (M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)
    (fun ι => pairNoise (walkMatrix c Λ) s G Gᴴ ι) 𝒜 s m hh hR hCV₁ hCV hCP hυ hcol hrow hres hnoise hXK hKcol hsmall
  rw [e] at pb
  refine ⟨?_, pb.2⟩
  have hd : driftQ (walkMatrix c Λ) (indicator 𝒜) (1 + η) s G =
      (1 + η - s) * (boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ))
          (Matrix.of.symm (twoRes G Gᴴ * cplx (walkMatrix c Λ) * twoRes G Gᴴ +
            M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)) +
        boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ * cplx (walkMatrix c Λ) * twoRes G Gᴴ +
            M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)) (Matrix.of.symm (twoRes G Gᴴ)) +
        ∑ ι, boxForm (indicator 𝒜) (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι))
          (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι))) -
      boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (twoRes G Gᴴ)) := by
    rw [driftQ]
    ring
  rw [hd]
  exact pb.1

end QD.M3Boxdrift
