module

public import QD.Proofs.M8Square.DriftNoise
public import QD.Lib.MomentDuhamel

/-!
# Lemma 13.10: the drift of `b` over all roots ((13.28), proof of Lemma 13.10)

* `pairDriftOn_eq`: `M3.pairDriftOn … G G^* univ = X⁺ S X⁺ + X_res` (`∑_𝗋 S_𝗋 = S`), the form used by `driftV_le`;
* `massL_pairDrift_le`: `b(dX⁺) ≤ (‖Υ(G)‖ + ‖Υ(G^*)‖) δ⁻¹ b + C ‖q₁‖₂ ‖q₂‖₂`, from the two drift terms (`DriftB`) and the
  bracket term (`DriftNoise`), with the order-zero bracket constant `C`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The drift of `X⁺` over all roots is `X⁺ S X⁺ + X_res`. -/
lemma pairDriftOn_eq (c : Cond) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M3.pairDriftOn (walkMatrix c Λ) s G Gᴴ Finset.univ =
      twoRes G Gᴴ * cplx (walkMatrix c Λ) * twoRes G Gᴴ + M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ := by
  rw [M3.residualDrift, QD.Lib.Moment.sum_root_sandwich, add_sub_cancel]

/-- **The drift of `b`** (see the module docstring). -/
theorem massL_pairDrift_le (c : Cond) (hS : ‖cplx (walkMatrix c Λ)‖ ≤ 1) (s : ℝ) {D : Λ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (hC : 0 ≤ C)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
        ∑ ι, modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι) * Z *
          (modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι))ᴴ).PosSemidef)
    (Q : Finset (Fin 3 → ℤ)) :
    massL (QD.indicator Q) (Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ) s G Gᴴ Finset.univ)) ≤
      (‖M3.upsilonOn (walkMatrix c Λ) s G Finset.univ‖ + ‖M3.upsilonOn (walkMatrix c Λ) s Gᴴ Finset.univ‖) * δ⁻¹ *
          M8.boxdataMass Q G +
        C * (QD.Lib.Approx.l2S (twoRes G Gᴴ *ᵥ QD.indicator Q) *
          QD.Lib.Approx.l2S ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Q)) := by
  set S := walkMatrix c Λ
  have hsum : ∑ b ∈ (Finset.univ : Finset (Root Λ)), ∑ ι ∈ Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = b),
      twoRes (resolventNoise S s G ι) (resolventNoise S s Gᴴ ι) =
      ∑ ι : CubeDirection Λ M, twoRes (-(G * modDirection S s G (direction S ι) * G))
        (-(G * modDirection S s G (direction S ι) * G))ᴴ := by
    rw [Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [QD.Lib.ContinuationMap.resolventNoise_conjTranspose]
    rfl
  have e : Matrix.of.symm (M3.pairDriftOn S s G Gᴴ Finset.univ) =
      Matrix.of.symm (twoRes (G * M3.upsilonOn S s G Finset.univ * G) Gᴴ) +
        Matrix.of.symm (twoRes G (Gᴴ * M3.upsilonOn S s Gᴴ Finset.univ * Gᴴ)) +
        ∑ ι : CubeDirection Λ M, Matrix.of.symm (twoRes (-(G * modDirection S s G (direction S ι) * G))
          (-(G * modDirection S s G (direction S ι) * G))ᴴ) := by
    rw [M3.pairDriftOn, hsum]
    rfl
  rw [e, map_add, map_add, map_sum, add_mul, add_mul]
  refine add_le_add (add_le_add (massL_driftL_le hδ hD hw₁ hw₂ Q _) (massL_driftR_le hδ hD hw₁ hw₂ Q _)) ?_
  exact massL_noise_le S hS Q G _ hC hbr

end QD.M8Square
