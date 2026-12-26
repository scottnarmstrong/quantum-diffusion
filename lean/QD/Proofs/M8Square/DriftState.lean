module

public import QD.Proofs.M8Square.DriftPair
public import QD.Proofs.M8Square.DriftWalk

/-!
# Lemma 13.10: the drift bound of Step 1 at one state, in the form of the inputs' conclusions (proof of Lemma 13.10)

`drift_state_le`: at a shifted resolvent `G` with the Ward identity (`D ≥ δ`), a reference `K` of `X⁺` (`‖X⁺ - K‖ ≤ μh²`,
columns and rows `≤ κ`), the order-zero bracket with constant `C` (`QD.M2Bracket.Stmt`), `‖Υ(G)‖, ‖Υ(G^*)‖ ≤ U`
(`QD.M4DriftClaim.Stmt`), and the box bounds of `QD.M3Residual.Stmt` (`‖X_res f‖₂ + ‖X_resᵗ f‖₂ ≤ β h³ √(b + Q_f)`, bracket
rates `≤ β h⁴ (b + Q_f)`), with `2Uδ⁻¹ ≤ βh²`, the drift of `φ = b + C Q_f` (`C_f = C`, the Itô drift `driftV` of
`stretch_ito`, `a - s = h⁻²`) is at most `C · 32 (κT)²/h⁴ + (1 + 5C) β h² b`, `T = δ⁻¹ ∑_{y ∈ Λ_obs} Im g_y`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma massL_twoRes_self (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Q) (Matrix.of.symm (twoRes G Gᴴ)) = M8.boxdataMass Q G := by
  rw [massL_apply, Equiv.apply_symm_apply]
  rfl

lemma sqForm_of_symm (f : Λ → ℂ) (X : Matrix Λ Λ ℂ) :
    sqForm f (Matrix.of.symm X) (Matrix.of.symm X) = M3.euclidNormSq (X *ᵥ f) + M3.euclidNormSq (Xᵀ *ᵥ f) := by
  rw [sqForm_self, Equiv.apply_symm_apply]

lemma l2S_eq_sqrt (v : Λ → ℂ) : QD.Lib.Approx.l2S v = √(M3.euclidNormSq v) := by
  rw [QD.Lib.Approx.l2S_eq, M3.euclidNormSq]

/-- **The drift bound of Step 1 at one state** (see the module docstring). -/
theorem drift_state_le (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (Q : Finset (Fin 3 → ℤ))
    {D : Λ → ℝ} {δ κ μ h a s β U C : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G)
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) {K : Matrix Λ Λ ℂ}
    (hXK : ‖twoRes G Gᴴ - K‖ ≤ μ * h ^ 2) (hκ : 0 ≤ κ) (hcol : ∀ y, √(∑ x, ‖K x y‖ ^ 2) ≤ κ)
    (hrow : ∀ y, √(∑ x, ‖K y x‖ ^ 2) ≤ κ) (hh : 0 < h) (has : a - s = (h ^ 2)⁻¹) (hμ : μ ≤ 1 / 16)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 16) (hC : 0 ≤ C)
    (hbr : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
      (((C : ℝ) : ℂ) • orbDiag (cplx (walkMatrix c Λ) *ᵥ siteTraces Z) -
        ∑ ι, modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι) * Z *
          (modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι))ᴴ).PosSemidef)
    (hU₁ : ‖M3.upsilonOn (walkMatrix c Λ) s G Finset.univ‖ ≤ U)
    (hU₂ : ‖M3.upsilonOn (walkMatrix c Λ) s Gᴴ Finset.univ‖ ≤ U) (hUβ : 2 * U * δ⁻¹ ≤ β * h ^ 2)
    (hres : √(M3.euclidNormSq (M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ *ᵥ QD.indicator Q)) +
        √(M3.euclidNormSq ((M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)ᵀ *ᵥ QD.indicator Q)) ≤
      β * h ^ 3 * √(M8.boxdataMass Q G + M8.boxdataQf h Q G))
    (hnoise : ∑ ι, (M3.euclidNormSq (pairNoise (walkMatrix c Λ) s G Gᴴ ι *ᵥ QD.indicator Q) +
        M3.euclidNormSq ((pairNoise (walkMatrix c Λ) s G Gᴴ ι)ᵀ *ᵥ QD.indicator Q)) ≤
      β * h ^ 4 * (M8.boxdataMass Q G + M8.boxdataQf h Q G)) :
    driftV (QD.indicator Q) C a s (Matrix.of.symm (twoRes G Gᴴ))
        (Matrix.of.symm (M3.pairDriftOn (walkMatrix c Λ) s G Gᴴ Finset.univ))
        (fun ι => Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι)) ≤
      C * (32 * (κ * (δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im)) ^ 2 / h ^ 4) +
        (1 + 5 * C) * β * h ^ 2 * M8.boxdataMass Q G := by
  set f : Λ → ℂ := QD.indicator Q
  set X := twoRes G Gᴴ
  set b := M8.boxdataMass Q G
  set E := κ * (δ⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Λ => y.1 ∈ Q), (siteTrace G y).im)
  have hS := (QD.Lib.M8GoodSet.walk_facts (Λ := Λ) c hc hdeg).2.2
  have hK : (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) := by
    ext x y
    simp only [Matrix.transpose_apply, cplx, Matrix.map_apply]
    rw [QD.Lib.Walk.walkMatrix_symm]
  have hb : massL f (Matrix.of.symm X) = b := massL_twoRes_self Q G
  have hQf : (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X) = M8.boxdataQf h Q G := by
    rw [sqForm_of_symm]
    rfl
  obtain ⟨hW₁, hW₂⟩ := walk_bounds c hc hdeg hδ hD hw₁ hw₂ hXK hκ hcol hrow Q
  have h2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  have ha12 : QD.Lib.Approx.l2S (X *ᵥ f) * QD.Lib.Approx.l2S (Xᵀ *ᵥ f) ≤
      h ^ 2 * ((h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)) / 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul, sqForm_self, Equiv.apply_symm_apply, ← l2S_sq_eq, ← l2S_sq_eq]
    nlinarith [sq_nonneg (QD.Lib.Approx.l2S (X *ᵥ f) - QD.Lib.Approx.l2S (Xᵀ *ᵥ f))]
  have hb0 : 0 ≤ b := boxdataMass_nonneg Q G
  have hdb : massL f (Matrix.of.symm (X * cplx (walkMatrix c Λ) * X +
      M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)) ≤
      C / 2 * h ^ 2 * ((h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)) +
        β * h ^ 2 * massL f (Matrix.of.symm X) := by
    rw [← pairDriftOn_eq, hb]
    refine (massL_pairDrift_le c hS s hδ hD hw₁ hw₂ hC hbr Q).trans ?_
    have h1 : (‖M3.upsilonOn (walkMatrix c Λ) s G Finset.univ‖ + ‖M3.upsilonOn (walkMatrix c Λ) s Gᴴ Finset.univ‖) *
        δ⁻¹ * b ≤ β * h ^ 2 * b := by
      refine mul_le_mul_of_nonneg_right ?_ hb0
      refine le_trans ?_ hUβ
      have := inv_nonneg.2 hδ.le
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left ha12 hC
    linarith
  have hR' : QD.Lib.Approx.l2S (M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ *ᵥ f) +
      QD.Lib.Approx.l2S ((M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ)ᵀ *ᵥ f) ≤
      β * h ^ 3 * √(massL f (Matrix.of.symm X) + (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)) := by
    rw [l2S_eq_sqrt, l2S_eq_sqrt, hb, hQf]
    exact hres
  have hB' : ∑ ι, sqForm f (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι))
      (Matrix.of.symm (pairNoise (walkMatrix c Λ) s G Gᴴ ι)) ≤
      β * h ^ 4 * (massL f (Matrix.of.symm X) + (h ^ 2)⁻¹ * sqForm f (Matrix.of.symm X) (Matrix.of.symm X)) := by
    rw [hb, hQf]
    simp only [sqForm_of_symm]
    exact hnoise
  have hmain := driftV_le f X (cplx (walkMatrix c Λ)) (M3.residualDrift (walkMatrix c Λ) s G Gᴴ Finset.univ) hK
    (fun ι => pairNoise (walkMatrix c Λ) s G Gᴴ ι) (A := C / 2) (E := E) (by linarith) hh has hμ hβ hβ'
    (hb ▸ hb0) hW₁ hW₂ hR' hB' hdb
  rw [← pairDriftOn_eq, hb, show 2 * (C / 2) = C by ring] at hmain
  exact hmain.trans (le_of_eq (by ring))

end QD.M8Square
