module

public import QD.Proofs.IncrementsCharacter.AvUse
public import QD.Proofs.IncrementsCharacter.Sample

/-!
# Lemma 20.5: the dyadic pieces on the samples

The pieces `B_j` are covariant with the character `e^{-iq·v/r}`, so the column of
`B_j e^{-ir²tH}F₂(H)` at `y₀` is bounded by the averaged norm of `B_j`; and the measurability of `⟨w₁, B_j w₂⟩`.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped InnerProductSpace

namespace QD.IncrementsCharacter

open QD.Lib.MatrixCalculus

variable {M : ℕ}

lemma ph_add (q : R3) (r : ℝ) (x v : Site) : ph q r (x + v) = ph q r x * ph q r v := by
  have e : Site.toE (x + v) = Site.toE x + Site.toE v := by
    ext i
    simp [Site.toE]
  rw [ph, ph, ph, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, e, smul_add, inner_add_right]

lemma toE_add_sub (x y v : Site) : Site.toE (x + v) - Site.toE (y + v) = Site.toE x - Site.toE y := by
  ext i
  simp [Site.toE]

lemma entryMeasurable_piece {X : Type*} [MeasurableSpace X] (B T : X → Hil M →L[ℂ] Hil M) (q : R3) (r : ℝ)
    (j : ℕ) (hB : ∀ h, ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B h (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T h (basisVec b.1 b.2)⟫_ℂ) (hT : EntryMeasurable T) : EntryMeasurable B := by
  intro a b
  simp only [hB]
  exact (hT a b).const_mul _

/-- **The column of `B e^{-ir²tH}F₂(H)` at the site of `ψ`** (proof of Lemma 20.5). -/
lemma piece_apply (hAv : AvNormClaim.Stmt) (hAlg : BorelCalculusAlgebra.Stmt) {μc : Measure Cond} {cstar : ℝ}
    {Rdep : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Ω → Cond} {H : Ω → Mat M} (hc : P.map c = μc)
    (hH : IsConditionalHamiltonian M P c H) {k e : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k)
    (he : Continuous e) (hes : HasCompactSupport e) {Kp : ℝ} (hKp : 0 ≤ Kp) (heb : ∀ s, ‖e s‖ ≤ Kp)
    (B : Mat M → Hil M →L[ℂ] Hil M) (q : R3) (r : ℝ) (j : ℕ)
    (hB : ∀ h, ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B h (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, psi h k (basisVec b.1 b.2)⟫_ℂ)
    {bB : ℝ} (hBb : ∀ h, ‖B h‖ ≤ bB) (y : Site) (ψ : Hil M) (hψ : ‖ψ‖ = 1) (hs : ∀ a, ψ a ≠ 0 → a.1 = y) :
    Integrable (fun w => ‖B (H w) (psi (H w) e ψ)‖ ^ 2) P ∧
      ∫ w, ‖B (H w) (psi (H w) e ψ)‖ ^ 2 ∂P ≤ M * Kp ^ 2 * ∫ w, colv (B (H w)) ∂P := by
  refine integral_apply_le hAv hlaw hc hH (ae_good_sample hlaw hc hH) B (fun h => psi h e)
    (entryMeasurable_piece B (fun h => psi h k) q r j hB (entryMeasurable_psi hk hks))
    (entryMeasurable_psi he hes) (fun v => (ph q r v)⁻¹) (fun v => by rw [norm_inv, norm_ph, inv_one])
    (fun v h gh a b => ?_) (fun v h gh a b => psi_shift gh v he hes _ _ _ _) hBb
    (fun h => norm_psi_le hAlg h he.measurable hKp heb) y ψ hψ hs
  have hsh : ⟪basisVec a.1 a.2, psi (shiftH v h) k (basisVec b.1 b.2)⟫_ℂ =
      ⟪basisVec (a.1 + v) a.2, psi h k (basisVec (b.1 + v) b.2)⟫_ℂ := psi_shift gh v hk hks _ _ _ _
  have h2 := hB h (a.1 + v, a.2) (b.1 + v, b.2)
  dsimp only at h2
  rw [hB (shiftH v h) a b, h2, hsh]
  rw [ph_add, ph_add, toE_add_sub, ← sub_mul]
  have : ph q r v ≠ 0 := Complex.exp_ne_zero _
  field_simp

lemma measurable_pairing {e₁ e₂ : ℝ → ℂ} (h₁ : Continuous e₁) (h₁s : HasCompactSupport e₁) (h₂ : Continuous e₂)
    (h₂s : HasCompactSupport e₂) (B : Mat M → Hil M →L[ℂ] Hil M) (hB : EntryMeasurable B) (ψ₁ ψ₂ : Hil M) :
    Measurable fun h : Mat M => ⟪psi h e₁ ψ₁, B h (psi h e₂ ψ₂)⟫_ℂ := by
  have h := ((entryMeasurable_adjoint (entryMeasurable_psi (M := M) h₁ h₁s)).comp
    (hB.comp (entryMeasurable_psi h₂ h₂s))).form ψ₁ ψ₂
  have e : (fun h : Mat M => ⟪psi h e₁ ψ₁, B h (psi h e₂ ψ₂)⟫_ℂ) =
      fun h => ⟪ψ₁, (ContinuousLinearMap.adjoint (psi h e₁) ∘L B h ∘L psi h e₂) ψ₂⟫_ℂ := by
    funext w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
  rw [e]
  exact h

end QD.IncrementsCharacter
