module

public import QD.Proofs.Narrow.Filter
public import QD.Defs.M17.Filters

/-!
# Proposition 21.4, Step 2: the four resolvent pairs

Expanding both imaginary parts, `⟪φ, Im G(z_{p'}) m Im G(z_p) ψ⟫` is `-¼` times the signed sum
of the four forms `⟪φ, G(z₂) m G(z₁) ψ⟫` with `z₁ = E + δp ± iη`, `z₂ = E + δp' ± iη`. Each pair satisfies (18.1) when
`2r²δ ≤ J^{ν₁}` and `J^{-ν₁} ≤ r²η ≤ J^{ν₁}`; the pairs of equal signs have `Ψ_f = 0`, and the pairs of opposite signs give
`Ψ_f^+(p, p')` and `Ψ_f^-(p, p')` (`QD.psiPlus`, `QD.psiMinus`). So an approximation of every form by `r²Ψ_f c` up to `r²ε`
gives `⟪φ, Im G m Im G ψ⟫ = (r²/4)(Ψ_f^+ + Ψ_f^-) c` up to `r²ε`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The point `a + iq` (for `q < 0` in the lower half-plane). -/
noncomputable def zpt (a q : ℝ) : ℂ :=
  (a : ℂ) + (q : ℂ) * I

lemma zpt_re (a q : ℝ) : (zpt a q).re = a := by simp [zpt]

lemma zpt_im (a q : ℝ) : (zpt a q).im = q := by simp [zpt]

omit [CompleteSpace E] in
/-- **The expansion of the imaginary parts** (proof of Proposition 21.4): `(2i)⁻² = -¼`. -/
lemma inner_imRes_imRes (m : E →L[ℂ] E) (φ ψ : E) (a a' η : ℝ) :
    ⟪φ, imRes Φ a' η (m (imRes Φ a η ψ))⟫_ℂ = -(1 / 4 : ℂ) *
      (⟪φ, res Φ (zpt a' η) (m (res Φ (zpt a η) ψ))⟫_ℂ - ⟪φ, res Φ (zpt a' η) (m (res Φ (zpt a (-η)) ψ))⟫_ℂ -
        ⟪φ, res Φ (zpt a' (-η)) (m (res Φ (zpt a η) ψ))⟫_ℂ +
        ⟪φ, res Φ (zpt a' (-η)) (m (res Φ (zpt a (-η)) ψ))⟫_ℂ) := by
  have e1 : ∀ b : ℝ, (b : ℂ) - (η : ℂ) * I = zpt b (-η) := fun b => by simp [zpt, sub_eq_add_neg]
  have e2 : ∀ b : ℝ, (b : ℂ) + (η : ℂ) * I = zpt b η := fun b => rfl
  simp only [imRes, e1, e2, smul_apply, sub_apply, map_smul, map_sub,
    inner_smul_right, inner_sub_right]
  have hI : (2 * I)⁻¹ * (2 * I)⁻¹ = -(1 / 4 : ℂ) := by
    rw [← mul_inv, show (2 * I) * (2 * I) = (-4 : ℂ) by ring_nf; rw [I_sq]; ring]
    norm_num
  linear_combination (⟪φ, res Φ (zpt a' η) (m (res Φ (zpt a η) ψ))⟫_ℂ - ⟪φ, res Φ (zpt a' η) (m (res Φ (zpt a (-η)) ψ))⟫_ℂ -
        ⟪φ, res Φ (zpt a' (-η)) (m (res Φ (zpt a η) ψ))⟫_ℂ +
        ⟪φ, res Φ (zpt a' (-η)) (m (res Φ (zpt a (-η)) ψ))⟫_ℂ) * hI

omit [CompleteSpace E] in
lemma rowSolutionPair_same (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) {a a' q q' : ℝ} (h : 0 ≤ q * q') (f : R3 → ℝ)
    (u : R3) : rowSolutionPair D r (zpt a q) (zpt a' q') f u = 0 := by
  rw [rowSolutionPair, ite_eq_right]
  rw [IsOppositePair, zpt_im, zpt_im]
  exact not_lt.2 h

omit [CompleteSpace E] in
/-- The pair `(E + δp + iη, E + δp' - iη)` gives `Ψ_f^+(p, p')`. -/
lemma rowSolutionPair_plus (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) {E₀ δ η : ℝ} (hη : 0 < η) (p p' : ℝ) (f : R3 → ℝ)
    (u : R3) : rowSolutionPair D r (zpt (E₀ + δ * p) η) (zpt (E₀ + δ * p') (-η)) f u = psiPlus D f r η δ p p' u := by
  have hop : IsOppositePair (zpt (E₀ + δ * p) η) (zpt (E₀ + δ * p') (-η)) := by
    rw [IsOppositePair, zpt_im, zpt_im]
    nlinarith only [hη]
  rw [rowSolutionPair, ite_eq_left hop, psiPlus, rowDelta, upperParam, lowerParam, ite_eq_left (by rw [zpt_im]; exact hη),
    ite_eq_left (by rw [zpt_im]; exact hη)]
  congr 1
  simp only [zpt]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

omit [CompleteSpace E] in
/-- The pair `(E + δp - iη, E + δp' + iη)` gives `Ψ_f^-(p, p')`. -/
lemma rowSolutionPair_minus (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) {E₀ δ η : ℝ} (hη : 0 < η) (p p' : ℝ) (f : R3 → ℝ)
    (u : R3) : rowSolutionPair D r (zpt (E₀ + δ * p) (-η)) (zpt (E₀ + δ * p') η) f u = psiMinus D f r η δ p p' u := by
  have hop : IsOppositePair (zpt (E₀ + δ * p) (-η)) (zpt (E₀ + δ * p') η) := by
    rw [IsOppositePair, zpt_im, zpt_im]
    nlinarith only [hη]
  have hn : ¬ 0 < (zpt (E₀ + δ * p) (-η)).im := by rw [zpt_im]; linarith only [hη]
  rw [rowSolutionPair, ite_eq_left hop, psiMinus, rowDelta, upperParam, lowerParam, ite_eq_right hn, ite_eq_right hn]
  congr 1
  simp only [zpt]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

omit [CompleteSpace E] in
/-- The four pairs satisfy (18.1). -/
lemma isRowPair_zpt {r J ν₁ E₀ δ η p p' q q' : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hq : |q| = η) (hq' : |q'| = η)
    (hp : |p| ≤ 1) (hp' : |p'| ≤ 1) (h2 : 2 * r ^ 2 * δ ≤ J ^ ν₁) (hl : J ^ (-ν₁) ≤ r ^ 2 * η)
    (hu : r ^ 2 * η ≤ J ^ ν₁) : IsRowPair r J ν₁ E₀ (zpt (E₀ + δ * p) q) (zpt (E₀ + δ * p') q') := by
  refine ⟨η, hη, by rw [zpt_im, hq], by rw [zpt_im, hq'], ?_, hl, hu⟩
  rw [zpt_re, zpt_re, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hδ]
  have h1 : δ * |p| + δ * |p'| ≤ 2 * δ := by nlinarith only [hδ, hp, hp']
  have h0 : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith only [mul_le_mul_of_nonneg_left h1 h0, h2]

omit [CompleteSpace E] in
/-- **The four pairs approximated** (proof of Proposition 21.4): from forms approximated by `r²Ψ_f c` up
to `r²ε`. -/
lemma norm_inner_imRes_imRes_sub_le (m : E →L[ℂ] E) (φ ψ : E) (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (u : R3)
    (c : ℂ) {r J ν₁ E₀ δ η ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (h2 : 2 * r ^ 2 * δ ≤ J ^ ν₁)
    (hl : J ^ (-ν₁) ≤ r ^ 2 * η) (hu : r ^ 2 * η ≤ J ^ ν₁)
    (hrow : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E₀ z₁ z₂ →
      ‖⟪φ, res Φ z₂ (m (res Φ z₁ ψ))⟫_ℂ - (r : ℂ) ^ 2 * rowSolutionPair D r z₁ z₂ f u * c‖ ≤ r ^ 2 * ε)
    {p p' : ℝ} (hp : |p| ≤ 1) (hp' : |p'| ≤ 1) :
    ‖⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ -
      ((r ^ 2 / 4 : ℝ) : ℂ) * (psiPlus D f r η δ p p' u + psiMinus D f r η δ p p' u) * c‖ ≤ r ^ 2 * ε := by
  have hη' : |η| = η := abs_of_pos hη
  have hη'' : |-η| = η := by rw [abs_neg, hη']
  have R := fun q q' (hq : |q| = η) (hq' : |q'| = η) =>
    hrow _ _ (isRowPair_zpt (E₀ := E₀) (p := p) (p' := p') hδ hη hq hq' hp hp' h2 hl hu)
  have R1 := R η η hη' hη'
  have R2 := R (-η) η hη'' hη'
  have R3 := R η (-η) hη' hη''
  have R4 := R (-η) (-η) hη'' hη''
  rw [rowSolutionPair_same D r (by nlinarith only [hη]) f u] at R1 R4
  rw [rowSolutionPair_minus D r hη p p' f u] at R2
  rw [rowSolutionPair_plus D r hη p p' f u] at R3
  rw [inner_imRes_imRes]
  set t1 := ⟪φ, res Φ (zpt (E₀ + δ * p') η) (m (res Φ (zpt (E₀ + δ * p) η) ψ))⟫_ℂ
  set t2 := ⟪φ, res Φ (zpt (E₀ + δ * p') η) (m (res Φ (zpt (E₀ + δ * p) (-η)) ψ))⟫_ℂ
  set t3 := ⟪φ, res Φ (zpt (E₀ + δ * p') (-η)) (m (res Φ (zpt (E₀ + δ * p) η) ψ))⟫_ℂ
  set t4 := ⟪φ, res Φ (zpt (E₀ + δ * p') (-η)) (m (res Φ (zpt (E₀ + δ * p) (-η)) ψ))⟫_ℂ
  set P := psiPlus D f r η δ p p' u
  set N := psiMinus D f r η δ p p' u
  have e : -(1 / 4 : ℂ) * (t1 - t2 - t3 + t4) - ((r ^ 2 / 4 : ℝ) : ℂ) * (P + N) * c =
      -(1 / 4 : ℂ) * ((t1 - (r : ℂ) ^ 2 * 0 * c) - (t2 - (r : ℂ) ^ 2 * N * c) - (t3 - (r : ℂ) ^ 2 * P * c) +
        (t4 - (r : ℂ) ^ 2 * 0 * c)) := by
    push_cast
    ring
  rw [e, norm_mul, show ‖-(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  have h4 := norm_add_le ((t1 - (r : ℂ) ^ 2 * 0 * c) - (t2 - (r : ℂ) ^ 2 * N * c) - (t3 - (r : ℂ) ^ 2 * P * c))
    (t4 - (r : ℂ) ^ 2 * 0 * c)
  have h3 := norm_sub_le ((t1 - (r : ℂ) ^ 2 * 0 * c) - (t2 - (r : ℂ) ^ 2 * N * c)) (t3 - (r : ℂ) ^ 2 * P * c)
  have h2' := norm_sub_le (t1 - (r : ℂ) ^ 2 * 0 * c) (t2 - (r : ℂ) ^ 2 * N * c)
  linarith only [h4, h3, h2', R1, R2, R3, R4]

end QD.Narrow
