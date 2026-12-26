module

public import QD.Statements.M1.M1Segment
public import QD.Statements.M1.WalkScalarClaim
public import QD.Proofs.M1Segment.Diagonal

/-!
# Proof of `QD.M1Segment.Stmt` (Lemma 5.10)

In an eigenbasis of `1 - S` the energy forms, `Υ` and the reference are diagonal (`QD.M1Segment.diagonal_case`). The difference of
two pairs is written by the resolvent identity `F - F' = ι A (Φ - Φ') B' + (1 - ι) C (Ψ - Ψ') D'`, which is the integrated form of
the derivative along the segment of Step 3; the reversed products of Step 2 are obtained by taking adjoints.
-/

public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

open QD.Lib

namespace QD.M1Segment

theorem proof : QD.WalkScalarClaim.Stmt → QD.M1Segment.Stmt := by
  intro HW cstar hc0 hc12 a b ha hab hb
  obtain ⟨c, C, hc, hC, -, h2⟩ := HW a b ha hab hb
  set A : ℝ := max 1 (C / c) with hA
  set β : ℝ := min 1 (c / C) with hβ
  have hA1 : 1 ≤ A := le_max_left _ _
  have hβ0 : 0 < β := lt_min one_pos (div_pos hc hC)
  have hβ1 : β ≤ 1 := min_le_left _ _
  set K : ℝ := 100 * (A + 1) / β with hK
  have hKpos : 0 < K := div_pos (by linarith) hβ0
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hβ0]
    linarith
  have hKC : 2 / β ≤ K ^ 2 := by
    have h1 : 2 / β ≤ K := by
      rw [hK]
      exact div_le_div_of_nonneg_right (by linarith) hβ0.le
    exact h1.trans (le_self_pow₀ hK1 two_ne_zero)
  refine ⟨β / 4, K ^ 2, by positivity, pow_pos hKpos 2, ?_⟩
  intro Λ hΛ cf hcf hdeg E₁ E₂ η hE₁ hE₂ hη0 hη1 s s' hs0 hs1 hss' hs'1 S z₁ z₂ m₁ m₂ Δ τ τ' hpos ι ℰ ℰ' Υ ref
    Φs Near
  have hτ : 0 < τ := sub_pos.2 hs1
  have hτ' : 0 ≤ τ' := sub_nonneg.2 hs'1
  have hττ' : τ' ≤ τ := sub_le_sub_left hss' 1
  have hι0 : 0 ≤ ι := div_nonneg hτ' hτ.le
  have hι1 : ι ≤ 1 := (div_le_one hτ).2 hττ'
  have hιτ : ι * τ = τ' := div_mul_cancel₀ _ hτ.ne'
  -- the scalar claim
  have H := h2 E₁ E₂ η hE₁ hE₂ hη0 hη1 true false s hs0 hs1.le
  simp only [ite_eq_left, Bool.false_eq_true, ite_false] at H
  obtain ⟨-, Hwalk, Hopp, -⟩ := H
  obtain ⟨hPS, hPL, Hres, -, -⟩ := Hwalk cstar hc0 hc12 Λ hΛ cf hcf hdeg
  obtain ⟨-, -, -, -, Hsym⟩ := Hopp trivial trivial
  have hres := (Hres (add_pos_of_pos_of_nonneg hτ hη0)).1
  set lam : ℂ := walkLambda m₁ m₂ with hlam
  set d : ℝ := ‖Δ‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  -- the eigenbasis of `1 - S`
  have hL : (1 - cplx S).IsHermitian := hPL.isHermitian
  set ℓ : Λ → ℝ := hL.eigenvalues with hℓ
  set U := hL.eigenvectorUnitary with hU
  set J := Unitary.conjStarAlgAut ℂ (Matrix Λ Λ ℂ) (star U) with hJ
  have hJapp : ∀ X, J X = star (U : Matrix Λ Λ ℂ) * X * (U : Matrix Λ Λ ℂ) := fun X => by
    rw [hJ, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
  have hUU : star (U : Matrix Λ Λ ℂ) * (U : Matrix Λ Λ ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix Λ Λ ℂ) * star (U : Matrix Λ Λ ℂ) = 1 := Unitary.coe_mul_star_self U
  have hJL : J (1 - cplx S) = dg ℓ := by
    have h1 := hL.conjStarAlgAut_star_eigenvectorUnitary
    rw [hJ, hU, h1]
    rfl
  have hJS : J (cplx S) = dg fun k => 1 - ℓ k := by
    have h1 : cplx S = 1 - (1 - cplx S) := by abel
    rw [h1, map_sub, map_one, hJL, ← dg_one, dg, dg, dg, Matrix.diagonal_sub]
    congr 1
    funext k
    push_cast
    ring
  have hℓ0 : ∀ k, 0 ≤ ℓ k := fun k => hPL.eigenvalues_nonneg k
  have hℓ1 : ∀ k, ℓ k ≤ 1 := by
    intro k
    have h1 := (hPS.conjTranspose_mul_mul_same (U : Matrix Λ Λ ℂ)).diag_nonneg (i := k)
    rw [← Matrix.star_eq_conjTranspose, ← hJapp, hJS, dg, Matrix.diagonal_apply_eq] at h1
    have h3 : 0 ≤ 1 - ℓ k := by exact_mod_cast h1
    linarith
  have hJnorm : ∀ X, ‖J X‖ = ‖X‖ := fun X => StarAlgEquiv.norm_map J X
  have hJinv : ∀ X, IsUnit X → J X⁻¹ = (J X)⁻¹ := by
    intro X hX
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX), map_one]
  have hJunit : ∀ X, IsUnit (J X) → IsUnit X := fun X hX => by
    have h1 := hX.map J.symm
    rwa [J.symm_apply_apply] at h1
  have hJrel : ∀ P Y : Matrix Λ Λ ℂ, relNorm P Y = relNorm (J P) (J Y) := by
    intro P Y
    have hform : ∀ (X : Matrix Λ Λ ℂ) (f w : Λ → ℂ), star f ⬝ᵥ (J X *ᵥ w) =
        star ((U : Matrix Λ Λ ℂ) *ᵥ f) ⬝ᵥ (X *ᵥ ((U : Matrix Λ Λ ℂ) *ᵥ w)) := by
      intro X f w
      rw [hJapp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.star_eq_conjTranspose]
    have hsurj : ∀ f : Λ → ℂ, (U : Matrix Λ Λ ℂ) *ᵥ (star (U : Matrix Λ Λ ℂ) *ᵥ f) = f := fun f => by
      rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    unfold relNorm
    congr 1
    ext K'
    constructor
    · intro h f w
      rw [hform, hform, hform]
      exact h _ _
    · intro h f w
      have h1 := h (star (U : Matrix Λ Λ ℂ) *ᵥ f) (star (U : Matrix Λ Λ ℂ) *ᵥ w)
      rwa [hform, hform, hform, hsurj, hsurj] at h1
  -- the symbols
  set e : Λ → ℝ := fun k => (ℓ k + d) / (ℓ k + (d + τ)) with he
  have hden : ∀ k, 0 < ℓ k + (d + τ) := fun k => by linarith [hℓ0 k]
  have he0 : ∀ k, 0 ≤ e k := fun k => div_nonneg (by linarith [hℓ0 k]) (hden k).le
  have he1 : ∀ k, e k ≤ 1 := fun k => (div_le_one (hden k)).2 (by linarith)
  have hups : ∀ k, ups e ι k = (ℓ k + (d + τ')) / (ℓ k + (d + τ)) := by
    intro k
    have h1 := (hden k).ne'
    rw [ups, he]
    field_simp
    rw [← hιτ]
    ring
  have hups0 : ∀ k, 0 < ups e ι k := fun k => by
    rw [hups]
    refine div_pos ?_ (hden k)
    linarith [hℓ0 k]
  have hJres : ∀ t : ℝ, 0 < d + t →
      J ((1 - cplx S + (d : ℂ) • 1) * (1 - cplx S + ((d + t : ℝ) : ℂ) • 1)⁻¹) = dg (fun k => (ℓ k + d) / (ℓ k + (d + t))) := by
    intro t ht
    have hadd : ∀ x : ℝ, J (1 - cplx S + (x : ℂ) • 1) = dg fun k => ℓ k + x := by
      intro x
      rw [map_add, map_smul, map_one, hJL, ← Matrix.diagonal_one, dg, dg, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext k
      simp
    have hinv : (dg fun k => ℓ k + (d + t)) * (dg fun k => (ℓ k + (d + t))⁻¹) = 1 := by
      rw [dg_mul, ← dg_one]
      congr 1
      funext k
      exact mul_inv_cancel₀ (by linarith [hℓ0 k])
    have hu : IsUnit (1 - cplx S + ((d + t : ℝ) : ℂ) • 1) := by
      refine hJunit _ ?_
      rw [hadd]
      exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hinv)
    rw [map_mul, hJinv _ hu, hadd, hadd, Matrix.inv_eq_right_inv hinv, dg_mul]
    congr 1
  have hJℰ : J ℰ = dg e := hJres τ (by linarith)
  have hJℰ' : J ℰ' = dg fun k => e k / ups e ι k := by
    refine (hJres τ' hpos).trans ?_
    congr 1
    funext k
    have h1 := (hden k).ne'
    rw [hups, he, div_div_div_cancel_right₀ h1]
  have hJΥ : J Υ = dg (ups e ι) := by
    change J (interpUpsilon ι ℰ) = _
    rw [interpUpsilon, map_add, map_smul, map_smul, map_one, hJℰ, ← Matrix.diagonal_one, dg, dg, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext k
    simp [ups]
  have hΥinv : (dg (ups e ι)) * (dg fun k => (ups e ι k)⁻¹) = 1 := by
    rw [dg_mul, ← dg_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hups0 k).ne'
  have hΥu : IsUnit Υ := by
    refine hJunit _ ?_
    rw [hJΥ]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hΥinv)
  have hJΥinv : J Υ⁻¹ = dg fun k => (ups e ι k)⁻¹ := by
    rw [hJinv _ hΥu, hJΥ, Matrix.inv_eq_right_inv hΥinv]
  -- the reference
  have hsym : ∀ k, c * (d + τ + ℓ k) ≤ ‖lam - (s : ℂ) * ((1 - ℓ k : ℝ) : ℂ)‖ ∧
      ‖lam - (s : ℂ) * ((1 - ℓ k : ℝ) : ℂ)‖ ≤ C * (d + τ + ℓ k) := by
    intro k
    have h1 := Hsym (1 - ℓ k) (sub_nonneg.2 (hℓ1 k)) (sub_le_self 1 (hℓ0 k))
    have h2 : d + τ + 1 - (1 - ℓ k) = d + τ + ℓ k := by ring
    rw [← h2]
    exact h1
  have hDpos : ∀ k, 0 < d + τ + ℓ k := fun k => by linarith [hℓ0 k]
  set μ : Λ → ℂ := fun k => lam - (s : ℂ) * ((1 - ℓ k : ℝ) : ℂ) with hμ
  have hμ0 : ∀ k, μ k ≠ 0 := fun k => norm_pos_iff.1 ((mul_pos hc (hDpos k)).trans_le (hsym k).1)
  have heD : ∀ k, e k = (d + ℓ k) / (d + τ + ℓ k) := fun k => by
    rw [he]
    ring
  have hupsD : ∀ k, ups e ι k = (d + τ' + ℓ k) / (d + τ + ℓ k) := fun k => by
    rw [hups]
    ring
  set φ : Λ → ℂ := fun k => if ref then 1 - (τ : ℂ) * ((μ k)⁻¹ * ((1 - ℓ k : ℝ) : ℂ)) else (e k : ℂ) with hφ
  have hJΦs : J Φs = Matrix.diagonal φ := by
    cases href : ref
    · change J (if ref then _ else ℰ) = _
      rw [href, ite_eq_right Bool.false_ne_true, hJℰ, dg]
      congr 1
      funext k
      simp [hφ, href]
    · change J (if ref then _ else ℰ) = _
      rw [href, ite_eq_left rfl]
      have hJμ : J (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) = Matrix.diagonal μ := by
        rw [map_sub, map_smul, map_smul, map_one, hJS, ← Matrix.diagonal_one, dg, ← Matrix.diagonal_smul,
          ← Matrix.diagonal_smul, Matrix.diagonal_sub]
        congr 1
        funext k
        simp [hμ]
      have hμi : Matrix.diagonal μ * Matrix.diagonal (fun k => (μ k)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext k
        exact mul_inv_cancel₀ (hμ0 k)
      have hK' : walkKernel S s m₁ m₂ = (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹ := rfl
      rw [map_sub, map_one, map_smul, map_mul, hK', hJinv _ hres, hJμ, hJS, Matrix.inv_eq_right_inv hμi, dg,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1
      funext k
      simp [hφ, href]
  have hφle : ∀ k, ‖φ k‖ ≤ A * e k := by
    intro k
    cases href : ref
    · have h1 : φ k = (e k : ℂ) := by simp [hφ, href]
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (he0 k)]
      exact le_mul_of_one_le_left (he0 k) hA1
    · have h1 : φ k = (lam - ((1 - ℓ k : ℝ) : ℂ)) / μ k := by
        have h2 : φ k = 1 - (τ : ℂ) * ((μ k)⁻¹ * ((1 - ℓ k : ℝ) : ℂ)) := by simp [hφ, href]
        have h3 := hμ0 k
        rw [h2, eq_div_iff h3, sub_mul, one_mul, mul_assoc, mul_comm (μ k)⁻¹, mul_assoc, inv_mul_cancel₀ h3, mul_one]
        have h4 : (τ : ℂ) = 1 - (s : ℂ) := by simp [τ]
        rw [h4, hμ]
        dsimp only
        ring
      have h5 : ‖lam - ((1 - ℓ k : ℝ) : ℂ)‖ ≤ C * (d + ℓ k) := by
        have h7 := (h2 E₁ E₂ η hE₁ hE₂ hη0 hη1 true false 1 zero_le_one le_rfl)
        simp only [ite_eq_left, Bool.false_eq_true, ite_false] at h7
        have h8 := (h7.2.2.1 trivial trivial).2.2.2.2 (1 - ℓ k) (sub_nonneg.2 (hℓ1 k)) (sub_le_self 1 (hℓ0 k))
        have h9 : d + (1 - 1) + 1 - (1 - ℓ k) = d + ℓ k := by ring
        have h10 := h8.2
        rw [Complex.ofReal_one, one_mul] at h10
        rw [← h9]
        exact h10
      rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 (hμ0 k))]
      have h11 : 0 ≤ d + ℓ k := add_nonneg hd0 (hℓ0 k)
      calc ‖lam - ((1 - ℓ k : ℝ) : ℂ)‖ ≤ C * (d + ℓ k) := h5
        _ = C / c * e k * (c * (d + τ + ℓ k)) := by
            rw [heD]
            have := (hDpos k).ne'
            field_simp
        _ ≤ A * e k * ‖μ k‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (he0 k)) (hsym k).1
              (mul_nonneg hc.le (hDpos k).le) (mul_nonneg (zero_le_one.trans hA1) (he0 k))
  have hwle : ∀ k, β * ups e ι k ≤ ‖(ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k‖ := by
    intro k
    cases href : ref
    · have h1 : φ k = (e k : ℂ) := by simp [hφ, href]
      have h2 : (ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k = (ups e ι k : ℂ) := by
        rw [h1, ups]
        push_cast
        ring
      rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hups0 k)]
      exact mul_le_of_le_one_left (hups0 k).le hβ1
    · have h1 : (ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k = (lam - (s' : ℂ) * ((1 - ℓ k : ℝ) : ℂ)) / μ k := by
        have h2 : φ k = 1 - (τ : ℂ) * ((μ k)⁻¹ * ((1 - ℓ k : ℝ) : ℂ)) := by simp [hφ, href]
        have h3 := hμ0 k
        have h4 : (ι : ℂ) * (τ : ℂ) = (τ' : ℂ) := by exact_mod_cast hιτ
        have h5 : (τ : ℂ) = 1 - (s : ℂ) := by simp [τ]
        have h6 : (s' : ℂ) = 1 - (τ' : ℂ) := by simp [τ']
        have h7 : (ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k =
            1 - ((τ : ℂ) - (ι : ℂ) * (τ : ℂ)) * ((1 - ℓ k : ℝ) : ℂ) * (μ k)⁻¹ := by
          rw [h2, Complex.ofReal_sub 1 ι, Complex.ofReal_one]
          ring
        rw [h7, h4, eq_div_iff h3, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ h3, mul_one, h6, h5, hμ]
        ring
      have h8 := (h2 E₁ E₂ η hE₁ hE₂ hη0 hη1 true false s' (hs0.trans hss') hs'1)
      simp only [ite_eq_left, Bool.false_eq_true, ite_false] at h8
      have h9 := ((h8.2.2.1 trivial trivial).2.2.2.2 (1 - ℓ k) (sub_nonneg.2 (hℓ1 k)) (sub_le_self 1 (hℓ0 k))).1
      have h10 : d + (1 - s') + 1 - (1 - ℓ k) = d + τ' + ℓ k := by
        change d + τ' + 1 - (1 - ℓ k) = _
        ring
      have h11 : c * (d + τ' + ℓ k) ≤ ‖lam - (s' : ℂ) * ((1 - ℓ k : ℝ) : ℂ)‖ := by
        rw [← h10]
        exact h9
      rw [h1, norm_div, le_div_iff₀ (norm_pos_iff.2 (hμ0 k))]
      have h12 : 0 ≤ d + τ' + ℓ k := by linarith [hℓ0 k]
      calc β * ups e ι k * ‖μ k‖ ≤ c / C * ups e ι k * (C * (d + τ + ℓ k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (hups0 k).le) (hsym k).2 (norm_nonneg _)
              (mul_nonneg (div_nonneg hc.le hC.le) (hups0 k).le)
        _ = c * (d + τ' + ℓ k) := by
            rw [hupsD]
            have := (hDpos k).ne'
            field_simp
        _ ≤ _ := h11
  -- the neighbourhood of the reference
  have hdata : ∀ Φ Ψ : Matrix Λ Λ ℂ, Near Φ Ψ → ∃ Z G : Matrix Λ Λ ℂ,
      NearData e ι A β φ Z G ∧ J Φ = phiOf e φ Z ∧ J Ψ = 1 + G := by
    intro Φ Ψ hN
    change ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm ℰ (Φ - Φs) ≤ ENNReal.ofReal (β / 4) at hN
    have hG : ‖J Ψ - 1‖ ≤ β / 4 := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_self_add.trans hN)
      rw [← map_one J, ← map_sub, hJnorm]
      exact h1
    have hrel : relNorm (dg e) (J Φ - Matrix.diagonal φ) ≤ ENNReal.ofReal (β / 4) := by
      rw [← hJℰ, ← hJΦs, ← map_sub, ← hJrel]
      exact le_add_self.trans hN
    obtain ⟨Z, hZ, hZeq⟩ := fac_of_relNorm he0 (by positivity) hrel
    refine ⟨Z, J Ψ - 1, ?_, ?_, (add_sub_cancel _ _).symm⟩
    · exact ⟨he0, he1, hι0, hι1, hups0, hA1, hβ0, hβ1, hφle, hwle, hZ, hG⟩
    · rw [phiOf, ← hZeq, add_sub_cancel]
  have hJW : ∀ Φ Ψ : Matrix Λ Λ ℂ, J (interpW ι Φ Ψ) = interpW ι (J Φ) (J Ψ) := fun Φ Ψ => by
    rw [interpW, interpW, map_add, map_smul, map_smul]
  refine ⟨hΥu, ?_, ?_, ?_⟩
  · refine J.injective ?_
    change J ℰ' = J (ℰ * Υ⁻¹)
    rw [map_mul, hJℰ, hJΥinv, hJℰ', dg_mul]
    simp only [div_eq_mul_inv]
  · intro Φ Ψ hN
    obtain ⟨Z, G, h, hΦ, hΨ⟩ := hdata Φ Ψ hN
    obtain ⟨hWu, M, hM, hinv⟩ := interpW_inv h
    rw [← hΦ, ← hΨ, ← hJW] at hWu hinv
    have hU' := hJunit _ hWu
    refine ⟨hU', ?_⟩
    rw [hJrel, hJΥinv, hJinv _ hU']
    refine (relNorm_le_of_fac (fun k => inv_nonneg.2 (hups0 k).le) hM ?_).trans (ENNReal.ofReal_le_ofReal hKC)
    rw [hinv]
    simp only [Real.sqrt_inv]
  · intro Φ Ψ Φ' Ψ' hN hN'
    obtain ⟨Z, G, h, hΦ, hΨ⟩ := hdata Φ Ψ hN
    obtain ⟨Z', G', h', hΦ', hΨ'⟩ := hdata Φ' Ψ' hN'
    have hfin : ∀ Φ Ψ : Matrix Λ Λ ℂ, Near Φ Ψ → relNorm ℰ (Φ - Φs) ≠ ⊤ := fun Φ Ψ hN => by
      change ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm ℰ (Φ - Φs) ≤ ENNReal.ofReal (β / 4) at hN
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hN)
    have hΔfin : relNorm ℰ (Φ - Φ') ≠ ⊤ := by
      have h1 : relNorm (dg e) (J Φ - J Φ') ≤ ENNReal.ofReal (β / 4 + β / 4) := by
        refine relNorm_le_of_fac he0 (Z := Z - Z') ((norm_sub_le _ _).trans (add_le_add h.Zle h'.Zle)) ?_
        rw [hΦ, hΦ', phiOf, phiOf, mul_sub, sub_mul]
        abel
      rw [← map_sub, ← hJℰ, ← hJrel] at h1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    set δ := (relNorm ℰ (Φ - Φ')).toReal with hδ
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hrel : relNorm (dg e) (J Φ - J Φ') ≤ ENNReal.ofReal δ := by
      rw [← map_sub, ← hJℰ, ← hJrel, hδ, ENNReal.ofReal_toReal hΔfin]
    obtain ⟨Z12, hZ12, hZ12eq⟩ := fac_of_relNorm he0 hδ0 hrel
    rw [hΦ, hΦ'] at hZ12eq
    have hγ : ‖(1 + G) - (1 + G')‖ ≤ matOpNorm (Ψ - Ψ') := by
      rw [← hΨ, ← hΨ', ← map_sub, hJnorm]
      exact le_rfl
    have hmain := diagonal_case h h' hZ12 hZ12eq hγ
    have hU1 : IsUnit (interpW ι Φ Ψ) := by
      refine hJunit _ ?_
      rw [hJW, hΦ, hΨ]
      exact (interpW_inv h).1
    have hU2 : IsUnit (interpW ι Φ' Ψ') := by
      refine hJunit _ ?_
      rw [hJW, hΦ', hΨ']
      exact (interpW_inv h').1
    rw [← hΦ, ← hΨ, ← hΦ', ← hΨ', ← hJW, ← hJW, ← hJinv _ hU1, ← hJinv _ hU2, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← map_sub, ← hJℰ', ← hJrel] at hmain
    refine hmain.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add hδ0 (by exact norm_nonneg _), hδ,
      ENNReal.ofReal_toReal hΔfin]

end QD.M1Segment
