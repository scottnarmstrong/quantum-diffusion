module

public import QD.Proofs.Continuation.OppSpec
public import QD.Proofs.Continuation.OppTrans

/-!
# One datum near the reference, opposite signs (proof of Proposition 5.9, Steps 1-2)

For data within `R₀` of the reference: `T_τ`, `𝒮_τ` are within `CR₀` of the identity, `‖X‖ ≤ C/(|Δ| + τ)`,
`𝒲 = 𝒮ᵗ(1 - (s' - s)XS)T` is invertible so the continuation exists ((5.43)), `𝒴 = T𝒲⁻¹𝒮ᵗX`, and
`C_{τ'} = (𝒮⁻¹𝒮')ᵗ(Φ𝒲⁻¹Ψ)(T⁻¹T')` with `T⁻¹T'`, `𝒮⁻¹𝒮'` within `CR₀ (|Δ|/(|Δ| + τ'))^{1/2}` of the identity.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The three parts of a bounded distance. -/
lemma distOpp_parts {S : Matrix n n ℝ} {𝒬 : Matrix n n ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : n → ℂ} {X X' : Matrix n n ℂ}
    {R : ℝ} (hR : 0 ≤ R) (h : distOpp S 𝒬 τ Δ vs v X v' X' ≤ ENNReal.ofReal R) :
    ‖Matrix.diagonal (fun x => v x - v' x) * 𝒬‖ ≤ R ∧ (τ + ‖Δ‖) * ‖X - X'‖ ≤ R ∧
      relNorm (energyForm S τ ‖Δ‖)
        (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredC S τ X' (transformT 𝒬 τ Δ vs v')) ≤ ENNReal.ofReal R := by
  rw [distOpp] at h
  refine ⟨?_, ?_, le_trans le_add_self h⟩
  · exact (ENNReal.ofReal_le_ofReal_iff hR).1 (le_trans (le_trans le_self_add le_self_add) h)
  · exact (ENNReal.ofReal_le_ofReal_iff hR).1 (le_trans (le_trans le_add_self le_self_add) h)

/-- The reference has `T = 𝒮 = 1` and `C_τ = 1 - τK_sS`. -/
lemma centredC_ref (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (K : Matrix n n ℂ) :
    centredC S τ K (transformT 𝒬 τ Δ vs fun _ => vs) = 1 - (τ : ℂ) • (K * cplx S) := by
  have hT : transformT 𝒬 τ Δ vs (fun _ => vs) = 1 := by
    simp [transformT]
  rw [centredC, hT, transformS, sub_self, Matrix.mul_zero, add_zero, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

section Datum

variable {S : Matrix n n ℝ} {U : Matrix n n ℂ} {μ : n → ℝ} {𝒬 : Matrix n n ℂ} {m₁ m₂ Δ vs : ℂ} {c : ℝ}

/-- One datum near the reference. -/
theorem opp_datum (hU1 : star U * U = 1) (hU2 : U * star U = 1) (hS : cplx S = fc U fun k => (μ k : ℂ))
    (hμ : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1) (hSn : ‖cplx S‖ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hvs : vs ≠ 0) (hlam : walkLambda m₁ m₂ = 1 + Δ / vs) (hre : c ≤ vs.re)
    (hsym : ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → c * (‖Δ‖ + (1 - t) + 1 - u) ≤ ‖walkLambda m₁ m₂ - t * u‖)
    {s s' R : ℝ} (hs0 : 0 ≤ s) (hss' : s < s') (hs'1 : s' ≤ 1) (hpos : 0 < ‖Δ‖ + (1 - s'))
    (hR0 : 0 ≤ R) (hR : R ≤ c ^ 4 / 4)
    (hW : ∀ Φ Ψ : Matrix n n ℂ, ‖Ψ - 1‖ ≤ 3 * ((c ^ 2)⁻¹ * R) →
      relNorm (energyForm S (1 - s) ‖Δ‖) (Φ - (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤
        ENNReal.ofReal R → IsUnit (interpW ((1 - s') / (1 - s)) Φ Ψ))
    {v : n → ℂ} {X : Matrix n n ℂ}
    (hd : distOpp S 𝒬 (1 - s) Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤ ENNReal.ofReal R) :
    IsUnit (transformT 𝒬 (1 - s) Δ vs v) ∧ ‖transformT 𝒬 (1 - s) Δ vs v‖ ≤ 2 ∧
      ‖(transformT 𝒬 (1 - s) Δ vs v)⁻¹‖ ≤ 2 ∧
      IsUnit (transformS S (transformT 𝒬 (1 - s) Δ vs v)) ∧ ‖transformS S (transformT 𝒬 (1 - s) Δ vs v)‖ ≤ 2 ∧
      ‖(transformS S (transformT 𝒬 (1 - s) Δ vs v))⁻¹‖ ≤ 2 ∧
      ‖(transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * transformT 𝒬 (1 - s) Δ vs v - 1‖ ≤ 3 * ((c ^ 2)⁻¹ * R) ∧
      relNorm (energyForm S (1 - s) ‖Δ‖) (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v) -
        (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤ ENNReal.ofReal R ∧
      IsUnit (interpW ((1 - s') / (1 - s)) (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v))
        ((transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * transformT 𝒬 (1 - s) Δ vs v)) ∧
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) ∧
      centredC S (1 - s') (continuation S (s' - s) X) (transformT 𝒬 (1 - s') Δ vs v) =
        ((transformS S (transformT 𝒬 (1 - s) Δ vs v))⁻¹ * transformS S (transformT 𝒬 (1 - s') Δ vs v))ᵀ *
          (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v) *
            (interpW ((1 - s') / (1 - s)) (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v))
              ((transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * transformT 𝒬 (1 - s) Δ vs v))⁻¹ *
            ((transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * transformT 𝒬 (1 - s) Δ vs v)) *
          ((transformT 𝒬 (1 - s) Δ vs v)⁻¹ * transformT 𝒬 (1 - s') Δ vs v) ∧
      continuation S (s' - s) X = transformT 𝒬 (1 - s) Δ vs v *
        (interpW ((1 - s') / (1 - s)) (centredC S (1 - s) X (transformT 𝒬 (1 - s) Δ vs v))
          ((transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * transformT 𝒬 (1 - s) Δ vs v))⁻¹ *
        (transformS S (transformT 𝒬 (1 - s) Δ vs v))ᵀ * X ∧
      ‖X‖ * (‖Δ‖ + (1 - s)) ≤ c⁻¹ + R ∧
      ‖(transformT 𝒬 (1 - s) Δ vs v)⁻¹ * transformT 𝒬 (1 - s') Δ vs v - 1‖ ≤
        2 * (c ^ 4)⁻¹ * R * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) ∧
      ‖(transformS S (transformT 𝒬 (1 - s) Δ vs v))⁻¹ * transformS S (transformT 𝒬 (1 - s') Δ vs v) - 1‖ ≤
        2 * (c ^ 4)⁻¹ * R * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) := by
  have hτ : 0 < 1 - s := by linarith
  have hτ1 : 1 - s ≤ 1 := by linarith
  have hτ1' : s ≤ 1 := by linarith
  have hτ' : 0 ≤ 1 - s' := by linarith
  have hpos2 : 0 < ‖Δ‖ + (1 - s) := by linarith
  set D := Matrix.diagonal (fun x => v x - vs) * 𝒬 with hD_def
  set κ : ℂ := ((1 - s : ℝ) : ℂ) / (Δ + ((1 - s : ℝ) : ℂ) * vs) with hκ_def
  set κ' : ℂ := ((1 - s' : ℝ) : ℂ) / (Δ + ((1 - s' : ℝ) : ℂ) * vs) with hκ'_def
  obtain ⟨hdD, hdX, hdC⟩ := distOpp_parts hR0 hd
  have hDn : ‖D‖ ≤ R := hdD
  have hc2 : 0 < c ^ 2 := by positivity
  have hκ : ‖κ‖ ≤ (c ^ 2)⁻¹ := kappa_le hc hvs hlam hre hsym hτ.le hτ1 hpos2
  have hKR : (c ^ 2)⁻¹ * R ≤ 1 / 2 := by
    have : R ≤ c ^ 2 / 2 := hR.trans (by nlinarith [pow_le_one₀ hc.le hc1 (n := 2), sq_nonneg c])
    rw [inv_mul_le_iff₀ hc2]
    linarith
  have hT : transformT 𝒬 (1 - s) Δ vs v = 1 + κ • D := rfl
  have hT' : transformT 𝒬 (1 - s') Δ vs v = 1 + κ' • D := rfl
  obtain ⟨-, hTu, hTn, hTi, -, hPu, hPn, hPi, hΨ⟩ := transform_near (S := S) hSn hκ hDn hKR
  rw [← hT] at hTu hTn hTi hPu hPn hPi hΨ
  set T := transformT 𝒬 (1 - s) Δ vs v with hTdef
  set T' := transformT 𝒬 (1 - s') Δ vs v with hT'def
  set P := transformS S T with hPdef
  set P' := transformS S T' with hP'def
  have hCref := centredC_ref S 𝒬 (1 - s) Δ vs (walkKernel S s m₁ m₂)
  rw [hCref] at hdC
  have hWu := hW _ _ hΨ hdC
  have hιτ : (1 - (1 - s') / (1 - s)) * (1 - s) = s' - s := by field_simp; ring
  have hWeq := interpW_eq P T (X * cplx S) hιτ
  have hM : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) := by
    have h1 : centredC S (1 - s) X T = Pᵀ * (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) * T := rfl
    rw [h1, hWeq, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul] at hWu
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hWu))
  have hδ : (s' - s) + (1 - s') = 1 - s := by ring
  obtain ⟨hG, hY⟩ := cont_identify P T X (cplx S) hδ hPu hTu hM
  have hC1 : centredC S (1 - s) X T = Pᵀ * (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) * T := rfl
  -- the bound on `‖X‖`
  have hXn : ‖X‖ * (‖Δ‖ + (1 - s)) ≤ c⁻¹ + R := by
    obtain ⟨-, -, hK⟩ := kernel_opp hU1 hU2 hS hμ hc hsym hs0 hτ1' hpos2
    set K := walkKernel S s m₁ m₂
    have h1 : ‖X‖ ≤ ‖K‖ + ‖X - K‖ := by
      calc ‖X‖ = ‖K + (X - K)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖K‖ * (‖Δ‖ + (1 - s)) ≤ c⁻¹ := by
      calc ‖K‖ * (‖Δ‖ + (1 - s)) ≤ (c * (‖Δ‖ + (1 - s)))⁻¹ * (‖Δ‖ + (1 - s)) :=
            mul_le_mul_of_nonneg_right hK hpos2.le
        _ = c⁻¹ := by field_simp
    have h3 : ‖X - K‖ * (‖Δ‖ + (1 - s)) ≤ R := by
      linarith [hdX, show (1 - s + ‖Δ‖) * ‖X - K‖ = ‖X - K‖ * (‖Δ‖ + (1 - s)) by ring]
    have h4 := mul_le_mul_of_nonneg_right h1 hpos2.le
    rw [add_mul] at h4
    linarith
  -- the changes of transforms
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hTu
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  have hθ := div_add_mem (norm_nonneg Δ) hτ'
  have hκs : ‖κ' - κ‖ ≤ (c ^ 4)⁻¹ * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) :=
    (kappa_sub_le hc hvs hlam hre hsym hτ' (by linarith) hτ1 hpos).trans
      (mul_le_mul_of_nonneg_left (le_sqrt_self hθ.1 hθ.2) (by positivity))
  have hTT : T' - T = (κ' - κ) • D := by
    change (1 + κ' • D) - (1 + κ • D) = _
    rw [sub_smul]
    abel
  have hTTn : ‖T' - T‖ ≤ (c ^ 4)⁻¹ * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) * R := by
    rw [hTT, norm_smul]
    exact mul_le_mul hκs hDn (norm_nonneg _) (by positivity)
  have hA : ‖T⁻¹ * T' - 1‖ ≤ 2 * (c ^ 4)⁻¹ * R * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) := by
    rw [show T⁻¹ * T' - 1 = T⁻¹ * (T' - T) by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hTd]]
    calc _ ≤ ‖T⁻¹‖ * ‖T' - T‖ := norm_mul_le _ _
      _ ≤ 2 * ((c ^ 4)⁻¹ * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) * R) := mul_le_mul hTi hTTn (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hB : ‖P⁻¹ * P' - 1‖ ≤ 2 * (c ^ 4)⁻¹ * R * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) := by
    have hPP : P' - P = cplx S * (T' - T) := by
      rw [hP'def, hPdef, transformS, transformS, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [show P⁻¹ * P' - 1 = P⁻¹ * (P' - P) by rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hPd], hPP]
    calc _ ≤ ‖P⁻¹‖ * (‖cplx S‖ * ‖T' - T‖) := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * (1 * ((c ^ 4)⁻¹ * √(‖Δ‖ / (‖Δ‖ + (1 - s'))) * R)) :=
          mul_le_mul hPi (mul_le_mul hSn hTTn (norm_nonneg _) zero_le_one) (by positivity) (by norm_num)
      _ = _ := by ring
  have hCeq : centredC S (1 - s') (continuation S (s' - s) X) T' = (P⁻¹ * P')ᵀ *
      (centredC S (1 - s) X T * (interpW ((1 - s') / (1 - s)) (centredC S (1 - s) X T) (Pᵀ * T))⁻¹ * (Pᵀ * T)) *
        (T⁻¹ * T') := by
    have e1 : centredC S (1 - s') (continuation S (s' - s) X) T' = P'ᵀ * (1 - ((1 - s' : ℝ) : ℂ) •
        ((1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))⁻¹ * X * cplx S)) * T' := rfl
    rw [e1, change_transforms P P' T T' _ hPu hTu, hG, hC1, hWeq]
  have hYeq : continuation S (s' - s) X =
      T * (interpW ((1 - s') / (1 - s)) (centredC S (1 - s) X T) (Pᵀ * T))⁻¹ * Pᵀ * X := by
    rw [continuation, hC1, hWeq]
    exact hY
  exact ⟨hTu, hTn, hTi, hPu, hPn, hPi, hΨ, hdC, hWu, hM, hCeq, hYeq, hXn, hA, hB⟩

end Datum

end QD.Continuation
