module

public import QD.Statements.M4.M4SeparatedClaim
public import QD.Statements.M3.M3Separated

/-!
# Proof of `QD.M4SeparatedClaim.Stmt` (`M4SeparatedClaim`)

§8.3: Lemma 7.11 at `X = X⁺_s`; the moment condition (8.10) is its hypothesis
`max_i 𝗆_i(s) ≤ 1`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M4SeparatedClaim

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `𝗆_i = h^{-202} ‖(X - K)^{[200eᵢ]}‖`. -/
lemma displacementError_eq {τ η : ℝ} (h0 : 0 < heightLength τ η) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError τ η i X K =
      (heightLength τ η ^ 2)⁻¹ *
        ((heightLength τ η ^ 200)⁻¹ * matOpNorm (siteDisplace (Pi.single i 200) (X - K))) := by
  set h := heightLength τ η with hh
  have hmon : ∀ d : Fin 3 → ℤ, displacementMonomial (Pi.single i 200) d = d i ^ 200 := fun d => by
    rw [displacementMonomial, Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, pow_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have hM : (Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * (X - K) x y)) =
      (((h ^ 200)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (X - K) := by
    ext x y
    have hp : Numbers.displacementPower = 200 := rfl
    rw [Matrix.of_apply, Matrix.smul_apply, siteDisplace, hmon, hp, smul_eq_mul, Pi.sub_apply, div_pow]
    simp only [Int.cast_pow, Complex.ofReal_pow, Complex.ofReal_inv]
    ring
  have hnorm : ∀ (r : ℝ), 0 ≤ r → ∀ A : Matrix Λ Λ ℂ, matOpNorm ((r : ℂ) • A) = r * matOpNorm A := fun r hr A => by
    rw [matOpNorm, matOpNorm, map_smul, norm_smul, Complex.norm_of_nonneg hr]
  rw [displacementError, ← hh, hM, hnorm _ (inv_nonneg.2 (pow_nonneg h0.le _)), Real.rpow_neg h0.le,
    Real.rpow_two]

/-- Proof of the text claim `M4SeparatedClaim`. -/
theorem proof : QD.M3Separated.Stmt → QD.M4SeparatedClaim.Stmt := by
  intro hsep cstar hc0 hc1 a b ha hab hb
  obtain ⟨C, hC, H, -⟩ := hsep cstar hc0 hc1 a b ha hab hb
  refine ⟨C, hC, fun n Λ hΛ c hc hdeg M _ s hs0 hs1 E η hE hη0 hη1 hpos H' g _ _ => ?_⟩
  intro S z m h G X hn hX hmom
  have h0 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hpos _
  refine H n Λ hΛ c hc hdeg s hs0 hs1 E η hE hη0 hη1 hpos X hn hX fun i => ?_
  rw [displacementError_eq h0, inv_mul_le_one₀ (pow_pos h0 2)]
  exact hmom i

end QD.M4SeparatedClaim
