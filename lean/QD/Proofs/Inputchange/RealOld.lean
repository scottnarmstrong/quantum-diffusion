module

public import QD.Proofs.Inputchange.RealZero
public import QD.Lib.ContinuationInverses
public import QD.Lib.TwoResNonneg
public import QD.Lib.RealTEq

/-!
# Proposition 12.3: the real data at an old solution

"Since `‖τK⁺(Id - S)‖ ≤ τ`, Lemma 5.13 at the initial point ... give `max(‖τX⁺(Id - S)‖, ‖τ(Id - S)X⁺‖) ≤ τ + Cμ₀ + …
< 1/2`." Here `K⁺ = (1 - sS)⁻¹` and `K⁺(1 - S) = 1 - τK⁺S`, so `‖τK⁺(1 - S)‖ ≤ 2τ` (`kernel_mul_one_sub`); a bound `δ` of
`τ‖X - K⁺‖` gives `‖τX(1 - S)‖, ‖τ(1 - S)X‖ ≤ 2τ + 2δ` (`transfer_le_of_kernel`). The data `(Im g, 𝒳(G, G*))` of a real
solution are real, nonnegative, and satisfy (5.19) at `Δ = 0` (`exists_realX`, `real_ward`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `K(1 - S) = 1 - τKS` and `(1 - S)K = 1 - τSK` for `K = (1 - sS)⁻¹`, `τ = 1 - s`, with `‖K‖ ≤ τ⁻¹`. -/
lemma kernel_mul_one_sub {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (1 - (s : ℂ) • cplx S)⁻¹ * (1 - cplx S) = 1 - ((1 - s : ℝ) : ℂ) • ((1 - (s : ℂ) • cplx S)⁻¹ * cplx S) ∧
      (1 - cplx S) * (1 - (s : ℂ) • cplx S)⁻¹ = 1 - ((1 - s : ℝ) : ℂ) • (cplx S * (1 - (s : ℂ) • cplx S)⁻¹) ∧
      ‖(1 - (s : ℂ) • cplx S)⁻¹‖ ≤ (1 - s)⁻¹ := by
  have hA : ‖(s : ℂ) • cplx S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact mul_le_of_le_one_right hs0 hS
  obtain ⟨hu, hn⟩ := QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le hA hs1
  have e : (1 : Matrix Λ Λ ℂ) - cplx S = (1 - (s : ℂ) • cplx S) - ((1 - s : ℝ) : ℂ) • cplx S := by
    push_cast
    rw [sub_smul, one_smul]
    abel
  refine ⟨?_, ?_, hn⟩
  · rw [e, Matrix.mul_sub, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.mul_smul]
  · rw [e, Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.smul_mul]

/-- **The transfer factors near the reference kernel**: `‖τX(1 - S)‖, ‖τ(1 - S)X‖ ≤ 2τ + 2δ` when `τ‖X - K‖ ≤ δ`. -/
lemma transfer_le_of_kernel {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {X : Matrix Λ Λ ℂ} {δ : ℝ} (hX : (1 - s) * ‖X - (1 - (s : ℂ) • cplx S)⁻¹‖ ≤ δ) :
    ‖((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))‖ ≤ 2 * (1 - s) + 2 * δ ∧
      ‖((1 - s : ℝ) : ℂ) • ((1 - cplx S) * X)‖ ≤ 2 * (1 - s) + 2 * δ := by
  obtain ⟨e₁, e₂, hK⟩ := kernel_mul_one_sub hS hs0 hs1
  set K := (1 - (s : ℂ) • cplx S)⁻¹ with hKdef
  have hτ : 0 < 1 - s := by linarith
  have hτn : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hW : ‖1 - cplx S‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [QD.Lib.Approx.norm_one_le (n := Λ)])
  have hKS : ‖K * cplx S‖ ≤ (1 - s)⁻¹ := (norm_mul_le _ _).trans (by
    have := mul_le_mul hK hS (norm_nonneg _) (by positivity)
    linarith)
  have hSK : ‖cplx S * K‖ ≤ (1 - s)⁻¹ := (norm_mul_le _ _).trans (by
    have := mul_le_mul hS hK (norm_nonneg _) zero_le_one
    linarith)
  have hone : ∀ P : Matrix Λ Λ ℂ, ‖P‖ ≤ (1 - s)⁻¹ →
      ‖((1 - s : ℝ) : ℂ) • (1 - ((1 - s : ℝ) : ℂ) • P)‖ ≤ 2 * (1 - s) := fun P hP => by
    rw [norm_smul, hτn]
    have h1 : ‖1 - ((1 - s : ℝ) : ℂ) • P‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hτn]
      have : (1 - s) * ‖P‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hP hτ.le
        rwa [mul_inv_cancel₀ hτ.ne'] at this
      linarith [QD.Lib.Approx.norm_one_le (n := Λ)]
    nlinarith
  have hd : ‖X - K‖ * 2 * (1 - s) ≤ 2 * δ := by nlinarith
  constructor
  · have e : ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S)) =
        ((1 - s : ℝ) : ℂ) • (K * (1 - cplx S)) + ((1 - s : ℝ) : ℂ) • ((X - K) * (1 - cplx S)) := by
      rw [← smul_add, ← Matrix.add_mul, add_sub_cancel]
    rw [e, e₁]
    refine (norm_add_le _ _).trans (add_le_add (hone _ hKS) ?_)
    rw [norm_smul, hτn]
    have := (norm_mul_le (X - K) (1 - cplx S)).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
    nlinarith
  · have e : ((1 - s : ℝ) : ℂ) • ((1 - cplx S) * X) =
        ((1 - s : ℝ) : ℂ) • ((1 - cplx S) * K) + ((1 - s : ℝ) : ℂ) • ((1 - cplx S) * (X - K)) := by
      rw [← smul_add, ← Matrix.mul_add, add_sub_cancel]
    rw [e, e₂]
    refine (norm_add_le _ _).trans (add_le_add (hone _ hSK) ?_)
    rw [norm_smul, hτn]
    have := (norm_mul_le (1 - cplx S) (X - K)).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
    nlinarith

/-- `𝒳(G, G^*)` is the complexification of a nonnegative real matrix. -/
lemma exists_realX (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∃ Xr : Matrix Λ Λ ℝ, (∀ x y, 0 ≤ Xr x y) ∧ cplx Xr = twoRes G Gᴴ := by
  refine ⟨fun x y => (twoRes G Gᴴ x y).re, fun x y => QD.Lib.re_twoRes_nonneg G x y, ?_⟩
  ext x y
  change (((twoRes G Gᴴ x y).re : ℝ) : ℂ) = twoRes G Gᴴ x y
  rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_re]

/-- **The Ward identities at a real parameter**: `(Im g, 𝒳(G, G^*))` with `Δ = 0`. -/
lemma real_ward {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J E : ℝ} {g : Λ → ℂ}
    (o : Old H S J (E : ℂ) g) :
    WardPair S (tauOf J) 0 (fun x => (((g x).im : ℝ) : ℂ))
      (twoRes (shiftedResolvent H S (timeOf J) E g) (shiftedResolvent H S (timeOf J) E g)ᴴ) := by
  have hw := ward_pair_adj o.herm o.sol o.sol o.jac.1
  rwa [specGap_real, one_sub_timeOf, QD.Lib.RealTEq.traceGap_conj] at hw

end QD.Inputchange
