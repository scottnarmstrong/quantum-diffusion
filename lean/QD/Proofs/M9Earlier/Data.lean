module

public import QD.Defs.M6.Initial
public import QD.Statements.M7.Paramchange
public import QD.Lib.ProfileBounds
public import QD.Lib.CrudeMono

/-!
# Lemma 14.3: what the good datum gives at the time `s_J`

"Use (G5) for the datum with this cube, the energy `E'`, the fixed grid and `Z = {E' + iη}`" to
start the continuation, and "use (G1) and (G2) for the same datum. By Lemma 14.2 we can apply Proposition 12.1
at `s_{J_i}` from `E' + iη` to `E'`".
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.M9Earlier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- (G5) at `Z = {E + iη}` is the initial estimate of Definition 10.2 at `E + iη` with any error `μ` above the errors of
(G5). -/
lemma initial_of_good {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ CG J μ E η : ℝ} {𝒢 : Finpartition Λ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {gZ : ℂ → Λ → ℂ} (hH : H.IsHermitian) (hr : IsRangeOne H)
    (hsol : IsUpperSolution H S (timeOf J) ⟨E, η⟩ (gZ ⟨E, η⟩))
    (hG : GoodClauses S Cpr ν₀ Cemp q₀ CG J E 𝒢 [⟨E, η⟩] H g gZ) (hJ : 1 ≤ J) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr)
    (hq₀ : 0 ≤ q₀) (hη : 0 ≤ η) (h41 : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ)
    (h43 : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [⟨E, η⟩] H := by
  obtain ⟨hcr, hex, hdist, hdisp, -⟩ := hG
  have hz : (⟨E, η⟩ : ℂ) ∈ [(⟨E, η⟩ : ℂ)] := List.mem_singleton_self _
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hR : J ^ (3 * ν₀ / 4) ≤ J ^ ν₀ := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hR0 : 0 < J ^ (3 * ν₀ / 4) := Real.rpow_pos_of_pos hJ0 _
  have hprof : ∀ x y : Λ, 0 ≤ profile Cpr q₀ J x.1 y.1 := fun x y =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨hH, hr, gZ, fun z hz' => ?_, fun z hz' => ?_, fun z hz' Q hQ hQJ => ?_, fun z₁ h₁ z₂ h₂ => ?_,
    fun z hz' i => ?_⟩
  · rwa [List.mem_singleton.1 hz']
  · exact QD.Lib.CrudeMono.crude_mono (hcr z hz') hprof hR0 hR
  · have h := hex z hz' Q hQ hQJ
    exact ⟨h.1.trans h41, h.2.trans h41⟩
  · have h := hdist z₁ h₁ z₂ h₂
    refine ⟨h.1.trans (ENNReal.ofReal_le_ofReal h41), ?_⟩
    have him : z₁.im = η := by rw [List.mem_singleton.1 h₁]
    have hτ : 0 < tauOf J + z₁.im := by
      rw [him]
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hJ0 _) hη
    have e : heightLength (tauOf J) z₁.im ^ (-2 : ℝ) = tauOf J + z₁.im := by
      rw [heightLength, ← Real.rpow_mul hτ.le]
      norm_num
    have h2 := h.2
    rw [sameSignError, e] at h2
    exact h2.trans h43
  · exact (hdisp z hz' i).trans (by rw [Numbers.displacementBound]; norm_num)

/-- **The trace at `E` and at `E + iη`** (proof of Lemma 14.3, by Proposition 12.1 at `s_J` from `E + iη` to `E`): they differ
by at most
`J^{-7}` once the crude bounds and the end-norm bound hold at `E + iη`. -/
lemma trace_near (hPc : QD.Paramchange.Stmt) : ∃ h₀ : ℝ, ∀ J : ℝ, h₀ ≤ J → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 0 < M → ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
    ∀ E η : ℝ, 0 < η → η ≤ J ^ (-10 : ℝ) → ∀ g gz : Λ → ℂ,
    IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
    IsUpperSolution H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz →
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz)
        (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz) * cplx (walkMatrix c Λ))) →
    (∀ x y, matOpNorm (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz) x y) ≤ J ^ (0.001 : ℝ)) →
    (∀ x, matOpNorm (matImPart (block (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz) x x))⁻¹ ≤
      J ^ (0.001 : ℝ)) →
    normInfInf (traceSolve (walkMatrix c Λ) (timeOf J)
      (shiftedResolvent H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz)) ≤ J ^ (0.001 : ℝ) →
    ∀ x, ‖g x - gz x‖ ≤ J ^ (-7 : ℝ) := by
  obtain ⟨h₀, h⟩ := hPc 1 one_pos
  refine ⟨h₀, fun J hJ cstar hc0 hc12 n Λ _ hΛ c hc hdeg M hM H hH E η hη hηJ g gz hg hgz hU hb hi ht x => ?_⟩
  have hz0 : 0 ≤ (⟨E, η⟩ : ℂ).im := hη.le
  have hz1 : (⟨E, η⟩ : ℂ).im ≤ 1 * J ^ (-10 : ℝ) := by rwa [one_mul]
  have hw0 : 0 ≤ (E : ℂ).im := by rw [Complex.ofReal_im]
  have hw1 : (E : ℂ).im ≤ 1 * J ^ (-10 : ℝ) := by
    rw [Complex.ofReal_im, one_mul]
    exact hη.le.trans hηJ
  have hd : ‖(E : ℂ) - ⟨E, η⟩‖ ≤ 1 * J ^ (-10 : ℝ) := by
    have e : (E : ℂ) - ⟨E, η⟩ = -((η : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [e, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le, one_mul]
    exact hηJ
  have hbrz : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ gz := Or.inl hgz
  have hbrE : M4.IsStabilityBranch H (walkMatrix c Λ) (timeOf J) (E : ℂ) g :=
    Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩
  have key := h J hJ cstar hc0 hc12 n Λ hΛ c hc hdeg M hM H hH ⟨E, η⟩ ⟨E, η⟩ (E : ℂ) (E : ℂ) gz gz hz0 hz1 hz0 hz1
    hw0 hw1 hw0 hw1 hd hd hbrz hbrz ⟨hU, fun h0 => absurd h0 hη.ne', fun _ => ⟨hb, hi, ht⟩⟩
    ⟨hU, fun h0 => absurd h0 hη.ne', fun _ => ⟨hb, hi, ht⟩⟩
  have h1 := (key.2.2 g g hbrE hbrE).1 x x x
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1

end QD.M9Earlier
