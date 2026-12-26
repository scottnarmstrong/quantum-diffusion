module

public import QD.Statements.M1.Stability
public import QD.Proofs.M8PersistClaim.Clauses
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.CubeBox

/-!
# Upper solutions exist at every side (§13.2)

The comparison path is Hermitian at both sides of every time (the inserted corrections are truncated corrections or zero), so
Proposition 5.1 gives an upper solution at every `z_j` (`Im z_j = η_j > 0`) and every time in `[0, 1]`: `badNoSol` never
holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input at a side is Hermitian. -/
lemma isHermitian_sideInput {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin c₁ C₁ : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ} {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ : ℕ → Λ → ℂ} (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀)
    (hH : ∀ u, (Hhat u).IsHermitian) (hℓin : 1 ≤ ℓin) (t : ℝ) (side : Bool) :
    (sideInput ℓ ℓin Hhat Ytilde t side).IsHermitian := by
  have hY := fun s (hs : M8.IsCorrectionTime ℓ ℓin s) => QD.Lib.M8Stretch.isHermitian_Ytilde hrule hs
  cases side
  · exact QD.Lib.M8Path.isHermitian_comparisonPathLeft hℓin hH hY t
  · exact QD.Lib.M8Stretch.isHermitian_comparisonPath hℓin hH hY t

/-- No reached side lacks an upper solution. -/
theorem noSol_step (hstab : QD.Stability.Stmt) : Shape badNoSol := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨1 / 16, by norm_num, le_rfl, fun μ hμ _ => ⟨μ / 2, half_pos hμ, half_lt_self hμ,
    fun μ₀ _ _ b₁ b₂ _ _ Cvol _ qpol _ => ⟨0, fun qStar _ qin cbox _ Cgrid _ ε _ =>
      ⟨1, fun M hM Θ ℓ hset _ E _ Λ inst hΛ Λobs _ _ c hc hdeg 𝒢 _ _ => ?_⟩⟩⟩⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W _ sF _ F _ _ ℱ' What Hdot hlaw g₀ Ytilde _ hrule
  have hM1 : 1 ≤ M := by exact_mod_cast hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  obtain ⟨h1, -, h3⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hℓin : 1 ≤ ℓin := le_trans (Real.one_le_rpow hMr (by positivity)) h1
  have hℓ2 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ
    (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne')
  have hempty : {ω | badNoSol S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
      (Ytilde ω) (g₀ ω) sFin} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨t, ht0, htF, side, -, j, -, hng⟩ := hω
    apply hng
    have hHerm := isHermitian_sideInput (hrule ω) (fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω) hℓin t
      side
    have ht0' : 0 ≤ t := (QD.Lib.M8Stretch.startTime_nonneg hℓin).trans ht0
    have ht1 : t ≤ 1 := by
      have : t ≤ 1 - ℓ ^ (-2 : ℝ) := htF
      linarith
    obtain ⟨hex, -⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M (by omega) _ hHerm t ht0' ht1
    have him : 0 < (M8.param E ℓ j).im := by
      simp only [M8.param, M8.eta, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      positivity
    exact (hex _ him).exists
  rw [hempty, measure_empty]
  exact zero_le

end QD.M8PersistClaim
