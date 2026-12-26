module

public import QD.Proofs.FContinuation.Constants
public import QD.Proofs.FContinuation.OkPair
public import QD.Lib.Direction

/-!
# Proposition 11.5, Step 1: pieces of the application of Proposition 7.1

proof of Proposition 11.5. The deterministic bound `ῡ = R² (max(C_d, J^{10⁻⁸}))^{1/2} h_a^{-1/2}` of (7.15) is at most
one for large `J` (`upsilonBar_le_one`), and the parameter of the base family is positive (`upsilonCont_pos`). The semicircle value
at the lower parameter is the conjugate (`mscLowF_eq`); the root mean square of Proposition 7.1 is that of the statement
(`rmsDeviation_le`); the input continued along real combinations of the directions stays Hermitian (`isHermitian_of_formula`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`ῡ ≤ 1`** for large `J`, on heights `h ≥ J/2`. -/
lemma upsilonBar_le_one {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) → ∀ h : ℝ, J / 2 ≤ h →
      (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  obtain ⟨J₀, hJ₀, hK⟩ := exists_le_rpow (√2 * √(Cd + 1)) (δ := 1 / 2 - (5 / 10 ^ 9 + 1 / 10 ^ 15)) (by norm_num)
  refine ⟨J₀, hJ₀, fun J hJ ν₀ hν₀ hν₁ h hh => ?_⟩
  have hJ1 : 1 ≤ J := hJ₀.trans hJ
  have hJ0 : 0 < J := by linarith
  rw [ten_rpow_neg_sixteen] at hν₁
  have hR : (J ^ ν₀) ^ 2 ≤ J ^ (1 / 10 ^ 15 : ℝ) := rpow_pow_le hJ1 _ (by push_cast; nlinarith)
  have hb : M3.baseLengthExp = 1 / 10 ^ 8 := rfl
  have hsq : √(max Cd (J ^ M3.baseLengthExp)) ≤ √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
    calc √(max Cd (J ^ M3.baseLengthExp)) ≤ √((Cd + 1) * J ^ M3.baseLengthExp) :=
          Real.sqrt_le_sqrt (max_le_mul hCd hJ1 (by rw [hb]; norm_num))
      _ = √(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ) := by
          rw [Real.sqrt_mul (by linarith), sqrt_rpow hJ0.le, hb]
          norm_num
  have hh0 : 0 < J / 2 := by linarith
  have hhalf : h ^ (-(1 / 2 : ℝ)) ≤ √2 * J ^ (-(1 / 2 : ℝ)) := by
    calc h ^ (-(1 / 2 : ℝ)) ≤ (J / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hh0 hh (by norm_num)
      _ = √2 * J ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hJ0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg,
            Real.sqrt_eq_rpow, mul_comm]
  have hK' := hK J hJ
  have hs0 : 0 ≤ √(max Cd (J ^ M3.baseLengthExp)) := Real.sqrt_nonneg _
  have hp : 0 ≤ h ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (hh0.le.trans hh) _
  calc (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * h ^ (-(1 / 2 : ℝ))
      ≤ J ^ (1 / 10 ^ 15 : ℝ) * (√(Cd + 1) * J ^ (5 / 10 ^ 9 : ℝ)) * (√2 * J ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = (√2 * √(Cd + 1)) * (J ^ (1 / 10 ^ 15 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ) * J ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ J ^ (1 / 2 - (5 / 10 ^ 9 + 1 / 10 ^ 15) : ℝ) *
          (J ^ (1 / 10 ^ 15 : ℝ) * J ^ (5 / 10 ^ 9 : ℝ) * J ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = 1 := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
        norm_num

/-- The parameter of the base family is positive. -/
lemma upsilonCont_pos {R Cd a J h hJ : ℝ} (hR : 0 < R) (hCd : 0 < Cd) (hh : 0 < h) :
    0 < M4.upsilonCont R (M3.familyLength Cd a J h hJ) h := by
  have hm : 0 < max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) := lt_max_of_lt_left hCd
  unfold M4.upsilonCont M3.familyLength
  have h1 : 0 < (h * max Cd (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- The semicircle value at the lower parameter is the conjugate of the value at the parameter. -/
lemma mscLowF_eq {E η : ℝ} (hη : 0 ≤ η) : mscLowF ⟨E, η⟩ = conj (mscF ⟨E, η⟩) := by
  rcases hη.lt_or_eq with h | h
  · rw [mscLowF_pos h, mscF_pos h]
  · subst h
    rw [mscLowF_zero, mscF_zero]

/-- The root mean square of `Im g - Im m_sc` in the form of Proposition 7.1. -/
lemma rmsDeviation_le {Q : Finset (Fin 3 → ℤ)} {g : Λ → ℂ} {m : ℂ} {ε : ℝ}
    (h : √(boxMean Q (fun x => ‖(g x).im - m.im‖ ^ 2)) ≤ ε) :
    rmsDeviation Q (fun x => (((g x).im : ℝ) : ℂ)) (((m.im : ℝ) : ℂ)) ≤ ε := by
  unfold rmsDeviation
  have e : (fun x => ‖(((g x).im : ℝ) : ℂ) - ((m.im : ℝ) : ℂ)‖ ^ 2) = fun x => ‖(g x).im - m.im‖ ^ 2 := by
    funext x
    rw [← Complex.ofReal_sub, Complex.norm_real]
  rw [e]
  exact h

/-- The input continued along real combinations of the Hermitian directions stays Hermitian. -/
lemma isHermitian_of_formula {S : Matrix Λ Λ ℝ} {Z Z₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {v : CubeDirection Λ M → ℝ}
    (h₀ : Z₀.IsHermitian) (h : Z = Z₀ + ∑ ι : CubeDirection Λ M, (v ι : ℂ) • direction S ι) : Z.IsHermitian := by
  rw [h]
  refine h₀.add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def, Complex.conj_ofReal]

end QD.FContinuation
