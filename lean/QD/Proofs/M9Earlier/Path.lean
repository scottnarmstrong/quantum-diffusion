module

public import QD.Defs.Setting.Inputs
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.CrudeMono
public import QD.Lib.ExcessLipschitz
public import QD.Lib.ImaginaryTools
public import QD.Lib.MatImPart
public import QD.Lib.MscLipschitz

/-!
# Lemma 14.3: from the time `s_J` to the later times

The change of at most `J^{-1/4}` in each block moves the traces and the imaginary parts of the
diagonal blocks by no more, so the diagonal imaginary blocks stay between `J^{-1}` and `J`, and "the required root mean square is
therefore at most `𝖺_i + J^{-7} + C J^{-10} + J^{-1/4}`. Here we used the bounded derivative of `msc` in the bulk."
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace QD.M9Earlier

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The traces of two orbital matrices differ by at most the norm of the diagonal block of the difference. -/
lemma trace_sub_le (hM : 0 < M) {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ} (hg : ∀ x, g x = siteTrace G x)
    (hg' : ∀ x, g' x = siteTrace G' x) (x : Λ) : ‖g x - g' x‖ ≤ matOpNorm (block (G - G') x x) := by
  have e : g x - g' x = siteTrace (G - G') x := by
    rw [hg x, hg' x]
    unfold siteTrace
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [Matrix.sub_apply]
  rw [e]
  exact QD.Lib.BranchRegularity.norm_siteTrace_le hM _ x

/-- A change of at most `e` of a diagonal block keeps its imaginary part between `J^{-1}` and `J`, if it was between `R^{-1}` and
`R` with room `e`. -/
lemma im_bounds {P P' : Matrix (Fin M) (Fin M) ℂ} {R J e : ℝ}
    (h1 : (matImPart P - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (h2 : (((R : ℝ) : ℂ) • 1 - matImPart P).PosSemidef)
    (hd : ‖P' - P‖ ≤ e) (he : 0 < e) (hlo : e + J⁻¹ ≤ R⁻¹) (hhi : R + e ≤ J) :
    (matImPart P' - ((J⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧ (((J : ℝ) : ℂ) • 1 - matImPart P').PosSemidef := by
  have hD : (matImPart (P' - P)).IsHermitian := QD.Lib.ImaginaryTools.isHermitian_matImPart _
  have hsum : matImPart P' = matImPart P + matImPart (P' - P) := by
    unfold matImPart
    rw [← smul_add, Matrix.conjTranspose_sub]
    congr 1
    abel
  obtain ⟨p1, p2⟩ := QD.Lib.CrudeMono.posSemidef_of_norm_le hD he ((QD.Lib.MatImPart.norm_matImPart_le _).trans hd)
  have s1 : (((R⁻¹ - J⁻¹ - e : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ R⁻¹ - J⁻¹ - e))
  have s2 : (((J - R - e : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ J - R - e))
  rw [hsum]
  refine ⟨?_, ?_⟩
  · have := (h1.add p2).add s1
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel
  · have := (h2.add p1).add s2
    convert this using 1
    simp only [Complex.ofReal_sub, sub_smul]
    abel

/-- **The root mean square of `g_s - msc(E + iη)`** (proof of Lemma 14.3): from that of `g - msc(E + i0)` at the time `s_J`, the
changes
of the trace from `E` to `E + iη` and from `s_J` to `s`, and the derivative of `msc` in the bulk. -/
lemma rms_le {Q : Finset (Fin 3 → ℤ)} {g gz gs : Λ → ℂ} {A E η a d₁ d₂ : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η)
    (hη1 : η ≤ 1) (hr : rmsDeviation Q g (mscBoundary E) ≤ a) (h₁ : ∀ x, ‖g x - gz x‖ ≤ d₁)
    (h₂ : ∀ x, ‖gs x - gz x‖ ≤ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    rmsDeviation Q gs (scStieltjes ⟨E, η⟩) ≤ a + d₁ + d₂ + (2 * √((4 - A ^ 2) / 64))⁻¹ * η := by
  set m := scStieltjes ⟨E, η⟩ with hm
  set δ := (2 * √((4 - A ^ 2) / 64))⁻¹ * η with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two (Real.sqrt_nonneg _))) hη.le
  have hmsc : ‖m - mscBoundary E‖ ≤ δ := by
    have h := QD.Lib.MscLipschitz.norm_mval_sub_le hE hE hA hη.le hη1 le_rfl zero_le_one
    rw [QD.Lib.Moment.mval_eq, QD.Lib.Moment.mval_eq, ite_eq_left hη, ite_eq_right (lt_irrefl (0 : ℝ))] at h
    have e : (⟨E, η⟩ : ℂ) - ⟨E, 0⟩ = (η : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le, div_eq_inv_mul] at h
    exact h
  have e : rmsDeviation Q (fun x => g x - mscBoundary E + m) m = rmsDeviation Q g (mscBoundary E) := by
    unfold rmsDeviation
    simp only [add_sub_cancel_right]
  have hpt : ∀ x, ‖gs x - (g x - mscBoundary E + m)‖ ≤ d₁ + d₂ + δ := by
    intro x
    have e : gs x - (g x - mscBoundary E + m) = (gs x - gz x) - (g x - gz x) - (m - mscBoundary E) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    linarith [h₁ x, h₂ x]
  have h := (abs_le.1 (QD.Lib.ExcessLipschitz.abs_rmsDeviation_sub_le Q m (add_nonneg (add_nonneg hd₁ hd₂) hδ0) hpt)).2
  rw [e] at h
  linarith

end QD.M9Earlier
