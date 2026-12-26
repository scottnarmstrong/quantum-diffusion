module

public import QD.Statements.M4.M4RatesClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.PersistShared
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of the claim `M4RatesClaim`

§8.5 ((8.25)): `(log h)' = h²/2`, and `log h_d` is the maximum of two functions whose
increments are at least `3/4` of the increments of `log h`. The argument is deterministic calculus; the two probabilistic
inputs of the statement are not used.
-/

public section

open MeasureTheory

namespace QD.M4RatesClaim

open QD.Lib.PersistShared

lemma heightLength_pos {t η : ℝ} (h : 0 < 1 - t + η) : 0 < heightLength (1 - t) η :=
  Real.rpow_pos_of_pos h _

/-- `(log h)' = h²/2`, integrated, with the integrability of `h²`. -/
lemma log_height_sub {η t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hpos : 0 < 1 - t₂ + η) :
    IntervalIntegrable (fun t => heightLength (1 - t) η ^ 2) volume t₁ t₂ ∧
      Real.log (heightLength (1 - t₂) η) - Real.log (heightLength (1 - t₁) η) =
        ∫ t in t₁..t₂, heightLength (1 - t) η ^ 2 / 2 := by
  have hp : ∀ t ∈ Set.uIcc t₁ t₂, 0 < 1 - t + η := by
    intro t ht
    rw [Set.uIcc_of_le h12] at ht
    linarith [ht.2]
  have hcont : ContinuousOn (fun t : ℝ => (1 - t + η)⁻¹) (Set.uIcc t₁ t₂) :=
    ((continuousOn_const.sub continuousOn_id).add continuousOn_const).inv₀ fun t ht => (hp t ht).ne'
  have hint : IntervalIntegrable (fun t => heightLength (1 - t) η ^ 2) volume t₁ t₂ :=
    (hcont.congr fun t ht => heightLength_sq (hp t ht)).intervalIntegrable
  refine ⟨hint, ?_⟩
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt (fun u => -(1 / 2) * Real.log (1 - u + η))
      (heightLength (1 - t) η ^ 2 / 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + η) (-1) t := ((hasDerivAt_id t).const_sub 1).add_const η
    have h2 := (h1.log (hp t ht).ne').const_mul (-(1 / 2) : ℝ)
    refine h2.congr_deriv ?_
    rw [heightLength_sq (hp t ht)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.div_const 2),
    log_heightLength (hp t₁ Set.left_mem_uIcc), log_heightLength (hp t₂ Set.right_mem_uIcc)]

/-- The maximum in (7.15) decreases at most like `h^{-1/4}`: `log h_d` increases by at least `3/4` of the increase of `log h`. -/
lemma log_familyLength_sub {C a J h₁ h₂ hJ : ℝ} (hC : 0 < C) (hJ0 : 0 < J) (hhJ : 0 < hJ) (h1 : 0 < h₁)
    (h12 : h₁ ≤ h₂) :
    3 / 4 * (Real.log h₂ - Real.log h₁) ≤
      Real.log (M3.familyLength C a J h₂ hJ) - Real.log (M3.familyLength C a J h₁ hJ) := by
  have h2 : 0 < h₂ := h1.trans_le h12
  have key : ∀ h : ℝ, 0 < h → Real.log (M3.familyLength C a J h hJ) =
      max (Real.log h + Real.log C) (Real.log (J ^ a) + 1 / 4 * Real.log hJ + 3 / 4 * Real.log h) := by
    intro h hh
    have hq : 0 < J ^ a * (hJ / h) ^ (1 / 4 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hJ0 _) (Real.rpow_pos_of_pos (div_pos hhJ hh) _)
    have hm : Real.log (max C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) =
        max (Real.log C) (Real.log (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) := by
      rcases le_total C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.log_le_log hC hle)]
      · rw [max_eq_left hle, max_eq_left (Real.log_le_log hq hle)]
    unfold M3.familyLength
    rw [Real.log_mul hh.ne' (lt_max_of_lt_left hC).ne', hm, ← max_add_add_left,
      Real.log_mul (Real.rpow_pos_of_pos hJ0 _).ne' (Real.rpow_pos_of_pos (div_pos hhJ hh) _).ne',
      Real.log_rpow (div_pos hhJ hh), Real.log_div hhJ.ne' hh.ne']
    congr 1
    ring
  have hlog : Real.log h₁ ≤ Real.log h₂ := Real.log_le_log h1 h12
  rw [key h₁ h1, key h₂ h2, le_sub_iff_add_le', ← max_add_add_right, max_le_iff]
  constructor
  · rcases le_total (Real.log h₁ + Real.log C)
      (Real.log (J ^ a) + 1 / 4 * Real.log hJ + 3 / 4 * Real.log h₁) with hle | hle
    · refine le_max_of_le_left ?_
      linarith
    · refine le_max_of_le_left ?_
      linarith
  · refine le_max_of_le_right ?_
    linarith

theorem proof : QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.M4RatesClaim.Stmt := by
  intro _ _ cstar _ _ a b _ _ _ qpol qstar Cd fo ν₀ _ _ L hL n Λ _ c _ _ M _ E η _ hη0 _ s₀ sIn sFin s _ _ _ hF
    hη _ _ H₀ H' g₀ g _ _ _ _ cont J fc qmax further _ hcont hjump hf htf hJ hdf Fams γf t₁ t₂ h1 h12 h2
  have hpos : ∀ t, t ≤ sFin → 0 < 1 - t + η := by
    intro t ht
    rcases eq_or_lt_of_le hη0 with h | h
    · have := hη h.symm
      linarith
    · linarith
  have hfpos : ∀ t, t ≤ sFin → 0 < hf t := fun t ht => heightLength_pos (hpos t ht)
  have H := log_height_sub h12 (hpos t₂ h2)
  have h38 : IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ := H.1.const_mul _
  have i38 : ∫ t in t₁..t₂, 3 / 8 * hf t ^ 2 = 3 / 4 * (Real.log (hf t₂) - Real.log (hf t₁)) := by
    change _ = 3 / 4 * (Real.log (heightLength (1 - t₂) η) - Real.log (heightLength (1 - t₁) η))
    rw [H.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change 3 / 8 * heightLength (1 - t) η ^ 2 = 3 / 4 * (heightLength (1 - t) η ^ 2 / 2)
    ring
  have mono : hf t₁ ≤ hf t₂ := by
    refine Real.rpow_le_rpow_of_nonpos (hpos t₂ h2) ?_ (by norm_num)
    linarith
  -- the continuation: `L = J`, `s_J ≤ s_in` and `C_d ≥ 1`
  have hcontfacts : cont = true → 0 < J ∧ 0 < hJ ∧ 1 ≤ Cd ∧ ∀ F ∈ further, Cd ≤ F.2 := by
    intro hc
    obtain ⟨hLJ, _, _, _, _, _, hCd, hfur⟩ := hcont hc
    have hJ0 : 0 < J := by linarith
    refine ⟨hJ0, ?_, hCd, fun F hF' => (hfur F hF').2⟩
    refine heightLength_pos ?_
    have := Real.rpow_pos_of_pos hJ0 (-2 : ℝ)
    unfold timeOf
    linarith
  have fam : cont = true → ∀ C' e : ℝ, 1 ≤ C' →
      ∫ t in t₁..t₂, 3 / 8 * hf t ^ 2 ≤
        Real.log (M3.familyLength C' e J (hf t₂) hJ) - Real.log (M3.familyLength C' e J (hf t₁) hJ) := by
    intro hc C' e hC'
    obtain ⟨hJ0, hhJ, _, _⟩ := hcontfacts hc
    rw [i38]
    exact log_familyLength_sub (one_pos.trans_le hC') hJ0 hhJ (hfpos t₁ (h12.trans h2)) mono
  refine ⟨H.2, fun hc => ?_, fun hc F _ C' hC' => ⟨⟨h38, fam hc C' _ hC'⟩, ⟨h38, fam hc C' _ hC'⟩⟩,
    fun F hFam j => ?_⟩
  · have hsF := (hjump hc).2.1
    have e : htf = fun t => heightLength (1 - t) 0 := by
      funext t
      simp only [htf, hc, Bool.false_eq_true, ite_false]
    rw [e]
    exact (log_height_sub h12 (by linarith)).2
  · cases hc : cont
    · have hsF := (hjump hc).2.1
      have e : htf = fun t => heightLength (1 - t) 0 := by
        funext t
        simp only [htf, hc, Bool.false_eq_true, ite_false]
      have hF0 : F = none := by
        rcases hFam with h | ⟨h, _⟩
        · exact h
        · rw [hc] at h
          exact absurd h Bool.false_ne_true
      have eγ : ∀ t, γf F t j = M3.jumpDenominators L (htf t) qstar j := by
        intro t
        simp only [γf, hF0, hc, Bool.false_eq_true, ite_false]
      have tpos : ∀ t, t ≤ sFin → 0 < htf t := by
        intro t ht
        rw [e]
        exact heightLength_pos (by linarith)
      have hA : 0 < L ^ (2 / 10 ^ 8 * (j : ℝ) + 10 * ((j - qstar : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hB : 0 < (j.factorial : ℝ) ^ (if qstar < j then 2 else 0) :=
        pow_pos (Nat.cast_pos.2 j.factorial_pos) _
      have γpos : ∀ t, t ≤ sFin → 0 < γf F t j := by
        intro t ht
        rw [eγ]
        exact mul_pos (mul_pos (pow_pos (tpos t ht) _) hA) hB
      have lγ : ∀ t, t ≤ sFin → Real.log (γf F t j) = (j : ℝ) * Real.log (htf t) +
          (Real.log (L ^ (2 / 10 ^ 8 * (j : ℝ) + 10 * ((j - qstar : ℕ) : ℝ))) +
            Real.log ((j.factorial : ℝ) ^ (if qstar < j then 2 else 0))) := by
        intro t ht
        rw [eγ]
        unfold M3.jumpDenominators
        rw [Real.log_mul (mul_pos (pow_pos (tpos t ht) _) hA).ne' hB.ne',
          Real.log_mul (pow_pos (tpos t ht) _).ne' hA.ne', Real.log_pow, add_assoc]
      have G := log_height_sub (η := 0) h12 (by linarith : 0 < 1 - t₂ + 0)
      have G1 : IntervalIntegrable (fun t => htf t ^ 2) volume t₁ t₂ := by
        rw [e]
        exact G.1
      have G2 : Real.log (htf t₂) - Real.log (htf t₁) = ∫ t in t₁..t₂, htf t ^ 2 / 2 := by
        rw [e]
        exact G.2
      refine ⟨fun t _ ht => γpos t ht, G1.const_mul _, ?_⟩
      rw [lγ t₂ h2, lγ t₁ (h12.trans h2), add_sub_add_right_eq_sub, ← mul_sub, G2,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h12 (G1.const_mul _) ((G1.div_const 2).const_mul _) fun t _ => ?_
      have := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (sq_nonneg (htf t))
      linarith
    · have e : htf = hf := by
        funext t
        simp only [htf, hc, ite_true]
      obtain ⟨hJ0, hhJ, hCd, hfur⟩ := hcontfacts hc
      -- every family for the continuation has `γ_j = h_d^j` with a constant at least `1`
      have hfam : ∃ C' x : ℝ, 1 ≤ C' ∧ ∀ t, γf F t j = M3.familyLength C' x J (hf t) hJ ^ j := by
        rcases hFam with h | ⟨_, F', hF', h⟩
        · refine ⟨Cd, M3.baseLengthExp, hCd, fun t => ?_⟩
          simp only [γf, h, hc, ite_true, M3.familyDenominators, hdf]
        · refine ⟨F'.2, M3.furtherLengthExp, hCd.trans (hfur F' hF'), fun t => ?_⟩
          simp only [γf, h, M3.familyDenominators]
      obtain ⟨C', x, hC', eγ⟩ := hfam
      have dpos : ∀ t, t ≤ sFin → 0 < M3.familyLength C' x J (hf t) hJ := fun t ht =>
        mul_pos (hfpos t ht) (lt_max_of_lt_left (one_pos.trans_le hC'))
      refine ⟨fun t _ ht => (eγ t).symm ▸ pow_pos (dpos t ht) _, ?_⟩
      have e38 : (fun t => 3 / 8 * (j : ℝ) * htf t ^ 2) = fun t => (j : ℝ) * (3 / 8 * hf t ^ 2) := by
        funext t
        rw [e]
        ring
      rw [e38]
      refine ⟨h38.const_mul _, ?_⟩
      rw [intervalIntegral.integral_const_mul, eγ, eγ, Real.log_pow, Real.log_pow, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (fam hc C' x hC') (Nat.cast_nonneg _)

end QD.M4RatesClaim
