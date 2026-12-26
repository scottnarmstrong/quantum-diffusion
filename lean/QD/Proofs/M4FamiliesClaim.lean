module

public import QD.Statements.M4.M4FamiliesClaim

/-!
# Proof of the claim `M4FamiliesClaim`

§8.1. For the continuation every family has denominators `h_d^j` with `h_d ≥ h`, since its constant is at
least one. With jumps `h̃ = τ^{-1/2} ≥ (τ + η)^{-1/2} = h`, and up to the order of the family the denominators of (7.16) are the
powers of `h̃ L^{2·10⁻⁸}`.
-/

public section

namespace QD.M4FamiliesClaim

/-- A family for the continuation with constant at least one has first denominator at least `h`. -/
lemma le_familyDenominators_one {C a J h hJ : ℝ} (hC : 1 ≤ C) (hh : 0 ≤ h) :
    h ≤ M3.familyDenominators (M3.familyLength C a J h hJ) 1 := by
  change h ≤ (h * max C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))) ^ 1
  rw [pow_one]
  exact le_mul_of_one_le_right hh (hC.trans (le_max_left _ _))

/-- The denominators of a family for the continuation are the powers of the first one. -/
lemma familyDenominators_eq_pow (hd : ℝ) (j : ℕ) : M3.familyDenominators hd j = M3.familyDenominators hd 1 ^ j := by
  change hd ^ j = (hd ^ 1) ^ j
  rw [pow_one]

theorem proof : QD.M4FamiliesClaim.Stmt := by
  intro cstar _ _ a b _ _ _ qpol qstar Cd fo ν₀ _ _ L hL n Λ _ c _ _ M _ E η _ hη _ s₀ sIn sFin s _ _ _ hsFin1 _ _ hs
    H₀ H' g₀ g _ _ _ _ cont J fc qmax further _ hcont hjump hf htf h ht hJ hdf Fams γf ordOf F hF
  have hh : ht = if cont then h else heightLength (1 - s) 0 := rfl
  cases cont with
  | true =>
    obtain ⟨_, _, _, _, _, _, hCd, hfur⟩ := hcont rfl
    have hτ : 0 ≤ 1 - s := by linarith
    have h0 : 0 ≤ h := Real.rpow_nonneg (add_nonneg hτ hη) _
    change ht = h at hh
    rw [hh]
    rcases hF with rfl | ⟨_, F', hF', rfl⟩
    · exact ⟨le_familyDenominators_one hCd h0, le_rfl, fun j _ => familyDenominators_eq_pow _ j⟩
    · exact ⟨le_familyDenominators_one (hCd.trans (hfur F' hF').2) h0, le_rfl, fun j _ => familyDenominators_eq_pow _ j⟩
  | false =>
    obtain ⟨_, hsFin, _, _, hq, _⟩ := hjump rfl
    have hτ : 0 < 1 - s := by linarith
    rcases hF with rfl | ⟨hc, _⟩
    swap
    · exact absurd hc Bool.false_ne_true
    change ht = heightLength (1 - s) 0 at hh
    have ht0 : 0 ≤ ht := hh ▸ Real.rpow_nonneg (by linarith) _
    have hγ : ∀ j ≤ qstar, γf none s j = (ht * L ^ (2 / 10 ^ 8 : ℝ)) ^ j := by
      intro j hj
      change M3.jumpDenominators L ht qstar j = _
      rw [M3.jumpDenominators, Nat.sub_eq_zero_of_le hj, ite_eq_right (not_lt.2 hj), Nat.cast_zero, mul_zero, add_zero,
        pow_zero, mul_one, Real.rpow_mul_natCast (by linarith), mul_pow]
    have h1 : γf none s 1 = ht * L ^ (2 / 10 ^ 8 : ℝ) := by rw [hγ 1 hq, pow_one]
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [h1]
      exact le_mul_of_one_le_right ht0 (Real.one_le_rpow (by linarith) (by positivity))
    · rw [hh]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    · rw [h1, hγ j hj]

end QD.M4FamiliesClaim
