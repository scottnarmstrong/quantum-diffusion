module

public import QD.Statements.M1.M1FloorClaim
public import QD.Statements.M1.WalkScalarClaim
public import QD.Lib.EnergyForm
public import QD.Lib.HeightLength

/-!
# Text claim `M1FloorClaim`: the energy floors and the comparison of the energies at two times

§5.5. The energy form is the functional calculus of `L = 1 - S ⪰ 0` at
`u ↦ (u + a) / (u + a + τ)`, so every bound is a bound for this function on `u ≥ 0`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.M1FloorClaim

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real function nonnegative on `[0, ∞)` gives a positive semidefinite matrix at `L ⪰ 0`. -/
private lemma posSemidef_cfc {L : Matrix n n ℂ} (hL : L.PosSemidef) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (cfc f L).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg fun x hx => hf x (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx)

/-- The walk of a box under (C3) has `1 - S ⪰ 0`, read off `WalkScalarClaim`. -/
private lemma posSemidef_one_sub_walk (hw : QD.WalkScalarClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) : (1 - cplx (walkMatrix c Λ)).PosSemidef := by
  obtain ⟨_, _, _, _, _, h⟩ := hw 0 0 (by norm_num) le_rfl (by norm_num)
  have h0 := h 0 0 0 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ le_rfl zero_le_one true true 0 le_rfl zero_le_one
  exact (h0.2.1 cstar hc0 hc1 Λ hΛ c hc hdeg).2.1

/-- **Text claim `M1FloorClaim`**: `ℰ_τ ⪰ ½ min{1, h₀²(1 - S)}`, `ℰ_τ ⪰ η h²`, and `ℰ_τ ⪯ ℰ_τ' ⪯ 4ℰ_τ`.
-/
theorem proof : QD.WalkScalarClaim.Stmt → QD.M1FloorClaim.Stmt := by
  intro hw cstar hc0 hc1 Λ hΛ c hc hdeg τ η a hτ hη hηa hτη
  dsimp only
  set S := walkMatrix c Λ with hS
  have hL : (1 - cplx S).PosSemidef := posSemidef_one_sub_walk hw hc0 hc1 hΛ hc hdeg
  have hsymm : S.IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  have ha : 0 ≤ a := hη.trans hηa
  have hb : 0 < a + τ := by linarith
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (1 - cplx S)) := fun g =>
    (Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn g
  have hsa : IsSelfAdjoint (1 - cplx S) := hL.isHermitian
  obtain ⟨hunit, hE⟩ := QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hb
  have hEτ : energyForm S τ a = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) := hE
  have hh : heightLength τ η ^ 2 = (τ + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq hτη
  refine ⟨hunit, fun h₀ hh₀ hle => ?_, ?_, fun τ' hτ' hττ' hτ'η hh' => ?_⟩
  · rw [hEτ]
    rcases hτ.lt_or_eq with hτpos | hτ0
    · refine QD.Lib.EnergyForm.isEnergyFloor_cfc hsymm hL hτpos ha hh₀ (hle.trans ?_)
      exact Real.rpow_le_rpow_of_nonpos hτpos (by linarith) (by norm_num)
    · subst hτ0
      have hapos : 0 < a := by linarith
      refine ⟨hsymm, ⟨_, rfl⟩, ?_⟩
      rw [← Matrix.le_iff, Complex.coe_smul, ← cfc_smul (1 / 2 : ℝ) _ (1 - cplx S) (hcont _)]
      refine cfc_mono (fun x hx => ?_) (hcont _) (hcont _)
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
      rw [add_zero, div_self (by linarith : x + a ≠ 0), smul_eq_mul]
      have := min_le_left (1 : ℝ) (h₀ ^ 2 * x)
      linarith
  · have hone : ((η * heightLength τ η ^ 2 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) =
        cfc (fun _ : ℝ => η * heightLength τ η ^ 2) (1 - cplx S) := by
      rw [cfc_const _ (1 - cplx S) hsa, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [hEτ, hone, ← cfc_sub _ _ (1 - cplx S) (hcont _) (hcont _)]
    refine posSemidef_cfc hL _ fun x hx => ?_
    have hd : 0 < x + (a + τ) := by linarith
    rw [hh, sub_nonneg, ← div_eq_mul_inv, div_le_div_iff₀ hτη hd]
    nlinarith [mul_le_mul_of_nonneg_right (show η ≤ x + a by linarith) hτ]
  · have hb' : 0 < a + τ' := by linarith
    have hEτ' : energyForm S τ' a = cfc (fun x : ℝ => (x + a) / (x + (a + τ'))) (1 - cplx S) :=
      (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hb').2
    have h4 : τ + η ≤ 4 * (τ' + η) := by
      have h0 : 0 ≤ heightLength τ' η := Real.rpow_nonneg hτ'η.le _
      have hsq := pow_le_pow_left₀ h0 hh' 2
      rw [mul_pow, QD.Lib.HeightLength.heightLength_sq hτ'η, hh, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ hτ'η hτη] at hsq
      linarith
    rw [hEτ, hEτ']
    constructor
    · rw [← cfc_sub _ _ (1 - cplx S) (hcont _) (hcont _)]
      refine posSemidef_cfc hL _ fun x hx => ?_
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · have hfour : (4 : ℂ) • cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) =
          cfc (fun x : ℝ => (4 : ℝ) • ((x + a) / (x + (a + τ)))) (1 - cplx S) := by
        rw [cfc_smul (4 : ℝ) _ (1 - cplx S) (hcont _), ← Complex.coe_smul, Complex.ofReal_ofNat]
      rw [hfour, ← cfc_sub _ _ (1 - cplx S) (hcont _) (hcont _)]
      refine posSemidef_cfc hL _ fun x hx => ?_
      have hd : 0 < x + (a + τ) := by linarith
      have hd' : 0 < x + (a + τ') := by linarith
      rw [sub_nonneg, smul_eq_mul, ← mul_div_assoc, div_le_div_iff₀ hd' hd]
      have hden : x + (a + τ) ≤ 4 * (x + (a + τ')) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ x + a by linarith)]

end QD.M1FloorClaim
