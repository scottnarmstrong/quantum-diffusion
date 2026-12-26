module

public import QD.Proofs.FContinuation.BMeshForm
public import QD.Lib.Walk

/-!
# Proposition 11.5, Step 2: the energy form at the mesh point

Source: ("the remaining factor in (6.28), with `r = h₀` by (5.30)"). The energy form
`ℰ_{τ',a} = (L + a)(L + a + τ')⁻¹` of the walk has the floor `½ min(1, r²L)` whenever `r²τ' ≤ 1` (`isEnergyFloor_energyForm`;
`τ' = 0` is allowed, as at `s' = 1`), and a matrix with zero sums has `‖Z‖_ℰ ≤ 2K‖Z‖` when `K` dominates the cube gap and, for
`a > 0`, `1/a` (`relNorm_energyForm_le`, from `relNorm_energy_le`).
-/

@[expose] public section

open scoped Matrix ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.FContinuation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The pointwise floor: `½ min(1, r²x) ≤ (x + a)/(x + a + τ)` for `x, a, τ ≥ 0`, `a + τ > 0`, `r²τ ≤ 1`. -/
lemma floor_pt {x a τ r : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hb : 0 < a + τ) (hr : r ^ 2 * τ ≤ 1) :
    1 / 2 * min 1 (r ^ 2 * x) ≤ (x + a) / (x + (a + τ)) := by
  have hm0 : 0 ≤ min 1 (r ^ 2 * x) := le_min zero_le_one (mul_nonneg (sq_nonneg r) hx)
  have hm1 : min 1 (r ^ 2 * x) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (r ^ 2 * x) ≤ r ^ 2 * x := min_le_right _ _
  have hmτ : min 1 (r ^ 2 * x) * τ ≤ x := by
    calc min 1 (r ^ 2 * x) * τ ≤ r ^ 2 * x * τ := mul_le_mul_of_nonneg_right hm2 hτ
      _ = (r ^ 2 * τ) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right hr hx
      _ = x := one_mul x
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hm1 (add_nonneg hx ha)]

/-- **The energy floor of `ℰ_{τ,a}`** with `c₁ = 1/2`, for `r²τ ≤ 1`. -/
lemma isEnergyFloor_energyForm {S : Matrix n n ℝ} (hS : S.IsSymm) (hL : (1 - cplx S).PosSemidef) {τ a r : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 < a + τ) (hr : r ^ 2 * τ ≤ 1) :
    IsEnergyFloor S (energyForm S τ a) r (1 / 2) := by
  rw [energyForm_eq_cfc hL hb]
  refine ⟨hS, ⟨_, rfl⟩, ?_⟩
  set L := 1 - cplx S with hLdef
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  rw [← Matrix.le_iff, Complex.coe_smul, ← cfc_smul (1 / 2 : ℝ) _ L (hcont _)]
  refine cfc_mono (fun x hx => ?_) (hcont _) (hcont _)
  rw [smul_eq_mul]
  exact floor_pt (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx) ha hτ hb hr

/-- **The relative norm of a matrix with zero sums**: `‖Z‖_{τ,a} ≤ 2K‖Z‖` for the walk, when `K` dominates the cube gap and,
for `a > 0`, `1/a`. -/
lemma relNorm_energyForm_le {c : Cond} {Λ : Finset (Fin 3 → ℤ)} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {τ a K : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (ha : 0 ≤ a) (hb : 0 < a + τ) (hK : 1 ≤ K)
    (haK : 0 < a → 1 ≤ K * a)
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re)
    {Z : Matrix Λ Λ ℂ} (hZ : HasZeroSums Z) :
    relNorm (energyForm (walkMatrix c Λ) τ a) Z ≤ ENNReal.ofReal (2 * K * ‖Z‖) := by
  obtain ⟨-, -, -, -, hS, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  refine relNorm_energy_le (S := walkMatrix c Λ) (fun x y => QD.Lib.Walk.walkMatrix_symm x y)
    (fun x => QD.Lib.Walk.walkMatrix_row_sum x) hL hS hτ hτ1 ha hK hb ?_
  rcases ha.lt_or_eq with h | h
  · exact Or.inl (haK h)
  · exact Or.inr ⟨h.symm, hZ, hgap⟩

end QD.FContinuation
