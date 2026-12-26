module

public import QD.Defs.M1.Transforms
public import QD.Lib.EnergyForm
public import QD.Lib.RelNorm
public import QD.Lib.RelNormForms
public import QD.Lib.Eigenbasis
public import QD.Lib.CellAverage
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Proposition 11.5, Step 4: the energy forms at two final times

For the walk `S` with `0 ⪯ S ⪯ 1`, the energy form `ℰ_{τ,a} = (L + a)(L + a + τ)⁻¹`,
`L = 1 - S`, at the earlier final time `τ' = τ₂ - δ` is at most `1 + δ/(a + τ')` times the one at `τ₂` (`energy_ratio`: the ratio
`1 + (s' - s₂)/(λ + |Δ| + 1 - s')` of the paper), so a relative norm moves from `τ'` to `τ₂` with that factor
(`relNorm_le_of_form_le`). A matrix `E` has `‖E‖_{τ,a} ≤ 2K‖E‖` if `K a ≥ 1`, or if `a = 0`, `E` has zero sums and the cube
gap `‖f‖² ≤ K ⟨f, L f⟩` holds off the constants (`relNorm_energy_le`); this bounds the rounding error (`relNorm_energy_move`).
-/

@[expose] public section

open scoped Matrix ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.FContinuation

open QD.Lib QD.Lib.RelNormForms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Comparison of two quadratic forms of the functional calculus of `L ⪰ 0`. -/
lemma re_form_cfc_le {L : Matrix n n ℂ} {g h : ℝ → ℝ} (hgh : ∀ x ∈ spectrum ℝ L, g x ≤ h x) (f : n → ℂ) :
    (star f ⬝ᵥ (cfc g L *ᵥ f)).re ≤ (star f ⬝ᵥ (cfc h L *ᵥ f)).re := by
  have hc : ∀ k : ℝ → ℝ, ContinuousOn k (spectrum ℝ L) := fun k =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn k
  have hle : cfc g L ≤ cfc h L := cfc_mono hgh (hc g) (hc h)
  have h1 := (Matrix.le_iff.1 hle).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h1
  exact h1

omit [DecidableEq n] in
/-- The quadratic form of a real multiple. -/
lemma re_form_smul (r : ℝ) (A : Matrix n n ℂ) (f : n → ℂ) :
    (star f ⬝ᵥ ((r • A) *ᵥ f)).re = r * (star f ⬝ᵥ (A *ᵥ f)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

/-- The energy form as a functional calculus of `L = 1 - S`. -/
lemma energyForm_eq_cfc {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ a : ℝ} (hb : 0 < a + τ) :
    energyForm S τ a = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) :=
  (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hb).2

/-- The pointwise energy ratio. -/
lemma energy_ratio_pt {x a τ' δ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hq : 0 < a + τ') :
    (x + a) / (x + (a + τ')) ≤ (1 + δ / (a + τ')) * ((x + a) / (x + (a + (τ' + δ)))) := by
  have h1 : 0 < x + (a + τ') := by linarith
  have h2 : 0 < x + (a + (τ' + δ)) := by linarith
  rw [div_le_iff₀ h1, one_add_div hq.ne', div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq h2)]
  have hxa : 0 ≤ x + a := by linarith
  nlinarith [mul_nonneg (mul_nonneg hxa hδ) hx]

/-- **The energy ratio** (proof of Proposition 11.5): `ℰ_{τ',a} ⪯ (1 + δ/(a + τ')) ℰ_{τ'+δ,a}`. -/
lemma energy_ratio {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ' δ a : ℝ} (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hq : 0 < a + τ') (f : n → ℂ) :
    (star f ⬝ᵥ (energyForm S τ' a *ᵥ f)).re ≤
      (1 + δ / (a + τ')) * (star f ⬝ᵥ (energyForm S (τ' + δ) a *ᵥ f)).re := by
  have hq2 : 0 < a + (τ' + δ) := by linarith
  have hc : ContinuousOn (fun x : ℝ => (x + a) / (x + (a + (τ' + δ)))) (spectrum ℝ (1 - cplx S)) :=
    (Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn _
  rw [energyForm_eq_cfc hL hq, energyForm_eq_cfc hL hq2, ← re_form_smul,
    ← cfc_const_mul _ _ _ hc]
  refine re_form_cfc_le (fun x hx => ?_) f
  exact energy_ratio_pt (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx) ha hδ hq

/-- The pointwise bound `x ≤ 2 (x + a)/(x + a + τ)` for `0 ≤ x ≤ 1`, `τ ≤ 1`. -/
lemma walk_le_energy_pt {x a τ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    x ≤ 2 * ((x + a) / (x + (a + τ))) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 2 - x)]

/-- `⟨f, (1 - S) f⟩ ≤ 2 ⟨f, ℰ_{τ,a} f⟩` for `0 ⪯ S ⪯ 1` and `0 ≤ τ ≤ 1`. -/
lemma walk_le_energy {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) (hS : (cplx S).PosSemidef) {τ a : ℝ}
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hb : 0 < a + τ) (f : n → ℂ) :
    (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re ≤ 2 * (star f ⬝ᵥ (energyForm S τ a *ᵥ f)).re := by
  have hsa : IsSelfAdjoint (1 - cplx S) := hL.isHermitian
  have hc : ContinuousOn (fun x : ℝ => (x + a) / (x + (a + τ))) (spectrum ℝ (1 - cplx S)) :=
    (Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn _
  have hle1 : ∀ x ∈ spectrum ℝ (1 - cplx S), x ≤ 1 := by
    refine (le_algebraMap_iff_spectrum_le hsa).1 ?_
    rw [map_one, Matrix.le_iff, sub_sub_cancel]
    exact hS
  rw [energyForm_eq_cfc hL hb, ← re_form_smul, ← cfc_const_mul _ _ _ hc]
  conv_lhs => rw [← cfc_id' ℝ (1 - cplx S) hsa]
  refine re_form_cfc_le (fun x hx => ?_) f
  exact walk_le_energy_pt (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx) (hle1 x hx) ha hτ hτ1

omit [DecidableEq n] in
/-- A relative norm moves to a form that dominates up to the factor `c`. -/
lemma relNorm_le_of_form_le {Φ Φ' D : Matrix n n ℂ} {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hΦ : ∀ f : n → ℂ, (star f ⬝ᵥ (Φ' *ᵥ f)).re ≤ c * (star f ⬝ᵥ (Φ *ᵥ f)).re)
    (hD : relNorm Φ' D ≤ ENNReal.ofReal e) : relNorm Φ D ≤ ENNReal.ofReal (c * e) := by
  have hl : ∀ f : n → ℂ, formLen Φ' f ≤ √c * formLen Φ f := fun f => by
    rw [formLen, formLen, ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt (hΦ f)
  refine relNorm_le_of_norm_form_le (mul_nonneg hc he) fun f w => ?_
  refine (norm_form_le_of_relNorm_le he hD f w).trans ?_
  have h1 := mul_le_mul (hl f) (hl w) (formLen_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _))
  have h2 : √c * formLen Φ f * (√c * formLen Φ w) = c * (formLen Φ f * formLen Φ w) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]
  calc e * formLen Φ' f * formLen Φ' w = e * (formLen Φ' f * formLen Φ' w) := by ring
    _ ≤ e * (c * (formLen Φ f * formLen Φ w)) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) he
    _ = c * e * formLen Φ f * formLen Φ w := by ring

omit [DecidableEq n] in
/-- The squared Euclidean norm as a sum. -/
lemma nv_sq (f : n → ℂ) : nv f ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  rw [nv, EuclideanSpace.norm_sq_eq]

/-- The pairing bound through representatives `f₀`, `w₀` of the two vectors. -/
lemma relNorm_le_of_reps {Φ E : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hf : ∀ f : n → ℂ, ∃ f₀ : n → ℂ, nv f₀ ^ 2 ≤ k * (star f ⬝ᵥ (Φ *ᵥ f)).re ∧
      ∀ w, star f ⬝ᵥ (E *ᵥ w) = star f₀ ⬝ᵥ (E *ᵥ w))
    (hw : ∀ w : n → ℂ, ∃ w₀ : n → ℂ, nv w₀ ^ 2 ≤ k * (star w ⬝ᵥ (Φ *ᵥ w)).re ∧
      ∀ f, star f ⬝ᵥ (E *ᵥ w) = star f ⬝ᵥ (E *ᵥ w₀)) :
    relNorm Φ E ≤ ENNReal.ofReal (k * ‖E‖) := by
  refine relNorm_le_of_norm_form_le (mul_nonneg hk (norm_nonneg _)) fun f w => ?_
  obtain ⟨f₀, hf₀, ef⟩ := hf f
  obtain ⟨w₀, hw₀, ew⟩ := hw w
  have hl : ∀ (g : n → ℂ) (g₀ : n → ℂ), nv g₀ ^ 2 ≤ k * (star g ⬝ᵥ (Φ *ᵥ g)).re → nv g₀ ≤ √k * formLen Φ g := by
    intro g g₀ hg
    have h0 : 0 ≤ nv g₀ := norm_nonneg _
    rw [formLen, ← Real.sqrt_mul hk, ← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hg
  rw [ef w, ew f₀]
  refine (dot_le E f₀ w₀).trans ?_
  have h1 := mul_le_mul (hl f f₀ hf₀) (hl w w₀ hw₀) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (formLen_nonneg _ _))
  calc ‖E‖ * nv f₀ * nv w₀ = ‖E‖ * (nv f₀ * nv w₀) := by ring
    _ ≤ ‖E‖ * (√k * formLen Φ f * (√k * formLen Φ w)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = k * ‖E‖ * formLen Φ f * formLen Φ w := by
        rw [show √k * formLen Φ f * (√k * formLen Φ w) = (√k * √k) * (formLen Φ f * formLen Φ w) by ring,
          Real.mul_self_sqrt hk]
        ring

/-- The constant `𝟙`. -/
abbrev ones : n → ℂ := fun _ => 1

/-- The part of `f` orthogonal to the constants. -/
noncomputable def centre (f : n → ℂ) : n → ℂ := f - ((∑ x, f x) / (Fintype.card n : ℂ)) • ones

omit [DecidableEq n] in
lemma sum_centre (f : n → ℂ) : ∑ x, centre f x = 0 := by
  simp only [centre, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 h
    simp
  · rw [mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
    ring

/-- Removing the constant mode leaves the Dirichlet form unchanged when `S` is symmetric and stochastic. -/
lemma form_centre {S : Matrix n n ℝ} (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (f : n → ℂ) :
    star (centre f) ⬝ᵥ ((1 - cplx S) *ᵥ centre f) = star f ⬝ᵥ ((1 - cplx S) *ᵥ f) := by
  have hc : ∀ y, ∑ x, S x y = 1 := fun y => by
    simp_rw [hsymm _ y]
    exact hrow y
  have h1 : (1 - cplx S) *ᵥ ones = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext x
    simp [Matrix.mulVec, dotProduct, cplx, ← Complex.ofReal_sum, hrow x]
  have h2 : ones ᵥ* (1 - cplx S) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    ext y
    simp [Matrix.vecMul, dotProduct, cplx, ← Complex.ofReal_sum, hc y]
  set c := (∑ x, f x) / (Fintype.card n : ℂ)
  have hs : star (c • ones) = (star c) • (ones : n → ℂ) := by
    ext x
    simp
  rw [centre, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, sub_zero, star_sub, hs, sub_dotProduct,
    smul_dotProduct, Matrix.dotProduct_mulVec (ones : n → ℂ), h2, zero_dotProduct, smul_zero, sub_zero]

omit [DecidableEq n] in
lemma centre_centre (f : n → ℂ) : centre (centre f) = centre f := by
  change centre f - ((∑ x, centre f x) / (Fintype.card n : ℂ)) • ones = centre f
  rw [sum_centre, zero_div, zero_smul, sub_zero]

omit [DecidableEq n] in
/-- A matrix with zero sums only sees the centred vectors. -/
lemma pairing_centre {E : Matrix n n ℂ} (hE : HasZeroSums E) (f w : n → ℂ) :
    star f ⬝ᵥ (E *ᵥ w) = star (centre f) ⬝ᵥ (E *ᵥ centre w) := by
  have hs : ∀ c : ℂ, star (c • (ones : n → ℂ)) = (star c) • (ones : n → ℂ) := fun c => by
    ext x
    simp
  rw [centre, centre, Matrix.mulVec_sub, Matrix.mulVec_smul, hE.1, smul_zero, sub_zero, star_sub, hs, sub_dotProduct,
    smul_dotProduct]
  have h0 : (ones : n → ℂ) ⬝ᵥ (E *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, hE.2, zero_dotProduct]
  rw [h0, smul_zero, sub_zero]

/-- **The relative norm by the operator norm**: `‖E‖_{τ,a} ≤ 2K‖E‖`, either for `K a ≥ 1`, or for `a = 0`, `E` with zero
sums and the gap `‖f‖² ≤ K ⟨f, (1 - S) f⟩` off the constants (proof of Proposition 11.5, "excluding the constant mode at
`Δ = 0`"). -/
lemma relNorm_energy_le {S : Matrix n n ℝ} (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1)
    (hL : (1 - cplx S).PosSemidef) (hS : (cplx S).PosSemidef) {τ a K : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (ha : 0 ≤ a)
    (hK : 1 ≤ K) (hb : 0 < a + τ) {E : Matrix n n ℂ}
    (hcase : 1 ≤ K * a ∨ (a = 0 ∧ HasZeroSums E ∧
      ∀ f : n → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re)) :
    relNorm (energyForm S τ a) E ≤ ENNReal.ofReal (2 * K * ‖E‖) := by
  have hK0 : 0 ≤ 2 * K := by linarith
  rcases hcase with h1 | ⟨-, hE, hgap⟩
  · have ha0 : 0 < a := by
      by_contra h
      have : a = 0 := le_antisymm (not_lt.1 h) ha
      rw [this, mul_zero] at h1
      linarith
    have key : ∀ f : n → ℂ, nv f ^ 2 ≤ 2 * K * (star f ⬝ᵥ (energyForm S τ a *ᵥ f)).re := by
      intro f
      have hlow := energyForm_lower hL ha0 hτ f
      rw [nv_sq]
      have hr : 1 ≤ 2 * K * (a / (a + τ)) := by
        rw [mul_div_assoc', le_div_iff₀ hb]
        nlinarith
      have hs : 0 ≤ ∑ x, ‖f x‖ ^ 2 := by positivity
      calc ∑ x, ‖f x‖ ^ 2 ≤ 2 * K * (a / (a + τ)) * ∑ x, ‖f x‖ ^ 2 := le_mul_of_one_le_left hs hr
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hK0
    exact relNorm_le_of_reps hK0 (fun f => ⟨f, key f, fun _ => rfl⟩) (fun w => ⟨w, key w, fun _ => rfl⟩)
  · have key : ∀ f : n → ℂ, nv (centre f) ^ 2 ≤ 2 * K * (star f ⬝ᵥ (energyForm S τ a *ᵥ f)).re := by
      intro f
      rw [nv_sq]
      refine (hgap _ (sum_centre f)).trans ?_
      rw [form_centre hsymm hrow, mul_comm 2 K, mul_assoc]
      exact mul_le_mul_of_nonneg_left (walk_le_energy hL hS ha hτ hτ1 hb f) (by linarith)
    refine relNorm_le_of_reps hK0 (fun f => ⟨centre f, key f, fun w => ?_⟩)
      (fun w => ⟨centre w, key w, fun f => ?_⟩)
    · rw [pairing_centre hE f w, pairing_centre hE (centre f) w, centre_centre]
    · rw [pairing_centre hE f w, pairing_centre hE f (centre w), centre_centre]

/-- **The relative estimate at the earlier final time** (proof of Proposition 11.5): from
`‖D'‖_{τ',a} ≤ e'`,
`‖D₂‖_{τ'+δ,a} ≤ (1 + δ/(a + τ')) e' + 2K ‖D₂ - D'‖`. -/
lemma relNorm_energy_move {S : Matrix n n ℝ} (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1)
    (hL : (1 - cplx S).PosSemidef) (hS : (cplx S).PosSemidef) {τ' δ a K e' : ℝ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ)
    (hτ1 : τ' + δ ≤ 1) (ha : 0 ≤ a) (hK : 1 ≤ K) (hq : 0 < a + τ') (he' : 0 ≤ e') {D₂ D' : Matrix n n ℂ}
    (hD' : relNorm (energyForm S τ' a) D' ≤ ENNReal.ofReal e')
    (hcase : 1 ≤ K * a ∨ (a = 0 ∧ HasZeroSums (D₂ - D') ∧
      ∀ f : n → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re)) :
    relNorm (energyForm S (τ' + δ) a) D₂ ≤
      ENNReal.ofReal ((1 + δ / (a + τ')) * e' + 2 * K * ‖D₂ - D'‖) := by
  have hc : 0 ≤ 1 + δ / (a + τ') := by positivity
  have h1 := relNorm_le_of_form_le hc he' (energy_ratio hL ha hδ hq) hD'
  have h2 := relNorm_energy_le hsymm hrow hL hS (by linarith) hτ1 ha hK (by linarith) hcase
  calc relNorm (energyForm S (τ' + δ) a) D₂ = relNorm (energyForm S (τ' + δ) a) (D' + (D₂ - D')) := by
        rw [add_sub_cancel]
    _ ≤ relNorm (energyForm S (τ' + δ) a) D' + relNorm (energyForm S (τ' + δ) a) (D₂ - D') :=
        QD.Lib.RelNorm.relNorm_add_le _ _ _
    _ ≤ ENNReal.ofReal ((1 + δ / (a + τ')) * e') + ENNReal.ofReal (2 * K * ‖D₂ - D'‖) := add_le_add h1 h2
    _ = _ := (ENNReal.ofReal_add (mul_nonneg hc he') (by positivity)).symm

end QD.FContinuation
