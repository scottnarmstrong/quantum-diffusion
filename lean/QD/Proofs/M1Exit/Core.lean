module

public import QD.Defs.M1.Transforms
public import QD.Lib.Eigenbasis
public import QD.Lib.EnergyForm
public import QD.Lib.Walk
public import QD.Lib.RelNormForms
public import QD.Lib.DetBounds
public import QD.Lib.NvNorm

/-!
# Lemma 5.17: the identity (5.57) and the bounds of Steps 2 and 3

proof of Lemma 5.17. The norm `‖·‖_τ` is read through the lengths `‖f‖_ℰ`: a matrix with `‖Y‖_τ ≤ c` maps
`‖·‖_ℰ` to the Euclidean norm with constant `c` on both sides, and `1 - S` is bounded by `‖·‖_ℰ`, so no square roots of
`Φ` are needed.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib QD.Lib.RelNormForms QD.Lib.DetBounds

namespace QD.M1Exit

variable {n : Type*} [Fintype n] [DecidableEq n] {L E Y : Matrix n n ℂ}

/-- **(5.57)** (Step 1), for a symmetric `S`, a defined transfer and an invertible `T`. -/
lemma centredC_eq (S : Matrix n n ℝ) (hS : (cplx S)ᵀ = cplx S) (τ : ℝ) (X T : Matrix n n ℂ)
    (hΨ : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) (hT : IsUnit T) :
    centredC S τ X T = comparisonC T (transfer S τ X) +
      (1 - comparisonC T (transfer S τ X) * T⁻¹) * (1 - cplx S) * (1 + (τ : ℂ) • (X * (1 - cplx S))) * (T⁻¹)ᵀ *
        comparisonC T (transfer S τ X) := by
  set Ψ := 1 + (τ : ℂ) • (X * (1 - cplx S)) with hΨdef
  set F := transfer S τ X with hFdef
  have hΨd := (Matrix.isUnit_iff_isUnit_det _).1 hΨ
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have h1F : 1 - F = Ψ⁻¹ * ((τ : ℂ) • X) := by
    rw [hFdef, transfer, ← hΨdef, sub_sub_cancel]
  have hΨF : Ψ * F = 1 - (τ : ℂ) • (X * cplx S) := by
    have h : Ψ * (1 - F) = (τ : ℂ) • X := by rw [h1F, Matrix.mul_nonsing_inv_cancel_left _ _ hΨd]
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h
    have h' : Ψ * F = Ψ - (τ : ℂ) • X := by
      rw [eq_sub_iff_add_eq, add_comm, ← h]
    rw [h', hΨdef, mul_sub, mul_one, smul_sub]
    abel
  have hΨ1 : (1 - F) * (1 - cplx S) * Ψ = Ψ - 1 := by
    have h : (τ : ℂ) • X * (1 - cplx S) = Ψ - 1 := by
      rw [hΨdef, add_sub_cancel_left, Matrix.smul_mul]
    rw [h1F, mul_assoc Ψ⁻¹, h, mul_sub, mul_one, sub_mul, Matrix.nonsing_inv_mul _ hΨd, one_mul]
  have hTt : (transformS S T)ᵀ = Tᵀ + (1 - Tᵀ) * (1 - cplx S) := by
    rw [transformS, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hS, Matrix.transpose_sub,
      Matrix.transpose_one]
    noncomm_ring
  have h4 : (T⁻¹)ᵀ * comparisonC T F = F * T := by
    rw [comparisonC, mul_assoc Tᵀ, ← mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hTd,
      Matrix.transpose_one, one_mul]
  have h5 : comparisonC T F * T⁻¹ = Tᵀ * F := by
    rw [comparisonC, Matrix.mul_nonsing_inv_cancel_right _ _ hTd]
  have key : (Tᵀ + (1 - Tᵀ) * (1 - cplx S)) * Ψ = Tᵀ + (1 - Tᵀ * F) * (1 - cplx S) * Ψ := by
    have h : Tᵀ * Ψ = Tᵀ + Tᵀ * ((1 - F) * (1 - cplx S) * Ψ) := by
      rw [hΨ1, mul_sub, mul_one, add_sub_cancel]
    rw [add_mul, h]
    noncomm_ring
  rw [mul_assoc _ (T⁻¹)ᵀ, h4, h5, centredC, hTt, ← hΨF, ← mul_assoc _ Ψ, key, comparisonC]
  noncomm_ring

omit [DecidableEq n] in
/-- `‖f‖² = re f^* f`. -/
lemma nv_sq (f : n → ℂ) : nv f ^ 2 = (star f ⬝ᵥ f).re := by
  rw [nv, @norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

/-- `‖Y v‖ ≤ c ‖v‖` when `‖Y‖ ≤ c`. -/
lemma nv_mulVec_le_of {c : ℝ} (h : ‖Y‖ ≤ c) (v : n → ℂ) : nv (Y *ᵥ v) ≤ c * nv v :=
  (Matrix.l2_opNorm_mulVec Y (WithLp.toLp 2 v)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The pairing of a product of three matrices. -/
lemma norm_dot_three_le (U V W : Matrix n n ℂ) (f w : n → ℂ) {a b c : ℝ} (ha : nv (Uᴴ *ᵥ f) ≤ a)
    (hb : ‖V‖ ≤ b) (hc : nv (W *ᵥ w) ≤ c) : ‖star f ⬝ᵥ ((U * V * W) *ᵥ w)‖ ≤ a * b * c := by
  have h : star f ⬝ᵥ ((U * V * W) *ᵥ w) = star (Uᴴ *ᵥ f) ⬝ᵥ (V *ᵥ (W *ᵥ w)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec]
  rw [h]
  refine (norm_dot_le_nv _ _).trans ?_
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have h2 : nv (V *ᵥ (W *ᵥ w)) ≤ b * c := (nv_mulVec_le_of hb _).trans (mul_le_mul_of_nonneg_left hc hb0)
  rw [mul_assoc]
  exact mul_le_mul ha h2 (norm_nonneg _) ha0

/-- Comparison of two functions of a matrix through their values on its spectrum. -/
lemma nv_cfc_mulVec_le (g₁ g₂ : ℝ → ℝ) (h : ∀ x ∈ spectrum ℝ L, |g₁ x| ≤ |g₂ x|)
    (v : n → ℂ) : nv (cfc g₁ L *ᵥ v) ≤ nv (cfc g₂ L *ᵥ v) := by
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have hsq : ∀ g : ℝ → ℝ, nv (cfc g L *ᵥ v) ^ 2 = (star v ⬝ᵥ (cfc (fun x => g x * g x) L *ᵥ v)).re := by
    intro g
    have hh : (cfc g L)ᴴ = cfc g L := (IsSelfAdjoint.cfc (f := g) (a := L) : IsSelfAdjoint (cfc g L))
    rw [nv_sq, cfc_mul g g L (hc _) (hc _), ← Matrix.mulVec_mulVec, Matrix.star_mulVec, hh,
      ← Matrix.dotProduct_mulVec]
  have hle : cfc (fun x => g₁ x * g₁ x) L ≤ cfc (fun x => g₂ x * g₂ x) L :=
    cfc_mono (fun x hx => by
      have h1 := sq_le_sq.2 (h x hx)
      rwa [sq, sq] at h1) (hc _) (hc _)
  have h2 := (Matrix.le_iff.1 hle).re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h2
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  change nv (cfc g₁ L *ᵥ v) ^ 2 ≤ nv (cfc g₂ L *ᵥ v) ^ 2
  rw [hsq, hsq]
  exact h2

/-- The spectrum of `0 ⪯ L ⪯ 1` lies in `[0, 1]`. -/
lemma mem_spectrum_Icc (hL : L.PosSemidef) (hL1 : (1 - L).PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ L) :
    0 ≤ x ∧ x ≤ 1 := by
  refine ⟨spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx, ?_⟩
  have h : L ≤ algebraMap ℝ (Matrix n n ℂ) 1 := by
    rw [map_one, Matrix.le_iff]
    exact hL1
  exact (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) (a := L) hL.isHermitian).1 h x hx

/-- The two facts on `‖·‖_ℰ` for `ℰ = (L + a)(L + a + τ)⁻¹`: it is below the Euclidean norm, and it controls `L`. -/
lemma formLen_energy (hL : L.PosSemidef) (hL1 : (1 - L).PosSemidef) {a τ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (f : n → ℂ) :
    formLen ((L + (a : ℂ) • 1) * (L + ((a + τ : ℝ) : ℂ) • 1)⁻¹) f ≤ nv f ∧
      nv (L *ᵥ f) ≤ 2 * formLen ((L + (a : ℂ) • 1) * (L + ((a + τ : ℝ) : ℂ) • 1)⁻¹) f := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  set e : ℝ → ℝ := fun x => (x + a) / (x + (a + τ)) with he
  set R := cfc (fun x => √(e x)) L with hR
  have he01 : ∀ x ∈ spectrum ℝ L, 0 ≤ e x ∧ e x ≤ 1 := by
    intro x hx
    obtain ⟨hx0, -⟩ := mem_spectrum_Icc hL hL1 hx
    have hd : 0 < x + (a + τ) := by linarith
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hlen : formLen ((L + (a : ℂ) • 1) * (L + ((a + τ : ℝ) : ℂ) • 1)⁻¹) f = nv (R *ᵥ f) := by
    have hRh : Rᴴ = R := (IsSelfAdjoint.cfc (f := fun x => √(e x)) (a := L) : IsSelfAdjoint R)
    have hRR : (L + (a : ℂ) • 1) * (L + ((a + τ : ℝ) : ℂ) • 1)⁻¹ = R * R := by
      rw [(QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a (add_pos_of_nonneg_of_pos ha hτ)).2, hR,
        ← cfc_mul _ _ L (hc _) (hc _)]
      exact cfc_congr fun x hx => (Real.mul_self_sqrt (he01 x hx).1).symm
    have h : (star f ⬝ᵥ ((R * R) *ᵥ f)).re = nv (R *ᵥ f) ^ 2 := by
      rw [nv_sq, Matrix.star_mulVec, hRh, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [formLen, hRR, h]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hlen]
  constructor
  · have h := nv_cfc_mulVec_le (L := L) (fun x => √(e x)) (fun _ => 1) (fun x hx => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_one]
      exact Real.sqrt_le_one.2 (he01 x hx).2) f
    rwa [cfc_const_one ℝ L hsa, Matrix.one_mulVec] at h
  · have h := nv_cfc_mulVec_le (L := L) (fun x => x) (fun x => 2 * √(e x)) (fun x hx => by
      obtain ⟨hx0, hx1⟩ := mem_spectrum_Icc hL hL1 hx
      have hd : 0 < x + (a + τ) := by linarith
      rw [abs_of_nonneg hx0, abs_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
      have h4 : (x / 2) ^ 2 ≤ e x := by
        rw [he, le_div_iff₀ hd]
        have h1 : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
        have h2 : x * x * (x + (a + τ)) ≤ x * 3 := mul_le_mul h1 (by linarith) hd.le hx0
        nlinarith
      have h5 := Real.le_sqrt_of_sq_le h4
      linarith) f
    rw [cfc_id' ℝ L hsa, cfc_const_mul 2 (fun x => √(e x)) L (hc _), ← hR, Matrix.smul_mulVec] at h
    refine h.trans_eq ?_
    rw [nv, WithLp.toLp_smul, norm_smul, Real.norm_ofNat]
    rfl

/-- At the reference `‖(1 - ℱ)(1 - S)‖ < 1`: here `‖τ (L + τ + β)⁻¹ L‖ ≤ 2/3` for `|β| ≤ τ/4`. -/
lemma norm_ref_le (hL : L.PosSemidef) (hL1 : (1 - L).PosSemidef) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {β : ℂ}
    (hβ : ‖β‖ ≤ τ / 4) (hM : IsUnit (L + ((τ : ℂ) + β) • 1)) :
    ‖(1 - (L + β • 1) * (L + ((τ : ℂ) + β) • 1)⁻¹) * L‖ ≤ 2 / 3 := by
  set M := L + ((τ : ℂ) + β) • (1 : Matrix n n ℂ) with hMdef
  have hMd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  have h1 : 1 - (L + β • 1) * M⁻¹ = (τ : ℂ) • M⁻¹ := by
    have h : L + β • (1 : Matrix n n ℂ) = M - (τ : ℂ) • 1 := by
      rw [hMdef, add_smul]
      abel
    rw [h, sub_mul, Matrix.mul_nonsing_inv _ hMd, Matrix.smul_mul, one_mul, sub_sub_cancel]
  have hcomm : M⁻¹ * L = L * M⁻¹ := by
    have h : M * L = L * M := by
      rw [hMdef, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    calc M⁻¹ * L = M⁻¹ * (L * M) * M⁻¹ := by rw [← mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hMd]
      _ = L * M⁻¹ := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hMd]
  rw [h1, Matrix.smul_mul, hcomm]
  refine norm_le_of_nv (by norm_num) fun g => ?_
  set h := M⁻¹ *ᵥ g with hh
  have hg : M *ᵥ h = g := by rw [hh, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMd, Matrix.one_mulVec]
  have hτL : cfc (fun x : ℝ => x + τ) L = L + (τ : ℂ) • 1 := by
    rw [cfc_add_const τ (fun x : ℝ => x) L (hc _) hsa, cfc_id' ℝ L hsa, Algebra.algebraMap_eq_smul_one,
      Complex.coe_smul]
  have hsplit : (L + (τ : ℂ) • 1) *ᵥ h = g - β • h := by
    rw [← hg, hMdef, add_smul, ← add_assoc, Matrix.add_mulVec (L + (τ : ℂ) • 1), Matrix.smul_mulVec β,
      Matrix.one_mulVec, add_sub_cancel_right]
  have hsmul : ∀ (r : ℂ) (u : n → ℂ), nv (r • u) = ‖r‖ * nv u := fun r u => by
    rw [nv, WithLp.toLp_smul, norm_smul, nv]
  have hup : nv ((L + (τ : ℂ) • 1) *ᵥ h) ≤ nv g + τ / 4 * nv h := by
    rw [hsplit, nv, WithLp.toLp_sub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    change nv (β • h) ≤ _
    rw [hsmul]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
  have hlow : τ * nv h ≤ nv ((L + (τ : ℂ) • 1) *ᵥ h) := by
    have h2 := nv_cfc_mulVec_le (L := L) (fun _ => τ) (fun x => x + τ) (fun x hx => by
      have hx0 := (mem_spectrum_Icc hL hL1 hx).1
      rw [abs_of_pos hτ, abs_of_pos (by linarith)]
      linarith) h
    rw [hτL, cfc_const τ L hsa, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Complex.coe_smul, hsmul, Complex.norm_of_nonneg hτ.le] at h2
    exact h2
  have hLh : (1 + τ) * nv (L *ᵥ h) ≤ nv ((L + (τ : ℂ) • 1) *ᵥ h) := by
    have h2 := nv_cfc_mulVec_le (L := L) (fun x => (1 + τ) * x) (fun x => x + τ) (fun x hx => by
      obtain ⟨hx0, hx1⟩ := mem_spectrum_Icc hL hL1 hx
      rw [abs_of_nonneg (mul_nonneg (by linarith) hx0), abs_of_pos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hx1 hτ.le]) h
    rw [hτL, cfc_const_mul (1 + τ) (fun x : ℝ => x) L (hc _), cfc_id' ℝ L hsa, Matrix.smul_mulVec,
      ← Complex.coe_smul, hsmul, Complex.norm_of_nonneg (by linarith)] at h2
    exact h2
  have h0 : 0 ≤ nv (L *ᵥ h) := norm_nonneg _
  have hg0 : 0 ≤ nv g := norm_nonneg _
  have h3 : τ * nv h ≤ 4 / 3 * nv g := by linarith
  have h4 : (1 + τ) * nv (L *ᵥ h) ≤ 4 / 3 * nv g := by linarith
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hh, hsmul, Complex.norm_of_nonneg hτ.le]
  have h5 : (1 + τ) * (τ * nv (L *ᵥ h)) ≤ (1 + τ) * (2 / 3 * nv g) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hτ.le
    nlinarith [mul_le_mul_of_nonneg_right hτ1 hg0]
  exact le_of_mul_le_mul_left h5 (by linarith)

end QD.M1Exit
