module

public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Variational
public import QD.Lib.EnergyForm
import QD.Lib.DirichletForms
public import QD.Proofs.M1Recover.Forms

/-!
# Proof of lemma 5.13

 .
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal ComplexConjugate

open QD.Lib.RelNormForms QD.Lib.DirichletForms

namespace QD.M1Recover

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_cfc_le_of_nonneg {L : Matrix n n ℂ} {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ spectrum ℝ L, 0 ≤ g x ∧ g x ≤ c) : ‖cfc g L‖ ≤ c :=
  norm_cfc_le hc fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x hx).1]
    exact (h x hx).2

/-- The facts on the energy form `ℰ = L (L + τ)⁻¹` of `L = 1 - S` used to recover `X`. -/
lemma energy_facts {L : Matrix n n ℂ} (hL : L.PosSemidef) (hL2 : ‖L‖ ≤ 2) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {E : Matrix n n ℂ} (hE : E = (L + ((0 : ℝ) : ℂ) • 1) * (L + ((0 + τ : ℝ) : ℂ) • 1)⁻¹) :
    E.PosSemidef ∧ (1 - E).PosSemidef ∧ ‖E‖ ≤ 1 ∧ ‖1 - E‖ ≤ 1 ∧ ‖(τ : ℂ) • E‖ ≤ 2 / 3 ∧
      (1 - E) * L = (τ : ℂ) • E := by
  have hsa : IsSelfAdjoint L := hL.isHermitian
  have hc : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ L) := fun g =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn g
  set g : ℝ → ℝ := fun x => (x + 0) / (x + (0 + τ)) with hg
  have hEg : E = cfc g L := hE.trans (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL 0 (by linarith)).2
  have hx0 : ∀ x ∈ spectrum ℝ L, 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  have hx2 : ∀ x ∈ spectrum ℝ L, x ≤ 2 := by
    intro x hx
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h := spectrum.norm_le_norm_mul_of_mem hx
    exact (Real.le_norm_self x).trans (h.trans ((mul_le_mul hL2 h1 (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)))
  have hg01 : ∀ x ∈ spectrum ℝ L, 0 ≤ g x ∧ g x ≤ 1 := by
    intro x hx
    have := hx0 x hx
    simp only [hg, add_zero, zero_add]
    exact ⟨div_nonneg this (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have h1E : 1 - E = cfc (fun x => 1 - g x) L := by
    rw [cfc_sub (fun _ => (1 : ℝ)) g L (hc _) (hc _), cfc_const_one ℝ L, hEg]
  have hτE : (τ : ℂ) • E = cfc (fun x => τ * g x) L := by
    rw [cfc_const_mul τ g L (hc _), hEg, Complex.coe_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.nonneg_iff_posSemidef, hEg]
    exact cfc_nonneg fun x hx => (hg01 x hx).1
  · rw [← Matrix.nonneg_iff_posSemidef, h1E]
    exact cfc_nonneg fun x hx => sub_nonneg.2 (hg01 x hx).2
  · rw [hEg]
    exact norm_cfc_le_of_nonneg zero_le_one hg01
  · rw [h1E]
    exact norm_cfc_le_of_nonneg zero_le_one fun x hx =>
      ⟨sub_nonneg.2 (hg01 x hx).2, sub_le_self _ (hg01 x hx).1⟩
  · rw [hτE]
    refine norm_cfc_le_of_nonneg (by norm_num) fun x hx => ⟨mul_nonneg hτ.le (hg01 x hx).1, ?_⟩
    have h0 := hx0 x hx
    have h2 := hx2 x hx
    simp only [hg, add_zero, zero_add]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hτ1), mul_nonneg hτ.le (sub_nonneg.2 h2)]
  · rw [h1E, hτE]
    conv_lhs => arg 2; rw [← cfc_id' ℝ L hsa]
    rw [← cfc_mul _ _ L (hc _) (hc _)]
    refine cfc_congr fun x hx => ?_
    have h : x + τ ≠ 0 := by linarith [hx0 x hx]
    simp only [hg, add_zero, zero_add]
    field_simp
    ring

/-- (5.51) and the subtraction of the identity at `K_s^+` (proof of Lemma 5.13). -/
lemma recover_X {L X E F K : Matrix n n ℂ} {τ : ℝ} (hτ : 0 < τ) (hL2 : ‖L‖ ≤ 2)
    (hA : IsUnit (1 + (τ : ℂ) • (X * L))) (hF : F = 1 - (1 + (τ : ℂ) • (X * L))⁻¹ * ((τ : ℂ) • X))
    (hE1 : ‖1 - E‖ ≤ 1) (hτE : ‖(τ : ℂ) • E‖ ≤ 2 / 3) (hEL : (1 - E) * L = (τ : ℂ) • E)
    (hB : IsUnit (1 - ((1 - τ : ℝ) : ℂ) • (1 - L))) (hK : K = (1 - ((1 - τ : ℝ) : ℂ) • (1 - L))⁻¹)
    (hFE : ‖F - E‖ ≤ 1 / 12) : τ * ‖X - K‖ ≤ 42 * ‖F - E‖ := by
  set A := 1 + (τ : ℂ) • (X * L) with hAdef
  set B := 1 - ((1 - τ : ℝ) : ℂ) • (1 - L) with hBdef
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hBdet := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have h1F : 1 - F = A⁻¹ * ((τ : ℂ) • X) := by rw [hF, sub_sub_cancel]
  set Z := (τ : ℂ) • E + (E - F) * L with hZ
  set Z₀ := (τ : ℂ) • E with hZ₀
  have hMA : (1 - Z) * A = 1 := by
    have hM : 1 - Z = A⁻¹ := by
      have h2 : (1 - F) * L = 1 - A⁻¹ := by
        have h3 : (τ : ℂ) • X * L = A - 1 := by rw [hAdef, add_sub_cancel_left, Matrix.smul_mul]
        rw [h1F, Matrix.mul_assoc, h3, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hAdet, Matrix.mul_one]
      have h4 : Z = (1 - F) * L := by
        rw [hZ, ← hEL, ← add_mul]
        congr 1
        abel
      rw [h4, h2, sub_sub_cancel]
    rw [hM, Matrix.nonsing_inv_mul _ hAdet]
  have hFEL : ‖(E - F) * L‖ ≤ 2 * ‖F - E‖ := by
    rw [mul_comm 2, norm_sub_rev F E]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hL2 (norm_nonneg _))
  have hZn : ‖Z‖ ≤ 5 / 6 := (norm_add_le _ _).trans (by linarith)
  have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
  have hinv := QD.Lib.Walk.isUnit_and_norm_inv_le (A := Z) (a := 1) hZn (by rw [h1n]; norm_num)
  have hinv₀ := QD.Lib.Walk.isUnit_and_norm_inv_le (A := Z₀) (a := 1) hτE (by rw [h1n]; norm_num)
  rw [one_smul, h1n] at hinv hinv₀
  have hAinv : (1 - Z)⁻¹ = A := Matrix.inv_eq_right_inv hMA
  have hAn : ‖A‖ ≤ 6 := by
    rw [← hAinv]
    exact hinv.2.trans (by norm_num)
  set P := (1 - Z₀)⁻¹ with hP
  have hPn : ‖P‖ ≤ 3 := hinv₀.2.trans (by norm_num)
  have hPm : P * (1 - Z₀) = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hinv₀.1)
  have hτK : (τ : ℂ) • K = P * (1 - E) := by
    have h5 : (1 - E) * B = (τ : ℂ) • (1 - Z₀) := by
      have h6 : B = (1 - ((1 - τ : ℝ) : ℂ) • 1) + ((1 - τ : ℝ) : ℂ) • L := by
        rw [hBdef, smul_sub]
        abel
      rw [h6, mul_add, mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_smul, hEL, mul_one, hZ₀]
      push_cast
      module
    have h7 : P * (1 - E) * B = (τ : ℂ) • 1 := by
      rw [Matrix.mul_assoc, h5, Matrix.mul_smul, hPm]
    rw [hK, ← Matrix.mul_nonsing_inv_cancel_right B (P * (1 - E)) hBdet, h7, Matrix.smul_mul, Matrix.one_mul]
  have hτX : (τ : ℂ) • X = A * (1 - F) := by
    rw [h1F, Matrix.mul_nonsing_inv_cancel_left _ _ hAdet]
  have hAP : A - P = A * (Z - Z₀) * P := by
    have h8 : Z - Z₀ = (1 - Z₀) - (1 - Z) := by abel
    have h9 : A * (1 - Z) = 1 := mul_eq_one_comm.1 hMA
    have h10 : (1 - Z₀) * P = 1 := mul_eq_one_comm.1 hPm
    rw [h8, mul_sub, h9, sub_mul, mul_assoc, h10, mul_one, one_mul]
  have hdiff : (τ : ℂ) • (X - K) = A * (E - F) + A * (Z - Z₀) * P * (1 - E) := by
    rw [smul_sub, hτX, hτK, ← hAP]
    noncomm_ring
  have hZZ : Z - Z₀ = (E - F) * L := by rw [hZ, add_sub_cancel_left]
  have hmain : ‖(τ : ℂ) • (X - K)‖ ≤ 42 * ‖F - E‖ := by
    rw [hdiff]
    have t1 : ‖A * (E - F)‖ ≤ 6 * ‖F - E‖ := by
      rw [norm_sub_rev F E]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
    have t2 : ‖A * (Z - Z₀) * P * (1 - E)‖ ≤ 6 * (2 * ‖F - E‖) * 3 * 1 := by
      rw [hZZ]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hE1 (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hPn (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans (mul_le_mul hAn hFEL (norm_nonneg _) (by norm_num))
    exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le] at hmain

/-- Conjugating back by `T⁻¹` (proof of Lemma 5.13). -/
lemma transfer_bound {T F E : Matrix n n ℂ} {d k : ℝ} (hd : ‖T - 1‖ ≤ d) (hd2 : d ≤ 1 / 2)
    (hTt : ‖(T - 1)ᵀ‖ ≤ d) (hE : ‖E‖ ≤ 1) (hC : ‖Tᵀ * F * T - E‖ ≤ k) :
    IsUnit T ∧ ‖F - E‖ ≤ 4 * (k + 3 * d) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have h1n : ‖(1 : ℂ)‖ = 1 := norm_one
  have hinv : ∀ D : Matrix n n ℂ, ‖D‖ ≤ d → IsUnit (1 + D) ∧ ‖(1 + D)⁻¹‖ ≤ 2 := by
    intro D hD
    have h := QD.Lib.Walk.isUnit_and_norm_inv_le (A := -D) (a := 1) (q := d) (by rwa [norm_neg])
      (by rw [h1n]; linarith)
    rw [one_smul, h1n, sub_neg_eq_add] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  set D := T - 1 with hD
  have hT : T = 1 + D := by rw [hD, add_sub_cancel]
  have hTT : Tᵀ = 1 + Dᵀ := by rw [hT, Matrix.transpose_add, Matrix.transpose_one]
  have h1 := hinv D hd
  have h2 := hinv Dᵀ hTt
  rw [← hT] at h1
  rw [← hTT] at h2
  refine ⟨h1.1, ?_⟩
  have hTdet := (Matrix.isUnit_iff_isUnit_det _).1 h1.1
  have hTtdet := (Matrix.isUnit_iff_isUnit_det _).1 h2.1
  have hFE : F - E = (Tᵀ)⁻¹ * (Tᵀ * F * T - Tᵀ * E * T) * T⁻¹ := by
    have h : Tᵀ * F * T - Tᵀ * E * T = Tᵀ * (F - E) * T := by rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTtdet, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hTdet]
  have hTE : ‖Tᵀ * E * T - E‖ ≤ 3 * d := by
    have h : Tᵀ * E * T - E = Dᵀ * E + E * D + Dᵀ * E * D := by
      rw [hTT]
      conv_lhs => rw [hT]
      noncomm_ring
    have t1 : ‖Dᵀ * E‖ ≤ d * 1 := (norm_mul_le _ _).trans (mul_le_mul hTt hE (norm_nonneg _) hd0)
    have t2 : ‖E * D‖ ≤ 1 * d := (norm_mul_le _ _).trans (mul_le_mul hE hd (norm_nonneg _) zero_le_one)
    have t3 : ‖Dᵀ * E * D‖ ≤ d * 1 * d :=
      (norm_mul_le _ _).trans (mul_le_mul t1 hd (norm_nonneg _) (by linarith))
    rw [h]
    refine (norm_add₃_le).trans ?_
    nlinarith
  have hmid : ‖Tᵀ * F * T - Tᵀ * E * T‖ ≤ k + 3 * d := by
    have h : Tᵀ * F * T - Tᵀ * E * T = (Tᵀ * F * T - E) - (Tᵀ * E * T - E) := by abel
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add hC hTE)
  have hk : 0 ≤ k + 3 * d := (norm_nonneg _).trans hmid
  rw [hFE]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  refine (mul_le_mul (mul_le_mul h2.2 hmid (norm_nonneg _) zero_le_two) h1.2 (norm_nonneg _)
    (mul_nonneg zero_le_two hk)).trans_eq ?_
  ring

/-- `|msc(E + i0)| = 1`, so `λ = 1` at the conjugate pair of boundary values. -/
lemma walkLambda_mscBoundary {E : ℝ} (hE : E ^ 2 ≤ 4) : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
  have h : Complex.normSq (mscBoundary E) = 1 := by
    have h1 : mscBoundary E = ⟨-(E / 2), √(4 - E ^ 2) / 2⟩ := by
      apply Complex.ext
      · simp [mscBoundary]
      · simp [mscBoundary]
        ring
    rw [h1, Complex.normSq_mk]
    have h2 := Real.mul_self_sqrt (sub_nonneg.2 hE)
    linear_combination h2 / 4
  rw [walkLambda, Complex.mul_conj, h, Complex.ofReal_one, inv_one]

theorem proof : QD.M1Variational.Stmt → QD.M1Recover.Stmt := by
  intro hvar cstar hc0 hc12
  refine ⟨1 / 400, 2000, by norm_num, by norm_num, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E hE1 hE2 s hs0 hs1 v X _ _ S τ vc Xc _ hA T ε ℰ F m hsmall
  have hτ : 0 < τ := sub_pos.2 hs1
  have hτ1 : τ ≤ 1 := sub_le_self _ hs0
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hSsymm : ∀ x y, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have hSn : ‖cplx S‖ ≤ 1 :=
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S hSsymm (QD.Lib.Walk.walkMatrix_nonneg hnn hdeg)
      QD.Lib.Walk.walkMatrix_row_sum
  have hSh : (cplx S).IsHermitian := by
    ext x y
    simp [cplx, hSsymm y x]
  set L := 1 - cplx S with hLdef
  have hL : L.PosSemidef := (QD.Lib.Walk.posSemidef_one_add_sub hSh hSn).2
  have hL2 : ‖L‖ ≤ 2 := by
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans ((add_le_add h1 hSn).trans_eq one_add_one_eq_two)
  obtain ⟨hℰ, h1ℰ, hℰn, h1ℰn, hτℰ, hℰL⟩ := energy_facts hL hL2 hτ hτ1 (E := ℰ) rfl
  -- the smallness of `ε` and `d`
  set d : ℝ := matOpNorm (T - 1) with hddef
  have hd : d = ‖T - 1‖ := (Matrix.cstar_norm_def _).symm
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsmall)
  set e := ε.toReal with hedef
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal hεtop).symm
  have hed : e + d ≤ 1 / 400 := by
    rw [hεe, ← ENNReal.ofReal_add he0 hd0, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hsmall
    exact hsmall
  -- `T` is real
  have hTim : ∀ x y, (T x y).im = 0 := by
    intro x y
    have hq : (cellAverage 𝒢 x y).im = 0 := by
      unfold cellAverage
      split_ifs
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      · rfl
    have ha : (((τ : ℂ) / (0 + τ * (vStarReal E : ℂ)))).im = 0 := by
      rw [zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
    have h1 : ((1 : Matrix Λ Λ ℂ) x y).im = 0 := by
      rw [Matrix.one_apply]
      split_ifs
      · simp
      · simp
    have h2 : (vc x - (vStarReal E : ℂ)).im = 0 := by simp [vc]
    change ((1 : Matrix Λ Λ ℂ) x y + ((τ : ℂ) / (0 + τ * (vStarReal E : ℂ))) *
      (Matrix.diagonal (fun x => vc x - (vStarReal E : ℂ)) * cellAverage 𝒢) x y).im = 0
    rw [Matrix.diagonal_mul, Complex.add_im, Complex.mul_im, Complex.mul_im, h1, h2, ha, hq]
    ring
  have hTt : ‖(T - 1)ᵀ‖ ≤ d := by
    have h : (T - 1)ᵀ = (T - 1)ᴴ := by
      have hT : Tᵀ = Tᴴ := by
        ext x y
        exact (Complex.conj_eq_iff_im.2 (hTim y x)).symm
      rw [Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_one, Matrix.conjTranspose_one, hT]
    rw [h, ← Matrix.star_eq_conjTranspose, norm_star, hd]
  have hTunit : IsUnit T := by
    have h := QD.Lib.Walk.isUnit_and_norm_inv_le (A := -(T - 1)) (a := 1) (q := d) (by rw [norm_neg, hd])
      (by rw [norm_one]; linarith)
    rw [one_smul, sub_neg_eq_add, add_sub_cancel] at h
    exact h.1
  -- the reference form and the second term
  obtain ⟨-, -, -, -, -, -, hup, hlow⟩ := (hvar cstar hc0 hc12 Λ hΛ c hc hdeg τ hτ).2 T hTim hTunit
  set U := refU S τ T with hU
  have hlo := hlow (show d ≤ 1 by linarith)
  set C := comparisonC T F with hCdef
  have hCU : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ ((C - U) *ᵥ w)‖ ≤ e * formLen U f * formLen U w :=
    norm_form_le_of_relNorm_le he0 (show relNorm U (C - U) ≤ ENNReal.ofReal e from hεe.le)
  have hUℰ : ∀ f : Λ → ℂ, formLen U f ≤ (1 + d) * formLen ℰ f := by
    intro f
    have h := formRe_nonneg hup f
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, Matrix.smul_mulVec, dotProduct_smul,
      Complex.smul_re, smul_eq_mul] at h
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rfl
  have hUE : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ ((U - ℰ) *ᵥ w)‖ ≤ 3 * d * formLen ℰ f * formLen ℰ w := by
    have hsm : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) • ℰ).PosSemidef := fun r hr =>
      hℰ.smul (Complex.zero_le_real.2 hr)
    refine norm_form_le_of_sandwich (by linarith) ?_ ?_
    · have h : ((3 * d : ℝ) : ℂ) • ℰ - (U - ℰ) =
          (((1 + d) ^ 2 : ℝ) • ℰ - U) + ((d - d ^ 2 : ℝ) : ℂ) • ℰ := by
        rw [← Complex.coe_smul ((1 + d) ^ 2)]
        push_cast
        module
      rw [h]
      exact hup.add (hsm _ (by nlinarith))
    · have h : ((3 * d : ℝ) : ℂ) • ℰ + (U - ℰ) =
          (U - ((1 - d) ^ 2 : ℝ) • ℰ) + ((d + d ^ 2 : ℝ) : ℂ) • ℰ := by
        rw [← Complex.coe_smul ((1 - d) ^ 2)]
        push_cast
        module
      rw [h]
      exact hlo.add (hsm _ (by nlinarith))
  have hCE : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ ((C - ℰ) *ᵥ w)‖ ≤ (4 * (e + d)) * formLen ℰ f * formLen ℰ w := by
    intro f w
    have hab : 0 ≤ formLen ℰ f * formLen ℰ w := mul_nonneg (formLen_nonneg _ _) (formLen_nonneg _ _)
    have h1 : ‖star f ⬝ᵥ ((C - U) *ᵥ w)‖ ≤ e * ((1 + d) * formLen ℰ f) * ((1 + d) * formLen ℰ w) :=
      (hCU f w).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hUℰ f) he0) (hUℰ w) (formLen_nonneg _ _)
        (mul_nonneg he0 (mul_nonneg (by linarith) (formLen_nonneg _ _))))
    have h2 : C - ℰ = (C - U) + (U - ℰ) := by abel
    rw [h2, Matrix.add_mulVec, dotProduct_add]
    refine (norm_add_le _ _).trans ((add_le_add h1 (hUE f w)).trans ?_)
    have h3 : e * (1 + d) ^ 2 + 3 * d ≤ 4 * (e + d) := by
      have h4 : (1 + d) ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 he0]
    linear_combination mul_le_mul_of_nonneg_right h3 hab
  have hrel : relNorm ℰ (C - ℰ) ≤ ENNReal.ofReal (4 * (e + d)) := relNorm_le_of_norm_form_le (by linarith) hCE
  have hCEn : ‖C - ℰ‖ ≤ 4 * (e + d) := norm_le_of_norm_form_le (by linarith) h1ℰ hCE
  -- the transfer and the recovery of `X`
  obtain ⟨-, hFE⟩ := transfer_bound (T := T) (F := F) (E := ℰ) (d := d) (k := 4 * (e + d)) hd.ge (by linarith) hTt
    hℰn hCEn
  have hFE28 : ‖F - ℰ‖ ≤ 28 * (e + d) := by linarith
  have hsS : ‖(s : ℂ) • cplx S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hSn hs0).trans_eq (mul_one s)
  have hB : IsUnit (1 - (s : ℂ) • cplx S) := by
    have h := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hsS (by rwa [norm_one])).1
    rwa [one_smul] at h
  have hlam : walkLambda m (conj m) = 1 := walkLambda_mscBoundary (by nlinarith)
  have hsτ : 1 - τ = s := sub_sub_cancel _ _
  have hSL : 1 - L = cplx S := sub_sub_cancel _ _
  have hX : τ * ‖Xc - walkKernel S s m (conj m)‖ ≤ 42 * ‖F - ℰ‖ := by
    refine recover_X (L := L) (E := ℰ) (F := F) hτ hL2 hA rfl h1ℰn hτℰ hℰL ?_ ?_ (by linarith)
    · rwa [hsτ, hSL]
    · rw [hsτ, hSL, walkKernel, hlam, one_smul]
  refine ⟨hTunit, by rwa [hlam, one_smul], ?_, ?_⟩
  · have hsum : ε + ENNReal.ofReal d = ENNReal.ofReal (e + d) := by rw [hεe, ENNReal.ofReal_add he0 hd0]
    have hXn : τ * matOpNorm (Xc - walkKernel S s m (conj m)) ≤ 1176 * (e + d) := by
      rw [show matOpNorm (Xc - walkKernel S s m (conj m)) = ‖Xc - walkKernel S s m (conj m)‖ from
        (Matrix.cstar_norm_def _).symm]
      linarith
    rw [hsum, ← ENNReal.ofReal_mul (by norm_num)]
    refine (add_le_add (ENNReal.ofReal_le_ofReal hXn) hrel).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hεe, ← ENNReal.ofReal_add he0 hd0, ← ENNReal.ofReal_mul (by norm_num),
      show matOpNorm (F - ℰ) = ‖F - ℰ‖ from (Matrix.cstar_norm_def _).symm]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end QD.M1Recover
