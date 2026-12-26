module

public import QD.Statements.M1.M1Exit
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.MixedReferenceClaim
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Proofs.M1Exit.Core
public import QD.Lib.MatrixBasics
public import QD.Lib.RelNorm
public import QD.Lib.DetBounds

/-!
# Proof of `QD.M1Exit.Stmt` (Lemma 5.17, lemma 5.17)

Step 1 is `QD.M1Exit.centredC_eq`. Steps 2 and 3 are `QD.M1Exit.exit_bounds`, for any
small `Δ`; the real conjugate pair is the case `E₁ = E₂ = E`, `η = 0`, with Lemma 5.13 for the smallness. The identity
and the bounds do not use the Ward identities.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib QD.Lib.RelNormForms QD.Lib.DetBounds

namespace QD.M1Exit

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A bound for the relative norm `‖Y‖_ℰ`, when `ℰ` is below the identity, bounds `Y` and `Y^*` from `‖·‖_ℰ`. -/
lemma nv_le_of_relNorm {E Y : Matrix n n ℂ} (hE : ∀ f, formLen E f ≤ nv f) {c : ℝ} (hc : 0 ≤ c)
    (h : relNorm E Y ≤ ENNReal.ofReal c) :
    (∀ w, nv (Y *ᵥ w) ≤ c * formLen E w) ∧ ∀ f, nv (Yᴴ *ᵥ f) ≤ c * formLen E f := by
  have hb := norm_form_le_of_relNorm_le hc h
  have cancel : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b * a → a ≤ b := by
    intro a b ha hb h
    rcases ha.eq_or_lt with h0 | h0
    · rwa [← h0]
    · exact le_of_mul_le_mul_right (by rwa [sq] at h) h0
  have hq : ∀ f, 0 ≤ c * formLen E f := fun f => mul_nonneg hc (formLen_nonneg _ _)
  refine ⟨fun w => cancel _ _ (norm_nonneg _) (hq w) ?_, fun f => cancel _ _ (norm_nonneg _) (hq f) ?_⟩
  · have h1 := (Complex.re_le_norm _).trans (hb (Y *ᵥ w) w)
    rw [← nv_sq] at h1
    refine h1.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hE _) (hq w)
  · have h1 := (Complex.re_le_norm _).trans (hb f (Yᴴ *ᵥ f))
    have e : star f ⬝ᵥ (Y *ᵥ (Yᴴ *ᵥ f)) = star (Yᴴ *ᵥ f) ⬝ᵥ (Yᴴ *ᵥ f) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [e, ← nv_sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hE _) (hq f))

/-- **Step 3**: the energy norm of the difference of (5.57) at the data and at the reference, from bounds on the factors. -/
lemma relNorm_exit_le {E L C F' Ti T2 Ψ Ψ' : Matrix n n ℂ} (hLh : Lᴴ = L) (hLq : ∀ f, nv (L *ᵥ f) ≤ 2 * formLen E f)
    (hLn : ‖L‖ ≤ 1) {A δ t : ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hTin : ‖Ti‖ ≤ 2) (hTi1 : ‖Ti - 1‖ ≤ 2 * t)
    (hT2n : ‖T2‖ ≤ 2) (hT21 : ‖T2 - 1‖ ≤ 2 * t) (hΨn : ‖Ψ‖ ≤ 6) (hΨ'n : ‖Ψ'‖ ≤ 3)
    (hPPn : ‖Ψ - Ψ'‖ ≤ 18 * (6 * A * (δ + t)))
    (hC : ∀ w, nv (C *ᵥ w) ≤ A * formLen E w)
    (hF' : ∀ f, nv (F'ᴴ *ᵥ f) ≤ A * formLen E f)
    (hD : (∀ w, nv ((C - F') *ᵥ w) ≤ δ * formLen E w) ∧ ∀ f, nv ((C - F')ᴴ *ᵥ f) ≤ δ * formLen E f)
    (hCrel : relNorm E (C - F') ≤ ENNReal.ofReal δ) :
    relNorm E ((C + (1 - C * Ti) * L * Ψ * T2 * C) - (F' + (1 - F') * L * Ψ' * F')) ≤
      ENNReal.ofReal (1000 * A ^ 3 * (δ + t)) := by
  have hA0 : 0 < A := by linarith
  have hdt : 0 ≤ δ + t := add_nonneg hδ ht
  have hq0 : ∀ f, 0 ≤ formLen E f := fun f => formLen_nonneg _ _
  set W := Ψ * T2 * C - Ψ' * F' with hWdef
  set P := Ti * L * Ψ * T2 with hPdef
  set P' := L * Ψ' with hP'def
  have hdiff : (C + (1 - C * Ti) * L * Ψ * T2 * C) - (F' + (1 - F') * L * Ψ' * F') =
      (C - F') + L * W - ((C - F') * P * C + F' * (P - P') * C + F' * P' * (C - F')) := by
    rw [hWdef, hPdef, hP'def]
    noncomm_ring
  have hWe : W = (Ψ - Ψ') * T2 * C + Ψ' * (T2 - 1) * C + Ψ' * (C - F') := by
    rw [hWdef]
    noncomm_ring
  set m : ℝ := (216 * A ^ 2 + 6 * A) * (δ + t) with hm
  have hm0 : 0 ≤ m := by positivity
  have hW : ∀ w, nv (W *ᵥ w) ≤ m * formLen E w := by
    intro w
    have step : ∀ (U : Matrix n n ℂ) (a b : ℝ) (v : n → ℂ), ‖U‖ ≤ a → nv v ≤ b * formLen E w →
        nv (U *ᵥ v) ≤ a * b * formLen E w := by
      intro U a b v hU hv
      rw [mul_assoc]
      exact (nv_mulVec_le_of hU v).trans (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans hU))
    have h1 := step _ _ A (C *ᵥ w) (norm_mul_le_of hPPn hT2n) (hC w)
    have h2 := step _ _ A (C *ᵥ w) (norm_mul_le_of hΨ'n hT21) (hC w)
    have h3 := step _ _ δ ((C - F') *ᵥ w) hΨ'n (hD.1 w)
    rw [hWe, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec w ((Ψ - Ψ') * T2),
      ← Matrix.mulVec_mulVec w (Ψ' * (T2 - 1)), ← Matrix.mulVec_mulVec w Ψ']
    rw [nv, WithLp.toLp_add, WithLp.toLp_add]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hq0 _)
    have h4 : 0 ≤ (3 * A - 3) * δ := mul_nonneg (by linarith) hδ
    have h5 : 0 ≤ A * δ := mul_nonneg hA0.le hδ
    have h6 : 0 ≤ A ^ 2 * δ := mul_nonneg (sq_nonneg _) hδ
    rw [hm]
    nlinarith
  have hPn : ‖P‖ ≤ 24 :=
    (norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hTin hLn) hΨn) hT2n).trans_eq (by norm_num)
  have hP'n : ‖P'‖ ≤ 3 := (norm_mul_le_of hLn hΨ'n).trans_eq (one_mul _)
  have hPPd : ‖P - P'‖ ≤ (30 + 216 * A) * (δ + t) := by
    have e : P - P' = (Ti - 1) * L * Ψ * T2 + L * (Ψ - Ψ') * T2 + L * Ψ' * (T2 - 1) := by
      rw [hPdef, hP'def]
      noncomm_ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    have h1 := norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hTi1 hLn) hΨn) hT2n
    have h2 := norm_mul_le_of (norm_mul_le_of hLn hPPn) hT2n
    have h3 := norm_mul_le_of (norm_mul_le_of hLn hΨ'n) hT21
    nlinarith
  set k : ℝ := δ + 2 * m + (A * 24 * δ + A * ((30 + 216 * A) * (δ + t)) * A + A * 3 * δ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkA : k ≤ 1000 * A ^ 3 * (δ + t) := by
    have h1 : δ ≤ δ + t := by linarith
    have h2 : k ≤ (1 + 2 * (216 * A ^ 2 + 6 * A) + 24 * A + A * (30 + 216 * A) * A + 3 * A) * (δ + t) := by
      have h3 : A * 24 * δ ≤ A * 24 * (δ + t) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : A * 3 * δ ≤ A * 3 * (δ + t) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [hk, hm]
      nlinarith
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hdt)
    have h5 : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ hA
    nlinarith
  refine (relNorm_le_of_norm_form_le hk0 fun f w => ?_).trans (ENNReal.ofReal_le_ofReal hkA)
  have hqq : 0 ≤ formLen E f * formLen E w := mul_nonneg (hq0 _) (hq0 _)
  have t1 : ‖star f ⬝ᵥ ((C - F') *ᵥ w)‖ ≤ δ * formLen E f * formLen E w := norm_form_le_of_relNorm_le hδ hCrel f w
  have t2 : ‖star f ⬝ᵥ ((L * W) *ᵥ w)‖ ≤ 2 * formLen E f * (m * formLen E w) := by
    have e : star f ⬝ᵥ ((L * W) *ᵥ w) = star (L *ᵥ f) ⬝ᵥ (W *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, hLh, Matrix.dotProduct_mulVec]
    rw [e]
    exact (norm_dot_le_nv _ _).trans
      (mul_le_mul (hLq f) (hW w) (norm_nonneg _) (mul_nonneg zero_le_two (hq0 _)))
  have t3 := norm_dot_three_le (C - F') P C f w (hD.2 f) hPn (hC w)
  have t4 := norm_dot_three_le F' (P - P') C f w
    (hF' f) hPPd (hC w)
  have t5 := norm_dot_three_le F' P' (C - F') f w
    (hF' f) hP'n (hD.1 w)
  rw [hdiff, Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add, Matrix.add_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add₃_le)).trans ?_
  refine (add_le_add (add_le_add t1 t2) (add_le_add (add_le_add t3 t4) t5)).trans_eq ?_
  rw [hk]
  ring

/-- **Step 2**: `Ψ = 1 + τX(1 - S)` is bounded, close to the reference, and `τ(X - K)` is small. -/
lemma psi_bounds {L F F' Ψ Ψ' X K : Matrix n n ℂ} {τ A δ t : ℝ} (hτ : 0 < τ) (hA : 1 ≤ A) (hdt : 0 ≤ δ + t)
    (hκ : 6 * A * (δ + t) ≤ 1 / 6) (hLn : ‖L‖ ≤ 1) (hFFn : ‖F - F'‖ ≤ 6 * A * (δ + t)) (hF'n : ‖F'‖ ≤ A)
    (hB'n : ‖(1 - F') * L‖ ≤ 2 / 3) (hΨF : Ψ * (1 - F) = (τ : ℂ) • X) (hΨB : Ψ * (1 - (1 - F) * L) = 1)
    (hΨF' : Ψ' * (1 - F') = (τ : ℂ) • K) (hΨB' : Ψ' * (1 - (1 - F') * L) = 1) :
    ‖Ψ‖ ≤ 6 ∧ ‖Ψ'‖ ≤ 3 ∧ ‖Ψ - Ψ'‖ ≤ 18 * (6 * A * (δ + t)) ∧ τ * ‖X - K‖ ≤ 1000 * A ^ 3 * (δ + t) := by
  have hA0 : 0 < A := by linarith
  set B := (1 - F) * L with hBdef
  set B' := (1 - F') * L with hB'def
  have hBB : B - B' = -((F - F') * L) := by
    rw [hBdef, hB'def]
    noncomm_ring
  have hBBn : ‖B - B'‖ ≤ 6 * A * (δ + t) := by
    rw [hBB, norm_neg]
    exact (norm_mul_le_of hFFn hLn).trans_eq (mul_one _)
  have hBn : ‖B‖ ≤ 5 / 6 := by
    have h := norm_add_le B' (B - B')
    rw [add_sub_cancel] at h
    linarith
  have inv_bound : ∀ (P Q : Matrix n n ℂ) (r : ℝ), P * (1 - Q) = 1 → ‖Q‖ ≤ r → r < 1 → ‖P‖ ≤ (1 - r)⁻¹ := by
    intro P Q r h hQ hr
    have h2 := (QD.Lib.Walk.isUnit_and_norm_inv_le (A := Q) (a := 1) (q := r) hQ (by rwa [norm_one])).2
    rwa [one_smul, Matrix.inv_eq_left_inv h, norm_one] at h2
  have hΨn : ‖Ψ‖ ≤ 6 := (inv_bound Ψ B _ hΨB hBn (by norm_num)).trans (by norm_num)
  have hΨ'n : ‖Ψ'‖ ≤ 3 := (inv_bound Ψ' B' _ hΨB' hB'n (by norm_num)).trans (by norm_num)
  have hPP : Ψ - Ψ' = Ψ * (B - B') * Ψ' := by
    have h' : (1 - B') * Ψ' = 1 := mul_eq_one_comm.1 hΨB'
    have e : Ψ * (B - B') * Ψ' = Ψ * ((1 - B') * Ψ') - (Ψ * (1 - B)) * Ψ' := by noncomm_ring
    rw [e, h', hΨB, mul_one, one_mul]
  have hPPn : ‖Ψ - Ψ'‖ ≤ 18 * (6 * A * (δ + t)) := by
    rw [hPP]
    exact (norm_mul_le_of (norm_mul_le_of hΨn hBBn) hΨ'n).trans_eq (by ring)
  have hA2 : A ≤ A ^ 3 := le_self_pow₀ hA three_ne_zero
  have hA3 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hA (by norm_num)
  have hXKn : τ * ‖X - K‖ ≤ 1000 * A ^ 3 * (δ + t) := by
    have hXK : (τ : ℂ) • (X - K) = (Ψ - Ψ') * (1 - F) - Ψ' * (F - F') := by
      rw [smul_sub, ← hΨF, ← hΨF']
      noncomm_ring
    have hFn : ‖1 - F‖ ≤ A + 2 := by
      have e : 1 - F = 1 - F' - (F - F') := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have h11 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
        rw [Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
      have h1 : ‖1 - F'‖ ≤ 1 + A := (norm_sub_le _ _).trans (add_le_add h11 hF'n)
      linarith
    have h := congrArg norm hXK
    rw [norm_smul, Complex.norm_of_nonneg hτ.le] at h
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_mul_le_of hPPn hFn) (norm_mul_le_of hΨ'n hFFn)).trans ?_
    have h1 : 18 * (6 * A * (δ + t)) * (A + 2) + 3 * (6 * A * (δ + t)) = (108 * A ^ 2 + 234 * A) * (δ + t) := by
      ring
    have hAA : A ≤ A ^ 2 := le_self_pow₀ hA two_ne_zero
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hdt
  exact ⟨hΨn, hΨ'n, hPPn, hXKn⟩

/-- **Steps 2 and 3**: the bounds (5.58) and `τ‖X - K‖` from `‖𝒞 - ℰ^Δ‖_τ ≤ δ` and `‖T - 1‖ ≤ t`. -/
lemma exit_bounds (S : Matrix n n ℝ) (hS : (cplx S)ᵀ = cplx S) (hSp : (cplx S).PosSemidef)
    (hL : (1 - cplx S).PosSemidef) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {Δ vs : ℂ} (hΔ1 : ‖Δ‖ ≤ 1)
    (hβ : ‖Δ / vs‖ ≤ τ / 4) {K X T : Matrix n n ℂ} (hKΨ : IsUnit (1 + (τ : ℂ) • (K * (1 - cplx S))))
    (hM : IsUnit (1 - cplx S + ((τ : ℂ) + Δ / vs) • (1 : Matrix n n ℂ)))
    (hK : transfer S τ K = mixedEnergy S τ Δ vs) {A δ t : ℝ} (hA : 1 ≤ A)
    (hKrel : relNorm (energyForm S τ ‖Δ‖) (mixedEnergy S τ Δ vs) ≤ ENNReal.ofReal (A - 1))
    (hΨ : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) (hT : IsUnit T) (hδ : 0 ≤ δ)
    (hCrel : relNorm (energyForm S τ ‖Δ‖) (comparisonC T (transfer S τ X) - mixedEnergy S τ Δ vs) ≤
      ENNReal.ofReal δ)
    (hTt : ‖T - 1‖ ≤ t) (hsmall : δ + t ≤ 1 / (36 * A)) :
    relNorm (energyForm S τ ‖Δ‖) (centredC S τ X T - (1 - (τ : ℂ) • (K * cplx S))) ≤
        ENNReal.ofReal (1000 * A ^ 3 * (δ + t)) ∧
      τ * ‖X - K‖ ≤ 1000 * A ^ 3 * (δ + t) := by
  have hA0 : 0 < A := by linarith
  have ht : 0 ≤ t := (norm_nonneg _).trans hTt
  have hκ : 6 * A * (δ + t) ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left hsmall (by positivity : (0 : ℝ) ≤ 6 * A)
    have e : 6 * A * (1 / (36 * A)) = 1 / 6 := by
      field_simp
      norm_num
    rwa [e] at h
  have hsum : δ + t ≤ 1 / 36 :=
    hsmall.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ht2 : t ≤ 1 / 2 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hdt : 0 ≤ δ + t := add_nonneg hδ ht
  set L := 1 - cplx S with hLdef
  have hL1 : (1 - L).PosSemidef := by rwa [hLdef, sub_sub_cancel]
  set E := energyForm S τ ‖Δ‖ with hEdef
  set F' := mixedEnergy S τ Δ vs with hF'def
  set F := transfer S τ X with hFdef
  set C := comparisonC T F with hCdef
  set Ψ := 1 + (τ : ℂ) • (X * L) with hΨdef
  set Ψ' := 1 + (τ : ℂ) • (K * L) with hΨ'def
  have hE : ∀ f, formLen E f ≤ nv f ∧ nv (L *ᵥ f) ≤ 2 * formLen E f := fun f =>
    formLen_energy hL hL1 (norm_nonneg Δ) hΔ1 hτ hτ1 f
  have half := fun (Y : Matrix n n ℂ) (c : ℝ) => nv_le_of_relNorm (E := E) (Y := Y) (c := c) fun f => (hE f).1
  have opn : ∀ (Y : Matrix n n ℂ) (c : ℝ), 0 ≤ c → (∀ w, nv (Y *ᵥ w) ≤ c * formLen E w) → ‖Y‖ ≤ c := fun Y c hc h =>
    norm_le_of_nv hc fun w => (h w).trans (mul_le_mul_of_nonneg_left (hE w).1 hc)
  have hF'half := half F' (A - 1) (by linarith) hKrel
  have hDhalf := half (C - F') δ hδ hCrel
  have hChalf : ∀ w, nv (C *ᵥ w) ≤ A * formLen E w := by
    have h : relNorm E C ≤ ENNReal.ofReal (A - 1 + δ) := by
      have h := QD.Lib.RelNorm.relNorm_add_le E F' (C - F')
      rw [add_sub_cancel] at h
      rw [ENNReal.ofReal_add (by linarith) hδ]
      exact h.trans (add_le_add hKrel hCrel)
    have h2 := half C (A - 1 + δ) (by linarith) h
    exact fun w => (h2.1 w).trans (mul_le_mul_of_nonneg_right (by linarith) (formLen_nonneg _ _))
  have hF'A : ∀ f, nv (F'ᴴ *ᵥ f) ≤ A * formLen E f := fun f =>
    (hF'half.2 f).trans (mul_le_mul_of_nonneg_right (by linarith) (formLen_nonneg _ _))
  have hF'n : ‖F'‖ ≤ A := (opn F' _ (by linarith) hF'half.1).trans (by linarith)
  have hDn : ‖C - F'‖ ≤ δ := opn _ _ hδ hDhalf.1
  have hCn : ‖C‖ ≤ A := opn _ _ hA0.le hChalf
  have hLn : ‖L‖ ≤ 1 := by
    refine norm_le_of_nv zero_le_one fun v => ?_
    have h := nv_cfc_mulVec_le (L := L) (fun x => x) (fun _ => 1) (fun x hx => by
      obtain ⟨h0, h1⟩ := mem_spectrum_Icc hL hL1 hx
      rwa [abs_of_nonneg h0, abs_one]) v
    have hsa : IsSelfAdjoint L := hL.isHermitian
    rw [cfc_id' ℝ L hsa, cfc_const_one ℝ L hsa, Matrix.one_mulVec] at h
    rwa [one_mul]
  -- `T⁻¹`
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  set Ti := T⁻¹ with hTidef
  have hTin : ‖Ti‖ ≤ 2 := by
    have h := (QD.Lib.Walk.isUnit_and_norm_inv_le (A := 1 - T) (a := 1) (q := t) (by rwa [norm_sub_rev])
      (by rw [norm_one]; linarith)).2
    rw [one_smul, sub_sub_cancel, norm_one] at h
    refine h.trans ?_
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hTi1 : ‖Ti - 1‖ ≤ 2 * t := by
    have h : Ti - 1 = Ti * (1 - T) := by rw [mul_sub, mul_one, hTidef, Matrix.nonsing_inv_mul _ hTd]
    rw [h]
    exact norm_mul_le_of hTin (by rwa [norm_sub_rev])
  set T2 := Tiᵀ with hT2def
  have hT2n : ‖T2‖ ≤ 2 := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hTin
  have hT21 : ‖T2 - 1‖ ≤ 2 * t := by
    have h : T2 - 1 = (Ti - 1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [h]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hTi1
  -- `F`, `Ψ`
  have hFF : F - F' = (T2 - 1) * C * Ti + C * (Ti - 1) + (C - F') := by
    have h : T2 * C * Ti = F := by
      have h1 : T2 * C = F * T := by
        rw [hCdef, comparisonC, mul_assoc Tᵀ, ← mul_assoc, hT2def, ← Matrix.transpose_mul, hTidef,
          Matrix.mul_nonsing_inv _ hTd, Matrix.transpose_one, one_mul]
      rw [h1, hTidef, Matrix.mul_nonsing_inv_cancel_right _ _ hTd]
    rw [← h]
    noncomm_ring
  have hFFn : ‖F - F'‖ ≤ 6 * A * (δ + t) := by
    rw [hFF]
    refine (norm_add₃_le).trans ?_
    have h1 : ‖(T2 - 1) * C * Ti‖ ≤ 2 * t * A * 2 := norm_mul_le_of (norm_mul_le_of hT21 hCn) hTin
    have h2 : ‖C * (Ti - 1)‖ ≤ A * (2 * t) := norm_mul_le_of hCn hTi1
    nlinarith [mul_le_mul_of_nonneg_right hA hδ, mul_nonneg hA0.le hδ, mul_nonneg hA0.le ht]
  have hΨd := (Matrix.isUnit_iff_isUnit_det _).1 hΨ
  have hΨ'd := (Matrix.isUnit_iff_isUnit_det _).1 hKΨ
  have recon : ∀ Y : Matrix n n ℂ, IsUnit (1 + (τ : ℂ) • (Y * L)).det →
      (1 + (τ : ℂ) • (Y * L)) * (1 - transfer S τ Y) = (τ : ℂ) • Y ∧
        (1 + (τ : ℂ) • (Y * L)) * (1 - (1 - transfer S τ Y) * L) = 1 := by
    intro Y hY
    have h : (1 + (τ : ℂ) • (Y * L)) * (1 - transfer S τ Y) = (τ : ℂ) • Y := by
      rw [transfer, ← hLdef, sub_sub_cancel, Matrix.mul_nonsing_inv_cancel_left _ _ hY]
    refine ⟨h, ?_⟩
    rw [mul_sub, mul_one, ← mul_assoc, h, Matrix.smul_mul, add_sub_cancel_right]
  obtain ⟨hΨF, hΨB⟩ := recon X hΨd
  obtain ⟨hΨF', hΨB'⟩ := recon K hΨ'd
  rw [← hΨdef, ← hFdef] at hΨF hΨB
  rw [← hΨ'def, hK] at hΨF' hΨB'
  have hB'n : ‖(1 - F') * L‖ ≤ 2 / 3 := by
    have h := norm_ref_le hL hL1 hτ hτ1 hβ hM
    rwa [hF'def, mixedEnergy, ← hLdef]
  obtain ⟨hΨn, hΨ'n, hPPn, hXKn⟩ := psi_bounds hτ hA hdt hκ hLn hFFn hF'n hB'n hΨF hΨB hΨF' hΨB'
  have href : (1 - (τ : ℂ) • (K * cplx S)) = F' + (1 - F') * L * Ψ' * F' := by
    have h := centredC_eq S hS τ K 1 hKΨ isUnit_one
    have h1 : comparisonC 1 (transfer S τ K) = F' := by
      rw [comparisonC, Matrix.transpose_one, one_mul, mul_one, hK]
    have h2 : centredC S τ K 1 = 1 - (τ : ℂ) • (K * cplx S) := by
      rw [centredC, transformS, sub_self, mul_zero, add_zero, Matrix.transpose_one, one_mul, mul_one]
    rwa [h1, h2, inv_one, Matrix.transpose_one, mul_one, mul_one, ← hLdef, ← hΨ'def] at h
  have hid : centredC S τ X T = C + (1 - C * Ti) * L * Ψ * T2 * C := centredC_eq S hS τ X T hΨ hT
  refine ⟨?_, hXKn⟩
  rw [hid, href]
  exact relNorm_exit_le hL.isHermitian (fun f => (hE f).2) hLn hA hδ ht hTin hTi1 hT2n hT21 hΨn hΨ'n hPPn hChalf hF'A
    hDhalf hCrel

theorem proof : QD.M1Recover.Stmt → QD.MixedReferenceClaim.Stmt → QD.WalkScalarClaim.Stmt → QD.WardPairClaim.Stmt →
    QD.M1Exit.Stmt := by
  intro HR HM HW _ cstar hc0 hc12 a b ha hab hb
  obtain ⟨cr, Cr, hcr, hCr, hrec⟩ := HR cstar hc0 hc12
  obtain ⟨cm, Cm, -, hCm, hmix⟩ := HM a b ha hab hb
  obtain ⟨cw, Cw, hcw, hCw, -, hwalk⟩ := HW a b ha hab hb
  set A : ℝ := Cm + 1 with hAdef
  have hA : 1 ≤ A := by linarith
  set c₁ : ℝ := 1 / (36 * A) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set c₀ : ℝ := min (min (c₁ / (Cr + 1)) (cw / 4)) (min cr 1) with hc₀
  set C0 : ℝ := 1000 * A ^ 3 with hC0
  have hC00 : 0 < C0 := by positivity
  set C : ℝ := (3 * C0 + 1 + Cw) * (Cr + 1) with hC
  have hc₀0 : 0 < c₀ :=
    lt_min (lt_min (div_pos hc₁0 (by linarith)) (by positivity)) (lt_min hcr one_pos)
  have hc₀1 : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀r : c₀ ≤ cr := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀w : c₀ ≤ cw / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀c : c₀ * (Cr + 1) ≤ c₁ :=
    (le_div_iff₀ (by linarith)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hc₀c1 : c₀ ≤ c₁ := (le_mul_of_one_le_right hc₀0.le (by linarith : (1 : ℝ) ≤ Cr + 1)).trans hc₀c
  have hCpos : 0 < C := mul_pos (by linarith) (by linarith)
  refine ⟨c₀, C, hc₀0, hCpos, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 s hs0 hs1 S 𝒬 τ
  have hτ : 0 < τ := sub_pos.2 hs1
  have hτ1 : τ ≤ 1 := sub_le_self 1 hs0
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, hSp, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) (cf := c) hnn hdeg
  have hS : (cplx S)ᵀ = cplx S := by
    ext x y
    simp only [cplx, Matrix.transpose_apply, Matrix.map_apply, S, QD.Lib.Walk.walkMatrix_symm y x]
  have hnorm : ∀ Y : Matrix Λ Λ ℂ, matOpNorm Y = ‖Y‖ := fun Y => (Matrix.cstar_norm_def Y).symm
  -- opposite signs, with explicit sizes of the two errors
  have opp : ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      let z₁ : ℂ := ⟨E₁, η⟩
      let z₂ : ℂ := ⟨E₂, -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
      let Δ : ℂ := specGap z₁ z₂
      let vs : ℂ := vStarPair m₁ m₂
      ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
        let T := transformT 𝒬 τ Δ vs v
        IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) → IsUnit T → ‖Δ‖ ≤ c₀ * τ →
        ∀ δ : ℝ, 0 ≤ δ →
          relNorm (energyForm S τ ‖Δ‖) (comparisonC T (transfer S τ X) - mixedEnergy S τ Δ vs) ≤
            ENNReal.ofReal δ →
          δ + ‖T - 1‖ ≤ c₁ →
          relNorm (energyForm S τ ‖Δ‖) (centredC S τ X T - (1 - (τ : ℂ) • (walkKernel S s m₁ m₂ * cplx S))) ≤
              ENNReal.ofReal (C0 * (δ + ‖T - 1‖)) ∧
            (τ + ‖Δ‖) * ‖X - walkKernel S s m₁ m₂‖ ≤ 2 * C0 * (δ + ‖T - 1‖) ∧
            distOpp S 𝒬 τ Δ vs v X (fun _ => vs) (walkKernel S s m₁ m₂) ≤
              ENNReal.ofReal ((3 * C0 + 1 + Cw) * (δ + ‖T - 1‖)) := by
    intro E₁ E₂ η hE₁ hE₂ hη hη1 z₁ z₂ m₁ m₂ Δ vs v X T hΨ hT hΔ δ hδ hCrel hsmall
    have hW := hwalk E₁ E₂ η hE₁ hE₂ hη hη1 true false s hs0 hs1.le
    simp only [ite_eq_left, Bool.false_eq_true, ite_false] at hW
    obtain ⟨-, -, hopp, -⟩ := hW
    obtain ⟨-, -, hre, hvsC, -⟩ := hopp trivial trivial
    change cw ≤ vs.re at hre
    change ‖vs‖ ≤ Cw at hvsC
    have hvs : cw ≤ ‖vs‖ := hre.trans (Complex.re_le_norm _)
    have hvs0 : 0 < ‖vs‖ := hcw.trans_le hvs
    have hΔτ : ‖Δ‖ ≤ τ := hΔ.trans (mul_le_of_le_one_left hτ.le hc₀1)
    have hβ : ‖Δ / vs‖ ≤ τ / 4 := by
      rw [norm_div, div_le_iff₀ hvs0]
      refine hΔ.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hc₀w hτ.le
      have h2 := mul_le_mul_of_nonneg_left hvs (by positivity : 0 ≤ τ / 4)
      linarith
    obtain ⟨-, hmat⟩ := hmix E₁ E₂ η hE₁ hE₂ hη hη1 s hs0 hs1
    obtain ⟨-, hKΨ, hM, htr, hKrel⟩ := hmat cstar hc0 hc12 Λ hΛ c hc hdeg
    have hKrel' : relNorm (energyForm S τ ‖Δ‖) (mixedEnergy S τ Δ vs) ≤ ENNReal.ofReal (A - 1) := by
      rw [hAdef, add_sub_cancel_right]
      exact hKrel
    obtain ⟨hb1, hb2⟩ := exit_bounds S hS hSp hL hτ hτ1 (hΔτ.trans hτ1) hβ hKΨ hM htr hA hKrel' hΨ hT hδ hCrel
      le_rfl hsmall
    set K := walkKernel S s m₁ m₂ with hKdef
    set t := ‖T - 1‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hdt : 0 ≤ δ + t := add_nonneg hδ ht0
    have hXK : (τ + ‖Δ‖) * ‖X - K‖ ≤ 2 * C0 * (δ + t) := by
      have h1 : (τ + ‖Δ‖) * ‖X - K‖ ≤ 2 * (τ * ‖X - K‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left hb2 zero_le_two)
    refine ⟨hb1, hXK, ?_⟩
    have hT1 : transformT 𝒬 τ Δ vs (fun _ => vs) = 1 := by
      simp only [transformT, sub_self, Matrix.diagonal_zero, zero_mul, smul_zero, add_zero]
    have hC1 : centredC S τ K 1 = 1 - (τ : ℂ) • (K * cplx S) := by
      rw [centredC, transformS, sub_self, mul_zero, add_zero, Matrix.transpose_one, one_mul, mul_one]
    have hdiag : ‖Matrix.diagonal (fun x => v x - vs) * 𝒬‖ ≤ (1 + Cw) * t := by
      have hne : Δ + τ * vs ≠ 0 := by
        have hvne : vs ≠ 0 := norm_pos_iff.1 hvs0
        have e : Δ + τ * vs = (Δ / vs + τ) * vs := by rw [add_mul, div_mul_cancel₀ _ hvne]
        rw [e]
        refine mul_ne_zero (fun h => ?_) hvne
        have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
        rw [norm_neg, Complex.norm_of_nonneg hτ.le] at h1
        linarith
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
      have e : Matrix.diagonal (fun x => v x - vs) * 𝒬 = ((Δ + τ * vs) / τ) • (T - 1) := by
        have h : T - 1 = ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (fun x => v x - vs) * 𝒬) := by
          change transformT 𝒬 τ Δ vs v - 1 = _
          rw [transformT, add_sub_cancel_left]
        have h1 : (Δ + τ * vs) / τ * (τ / (Δ + τ * vs)) = 1 := by
          rw [div_mul_div_cancel₀ hτc, div_self hne]
        rw [h, smul_smul, h1, one_smul]
      rw [e, norm_smul, ← ht]
      refine mul_le_mul_of_nonneg_right ?_ ht0
      rw [norm_div, Complex.norm_of_nonneg hτ.le, div_le_iff₀ hτ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_of_nonneg hτ.le]
      nlinarith [mul_le_mul_of_nonneg_left hvsC hτ.le]
    have h1 : ‖Matrix.diagonal (fun x => v x - vs) * 𝒬‖ ≤ (1 + Cw) * (δ + t) :=
      hdiag.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    unfold distOpp
    rw [hT1, hC1, hnorm, hnorm]
    refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal hXK)) hb1).trans ?_
    have h2 : 0 ≤ (1 + Cw) * (δ + t) := mul_nonneg (by linarith) hdt
    have h3 : 0 ≤ 2 * C0 * (δ + t) := mul_nonneg (by linarith) hdt
    have h4 : 0 ≤ C0 * (δ + t) := mul_nonneg hC00.le hdt
    rw [← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_add (add_nonneg h2 h3) h4]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hCC : 3 * C0 + 1 + Cw ≤ C := le_mul_of_one_le_right (by linarith) (by linarith)
  constructor
  · intro E₁ E₂ η hE₁ hE₂ hη hη1 z₁ z₂ m₁ m₂ Δ vs v X T 𝒞 Cτ _ hΨ hT
    refine ⟨centredC_eq S hS τ X T hΨ hT, fun hΔ hsmall => ?_⟩
    set r := relNorm (energyForm S τ ‖Δ‖) (𝒞 - mixedEnergy S τ Δ vs) with hr
    have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsmall)
    set δ := r.toReal with hδdef
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hrδ : r = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hrtop).symm
    rw [hnorm] at hsmall ⊢
    rw [hrδ, ← ENNReal.ofReal_add hδ0 (norm_nonneg _)] at hsmall ⊢
    have hsum : δ + ‖T - 1‖ ≤ c₁ := ((ENNReal.ofReal_le_ofReal_iff hc₀0.le).1 hsmall).trans hc₀c1
    have hdt : 0 ≤ δ + ‖T - 1‖ := add_nonneg hδ0 (norm_nonneg _)
    obtain ⟨h1, h2, h3⟩ := opp E₁ E₂ η hE₁ hE₂ hη hη1 v X hΨ hT hΔ δ hδ0 hrδ.le hsum
    rw [← ENNReal.ofReal_mul hCpos.le, hnorm]
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hdt)),
      ENNReal.ofReal_le_ofReal (h2.trans (mul_le_mul_of_nonneg_right (by linarith) hdt)),
      h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC hdt))⟩
  · intro E hE v X hv hX vs vc T m hWard hΨ hsmall
    have hE2 : -2 < E ∧ E < 2 := ⟨ha.trans_le hE.1, hE.2.trans_lt hb⟩
    have hsmallr : relError S τ T (cplx X) + ENNReal.ofReal (matOpNorm (T - 1)) ≤ ENNReal.ofReal cr :=
      hsmall.trans (ENNReal.ofReal_le_ofReal hc₀r)
    obtain ⟨hT, -, hbound, -⟩ :=
      hrec Λ hΛ c hc hdeg 𝒢 E hE2.1 hE2.2 s hs0 hs1 v X hv hX hWard hΨ hsmallr
    set r := relError S τ T (cplx X) with hr
    have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsmall)
    set ε := r.toReal with hεdef
    have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
    have hrε : r = ENNReal.ofReal ε := (ENNReal.ofReal_toReal hrtop).symm
    rw [hnorm] at hsmall ⊢
    rw [hrε, ← ENNReal.ofReal_add hε0 (norm_nonneg _)] at hsmall ⊢
    have hsum : ε + ‖T - 1‖ ≤ c₀ := (ENNReal.ofReal_le_ofReal_iff hc₀0.le).1 hsmall
    have hdt : 0 ≤ ε + ‖T - 1‖ := add_nonneg hε0 (norm_nonneg _)
    have hΔ : specGap ⟨E, 0⟩ ⟨E, -0⟩ = 0 := by rw [neg_zero, specGap, sub_self, zero_div]
    have hvs : vStarPair m (conj m) = vs := by
      change (m - conj m) / (2 * Complex.I) = ((m.im : ℝ) : ℂ)
      rw [Complex.sub_conj]
      push_cast
      field_simp
    have hmixed : mixedEnergy S τ 0 vs = energyForm S τ 0 := by
      simp only [mixedEnergy, energyForm, zero_div, add_zero, Complex.ofReal_zero, zero_smul, zero_add]
    change ENNReal.ofReal (τ * matOpNorm (cplx X - walkKernel S s m (conj m))) +
        relNorm (energyForm S τ 0) (comparisonC T (transfer S τ (cplx X)) - energyForm S τ 0) ≤
      ENNReal.ofReal Cr * (r + ENNReal.ofReal (matOpNorm (T - 1))) at hbound
    rw [hnorm (T - 1), hrε, ← ENNReal.ofReal_add hε0 (norm_nonneg _), ← ENNReal.ofReal_mul hCr.le] at hbound
    have hCrel := le_add_self.trans hbound
    have h := opp E E 0 hE hE le_rfl zero_le_one vc (cplx X)
    simp only [lt_irrefl, ite_false] at h
    rw [hΔ, hvs, norm_zero, hmixed] at h
    have hsum' : Cr * (ε + ‖T - 1‖) + ‖T - 1‖ ≤ c₁ := by
      have h1 := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ Cr + 1)
      nlinarith
    obtain ⟨-, -, h3⟩ := h hΨ hT (mul_nonneg hc₀0.le hτ.le) (Cr * (ε + ‖T - 1‖)) (mul_nonneg hCr.le hdt)
      hCrel hsum'
    rw [← ENNReal.ofReal_mul hCpos.le]
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hC, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    change Cr * (ε + ‖T - 1‖) + ‖T - 1‖ ≤ (Cr + 1) * (ε + ‖T - 1‖)
    linarith

end QD.M1Exit
