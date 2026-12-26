module

public import QD.Proofs.M5Block.Offset
public import QD.Proofs.M5Block.Core

/-!
# Step 2 of Lemma 9.8 on the real axis, and the assembled bound

Paper : for real `w = t` the offset `Ψ - tΦ` is Hermitian, deleting `-iε` in the denominator can only
decrease its modulus, and Cauchy–Schwarz with (9.15) ((9.22)), (9.18), (9.19) and the lower bound
of (9.21) bound `E|𝓛_ε(t)|^{1/8}` by a constant in which `ς(Ψ - tΦ)` cancels.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Matrix ENNReal ComplexOrder

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma ennreal_rpow_anti {x y : ℝ≥0∞} (h : x ≤ y) {z : ℝ} (hz : z ≤ 0) : y ^ z ≤ x ^ z := by
  calc y ^ z = (y ^ (-z))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
    _ ≤ (x ^ (-z))⁻¹ := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by linarith))
    _ = x ^ z := by rw [← ENNReal.rpow_neg, neg_neg]

lemma varsigma_scalar_le {c : ℂ} (hc : ‖c‖ ≤ 2) : varsigma (c • (1 : Matrix n n ℂ)) ≤ 2 ^ Fintype.card n :=
  varsigma_le_pow (by norm_num) fun v => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, nv_smul]
    exact mul_le_mul_of_nonneg_right hc (nv_nonneg v)

lemma rpow_cancel {a c A B D : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hA : 0 ≤ A) :
    (A * a) ^ (1 / 4 : ℝ) * B * (D * (c * a ^ 2) ^ (-(1 / 8) : ℝ)) =
      A ^ (1 / 4 : ℝ) * B * D * c ^ (-(1 / 8) : ℝ) := by
  rw [Real.mul_rpow hA ha.le, Real.mul_rpow hc (by positivity), ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  have h : a ^ (1 / 4 : ℝ) * a ^ ((((2 : ℕ) : ℝ)) * (-(1 / 8) : ℝ)) = 1 := by
    rw [← Real.rpow_add ha]
    norm_num
  calc A ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) * B * (D * (c ^ (-(1 / 8) : ℝ) * a ^ ((((2 : ℕ) : ℝ)) * (-(1 / 8) : ℝ))))
      = A ^ (1 / 4 : ℝ) * B * D * c ^ (-(1 / 8) : ℝ) * (a ^ (1 / 4 : ℝ) * a ^ ((((2 : ℕ) : ℝ)) * (-(1 / 8) : ℝ))) := by
        ring
    _ = A ^ (1 / 4 : ℝ) * B * D * c ^ (-(1 / 8) : ℝ) := by rw [h, mul_one]

/-- The constant of the lower bound of (9.21). -/
noncomputable def cOff (K c₁ : ℝ) (M : ℕ) : ℝ := c₁ / 2 * (1 / (16 * (max (opB K) 1) ^ 2)) ^ M

/-- The constant of Step 2 on the real axis. -/
noncomputable def constA (K c₁ G₂ G₃ : ℝ) (M : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((8 : ℝ) ^ M) ^ (1 / 4 : ℝ) * G₂ * G₃ * cOff K c₁ M ^ (-(1 / 8) : ℝ)) ^ (1 / 2 : ℝ)

/-- Step 2 on the real axis ((9.22) with (9.21)). -/
theorem lintegral_Lq_real_le {Ψ Φ : Matrix n n ℂ} (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) {s K c₁ G₂ G₃ : ℝ}
    (hK : 0 < K) (hM : 3 ≤ Fintype.card n) (hs : s ≠ 0) (hsK : s ^ 2 ≤ K / Fintype.card n) (hc₁ : 0 < c₁)
    (hG₂ : 0 ≤ G₂) (hG₃ : 0 ≤ G₃)
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (hmul : ∀ Z₁ Z₂ : Matrix n n ℂ, varsigma (Z₁ * Z₂) ≤ varsigma Z₁ * varsigma Z₂)
    (hadd : ∀ Z₁ Z₂ : Matrix n n ℂ, varsigma (Z₁ + Z₂) ≤ 2 ^ Fintype.card n * varsigma Z₁ * varsigma Z₂)
    (hGauss : ∫⁻ g, ENNReal.ofReal (varsigma (gue s g) ^ (1 / 4 : ℝ)) ∂noise n ≤ ENNReal.ofReal G₂)
    (hGroups : ∀ Y : Matrix n n ℂ, ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n ≤
      ENNReal.ofReal G₃ * (∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n) ^ (-(1 / 8) : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) :
    ∫⁻ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g t‖ ^ (1 / 8 : ℝ)) ∂noise n ≤ constA K c₁ G₂ G₃ (Fintype.card n) := by
  set M := Fintype.card n
  set Y : Matrix n n ℂ := Ψ - t • Φ with hYdef
  have hY : Y.IsHermitian := hΨ.sub (isHermitian_real_smul hΦ.isHermitian t)
  set a := varsigma Y
  have ha : 0 < a := varsigma_pos Y
  have hYg : ∀ g, (Y + gue s g).IsHermitian := fun g => hY.add (gue_isHermitian s g)
  set p1 : (n × n → ℝ) → ℂ := fun g => ((Y + gue s g) - (I * ε : ℂ) • (1 : Matrix n n ℂ) - I • 1).det with hp1
  set p2 : (n × n → ℝ) → ℂ := fun g => (Y + gue s g).det with hp2
  have hden_eq : ∀ g, denM Ψ Φ s ε g t = (Y + gue s g) - (I * ε : ℂ) • (1 : Matrix n n ℂ) := by
    intro g
    rw [denM, hYdef, Complex.coe_smul]
    abel
  have hc1 : Continuous p1 := Continuous.matrix_det (by have := continuous_gue (n := n) s; fun_prop)
  have hc2 : Continuous p2 := Continuous.matrix_det (by have := continuous_gue (n := n) s; fun_prop)
  -- pointwise comparison
  have hpt : ∀ g, ENNReal.ofReal (‖Lq Ψ Φ s ε g t‖ ^ (1 / 8 : ℝ)) ≤
      ‖p1 g‖ₑ ^ (1 / 8 : ℝ) * ‖p2 g‖ₑ ^ (-(1 / 8) : ℝ) := by
    intro g
    have hne := det_denM_ne_zero s g hΨ hΦ hε0 (w := t) (by simp)
    rw [hden_eq] at hne
    have hle : ‖p2 g‖ₑ ≤ ‖((Y + gue s g) - (I * ε : ℂ) • (1 : Matrix n n ℂ)).det‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_det_le_norm_det_sub_I (hYg g) ε)
    rw [Lq, hden_eq, ← enorm_div_rpow_eq hne _ (by norm_num), ENNReal.rpow_neg, ← div_eq_mul_inv,
      ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (ENNReal.div_le_div_left hle _) (by norm_num)
  -- Cauchy–Schwarz
  have hf : AEMeasurable (fun g => ‖p1 g‖ₑ ^ (1 / 8 : ℝ)) (noise n) :=
    (hc1.enorm.measurable.pow_const _).aemeasurable
  have hg : AEMeasurable (fun g => ‖p2 g‖ₑ ^ (-(1 / 8) : ℝ)) (noise n) :=
    (hc2.enorm.measurable.pow_const _).aemeasurable
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (noise n) Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hCS
  norm_num at hCS
  -- the numerator
  have hI1 : ∫⁻ g, ‖p1 g‖ₑ ^ (1 / 4 : ℝ) ∂noise n ≤
      ENNReal.ofReal (((8 : ℝ) ^ M * a) ^ (1 / 4 : ℝ)) * ENNReal.ofReal G₂ := by
    have hp : ∀ g, ‖p1 g‖ₑ ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (((8 : ℝ) ^ M * a) ^ (1 / 4 : ℝ)) * ENNReal.ofReal (varsigma (gue s g) ^ (1 / 4 : ℝ)) := by
      intro g
      have hmat : (Y + gue s g) - (I * ε : ℂ) • (1 : Matrix n n ℂ) - I • 1 =
          (Y + gue s g) + (-(I * ε) - I : ℂ) • (1 : Matrix n n ℂ) := by
        rw [sub_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      have hcn : ‖(-(I * ε) - I : ℂ)‖ ≤ 2 := by
        calc ‖(-(I * ε) - I : ℂ)‖ ≤ ‖-(I * ε)‖ + ‖I‖ := norm_sub_le _ _
          _ = ε + 1 := by
            rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
            ring
          _ ≤ 2 := by linarith
      have h1 : ‖p1 g‖ ≤ (8 : ℝ) ^ M * a * varsigma (gue s g) := by
        rw [hp1]
        simp only
        rw [hmat]
        have hv := varsigma_pos (gue s g)
        calc ‖((Y + gue s g) + (-(I * ε) - I : ℂ) • (1 : Matrix n n ℂ)).det‖
            ≤ varsigma ((Y + gue s g) + (-(I * ε) - I : ℂ) • (1 : Matrix n n ℂ)) := QD.Lib.DetBounds.norm_det_le_vs _
          _ ≤ 2 ^ M * varsigma (Y + gue s g) * varsigma ((-(I * ε) - I : ℂ) • (1 : Matrix n n ℂ)) := hadd _ _
          _ ≤ 2 ^ M * (2 ^ M * a * varsigma (gue s g)) * 2 ^ M := by
            gcongr
            · exact (varsigma_pos _).le
            · exact hadd _ _
            · exact varsigma_scalar_le hcn
          _ = (8 : ℝ) ^ M * a * varsigma (gue s g) := by
            rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
            ring
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← Real.mul_rpow (by positivity) (varsigma_pos _).le]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
      linarith [h1]
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hGauss
  -- the denominator
  have hI2 : ∫⁻ g, ‖p2 g‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n ≤
      ENNReal.ofReal G₃ * ENNReal.ofReal ((cOff K c₁ M * a ^ 2) ^ (-(1 / 8) : ℝ)) := by
    have hoff := lintegral_det_herm_ge hK hM hs hsK hc₁.le hfresh hmul hY
    have hcpos : 0 < cOff K c₁ M * a ^ 2 := by unfold cOff; positivity
    have := hGroups Y
    refine this.trans (mul_le_mul' le_rfl ?_)
    rw [← ENNReal.ofReal_rpow_of_pos hcpos]
    exact ennreal_rpow_anti hoff (by norm_num)
  refine (lintegral_mono hpt).trans (hCS.trans ?_)
  have hcpos : 0 ≤ cOff K c₁ M := by unfold cOff; positivity
  calc (∫⁻ g, ‖p1 g‖ₑ ^ (1 / 4 : ℝ) ∂noise n) ^ (1 / 2 : ℝ) * (∫⁻ g, ‖p2 g‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (((8 : ℝ) ^ M * a) ^ (1 / 4 : ℝ)) * ENNReal.ofReal G₂) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal G₃ * ENNReal.ofReal ((cOff K c₁ M * a ^ 2) ^ (-(1 / 8) : ℝ))) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hI1 (by norm_num)) (ENNReal.rpow_le_rpow hI2 (by norm_num))
    _ = constA K c₁ G₂ G₃ M := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), constA,
          rpow_cancel ha hcpos (by positivity)]

/-- The full fresh block: `‖det(Y + H)‖²_{L²} ≥ c₁`. -/
lemma lintegral_det_sq_ge {s c₁ : ℝ}
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (Y : Matrix n n ℂ) : ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n := by
  set e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have := hfresh _ e.symm.toEmbedding (Y.submatrix e.symm e.symm)
  refine this.trans (le_of_eq (lintegral_congr fun g => ?_))
  have : (gue s g).submatrix e.symm.toEmbedding e.symm.toEmbedding + Y.submatrix e.symm e.symm =
      (Y + gue s g).submatrix e.symm e.symm := by
    rw [Matrix.submatrix_add, add_comm]
    rfl
  rw [this, Matrix.det_submatrix_equiv_self]

/-- The limiting denominator is nonzero almost surely (proof of Lemma 9.8). -/
lemma ae_det_ne_zero {s c₁ G₃ : ℝ} (hc₁ : 0 < c₁)
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (hGroups : ∀ Y : Matrix n n ℂ, ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n ≤
      ENNReal.ofReal G₃ * (∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n) ^ (-(1 / 8) : ℝ))
    (Y : Matrix n n ℂ) : ∀ᵐ g ∂noise n, (Y + gue s g).det ≠ 0 := by
  have hL2 := lintegral_det_sq_ge hfresh Y
  have hfin : ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hGroups Y)
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (ennreal_rpow_anti hL2 (by norm_num)))
    rw [ENNReal.ofReal_rpow_of_pos hc₁]
    exact ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (fun g => ‖(Y + gue s g).det‖ₑ ^ (-(1 / 4) : ℝ)) (noise n) :=
    ((Continuous.matrix_det (by have := continuous_gue (n := n) s; fun_prop)).enorm.measurable.pow_const
      _).aemeasurable
  filter_upwards [ae_lt_top' hmeas hfin] with g hg h0
  rw [h0, enorm_zero, ENNReal.zero_rpow_of_neg (by norm_num)] at hg
  exact lt_irrefl _ hg

/-- The bound of (9.20) for the model law on `n`, from the inputs in the form used here. -/
theorem lintegral_block_model {Ψ Φ : Matrix n n ℂ} (hΨ : Ψ.IsHermitian) (hΦ : Φ.PosSemidef) {s K c₁ G₂ G₃ : ℝ}
    (hK : 0 < K) (hM : 3 ≤ Fintype.card n) (hs : s ≠ 0) (hsK : s ^ 2 ≤ K / Fintype.card n) (hc₁ : 0 < c₁)
    (hG₂ : 0 ≤ G₂) (hG₃ : 0 ≤ G₃)
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (hmul : ∀ Z₁ Z₂ : Matrix n n ℂ, varsigma (Z₁ * Z₂) ≤ varsigma Z₁ * varsigma Z₂)
    (hadd : ∀ Z₁ Z₂ : Matrix n n ℂ, varsigma (Z₁ + Z₂) ≤ 2 ^ Fintype.card n * varsigma Z₁ * varsigma Z₂)
    (hGauss : ∫⁻ g, ENNReal.ofReal (varsigma (gue s g) ^ (1 / 4 : ℝ)) ∂noise n ≤ ENNReal.ofReal G₂)
    (hGroups : ∀ Y : Matrix n n ℂ, ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (-(1 / 4) : ℝ) ∂noise n ≤
      ENNReal.ofReal G₃ * (∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n) ^ (-(1 / 8) : ℝ)) :
    ∫⁻ g, (‖(Ψ + gue s g - I • Φ - I • (1 : Matrix n n ℂ)).det‖ₑ / ‖(Ψ + gue s g - I • Φ).det‖ₑ) ^ (1 / 8 : ℝ)
      ∂noise n ≤ constA K c₁ G₂ G₃ (Fintype.card n) := by
  refine lintegral_block_le hΨ hΦ s (fun ε hε0 hε1 t => lintegral_Lq_real_le hΨ hΦ hK hM hs hsK hc₁ hG₂ hG₃ hfresh
    hmul hadd hGauss hGroups hε0 hε1 t) ?_
  filter_upwards [ae_det_ne_zero hc₁ hfresh hGroups (Ψ - I • Φ)] with g hg
  rwa [show Ψ + gue s g - I • Φ = Ψ - I • Φ + gue s g by abel]

end QD.M5Block
