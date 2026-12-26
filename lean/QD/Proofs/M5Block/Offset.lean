module

public import QD.Proofs.M5Block.Block

/-!
# Step 1 of Lemma 9.8: the lower bound of (9.21)

Paper proof of Lemma 9.8: `‖det(Ψ + H'_{xx})‖_{L²} ≥ e^{-CM} ς(Ψ)`. We diagonalize `Ψ` by unitary invariance, let `𝓘` be
the indices with `|λ_j(Ψ)| > 2b`, use the event `‖H_{𝓘𝓘}‖ ≤ b` (probability at least `1/2`), and the Schur determinant with
a fresh Gaussian block on the other `q` coordinates, whose squared `L²` norm is at least `e^{-CM}` (the hypothesis `hfresh`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
lemma gue_mix_of_not (s : ℝ) (S : Finset n) (g g' : n × n → ℝ) {a b : n} (h : a ∉ S ∨ b ∉ S) :
    gue s (mix S g g') a b = gue s g' a b := by
  have h1 : ¬(a ∈ S ∧ b ∈ S) := by tauto
  have h2 : ¬(b ∈ S ∧ a ∈ S) := by tauto
  rw [gue_apply, gue_apply]
  simp only [mix, h1, h2, ite_false]

omit [Fintype n] in
lemma gue_mix_of_mem (s : ℝ) (S : Finset n) (g g' : n × n → ℝ) {a b : n} (ha : a ∈ S) (hb : b ∈ S) :
    gue s (mix S g g') a b = gue s g a b := by
  rw [gue_apply, gue_apply]
  simp only [mix, ha, hb, and_self, ite_true]

lemma continuous_det_add_gue (s : ℝ) (Y : Matrix n n ℂ) : Continuous fun g : n × n → ℝ => (Y + gue s g).det :=
  Continuous.matrix_det (continuous_const.add (continuous_gue (n := n) s))

/-- The diagonal case of Step 1. -/
theorem lintegral_det_diag_ge {K c₁ s : ℝ} (hK : 0 < K) (hM : 3 ≤ Fintype.card n) (hs : s ≠ 0)
    (hsK : s ^ 2 ≤ K / Fintype.card n) (hc₁ : 0 ≤ c₁)
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (lam : n → ℝ) :
    ENNReal.ofReal (c₁ / 2 * (1 / (16 * (max (opB K) 1) ^ 2)) ^ Fintype.card n * (∏ a, max 1 |lam a|) ^ 2) ≤
      ∫⁻ g, ‖(Matrix.diagonal (fun a => (lam a : ℂ)) + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n := by
  set B := max (opB K) 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hBop : opB K ≤ B := le_max_left _ _
  set L : Finset n := Finset.univ.filter fun a => 2 * B < |lam a| with hL
  set D : Matrix n n ℂ := Matrix.diagonal fun a => (lam a : ℂ) with hD
  set S := compL L with hS
  set e := embS L with he
  set E := goodL s B L with hE
  set cL : ℝ := (1 / 2) ^ Fintype.card L * ∏ l : L, |lam l| with hcL
  have hcL0 : 0 < cL := by
    refine mul_pos (by positivity) (Finset.prod_pos fun l _ => ?_)
    have := (Finset.mem_filter.1 l.2).2
    linarith
  have hS_iff : ∀ a, a ∈ S ↔ a ∉ L := fun a => by simp [hS]
  have hLS : ∀ l : L, (l : n) ∉ S := fun l => (hS_iff l).not.2 (not_not.2 l.2)
  -- the block on `L` is bounded below on the event
  have hAge : ∀ g' ∈ E, cL ≤ ‖((D + gue s g').submatrix ((↑) : L → n) ((↑) : L → n)).det‖ := by
    intro g' hg'
    have hsub : (D + gue s g').submatrix ((↑) : L → n) ((↑) : L → n) =
        Matrix.diagonal (fun l : L => (lam l : ℂ)) + (gue s g').submatrix ((↑) : L → n) ((↑) : L → n) := by
      ext l l'
      simp only [hD, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Subtype.ext_iff]
    rw [hsub]
    exact det_block_ge hB0 (fun l => (Finset.mem_filter.1 l.2).2.le) hg'
  -- the Schur factorization under the splitting of the noise
  have hfac : ∀ g' ∈ E, ∀ g, (D + gue s (mix S g g')).det =
      ((D + gue s g').submatrix ((↑) : L → n) ((↑) : L → n)).det * ((gue s g).submatrix e e +
        (D.submatrix e e - (D + gue s g').submatrix e ((↑) : L → n) *
          ((D + gue s g').submatrix ((↑) : L → n) ((↑) : L → n))⁻¹ *
            (D + gue s g').submatrix ((↑) : L → n) e)).det := by
    intro g' hg' g
    have eA : (D + gue s (mix S g g')).submatrix ((↑) : L → n) ((↑) : L → n) =
        (D + gue s g').submatrix ((↑) : L → n) ((↑) : L → n) := by
      ext l l'
      simp only [Matrix.submatrix_apply, Matrix.add_apply]
      rw [gue_mix_of_not s S g g' (Or.inl (hLS l))]
    have e12 : (D + gue s (mix S g g')).submatrix ((↑) : L → n) e = (D + gue s g').submatrix ((↑) : L → n) e := by
      ext l i
      simp only [Matrix.submatrix_apply, Matrix.add_apply]
      rw [gue_mix_of_not s S g g' (Or.inl (hLS l))]
    have e21 : (D + gue s (mix S g g')).submatrix e ((↑) : L → n) = (D + gue s g').submatrix e ((↑) : L → n) := by
      ext i l
      simp only [Matrix.submatrix_apply, Matrix.add_apply]
      rw [gue_mix_of_not s S g g' (Or.inr (hLS l))]
    have e22 : (D + gue s (mix S g g')).submatrix e e = D.submatrix e e + (gue s g).submatrix e e := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.add_apply]
      rw [gue_mix_of_mem s S g g' ((hS_iff _).2 (embS_not_mem L i)) ((hS_iff _).2 (embS_not_mem L j))]
    have hne : ((D + gue s (mix S g g')).submatrix ((↑) : L → n) ((↑) : L → n)).det ≠ 0 := by
      rw [eA]
      intro h0
      have := hAge g' hg'
      rw [h0, norm_zero] at this
      linarith
    rw [det_schur L (D + gue s (mix S g g')) hne, eA, e12, e21, e22]
    congr 2
    abel
  -- integration in two steps
  have hmeas : Measurable fun g : n × n → ℝ => ‖(D + gue s g).det‖ₑ ^ (2 : ℝ) :=
    ((continuous_det_add_gue s D).enorm.measurable).pow_const _
  rw [lintegral_eq_lintegral_mix S hmeas]
  have hinner : ∀ g', E.indicator (fun _ => ENNReal.ofReal (cL ^ 2) * ENNReal.ofReal c₁) g' ≤
      ∫⁻ g, ‖(D + gue s (mix S g g')).det‖ₑ ^ (2 : ℝ) ∂noise n := by
    intro g'
    by_cases hg' : g' ∈ E
    · rw [Set.indicator_of_mem hg']
      simp_rw [hfac g' hg', enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)]
      refine mul_le_mul' ?_ (hfresh _ e _)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hcL0.le (hAge g' hg') 2
    · rw [Set.indicator_of_notMem hg']
      exact bot_le
  refine le_trans ?_ (lintegral_mono hinner)
  rw [lintegral_indicator_const (measurableSet_goodL s B L)]
  have hhalf := half_le_noise_goodL hK hM hs hsK hBop L
  refine le_trans ?_ (mul_le_mul' le_rfl hhalf)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the comparison of constants
  set M := Fintype.card n
  have hLM : Fintype.card L ≤ M := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ L
  have hprodL : ∏ l : L, |lam l| = ∏ a ∈ L, |lam a| := Finset.prod_coe_sort L (fun a => |lam a|)
  have hsplit : ∏ a, max 1 |lam a| ≤ (∏ a ∈ L, |lam a|) * (2 * B) ^ M := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => 2 * B < |lam a|)]
    refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun a ha => ?_)) ?_ (Finset.prod_nonneg fun a _ =>
      zero_le_one.trans (le_max_left _ _)) (Finset.prod_nonneg fun a _ => abs_nonneg _)
    · have := (Finset.mem_filter.1 ha).2
      exact max_eq_right (by linarith)
    · calc ∏ a ∈ Finset.univ.filter (fun a => ¬2 * B < |lam a|), max 1 |lam a|
          ≤ ∏ _a ∈ Finset.univ.filter (fun a => ¬2 * B < |lam a|), (2 * B) := by
            refine Finset.prod_le_prod₀ (fun a _ => zero_le_one.trans (le_max_left _ _)) fun a ha => ?_
            have := (Finset.mem_filter.1 ha).2
            exact max_le (by linarith) (le_of_not_gt this)
        _ = (2 * B) ^ (Finset.univ.filter (fun a => ¬2 * B < |lam a|)).card := Finset.prod_const _
        _ ≤ (2 * B) ^ M := pow_le_pow_right₀ (by linarith) (Finset.card_le_univ _)
  have hPL : 0 ≤ ∏ a ∈ L, |lam a| := Finset.prod_nonneg fun a _ => abs_nonneg _
  have hmax0 : 0 ≤ ∏ a, max 1 |lam a| := Finset.prod_nonneg fun a _ => zero_le_one.trans (le_max_left _ _)
  have hsq : (∏ a, max 1 |lam a|) ^ 2 ≤ (∏ a ∈ L, |lam a|) ^ 2 * (4 * B ^ 2) ^ M := by
    calc (∏ a, max 1 |lam a|) ^ 2 ≤ ((∏ a ∈ L, |lam a|) * (2 * B) ^ M) ^ 2 := pow_le_pow_left₀ hmax0 hsplit 2
      _ = (∏ a ∈ L, |lam a|) ^ 2 * (4 * B ^ 2) ^ M := by rw [mul_pow, ← pow_mul, mul_comm M 2, pow_mul]; ring
  have hq : (1 / 4 : ℝ) ^ M ≤ (1 / 2) ^ Fintype.card L * (1 / 2) ^ Fintype.card L := by
    rw [← mul_pow, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hLM
  have hB2 : 0 < 16 * B ^ 2 := by positivity
  have key : (1 / (16 * B ^ 2)) ^ M * (∏ a, max 1 |lam a|) ^ 2 ≤ cL ^ 2 := by
    calc (1 / (16 * B ^ 2)) ^ M * (∏ a, max 1 |lam a|) ^ 2
        ≤ (1 / (16 * B ^ 2)) ^ M * ((∏ a ∈ L, |lam a|) ^ 2 * (4 * B ^ 2) ^ M) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (1 / 4) ^ M * (∏ a ∈ L, |lam a|) ^ 2 := by
          rw [← mul_assoc, mul_comm _ ((∏ a ∈ L, |lam a|) ^ 2), mul_assoc, ← mul_pow]
          rw [show 1 / (16 * B ^ 2) * (4 * B ^ 2) = 1 / 4 by field_simp; ring]
          ring
      _ ≤ (1 / 2) ^ Fintype.card L * (1 / 2) ^ Fintype.card L * (∏ a ∈ L, |lam a|) ^ 2 :=
          mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      _ = cL ^ 2 := by rw [hcL, hprodL]; ring
  calc c₁ / 2 * (1 / (16 * B ^ 2)) ^ M * (∏ a, max 1 |lam a|) ^ 2
      = c₁ / 2 * ((1 / (16 * B ^ 2)) ^ M * (∏ a, max 1 |lam a|) ^ 2) := by ring
    _ ≤ c₁ / 2 * cL ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = cL ^ 2 * c₁ * (1 / 2) := by ring

lemma nv_unitary_mulVec {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) : nv (U *ᵥ v) = nv v := by
  have h : nv (U *ᵥ v) ^ 2 = nv v ^ 2 := by
    rw [nv_sq, nv_sq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  exact (pow_left_inj₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 h

lemma varsigma_unitary_le {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : varsigma U ≤ 1 := by
  have := varsigma_le_pow (A := U) le_rfl fun v => by rw [one_mul, nv_unitary_mulVec hU]
  rwa [one_pow] at this

/-- Step 1 of Lemma 9.8 (the lower bound of (9.21), proof of Lemma 9.8) for a Hermitian offset. -/
theorem lintegral_det_herm_ge {K c₁ s : ℝ} (hK : 0 < K) (hM : 3 ≤ Fintype.card n) (hs : s ≠ 0)
    (hsK : s ^ 2 ≤ K / Fintype.card n) (hc₁ : 0 ≤ c₁)
    (hfresh : ∀ (k : ℕ) (e : Fin k ↪ n) (F : Matrix (Fin k) (Fin k) ℂ),
      ENNReal.ofReal c₁ ≤ ∫⁻ g, ‖((gue s g).submatrix e e + F).det‖ₑ ^ (2 : ℝ) ∂noise n)
    (hmul : ∀ Z₁ Z₂ : Matrix n n ℂ, varsigma (Z₁ * Z₂) ≤ varsigma Z₁ * varsigma Z₂)
    {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    ENNReal.ofReal (c₁ / 2 * (1 / (16 * (max (opB K) 1) ^ 2)) ^ Fintype.card n * varsigma Y ^ 2) ≤
      ∫⁻ g, ‖(Y + gue s g).det‖ₑ ^ (2 : ℝ) ∂noise n := by
  set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU1 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hY.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hY.eigenvectorUnitary.2
  set lam := hY.eigenvalues
  set D : Matrix n n ℂ := Matrix.diagonal fun a => (lam a : ℂ) with hD
  have hYe : Y = U * D * Uᴴ := by
    conv_lhs => rw [hY.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [Matrix.star_eq_conjTranspose]
    rfl
  have hconj : ∀ G : Matrix n n ℂ, (Y + G).det = (D + Uᴴ * G * U).det := by
    intro G
    have e1 : D + Uᴴ * G * U = Uᴴ * (Y + G) * U := by
      rw [hYe, Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.mul_assoc, hU2, Matrix.mul_one]
    rw [e1, Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc, ← Matrix.det_mul, hU2, Matrix.det_one,
      mul_one]
  have hf : Measurable fun X : Matrix n n ℂ => ‖(D + X).det‖ₑ ^ (2 : ℝ) :=
    (Continuous.matrix_det (continuous_const.add continuous_id)).enorm.measurable.pow_const _
  simp_rw [hconj]
  rw [lintegral_conj_gue hU1 s hf]
  refine le_trans ?_ (lintegral_det_diag_ge hK hM hs hsK hc₁ hfresh lam)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hle : varsigma Y ≤ ∏ a, max 1 |lam a| := by
    have h1 : varsigma D = ∏ a, max 1 |lam a| := by
      rw [hD, varsigma_diagonal]
      simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [hYe]
    calc varsigma (U * D * Uᴴ) ≤ varsigma (U * D) * varsigma Uᴴ := hmul _ _
      _ ≤ (varsigma U * varsigma D) * 1 := by
          refine mul_le_mul (hmul _ _) (varsigma_unitary_le (by rw [Matrix.conjTranspose_conjTranspose]; exact hU1))
            (varsigma_pos _).le (mul_nonneg (varsigma_pos _).le (varsigma_pos _).le)
      _ ≤ (1 * varsigma D) * 1 := by
          gcongr
          · exact (varsigma_pos _).le
          · exact varsigma_unitary_le hU2
      _ = ∏ a, max 1 |lam a| := by rw [one_mul, mul_one, h1]
  exact pow_le_pow_left₀ (varsigma_pos _).le hle 2

end QD.M5Block
