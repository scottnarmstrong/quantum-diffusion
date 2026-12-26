module

public import QD.Statements.M11.PDecay
public import QD.Defs.M13.Solution
public import QD.Defs.M12.Coefficients
public import QD.Lib.DecayingSolution
public import QD.Lib.QuadOpNorm
public import QD.Lib.TestBounds

/-!
# `RowsContinuumClaim`: the continuum solution `Ψ_f` (§18.4)

`rowSolution D κ f` is the inverse Fourier transform (Mathlib's normalization) of `f̂ / (κ + 2π² wᵗDw)`. Hence
`ū = v_*Ψ_f` (by the uniqueness of the decaying solution, Proposition 16.2) and the bounds (18.16), from
`‖f̂(w)‖ ≤ C J^{4ν₁} (1+|w|)^{-6}`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Metric
open scoped Matrix FourierTransform ContDiff RealInnerProductSpace
open QD.Lib.DecayingSolution

namespace QD.RowsContinuumClaim

/-- The test `f` read as a complex function. -/
noncomputable def toC (f : R3 → ℝ) : R3 → ℂ := fun x => (f x : ℂ)

/-- The multiplier `F / (κ + 2π² wᵗDw)`. -/
noncomputable def mult (D : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℂ) (F : R3 → ℂ) (w : R3) : ℂ :=
  F w / (κ + ((2 * π ^ 2 * quadForm D w : ℝ) : ℂ))

lemma quadForm_smul (D : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (w : R3) : quadForm D (t • w) = t ^ 2 * quadForm D w := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma rowSolution_eq (D : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℂ) (f : R3 → ℝ) (u : R3) :
    rowSolution D κ f u = 𝓕 (mult D κ (𝓕 (toC f))) (-u) := by
  set H : R3 → ℂ := fun w => (Real.fourierChar (-⟪w, -u⟫) : ℂ) * mult D κ (𝓕 (toC f)) w with hH
  have e : ∀ ξ : R3, Complex.exp (Complex.I * (inner ℝ ξ u : ℂ)) * fourierR3 (toC f) ξ /
      (κ + (quadForm D ξ / 2 : ℝ)) = H ((2 * π)⁻¹ • ξ) := by
    intro ξ
    have h1 : (Real.fourierChar (-⟪(2 * π)⁻¹ • ξ, -u⟫) : ℂ) = Complex.exp (Complex.I * (inner ℝ ξ u : ℂ)) := by
      rw [Real.fourierChar_apply, inner_neg_right, neg_neg, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
    have h2 : 2 * π ^ 2 * quadForm D ((2 * π)⁻¹ • ξ) = quadForm D ξ / 2 := by
      rw [quadForm_smul]
      field_simp
    simp only [hH, mult, h1, h2, fourierR3_eq, mul_div_assoc]
  have h3 : 𝓕 (mult D κ (𝓕 (toC f))) (-u) = ∫ w, H w := by
    rw [Real.fourier_eq]
    rfl
  have h4 : rowSolution D κ f u = ((2 * π) ^ 3 : ℂ)⁻¹ * ∫ ξ, H ((2 * π)⁻¹ • ξ) := by
    unfold rowSolution
    exact congrArg _ (integral_congr_ae (Eventually.of_forall e))
  rw [h3, h4, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    Complex.real_smul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero))), one_mul]

lemma quadForm_bounds {D : Matrix (Fin 3) (Fin 3) ℝ} {lo hi : ℝ} (h : IsLoewnerBetween lo hi D) (w : R3) :
    lo * ‖w‖ ^ 2 ≤ quadForm D w := by
  have e : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq (w i)
  rw [e]
  exact (h w.ofLp).1

lemma quadForm_nonneg {D : Matrix (Fin 3) (Fin 3) ℝ} {lo hi : ℝ} (hlo : 0 < lo) (h : IsLoewnerBetween lo hi D)
    (w : R3) : 0 ≤ quadForm D w :=
  (mul_nonneg hlo.le (sq_nonneg _)).trans (quadForm_bounds h w)

lemma re_den (D : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℂ) (w : R3) :
    (κ + ((2 * π ^ 2 * quadForm D w : ℝ) : ℂ)).re = κ.re + 2 * π ^ 2 * quadForm D w := by
  rw [Complex.add_re, Complex.ofReal_re]

lemma le_norm_den_row {D : Matrix (Fin 3) (Fin 3) ℝ} {κ : ℂ} {w : R3} (hq : 0 ≤ quadForm D w) :
    κ.re ≤ ‖κ + ((2 * π ^ 2 * quadForm D w : ℝ) : ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [re_den]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hq)

/-! ### Decay of the transform of the test -/

lemma exists_bounds {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, IsTestFunctionWithin K (toC f) := by
  have hg : ContDiff ℝ ∞ (toC f) := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport (toC f) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : R3)
  have hb : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (toC f) x‖ ≤ C := fun k =>
    (hgc.iteratedFDeriv k).exists_bound_of_continuous
      ((hg.of_le (m := k) (by exact_mod_cast le_top)).continuous_iteratedFDeriv le_rfl)
  choose C hC using hb
  have hC0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hC k 0)
  have hsum : 0 ≤ ∑ k ∈ Finset.range 13, C k := Finset.sum_nonneg fun k _ => hC0 k
  refine ⟨max R (∑ k ∈ Finset.range 13, C k), hg, hR.trans (closedBall_subset_closedBall (le_max_left _ _)),
    fun k hk x => (hC k x).trans (le_trans ?_ (le_max_right _ _))⟩
  exact Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- `‖f̂(w)‖ ≤ C R³ B (1+|w|)^{-6}` for a test supported in `B(0, R)` with derivatives at most `B`. -/
lemma exists_fourier_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → ∀ R B : ℝ, 0 ≤ R →
    tsupport f ⊆ closedBall 0 R → (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ B) →
    ∀ w : R3, ‖𝓕 (toC f) w‖ ≤ C * (R ^ 3 * B) * ((1 + ‖w‖) ^ 6)⁻¹ := by
  set V := volume.real (closedBall (0 : R3) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨32 * 449 * V, by positivity, fun f hf R B hR hs hb w => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ((subset_tsupport f).trans hs)
  have hg : ContDiff ℝ ∞ (toC f) := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport (toC f) := hfc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hD : ∀ q : ℕ, ∀ v, ‖iteratedFDeriv ℝ q (toC f) v‖ = ‖iteratedFDeriv ℝ q f v‖ := fun q v =>
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := v) (n := ∞) hf.contDiffAt
      (by exact_mod_cast le_top)
  have hint := QD.Lib.TestBounds.integrable_pow_mul_iteratedFDeriv hg hgc
  have hle : ∀ q ≤ 12, ∫ v, ‖iteratedFDeriv ℝ q (toC f) v‖ ≤ R ^ 3 * B * V := by
    intro q hq
    have h1 := QD.Lib.TestBounds.integral_pow_mul_iteratedFDeriv_le_ball hg hR
      (show tsupport (toC f) ⊆ closedBall 0 R from
        (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f).trans hs)
      0 q (fun v => (hD q v).trans_le (hb q hq v))
    simpa only [pow_zero, one_mul, ← hV] using h1
  have key : ∀ n : ℕ, n ≤ 6 → ‖w‖ ^ n * ‖𝓕 (toC f) w‖ ≤ 2 ^ n * (((n : ℝ) + 1) * (R ^ 3 * B * V)) := by
    intro n hn
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := toC f) (K := 0) (N := 6) (k := 0) (n := n)
      (hg.of_le (by exact_mod_cast le_top)) (fun p q _ _ => hint p q) le_rfl (by exact_mod_cast hn) w
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans ?_
    have h1 : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (toC f) v‖ ≤ (n + 1) * (R ^ 3 * B * V) := by
      rw [Finset.sum_product, zero_add, Finset.sum_range_one]
      simp only [pow_zero, one_mul]
      refine (Finset.sum_le_card_nsmul _ _ (R ^ 3 * B * V) fun q hq => hle q ?_).trans_eq ?_
      · rw [Finset.mem_range] at hq
        omega
      · rw [Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, zero_add] at h1 ⊢
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h0 := key 0 (by norm_num)
  have h6 := key 6 le_rfl
  rw [pow_zero, one_mul] at h0
  norm_num only at h0 h6
  have h1 : (1 + ‖w‖) ^ 6 ≤ 32 * (1 + ‖w‖ ^ 6) := by
    have := add_pow_le zero_le_one (norm_nonneg w) 6
    norm_num at this
    exact this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖𝓕 (toC f) w‖ * (1 + ‖w‖) ^ 6 ≤ ‖𝓕 (toC f) w‖ * (32 * (1 + ‖w‖ ^ 6)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 32 * (‖𝓕 (toC f) w‖ + ‖w‖ ^ 6 * ‖𝓕 (toC f) w‖) := by ring
    _ ≤ 32 * (R ^ 3 * B * V + 64 * (7 * (R ^ 3 * B * V))) := by
        rw [one_mul, one_mul] at h0
        gcongr
    _ = 32 * 449 * V * (R ^ 3 * B) := by ring

/-! ### Moments of a function with decay of order six -/

/-- `∫ (1+|w|)^{-4}` over `ℝ³`. -/
noncomputable def mass4 : ℝ := ∫ w : R3, ((1 + ‖w‖) ^ 4)⁻¹

lemma mass4_nonneg : 0 ≤ mass4 := integral_nonneg fun _ => by positivity

lemma moment_le {G : R3 → ℂ} (hG : Continuous G) {K : ℝ} (hb : ∀ w, ‖G w‖ ≤ K * ((1 + ‖w‖) ^ 6)⁻¹) {k : ℕ}
    (hk : k ≤ 2) : Integrable (fun w => ‖w‖ ^ k * ‖G w‖) ∧ ∫ w, ‖w‖ ^ k * ‖G w‖ ≤ K * mass4 := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hb 0)
  have hle : ∀ w, ‖w‖ ^ k * ‖G w‖ ≤ K * ((1 + ‖w‖) ^ 4)⁻¹ := by
    intro w
    have h1 : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h2 : ‖w‖ ^ k ≤ (1 + ‖w‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k).trans (pow_le_pow_right₀ h1 hk)
    refine (mul_le_mul h2 (hb w) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, mul_inv]
    field_simp
  have hi : Integrable (fun w => ‖w‖ ^ k * ‖G w‖) := by
    refine ((QD.Lib.TestBounds.integrable_inv_one_add_norm_pow (by norm_num : 3 < 4)).const_mul K).mono' ((continuous_norm.pow k).mul hG.norm).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle w
  refine ⟨hi, ?_⟩
  rw [mass4, ← integral_const_mul]
  exact integral_mono hi ((QD.Lib.TestBounds.integrable_inv_one_add_norm_pow (by norm_num : 3 < 4)).const_mul K) hle

lemma norm_fourier_le_moment (G : R3 → ℂ) (y : R3) : ‖𝓕 G y‖ ≤ ∫ w, ‖w‖ ^ 0 * ‖G w‖ := by
  simp only [pow_zero, one_mul]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma norm_clm_le_sum (L : R3 →L[ℝ] ℂ) : ‖L‖ ≤ ∑ j : Fin 3, ‖L (EuclideanSpace.single j 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

/-! ### `ū = v_*Ψ_f` -/

/-- Clause (3): the decaying solution of the first equation of (16.5) at `ζ = κ/v` is `vΨ_f`, for `𝒟 = 2va/ρ`. -/
theorem solution_eq (hP : QD.PDecay.Stmt) (a : Matrix (Fin 3) (Fin 3) ℝ) (lo hi ρ v : ℝ) (κ : ℂ) (hs : a.IsSymm)
    (hlo : 0 < lo) (hL : IsLoewnerBetween lo hi a) (hρ : 0 < ρ) (hv : 0 < v) (hκ : 0 < κ.re) (f : R3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ub : R3 → ℂ)
    (hub : IsDecayingSolution a ρ (κ / v) (fun x => (f x : ℂ)) ub) (x : R3) :
    ub x = (v : ℂ) * rowSolution (diffusionMatrixOf v ρ a) κ f x := by
  have hζ : 0 < (κ / (v : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos hκ hv
  have hζρ : 0 < (κ / (v : ℂ) * (ρ : ℂ)).re := by
    rw [Complex.re_mul_ofReal]
    exact mul_pos hζ hρ
  have hq := quadForm_nonneg hlo hL
  have hpd : a.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hs
    rw [star_trivial]
    have h1 : 0 < dotProduct y y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hy (dotProduct_self_eq_zero.1 h.symm)
    exact lt_of_lt_of_le (mul_pos hlo h1) (hL y).1
  obtain ⟨K, hK⟩ := exists_bounds hf hc
  obtain ⟨_, _, hD⟩ := hP 0
  have huniq := (hD a ρ K hs hpd hρ (toC f) hK).1 (κ / v) hζ
  have hsol := isDecayingSolution_fourier (a := a) hq hζρ hK.1
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  refine (congrFun (huniq.unique hub hsol) x).trans ?_
  rw [rowSolution_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : symb a (κ / v * ρ) ρ (toC f) w = (v : ℂ) * mult (diffusionMatrixOf v ρ a) κ (𝓕 (toC f)) w := by
    have hq2 : quadForm (diffusionMatrixOf v ρ a) w = 2 * v / ρ * quadForm a w := by
      simp only [diffusionMatrixOf, quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
    have hden : κ + ((2 * π ^ 2 * quadForm (diffusionMatrixOf v ρ a) w : ℝ) : ℂ) ≠ 0 := by
      refine norm_pos_iff.1 (hκ.trans_le (le_norm_den_row ?_))
      rw [hq2]
      exact mul_nonneg (by positivity) (hq w)
    have hden' : (((4 * π ^ 2 * quadForm a w : ℝ) : ℂ) + κ / v * ρ) =
        (ρ : ℂ) / v * (κ + ((2 * π ^ 2 * quadForm (diffusionMatrixOf v ρ a) w : ℝ) : ℂ)) := by
      rw [hq2]
      push_cast
      field_simp
      ring
    rw [symb, mult, hden']
    field_simp
  simp only [e, Circle.smul_def, smul_eq_mul]
  ring

/-! ### (18.16) -/

lemma continuous_mult {D : Matrix (Fin 3) (Fin 3) ℝ} (hq : ∀ w, 0 ≤ quadForm D w) {κ : ℂ} (hκ : 0 < κ.re)
    {F : R3 → ℂ} (hF : Continuous F) : Continuous (mult D κ F) :=
  hF.div (continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_quadForm D))))
    fun w => norm_pos_iff.1 (hκ.trans_le (le_norm_den_row (hq w)))

/-- The bounds of (18.16) from the decay `‖F(w)‖ ≤ K (1+|w|)^{-6}` of the transform of the test. -/
lemma row_bounds {D : Matrix (Fin 3) (Fin 3) ℝ} {lo hi : ℝ} (hlo : 0 < lo) (hL : IsLoewnerBetween lo hi D)
    {κ : ℂ} {P : ℝ} (hP : 1 ≤ P) (hκ : P⁻¹ ≤ κ.re) {f : R3 → ℝ} (hF : Continuous (𝓕 (toC f))) {K : ℝ}
    (hK : ∀ w, ‖𝓕 (toC f) w‖ ≤ K * ((1 + ‖w‖) ^ 6)⁻¹) (u : R3) :
    DifferentiableAt ℝ (rowSolution D κ f) u ∧
    DifferentiableAt ℂ (fun κ' => rowSolution D κ' f u) κ ∧
    ‖rowSolution D κ f u‖ + ‖fderiv ℝ (rowSolution D κ f) u‖ + ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤
      (2 + 6 * π) * (K * mass4) * P ^ 2 ∧
    ∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      DifferentiableAt ℝ (fun t : ℝ => rowSolution (D + t • W) κ f u) 0 ∧
      ‖deriv (fun t : ℝ => rowSolution (D + t • W) κ f u) 0‖ ≤ 2 * π ^ 2 * (K * mass4) * P ^ 2 * matOpNorm W := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hκ0 : 0 < κ.re := (inv_pos.2 hP0).trans_le hκ
  have hinv : κ.re⁻¹ ≤ P := inv_le_of_inv_le₀ hP0 hκ
  have hq := quadForm_nonneg hlo hL
  set F := 𝓕 (toC f) with hFdef
  set w₀ : R3 → ℂ := fun w => κ + ((2 * π ^ 2 * quadForm D w : ℝ) : ℂ) with hw₀
  have hw₀c : Continuous w₀ :=
    continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_quadForm D)))
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have hA : 0 ≤ K * mass4 := mul_nonneg hK0 mass4_nonneg
  have hmF : ∀ k ≤ 2, Integrable (fun w => ‖w‖ ^ k * ‖F w‖) ∧ ∫ w, ‖w‖ ^ k * ‖F w‖ ≤ K * mass4 :=
    fun k hk => moment_le hF hK hk
  have hFi : Integrable F := by
    refine (integrable_norm_iff hF.aestronglyMeasurable).1 ?_
    simpa only [pow_zero, one_mul] using (hmF 0 (by norm_num)).1
  set m := mult D κ F with hm
  have hmc : Continuous m := continuous_mult hq hκ0 hF
  have hmb : ∀ w, ‖m w‖ ≤ P * K * ((1 + ‖w‖) ^ 6)⁻¹ := by
    intro w
    rw [hm, mult, norm_div, div_eq_inv_mul, mul_assoc P K]
    exact mul_le_mul ((inv_anti₀ hκ0 (le_norm_den_row (hq w))).trans hinv) (hK w) (norm_nonneg _) hP0.le
  have hmm : ∀ k ≤ 2, Integrable (fun w => ‖w‖ ^ k * ‖m w‖) ∧ ∫ w, ‖w‖ ^ k * ‖m w‖ ≤ P * (K * mass4) := by
    intro k hk
    rw [← mul_assoc]
    exact moment_le hmc hmb hk
  have hM : Moments m := ⟨hmc, fun k hk => (hmm k hk).1⟩
  have hfun : rowSolution D κ f = fun y => 𝓕 m (-y) := funext fun y => rowSolution_eq D κ f y
  have hval : ‖rowSolution D κ f u‖ ≤ P * (K * mass4) := by
    rw [rowSolution_eq]
    exact (norm_fourier_le_moment _ _).trans (hmm 0 (by norm_num)).2
  have hgrad : ‖fderiv ℝ (rowSolution D κ f) u‖ ≤ 6 * π * (P * (K * mass4)) := by
    have h1 : Integrable fun w => ‖w‖ * ‖m w‖ := by simpa only [pow_one] using (hmm 1 (by norm_num)).1
    have h2 : ∫ w, ‖w‖ * ‖m w‖ ≤ P * (K * mass4) := by simpa only [pow_one] using (hmm 1 (by norm_num)).2
    have hj : ∀ j : Fin 3, ‖fderiv ℝ (rowSolution D κ f) u (EuclideanSpace.single j 1)‖ ≤
        2 * π * (P * (K * mass4)) := by
      intro j
      rw [hfun, fderiv_fourier_neg hM.integrable h1]
      refine (norm_fourier_le_moment _ _).trans ?_
      simp only [pow_zero, one_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 two_pi_pos.le)
      rw [← integral_const_mul]
      refine integral_mono ?_ (h1.const_mul _) fun w => norm_dmul_le j m w
      simpa only [pow_zero, one_mul] using integrable_dmul j hmc 0 (by simpa only [zero_add, pow_one] using h1)
    refine (norm_clm_le_sum _).trans ((Finset.sum_le_sum fun j _ => hj j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- the derivative in `κ`
  have hinv2 : (κ.re ^ 2)⁻¹ ≤ P ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 hκ0).le hinv 2
  have hder : ∀ h : R3 → ℂ, Integrable (fun w => ‖F w‖ * ‖h w‖) →
      ‖𝓕 (fun w : R3 => (-(F w * h w) / w₀ w ^ 2 : ℂ)) (-u)‖ ≤ P ^ 2 * ∫ w, ‖F w‖ * ‖h w‖ := by
    intro h hi
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
      (Eventually.of_forall fun w => ?_)
    change ‖-(F w * h w) / w₀ w ^ 2‖ ≤ P ^ 2 * (‖F w‖ * ‖h w‖)
    rw [norm_div, norm_neg, norm_mul, norm_pow, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ((inv_anti₀ (pow_pos hκ0 2) ?_).trans hinv2) (by positivity)
    exact pow_le_pow_left₀ hκ0.le (le_norm_den_row (hq w)) 2
  have h1i : Integrable (fun w => ‖F w‖ * ‖(1 : ℂ)‖) := by simpa only [norm_one, mul_one] using hFi.norm
  have hkappa : HasDerivAt (fun κ' => rowSolution D κ' f u) (𝓕 (fun w : R3 => (-(F w * 1) / w₀ w ^ 2 : ℂ)) (-u)) κ := by
    have h := hasDerivAt_fourier_param (F := F) (h := fun _ => 1) (w := w₀) hF continuous_const hw₀c hFi h1i
      (half_pos hκ0) (half_pos hκ0) (fun z hz v => by
        rw [mem_ball_zero_iff] at hz
        have h1 := le_norm_den_row (κ := κ) (hq v)
        have h2 : κ.re ≤ (w₀ v).re := by
          rw [hw₀]
          simp only [re_den]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hq v))
        have h3 := (abs_le.1 (Complex.abs_re_le_norm z)).1
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [mul_one, Complex.add_re]
        linarith) (-u)
    have h' := HasDerivAt.comp_sub_const κ κ (by rw [sub_self]; exact h)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun κ' => ?_)
    change rowSolution D κ' f u = _
    rw [rowSolution_eq]
    refine congrArg (fun g : R3 → ℂ => 𝓕 g (-u)) (funext fun w => ?_)
    change F w / (κ' + _) = F w / (w₀ w + (κ' - κ) * 1)
    rw [hw₀]
    ring_nf
  have hkb : ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤ P ^ 2 * (K * mass4) := by
    rw [hkappa.deriv]
    refine (hder _ h1i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [norm_one, mul_one, pow_zero, one_mul] using (hmF 0 (by norm_num)).2
  refine ⟨?_, hkappa.differentiableAt, ?_, fun W => ?_⟩
  · rw [hfun]
    exact (contDiff_fourier_neg hM).differentiable two_ne_zero u
  · have hPP : P * (K * mass4) ≤ P ^ 2 * (K * mass4) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hP two_ne_zero) hA
    have h6 := mul_le_mul_of_nonneg_left hPP (show 0 ≤ 6 * π by positivity)
    linarith
  -- the derivative in the matrix
  set h : R3 → ℂ := fun w => ((2 * π ^ 2 * quadForm W w : ℝ) : ℂ) with hh
  have hhc : Continuous h := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_quadForm W))
  have hW0 : 0 ≤ matOpNorm W := norm_nonneg _
  have hqW : ∀ w, |quadForm W w| ≤ matOpNorm W * ‖w‖ ^ 2 := by
    intro w
    have e : ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => sq (w i)
    rw [e]
    exact QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm W w.ofLp
  have hFh : ∀ w, ‖F w‖ * ‖h w‖ ≤ 2 * π ^ 2 * matOpNorm W * (‖w‖ ^ 2 * ‖F w‖) := by
    intro w
    have h1 : ‖h w‖ ≤ 2 * π ^ 2 * (matOpNorm W * ‖w‖ ^ 2) := by
      rw [hh]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos pi_pos, Nat.abs_ofNat]
      exact mul_le_mul_of_nonneg_left (hqW w) (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq ?_
    ring
  have hFhi : Integrable (fun w => ‖F w‖ * ‖h w‖) := by
    refine ((hmF 2 le_rfl).1.const_mul (2 * π ^ 2 * matOpNorm W)).mono' (hF.norm.mul hhc.norm).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hFh w
  have hr : 0 < lo / (matOpNorm W + 1) := div_pos hlo (by linarith)
  have ht := hasDerivAt_fourier_param (F := F) (h := h) (w := w₀) hF hhc hw₀c hFi hFhi hκ0 hr (fun z hz v => by
    rw [mem_ball_zero_iff] at hz
    refine le_trans ?_ (Complex.re_le_norm _)
    have h1 : |z.re| * |quadForm W v| ≤ lo * ‖v‖ ^ 2 := by
      have h2 : |z.re| * matOpNorm W ≤ lo := by
        refine (mul_le_mul (((Complex.abs_re_le_norm z).trans hz.le)) (le_add_of_nonneg_right zero_le_one) hW0
          hr.le).trans_eq ?_
        rw [div_mul_cancel₀ _ (by linarith : matOpNorm W + 1 ≠ 0)]
      refine (mul_le_mul_of_nonneg_left (hqW v) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    rw [← abs_mul] at h1
    have h3 := (abs_le.1 (h1.trans (quadForm_bounds hL v))).1
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * π ^ 2 by positivity)
    have e : (w₀ v + z * h v).re = κ.re + 2 * π ^ 2 * quadForm D v + z.re * (2 * π ^ 2 * quadForm W v) := by
      rw [Complex.add_re, hh, Complex.re_mul_ofReal, hw₀]
      simp only [re_den]
    rw [e]
    linarith) (-u)
  have htR : HasDerivAt (fun t : ℝ => rowSolution (D + t • W) κ f u) (𝓕 (fun w : R3 => (-(F w * h w) / w₀ w ^ 2 : ℂ)) (-u)) 0 := by
    have h' := HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using ht)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change rowSolution (D + t • W) κ f u = _
    rw [rowSolution_eq]
    refine congrArg (fun g : R3 → ℂ => 𝓕 g (-u)) (funext fun w => ?_)
    have e : quadForm (D + t • W) w = quadForm D w + t * quadForm W w := by
      simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change F w / (κ + _) = F w / (w₀ w + (t : ℂ) * h w)
    rw [e, hw₀, hh]
    push_cast
    ring_nf
  refine ⟨htR.differentiableAt, ?_⟩
  rw [htR.deriv]
  refine (hder h hFhi).trans ?_
  have h1 : ∫ w, ‖F w‖ * ‖h w‖ ≤ 2 * π ^ 2 * matOpNorm W * (K * mass4) := by
    refine (integral_mono hFhi ((hmF 2 le_rfl).1.const_mul _) hFh).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hmF 2 le_rfl).2 (by positivity)
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg P)).trans_eq (by ring)

end QD.RowsContinuumClaim
