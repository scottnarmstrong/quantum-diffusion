module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Statements.M7.Paramchange
public import QD.Lib.BlockDecay
public import QD.Lib.BlockNorm
public import QD.Lib.Direction
public import QD.Lib.MatImPart
public import QD.Lib.ProfileBounds

/-!
# Corollary 12.2: the estimates on one input path

The blocks and the inverses of the diagonal imaginary parts at `s = 1 - h_*^{-2}`, the block
change from `s` to time one, and the change of the spectral parameter at `s`.
-/

public section

open scoped Matrix ComplexConjugate NNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.Twoheights

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### A diagonal imaginary part close to a positive one -/

lemma abs_re_dotProduct_le {m : Type*} [Fintype m] [DecidableEq m] (E : Matrix m m ℂ) (v : m → ℂ) :
    |(star v ⬝ᵥ (E *ᵥ v)).re| ≤ ‖E‖ * ∑ i, ‖v i‖ ^ 2 := by
  set w : EuclideanSpace ℂ m := WithLp.toLp 2 v with hw
  have h1 : star v ⬝ᵥ (E *ᵥ v) = inner ℂ w (Matrix.toEuclideanCLM (𝕜 := ℂ) E w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  have h2 : ∑ i, ‖v i‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2, Matrix.cstar_norm_def]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)).trans (le_of_eq ?_)
  ring

/-- If `P₀ ≥ c` and `‖P - P₀‖ ≤ c/2`, then `‖P⁻¹‖ ≤ 2/c`. -/
lemma norm_inv_le_of_near_posDef {m : Type*} [Fintype m] [DecidableEq m] (P P₀ : Matrix m m ℂ) {c : ℝ} (hc : 0 < c)
    (h0 : (P₀ - ((c : ℝ) : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) (hd : ‖P - P₀‖ ≤ c / 2) : ‖P⁻¹‖ ≤ (c / 2)⁻¹ := by
  have hq : ∀ v : m → ℂ, c / 2 * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
    intro v
    have hsum : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hvv : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h1 := (Complex.le_def.1 (h0.dotProduct_mulVec_nonneg v)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, hvv, Complex.zero_re] at h1
    have h2 := (abs_le.1 ((abs_re_dotProduct_le (P - P₀) v).trans (mul_le_mul_of_nonneg_right hd hsum))).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h2
    linarith
  have hu : IsUnit P := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
    have h1 : P *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
    have h2 := hq (v - w)
    rw [h1, dotProduct_zero, Complex.zero_re] at h2
    have h3 : ∑ i, ‖(v - w) i‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 (half_pos hc)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    funext i
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hu
  have hright : ((-Complex.I) • P) * (Complex.I • P⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv P hdet]
    simp
  have hA : IsUnit ((-Complex.I) • P) := IsUnit.of_mul_eq_one _ hright
  have h := QD.Lib.BlockDecay.norm_inv_le_of_neg_im ((-Complex.I) • P) hA (half_pos hc) fun v => by
    refine (hq v).trans (le_of_eq ?_)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp [Complex.mul_im]
  rw [Matrix.inv_eq_right_inv hright, norm_smul, Complex.norm_I, one_mul] at h
  exact h

/-! ### The path facts for one upper parameter -/

/-- What the event of Proposition 11.1 gives at one upper parameter `z = E + iη` on the input path `H`: solutions up to time
one,
the block changes, and (11.13). -/
@[expose] def PathFacts (S : Matrix Λ Λ ℝ) [Nonempty Λ] (H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sJ : ℝ≥0) (z : ℂ)
    (η J R C : ℝ) : Prop :=
  (∀ t : ℝ≥0, sJ ≤ t → t ≤ 1 → ∃ g, IsUpperSolution (H t) S t z g) ∧
  (∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 → ∀ g₁ g₂ : Λ → ℂ,
    IsUpperSolution (H s₁) S s₁ z g₁ → IsUpperSolution (H s₂) S s₂ z g₂ → ∀ x y : Λ,
      matOpNorm (block (shiftedResolvent (H s₂) S s₂ z g₂ - shiftedResolvent (H s₁) S s₁ z g₁) x y) ≤
          J ^ (0.00004 : ℝ) * heightLength (1 - s₁) η ^ (-(1 / 2 : ℝ)) ∧
        matOpNorm (block (shiftedResolvent (H s₂) S s₂ z g₂ - shiftedResolvent (H s₁) S s₁ z g₁) x y) ≤
          J ^ (-(1 / 4 : ℝ))) ∧
  ∀ t : ℝ≥0, sJ ≤ t → t ≤ 1 → ∀ g : Λ → ℂ, IsUpperSolution (H t) S t z g →
    IsUnit (1 - ((1 - t : ℝ) : ℂ) •
        (twoRes (shiftedResolvent (H t) S t z g) (shiftedResolvent (H t) S t z g) * cplx S)) ∧
      normInfInf (traceSolve S t (shiftedResolvent (H t) S t z g)) ≤ C * R ^ 10

/-! ### The numbers -/

/-- The conditions on `J` and `h = h_*` that the comparison uses. -/
structure Large (ν₀ C J h : ℝ) : Prop where
  one_le_J : 1 ≤ J
  J_le : J ≤ h
  sq_le : 2 * J ^ 2 ≤ h
  two_R : 2 * J ^ ν₀ ≤ h ^ (0.001 : ℝ)
  jac : C * (J ^ ν₀) ^ 10 ≤ h ^ (0.001 : ℝ)
  small : J ^ (-(1 / 4 : ℝ)) ≤ (J ^ ν₀)⁻¹ / 2
  small' : J ^ (-(1 / 4 : ℝ)) ≤ J ^ ν₀

lemma large_of {ν₀ C J h : ℝ} (hν0 : 0 < ν₀) (hν : ν₀ ≤ 10 ^ (-16 : ℝ)) (hJ2 : 2 ≤ J)
    (hJ : (max C 2) ^ (2000 : ℕ) ≤ J) (hh : 2 * J ^ 2 ≤ h) : Large ν₀ C J h := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJh : J ≤ h := by nlinarith
  have hν' : ν₀ ≤ 0.00001 := hν.trans (by
    rw [Real.rpow_neg (by norm_num), show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num)
  have hX : (0 : ℝ) ≤ max C 2 := le_trans (by norm_num) (le_max_right _ _)
  have hbig : max C 2 ≤ J ^ (0.0005 : ℝ) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hX _) hJ (by norm_num : (0 : ℝ) ≤ 0.0005)
    rwa [← Real.rpow_natCast_mul hX, show ((2000 : ℕ) : ℝ) * 0.0005 = 1 by norm_num, Real.rpow_one] at h1
  have hsplit : J ^ (0.0005 : ℝ) * J ^ (0.0005 : ℝ) ≤ h ^ (0.001 : ℝ) := by
    rw [← Real.rpow_add hJ0, show (0.0005 : ℝ) + 0.0005 = 0.001 by norm_num]
    exact Real.rpow_le_rpow hJ0.le hJh (by norm_num)
  have hR : J ^ ν₀ ≤ J ^ (0.0005 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have hR10 : (J ^ ν₀) ^ 10 ≤ J ^ (0.0005 : ℝ) := by
    rw [← Real.rpow_mul_natCast hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by push_cast; linarith)
  refine ⟨hJ1, hJh, hh, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul ((le_max_right C 2).trans hbig) hR (Real.rpow_nonneg hJ0.le _) (by positivity)).trans hsplit
  · exact (mul_le_mul ((le_max_left C 2).trans hbig) hR10 (by positivity) (by positivity)).trans hsplit
  · have h2 : 2 ≤ J ^ (1 / 4 - ν₀) :=
      ((le_max_right C 2).trans hbig).trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith))
    have h3 : J ^ (-(1 / 4 : ℝ)) * J ^ (1 / 4 - ν₀) = (J ^ ν₀)⁻¹ := by
      rw [← Real.rpow_add hJ0, ← Real.rpow_neg hJ0.le]
      ring_nf
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hJ0.le (-(1 / 4 : ℝ)))
    rw [h3] at h4
    linarith
  · exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)

/-- "From `s` to time one the block change for each parameter is at most `CJ^{0.00004} h_*^{-1/2} ≤ h_*^{-1/4}`". -/
lemma change_le {J h η : ℝ} (hJ1 : 1 ≤ J) (hh : 2 * J ^ 2 ≤ h) (hη0 : 0 ≤ η) (hη : η ≤ h ^ (-10 : ℝ)) :
    J ^ (0.00004 : ℝ) * heightLength (1 - timeOf h) η ^ (-(1 / 2 : ℝ)) ≤ h ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have h1 : 1 ≤ h := by nlinarith
  have h0 : 0 < h := by linarith
  have hτ : 1 - timeOf h = h ^ (-2 : ℝ) := by
    unfold timeOf
    ring
  have hη2 : η ≤ h ^ (-2 : ℝ) := hη.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have hτ0 : 0 < h ^ (-2 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hhgt : heightLength (1 - timeOf h) η ^ (-(1 / 2 : ℝ)) = (h ^ (-2 : ℝ) + η) ^ (1 / 4 : ℝ) := by
    rw [hτ, heightLength, ← Real.rpow_mul (by linarith)]
    norm_num
  have h2 : (h ^ (-2 : ℝ) + η) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * h ^ (-(1 / 2 : ℝ)) := by
    refine (Real.rpow_le_rpow (by linarith) (show _ ≤ 2 * h ^ (-2 : ℝ) by linarith) (by norm_num)).trans
      (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hτ0.le, ← Real.rpow_mul h0.le]
    norm_num
  have h3 : 2 ^ (1 / 4 : ℝ) * J ^ (0.00004 : ℝ) ≤ h ^ (1 / 4 : ℝ) := by
    have hJ2 : J ^ (0.00004 : ℝ) ≤ (J ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul hJ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left hJ2 (by positivity)).trans ?_
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hh (by norm_num)
  have h4 : h ^ (1 / 4 : ℝ) * h ^ (-(1 / 2 : ℝ)) = h ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add h0]
    norm_num
  rw [hhgt, ← h4]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm (J ^ (0.00004 : ℝ))]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-! ### The bounds at `s = 1 - h_*^{-2}` -/

/-- The input path stays Hermitian. -/
lemma isHermitian_path (S : Matrix Λ Λ ℝ) (w : CubeDirection Λ M → ℝ) {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : H₀.IsHermitian) : (H₀ + ∑ ι : CubeDirection Λ M, ((w ι : ℝ) : ℂ) • direction S ι).IsHermitian := by
  refine h.add ?_
  change (∑ ι : CubeDirection Λ M, ((w ι : ℝ) : ℂ) • direction S ι)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Matrix.conjTranspose_smul, (QD.Lib.Direction.isHermitian_direction S ι).eq, Complex.star_def, Complex.conj_ofReal]

variable [Nonempty Λ] {S : Matrix Λ Λ ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ s : ℝ≥0} {z : ℂ}
  {η ν₀ C J h Cpr Cemp μ : ℝ} {q₀ : ℕ} {𝒢 : Finpartition Λ}

/-- "By item (i) of Definition 10.2 and Proposition 11.6, the blocks and the inverses of the diagonal imaginary
parts have norm at most `2R`", with (11.13). -/
lemma bounds_at (hF : PathFacts S H sJ z η J (J ^ ν₀) C) (hL : Large ν₀ C J h) (hCpr : 0 ≤ Cpr)
    (hsJ : (sJ : ℝ) = timeOf J) (hInit : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 [z] (H sJ))
    (hs : sJ ≤ s) (hs1 : s ≤ 1) {g : Λ → ℂ} (hg : IsUpperSolution (H s) S s z g) :
    (∀ x y, matOpNorm (block (shiftedResolvent (H s) S s z g) x y) ≤ h ^ (0.001 : ℝ)) ∧
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H s) S s z g) x x))⁻¹ ≤ h ^ (0.001 : ℝ)) ∧
      normInfInf (traceSolve S s (shiftedResolvent (H s) S s z g)) ≤ h ^ (0.001 : ℝ) := by
  obtain ⟨-, -, gU, hsol, hcrude, -, -⟩ := hInit
  have hg0 := hsol z (List.mem_singleton_self z)
  rw [← hsJ] at hg0
  have hc := hcrude z (List.mem_singleton_self z)
  rw [← hsJ] at hc
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hL.one_le_J
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hchg : ∀ x y : Λ, ‖block (shiftedResolvent (H s) S s z g) x y -
      block (shiftedResolvent (H sJ) S sJ z (gU z)) x y‖ ≤ J ^ (-(1 / 4 : ℝ)) := fun x y =>
    (hF.2.1 sJ s le_rfl hs hs1 (gU z) g hg0 hg x y).2
  refine ⟨fun x y => ?_, fun x => ?_, (hF.2.2 s hs hs1 g hg).2.trans hL.jac⟩
  · have h0 : ‖block (shiftedResolvent (H sJ) S sJ z (gU z)) x y‖ ≤ J ^ ν₀ :=
      (hc.2.2 x y).trans (mul_le_of_le_one_right hR.le
        (QD.Lib.ProfileBounds.profile_le_one hCpr (Nat.cast_nonneg _) hJ0.le _ _))
    refine le_trans ?_ hL.two_R
    change ‖block (shiftedResolvent (H s) S s z g) x y‖ ≤ 2 * J ^ ν₀
    refine (norm_le_insert' _ (block (shiftedResolvent (H sJ) S sJ z (gU z)) x y)).trans ?_
    linarith [hchg x y, hL.small']
  · have hd : ‖matImPart (block (shiftedResolvent (H s) S s z g) x x) -
        matImPart (block (shiftedResolvent (H sJ) S sJ z (gU z)) x x)‖ ≤ (J ^ ν₀)⁻¹ / 2 := by
      have hlin : ∀ A B : Matrix (Fin M) (Fin M) ℂ, matImPart A - matImPart B = matImPart (A - B) := fun A B => by
        unfold matImPart
        rw [← smul_sub, Matrix.conjTranspose_sub]
        congr 1
        abel
      rw [hlin]
      exact (QD.Lib.MatImPart.norm_matImPart_le _).trans ((hchg x x).trans hL.small)
    have hinv := norm_inv_le_of_near_posDef _ _ (inv_pos.2 hR) (hc.2.1 x).1 hd
    refine le_trans (hinv.trans (le_of_eq ?_)) hL.two_R
    rw [inv_div, div_inv_eq_mul]

/-! ### The comparison -/

/-- The proof of Corollary 12.2 on one path: (12.1) at `s` and the two block changes from `s` to time one. The bounds
at `s` are needed only at the old parameter `z₁`. -/
lemma compare {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z₁ z₂ : ℂ} {η₁ η₂ μ₁ : ℝ} {𝒢₁ : Finpartition Λ}
    (hF₁ : PathFacts S H sJ z₁ η₁ J (J ^ ν₀) C) (hF₂ : PathFacts S H sJ z₂ η₂ J (J ^ ν₀) C)
    (hL : Large ν₀ C J h) (hCpr : 0 ≤ Cpr) (hsJ : (sJ : ℝ) = timeOf J) (hs : (s : ℝ) = timeOf h)
    (hI₁ : M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₁ 𝒢₁ [z₁] (H sJ))
    (h1pos : 0 < η₁) (h1le : η₁ ≤ h ^ (-10 : ℝ)) (h2pos : 0 < η₂) (h2le : η₂ ≤ h ^ (-10 : ℝ))
    (hpc : ∀ g₁ : Λ → ℂ, IsUpperSolution (H s) S (timeOf h) z₁ g₁ →
      IsUnit (1 - (tauOf h : ℂ) • (twoRes (shiftedResolvent (H s) S (timeOf h) z₁ g₁)
          (shiftedResolvent (H s) S (timeOf h) z₁ g₁) * cplx S)) →
      (∀ x y, matOpNorm (block (shiftedResolvent (H s) S (timeOf h) z₁ g₁) x y) ≤ h ^ (0.001 : ℝ)) →
      (∀ x, matOpNorm (matImPart (block (shiftedResolvent (H s) S (timeOf h) z₁ g₁) x x))⁻¹ ≤ h ^ (0.001 : ℝ)) →
      normInfInf (traceSolve S (timeOf h) (shiftedResolvent (H s) S (timeOf h) z₁ g₁)) ≤ h ^ (0.001 : ℝ) →
      ∀ g₂ : Λ → ℂ, IsUpperSolution (H s) S (timeOf h) z₂ g₂ → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (H s) S (timeOf h) z₂ g₂ -
          shiftedResolvent (H s) S (timeOf h) z₁ g₁) x y) ≤ h ^ (-7 : ℝ))
    {g₁ g₂ : Λ → ℂ} (hg₁ : IsUpperSolution (H 1) S 1 z₁ g₁) (hg₂ : IsUpperSolution (H 1) S 1 z₂ g₂) (x y : Λ) :
    matOpNorm (block (shiftedResolvent (H 1) S 1 z₁ g₁ - shiftedResolvent (H 1) S 1 z₂ g₂) x y) ≤
      3 * h ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hL.one_le_J
  have h1h : 1 ≤ h := hL.one_le_J.trans hL.J_le
  have hsJs : sJ ≤ s := by
    rw [← NNReal.coe_le_coe, hsJ, hs]
    unfold timeOf
    have := Real.rpow_le_rpow_of_nonpos hJ0 hL.J_le (by norm_num : (-2 : ℝ) ≤ 0)
    linarith
  have hs1 : s ≤ 1 := by
    rw [← NNReal.coe_le_coe, hs, NNReal.coe_one]
    unfold timeOf
    have := Real.rpow_nonneg (zero_le_one.trans h1h) (-2 : ℝ)
    linarith
  obtain ⟨a, ha⟩ := hF₁.1 s hsJs hs1
  obtain ⟨b, hb⟩ := hF₂.1 s hsJs hs1
  have hchg₁ := (hF₁.2.1 s 1 hsJs hs1 le_rfl a g₁ ha (by rwa [NNReal.coe_one]) x y).1
  have hchg₂ := (hF₂.2.1 s 1 hsJs hs1 le_rfl b g₂ hb (by rwa [NNReal.coe_one]) x y).1
  obtain ⟨hb1, hb2, hb3⟩ := bounds_at hF₁ hL hCpr hsJ hI₁ hsJs hs1 ha
  have hunit := (hF₁.2.2 s hsJs hs1 a ha).1
  rw [NNReal.coe_one, hs] at hchg₁ hchg₂
  rw [hs] at ha hb hb1 hb2 hb3 hunit
  have hτ : 1 - timeOf h = tauOf h := by
    unfold timeOf tauOf
    ring
  rw [hτ] at hunit
  have hmid := hpc a ha hunit hb1 hb2 hb3 b hb x y
  have h₁ := hchg₁.trans (change_le hL.one_le_J hL.sq_le h1pos.le h1le)
  have h₂ := hchg₂.trans (change_le hL.one_le_J hL.sq_le h2pos.le h2le)
  have h7 : h ^ (-7 : ℝ) ≤ h ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1h (by norm_num)
  set A := block (shiftedResolvent (H 1) S 1 z₁ g₁) x y
  set B := block (shiftedResolvent (H 1) S 1 z₂ g₂) x y
  set A' := block (shiftedResolvent (H s) S (timeOf h) z₁ a) x y
  set B' := block (shiftedResolvent (H s) S (timeOf h) z₂ b) x y
  change ‖A - A'‖ ≤ _ at h₁
  change ‖B - B'‖ ≤ _ at h₂
  change ‖B' - A'‖ ≤ _ at hmid
  change ‖A - B‖ ≤ _
  have htri : ‖A - B‖ ≤ ‖A - A'‖ + ‖B' - A'‖ + ‖B - B'‖ := by
    have e : A - B = (A - A') - (B' - A') - (B - B') := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

end QD.Twoheights
