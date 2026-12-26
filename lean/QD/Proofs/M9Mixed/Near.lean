module

public import QD.Defs.M9.Event
public import QD.Lib.ContinuationInverses
public import QD.Lib.MscLipschitz
public import QD.Lib.WalkKernelReal
public import QD.Lib.Walk
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.HeightLength

/-!
# The semicircle values and the walk kernels at the nearby parameters, and the same-sign error
(Lemma 14.23)
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9Mixed

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The lower bound `c_v` of `Im m` in the bulk `|E| ≤ A`. -/
noncomputable def cv (A : ℝ) : ℝ := √((4 - A ^ 2) / 64)

lemma cv_pos {A : ℝ} (h0 : 0 ≤ A) (hA : A < 2) : 0 < cv A :=
  Real.sqrt_pos.2 (div_pos (by nlinarith) (by norm_num))

lemma cv_le_one (A : ℝ) : cv A ≤ 1 :=
  (Real.sqrt_le_left zero_le_one).2 (by nlinarith [sq_nonneg A])

/-- The semicircle value at a nearby upper parameter. -/
lemma msc_near {A E : ℝ} {z : ℂ} (hA : A < 2) (hE : |E| ≤ A) (hz : |z.re| ≤ A) (h0 : 0 < z.im) (h1 : z.im ≤ 1) :
    ‖scStieltjes z‖ ≤ 1 ∧ cv A ≤ (scStieltjes z).im ∧ cv A ≤ ‖scStieltjes z‖ ∧
      ‖scStieltjes z - mscBoundary E‖ ≤ ‖z - (E : ℂ)‖ / (2 * cv A) := by
  have e : scStieltjes z = if 0 < z.im then scStieltjes ⟨z.re, z.im⟩ else mscBoundary z.re := by
    rw [ite_eq_left h0]
  obtain ⟨m1, -, m3⟩ := QD.Lib.ContinuationInverses.msc_facts hA hz h0.le h1 e
  refine ⟨m1, m3, m3.trans (Complex.im_le_norm _), ?_⟩
  have h := QD.Lib.MscLipschitz.norm_mval_sub_le (η' := 0) hz hE hA h0.le h1 le_rfl zero_le_one
  have e1 : QD.Lib.Moment.mval z.re z.im = scStieltjes z := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left h0]
  have e2 : QD.Lib.Moment.mval E 0 = mscBoundary E := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_right (lt_irrefl _)]
  have e3 : (⟨E, 0⟩ : ℂ) = (E : ℂ) := rfl
  rw [e1, e2, e3] at h
  exact h

/-- `‖m - m_{sc}(E)‖` for a parameter at distance `2δ` from `E`. -/
lemma msc_near_le {A E δ : ℝ} {z : ℂ} (h0A : 0 ≤ A) (hA : A < 2) (hE : |E| ≤ A) (hz : |z.re| ≤ A) (h0 : 0 < z.im)
    (h1 : z.im ≤ 1) (hre : |z.re - E| ≤ δ) (him : z.im ≤ δ) : ‖scStieltjes z - mscBoundary E‖ ≤ δ / cv A := by
  refine (msc_near hA hE hz h0 h1).2.2.2.trans ?_
  have hc := cv_pos h0A hA
  have hn : ‖z - (E : ℂ)‖ ≤ 2 * δ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, abs_of_pos h0]
    linarith
  rw [div_le_div_iff₀ (by positivity) hc]
  have := mul_le_mul_of_nonneg_right hn hc.le
  linarith

/-- The distance of `λ = (m₁m₂)⁻¹` from its value at the real energy. -/
lemma lambda_sub_le {m₁ m₂ m : ℂ} {c d : ℝ} (hc : 0 < c) (hm : ‖m‖ = 1) (h₁ : c ≤ ‖m₁‖) (h₂ : c ≤ ‖m₂‖)
    (h₁' : ‖m₁‖ ≤ 1) (d₁ : ‖m₁ - m‖ ≤ d) (d₂ : ‖m₂ - m‖ ≤ d) :
    ‖(m * m)⁻¹ - (m₁ * m₂)⁻¹‖ ≤ 2 * d / c ^ 2 := by
  have hm0 : m ≠ 0 := norm_ne_zero_iff.1 (by rw [hm]; exact one_ne_zero)
  have h10 : m₁ ≠ 0 := norm_pos_iff.1 (hc.trans_le h₁)
  have h20 : m₂ ≠ 0 := norm_pos_iff.1 (hc.trans_le h₂)
  have hd0 : 0 ≤ d := (norm_nonneg _).trans d₁
  have e : (m * m)⁻¹ - (m₁ * m₂)⁻¹ = ((m₁ - m) * m₂ + m * (m₂ - m)) / (m * m * (m₁ * m₂)) := by
    field_simp
    ring
  have hnum : ‖(m₁ - m) * m₂ + m * (m₂ - m)‖ ≤ d * ‖m₂‖ + d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hm, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right d₁ (norm_nonneg _)) d₂
  have h2pos : 0 < ‖m₂‖ := hc.trans_le h₂
  rw [e, norm_div, norm_mul, norm_mul, hm, one_mul, one_mul, norm_mul,
    div_le_div_iff₀ (mul_pos (hc.trans_le h₁) h2pos) (pow_pos hc 2)]
  have k1 : c ^ 2 ≤ ‖m₁‖ * c := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₁ hc.le
  have k2 : ‖m₁‖ * c ≤ ‖m₁‖ * ‖m₂‖ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  have k3 : c ^ 2 ≤ ‖m₁‖ * ‖m₂‖ := k1.trans k2
  have k4 : c ^ 2 * ‖m₂‖ ≤ ‖m₁‖ * ‖m₂‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [sq]
    exact (mul_le_of_le_one_right hc.le (h₁.trans h₁')).trans h₁
  have k5 := mul_le_mul_of_nonneg_left (add_le_add k4 k3) hd0
  have k6 := mul_le_mul_of_nonneg_right hnum (sq_nonneg c)
  linarith

/-- **The same-sign error at the nearby parameters.** -/
lemma sameSign_near {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {A E s η m₄ : ℝ}
    (h0A : 0 ≤ A) (hA : A < 2) (hE : |E| ≤ A) (hs0 : 0 ≤ s) (hs1 : s < 1) (hη0 : 0 ≤ η) (hη : η ≤ 1 - s)
    {m₁ m₂ : ℂ} {d : ℝ} (h₁ : cv A ≤ ‖m₁‖) (h₂ : cv A ≤ ‖m₂‖) (h₁' : ‖m₁‖ ≤ 1) (h₂' : ‖m₂‖ ≤ 1)
    (hmE : ‖mscBoundary E‖ = 1) (d₁ : ‖m₁ - mscBoundary E‖ ≤ d) (d₂ : ‖m₂ - mscBoundary E‖ ≤ d)
    {X Xp : Matrix Λ Λ ℂ} {e : ℝ} (hX : matOpNorm (X - Xp) ≤ e)
    (hXp : (1 - s) * matOpNorm (Xp - walkKernel (walkMatrix c Λ) s (mscBoundary E) (mscBoundary E)) ≤ m₄) :
    sameSignError (1 - s) η X (walkKernel (walkMatrix c Λ) s m₁ m₂) ≤
      2 * ((1 - s) * e + m₄ + 8 / (4 - A ^ 2) * (2 * d / cv A ^ 2)) := by
  have hτ : 0 < 1 - s := by linarith
  have hcv := cv_pos h0A hA
  have hpos : 0 < (1 - s) + η := by linarith
  have hh : heightLength (1 - s) η ^ (-2 : ℝ) = (1 - s) + η := by
    have h0 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hpos _
    rw [Real.rpow_neg h0.le, Real.rpow_two, heightLength, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  set S := walkMatrix c Λ with hS
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  rw [← hS] at hSn
  have hsA : ‖(s : ℂ) • cplx S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hSn hs0).trans (mul_one _).le
  have hlam : ∀ {a b : ℂ}, cv A ≤ ‖a‖ → cv A ≤ ‖b‖ → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → 1 ≤ ‖walkLambda a b‖ := by
    intro a b ha hb ha' hb'
    rw [walkLambda, norm_inv, norm_mul]
    exact (one_le_inv₀ (mul_pos (hcv.trans_le ha) (hcv.trans_le hb))).2
      ((mul_le_of_le_one_right (norm_nonneg _) hb').trans ha')
  have hinv : ∀ lam : ℂ, 1 ≤ ‖lam‖ → IsUnit (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      ‖(lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)⁻¹‖ ≤ (1 - s)⁻¹ := by
    intro lam hl
    obtain ⟨u, n⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := lam) hsA (hs1.trans_le hl)
    exact ⟨u, n.trans (inv_anti₀ hτ (by linarith))⟩
  obtain ⟨u1, n1⟩ := hinv _ (hlam h₁ h₂ h₁' h₂')
  have hE1 : 1 ≤ ‖walkLambda (mscBoundary E) (mscBoundary E)‖ :=
    hlam (by rw [hmE]; exact cv_le_one A) (by rw [hmE]; exact cv_le_one A) hmE.le hmE.le
  obtain ⟨u2, -⟩ := hinv _ hE1
  set K := walkKernel S s m₁ m₂ with hK
  set KE := walkKernel S s (mscBoundary E) (mscBoundary E) with hKE
  have nKE : ‖KE‖ ≤ 8 / (4 - A ^ 2) :=
    QD.Lib.WalkKernelReal.norm_walkKernel_real_le hE hA hc hdeg hs0 hs1.le
  have hdiff : ‖KE - K‖ ≤ (8 / (4 - A ^ 2)) * (2 * d / cv A ^ 2) / (1 - s) := by
    have e1 : KE - K = KE * (walkLambda m₁ m₂ • 1 - walkLambda (mscBoundary E) (mscBoundary E) • 1) * K := by
      have h := Matrix.inv_sub_inv (A := walkLambda (mscBoundary E) (mscBoundary E) • (1 : Matrix Λ Λ ℂ) -
        (s : ℂ) • cplx S) (B := walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) (iff_of_true u2 u1)
      rw [sub_sub_sub_cancel_right] at h
      exact h
    have nl : ‖walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - walkLambda (mscBoundary E) (mscBoundary E) • 1‖ ≤
        2 * d / cv A ^ 2 := by
      rw [← sub_smul, norm_smul, ← norm_neg, neg_sub]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        (lambda_sub_le hcv hmE h₁ h₂ h₁' d₁ d₂)
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have hb0 : 0 ≤ 8 / (4 - A ^ 2) := (norm_nonneg _).trans nKE
    rw [e1, div_eq_mul_inv _ (1 - s)]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul nKE nl (norm_nonneg _) hb0)) n1 (norm_nonneg _) (mul_nonneg hb0 ((norm_nonneg _).trans nl)))
  rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at hX hXp
  unfold sameSignError
  rw [hh, QD.Lib.BranchRegularity.matOpNorm_eq_norm]
  set w := 8 / (4 - A ^ 2) * (2 * d / cv A ^ 2) with hw
  have htri : ‖X - K‖ ≤ e + ‖Xp - KE‖ + w / (1 - s) := by
    have e2 : X - K = (X - Xp) + (Xp - KE) + (KE - K) := by abel
    rw [e2]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hX le_rfl)) hdiff)
  have h2 : (1 - s) * ‖X - K‖ ≤ (1 - s) * e + m₄ + w := by
    have := mul_le_mul_of_nonneg_left htri hτ.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ hτ.ne'] at this
    linarith
  have h3 := mul_le_mul_of_nonneg_right (show (1 - s) + η ≤ 2 * (1 - s) by linarith) (norm_nonneg (X - K))
  linarith

end QD.M9Mixed
