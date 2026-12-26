module

public import QD.Proofs.Propagation.Consts
public import QD.Proofs.Propagation.Bulk

/-!
# Proposition 11.1, Step 1: the equal-sign distances along a tracked path

Source: ("Taking `s_a = s_J`, compare also with the continuation of the reference by
Proposition 5.9. For equal signs this gives the factor `(h(s_J)/h)²`"). With `X_s` the pair at `s` and `K_s` the
reference: `dist(X_s, K_s) ≤ dist(X_s, 𝒴) + dist(𝒴, K_s)`, where `𝒴` is the continuation of `X_{s_J}` to `s`. The first term is
the equal-sign continuation error from `s_J` (`QD.Propagation.cont_same`), the second is at most
`C ((τ + η)/(τ_J + η)) dist(X_{s_J}, K_{s_J})` by (B) of Proposition 5.9, since the reference continues to the reference
(`M1ContinuationClaim`), and `(τ + η)/(τ_J + η) = (h_J/h)²`; `dist(X_{s_J}, K_{s_J}) ≤ μ` is item (iii) of Definition 10.2.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The reference `λ = (m(z₁) m(z₂))⁻¹` of two parameters of `U` lies outside the closed disc `|w - 1/2| ≤ 1/2`. -/
lemma half_lt_norm_walkLambda (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    1 / 2 < ‖walkLambda (mscOf z₁) (mscOf z₂) - 1 / 2‖ := by
  rcases hst.params with ⟨h0, E, hU⟩ | ⟨hη, -, -⟩
  · subst hU
    rw [List.mem_singleton] at hz₁ hz₂
    subst hz₁ hz₂
    have hm : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
    have hE := hst.re_abs_le (E : ℂ) (List.mem_singleton_self _)
    simp only [Complex.ofReal_re] at hE
    rw [hm, walkLambda]
    have := half_add_bulkC_le hE
    have := bulkC_pos B
    linarith
  · have hm₁ : mscOf z₁ = scStieltjes z₁ := by simp [mscOf, hst.im_eq z₁ hz₁, hη]
    have hm₂ : mscOf z₂ = scStieltjes z₂ := by simp [mscOf, hst.im_eq z₂ hz₂, hη]
    obtain ⟨hr₁, hn₁⟩ := QD.Lib.Semicircle.scStieltjes_equation (z := z₁) (by rw [hst.im_eq z₁ hz₁]; exact hη)
    obtain ⟨hr₂, hn₂⟩ := QD.Lib.Semicircle.scStieltjes_equation (z := z₂) (by rw [hst.im_eq z₂ hz₂]; exact hη)
    rw [hm₁, hm₂, walkLambda]
    have h0₁ : scStieltjes z₁ ≠ 0 := fun h => by rw [h] at hr₁; simp at hr₁
    have h0₂ : scStieltjes z₂ ≠ 0 := fun h => by rw [h] at hr₂; simp at hr₂
    have hp : 0 < ‖scStieltjes z₁ * scStieltjes z₂‖ := norm_pos_iff.2 (mul_ne_zero h0₁ h0₂)
    have hp1 : ‖scStieltjes z₁ * scStieltjes z₂‖ < 1 := by
      rw [norm_mul]
      have := norm_nonneg (scStieltjes z₁)
      have := norm_nonneg (scStieltjes z₂)
      nlinarith
    have hl : 1 < ‖(scStieltjes z₁ * scStieltjes z₂)⁻¹‖ := by
      rw [norm_inv]
      exact one_lt_inv₀ hp |>.2 hp1
    have h := norm_sub_norm_le (scStieltjes z₁ * scStieltjes z₂)⁻¹ (1 / 2 : ℂ)
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith

/-- The reference resolvent `(λ - tS)⁻¹` exists for `t ∈ [0, 1]`. -/
lemma isUnit_ref (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsUnit (walkLambda (mscOf z₁) (mscOf z₂) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ)) := by
  obtain ⟨Bm, hSB, hB, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ)
    (fun x j => B.hc0.le.trans (hst.hc x j)) hst.hdeg
  have h := half_lt_norm_walkLambda hst hz₁ hz₂
  exact (isUnit_and_norm_resolvent_le hSB hB ht0 ht1 (δ := ‖walkLambda (mscOf z₁) (mscOf z₂) - 1 / 2‖ - 1 / 2)
    (by linarith) (by linarith)).1

/-- `(h(a)/h(b))² = (τ_b + η)/(τ_a + η)`. -/
lemma sq_heightLength_div {η a b : ℝ} (ha : 0 < 1 - a + η) (hb : 0 < 1 - b + η) :
    (heightLength (1 - a) η / heightLength (1 - b) η) ^ 2 = ((1 - b) + η) / ((1 - a) + η) := by
  unfold heightLength
  rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 - b + η) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul ha.le,
    ← Real.rpow_mul hb.le]
  norm_num [Real.rpow_neg_one]
  exact (div_eq_inv_mul _ _).symm

/-- **The equal-sign distance at `s`** along a tracked path, from the distance at `s_J`. -/
theorem dist_same_le (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {s : ℝ≥0} (h1 : sJ ≤ s) (h2T : s ≤ T) :
    distSame (1 - (s : ℝ)) η (pairSame c H z₁ z₂ s) (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂)) ≤
      contC hy B * (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 *
          distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) +
        contC hy B * (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) /
          (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) := by
  have h2 : s ≤ sF := h2T.trans hTF
  have hs1 : (s : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 h2).trans hst.sF_le_one
  have hJs : (sJ : ℝ) ≤ s := NNReal.coe_le_coe.2 h1
  have hpos : 0 < 1 - (s : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 h2)
  have hposJ : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 (h1.trans h2))
  -- the chain from `s_J` to `s`
  obtain ⟨-, hchain⟩ := cont_same hy hst hM hT (h1.trans h2T) hTF hεR hβ hz₁ hz₂ le_rfl hJs (NNReal.coe_le_coe.2 h2T)
  -- the Lipschitz bound (B) from `s_J` to `s`
  obtain ⟨-, -, hall⟩ := (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec
  have hEq := (hall Λ hst.isBox c hst.hc hst.hdeg 𝒢).2 z₁.re z₂.re η (hst.re z₁ hz₁) (hst.re z₂ hz₂)
    hst.eta_nonneg hst.eta_le_one true
  simp only [ite_true] at hEq
  obtain ⟨hB, -⟩ := hEq
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl (hst.im_eq z₁ hz₁).symm
  have e₂ : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl (hst.im_eq z₂ hz₂).symm
  have hm₁ : mscOf z₁ = if 0 < η then scStieltjes ⟨z₁.re, η⟩ else mscBoundary z₁.re := by
    rw [mscOf, e₁, hst.im_eq z₁ hz₁]
  have hm₂ : mscOf z₂ = if 0 < η then scStieltjes ⟨z₂.re, η⟩ else mscBoundary z₂.re := by
    rw [mscOf, e₂, hst.im_eq z₂ hz₂]
  -- the distance at `s_J` is below the radius (the stop)
  obtain ⟨-, -, g, _, eg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h1.trans h2) (hT.1 sJ le_rfl (h1.trans h2T))
  have hd := hQ.2.2.2.2.2.1 z₁ hz₁ z₂ hz₂
  rw [eg z₁ hz₁, eg z₂ hz₂] at hd
  have hdJ : distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ)
      (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) ≤ contR0 hy B := by
    simp only [pairSame, Real.toNNReal_coe]
    exact hd.trans hεR
  have hzero : distSame (1 - (sJ : ℝ)) η (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂))
      (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) ≤ contR0 hy B := by
    have := contR0_pos hy B
    simp only [distSame, sub_self]
    unfold matOpNorm
    rw [map_zero, norm_zero, mul_zero]
    exact this.le
  rw [hm₁, hm₂] at hdJ hzero
  have hLip : distSame (1 - (s : ℝ)) η (continuation (walkMatrix c Λ) ((s : ℝ) - sJ) (pairSame c H z₁ z₂ sJ))
      (continuation (walkMatrix c Λ) ((s : ℝ) - sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂))) ≤
      contC hy B * (((1 - (s : ℝ)) + η) / ((1 - (sJ : ℝ)) + η)) *
        distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) := by
    have h := (hB sJ s sJ.2 hJs hs1 (by linarith)).2 _ _ hdJ hzero
    rw [hm₁, hm₂]
    exact h
  -- the reference continues to the reference
  have href : continuation (walkMatrix c Λ) ((s : ℝ) - sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) =
      walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂) :=
    ((hy.contClaim B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg).2.1 sJ s (mscOf z₁) (mscOf z₂)
      (isUnit_ref hst hz₁ hz₂ sJ.2 (hJs.trans hs1)) (isUnit_ref hst hz₁ hz₂ s.2 hs1)).2
  rw [href] at hLip
  have hr := sq_heightLength_div hposJ hpos
  have htri := QD.Lib.distSame_triangle (show 0 ≤ 1 - (s : ℝ) + η by linarith) (pairSame c H z₁ z₂ s)
    (continuation (walkMatrix c Λ) (s - sJ) (pairSame c H z₁ z₂ sJ))
    (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂))
  rw [hr]
  calc _ ≤ _ := htri
    _ ≤ _ := add_le_add hchain hLip
    _ = _ := by ring

/-- Item (iii) of Definition 10.2 for equal signs, with the canonical branches at `s_J`. -/
lemma init_same (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) ≤ μ := by
  have hJpos : (0 : ℝ) < J := by linarith [hst.two_le]
  have hsJ1 : (sJ : ℝ) ≤ 1 := by
    rw [hst.timeJ, timeOf]
    have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJpos _
    linarith
  have hτ : tauOf J = 1 - (sJ : ℝ) := by rw [hst.timeJ, tauOf, timeOf]; ring
  simp only [pairSame, Real.toNNReal_coe]
  unfold initAt at hI
  rcases hst.params with ⟨h0, E, hU⟩ | ⟨hη, -, -⟩
  · rw [ite_eq_left h0] at hI
    obtain ⟨E', hU', hH, -, g, hg, -, -, hd, -⟩ := hI
    rw [hU, List.mem_singleton] at hz₁ hz₂
    rw [hU] at hU'
    have hE : (E : ℂ) = E' := List.singleton_inj.1 hU'
    have hEE : E = E' := Complex.ofReal_inj.1 hE
    rw [← hst.timeJ] at hg
    have hre : ∀ z : ℂ, z = (E : ℂ) → z.re = E' ∧ z.im = 0 := by
      intro z hz
      subst hz
      exact ⟨by simp [hEE], by simp⟩
    have eg : ∀ z : ℂ, z = (E : ℂ) → branchOf (walkMatrix c Λ) (H sJ) sJ z = g := fun z hz =>
      branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1
        (Or.inr ⟨(hre z hz).2, by rw [(hre z hz).1]; exact hg⟩)
    have hm : ∀ z : ℂ, z = (E : ℂ) → mscOf z = mscBoundary E' := by
      intro z hz
      simp [mscOf, (hre z hz).2, (hre z hz).1]
    unfold resOf
    rw [eg z₁ hz₁, eg z₂ hz₂, hm z₁ hz₁, hm z₂ hz₂, h0, ← hτ, hst.timeJ, hz₁, hz₂, hE]
    exact hd
  · rw [ite_eq_right hη.ne'] at hI
    obtain ⟨hH, -, gU, hsol, -, -, hd3, -⟩ := hI
    obtain ⟨-, hds⟩ := hd3 z₁ hz₁ z₂ hz₂
    have eg : ∀ z ∈ U, branchOf (walkMatrix c Λ) (H sJ) sJ z = gU z := by
      intro z hz
      have h := hsol z hz
      rw [← hst.timeJ] at h
      exact branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1 (Or.inl h)
    have hm₁ : mscOf z₁ = scStieltjes z₁ := by simp [mscOf, hst.im_eq z₁ hz₁, hη]
    have hm₂ : mscOf z₂ = scStieltjes z₂ := by simp [mscOf, hst.im_eq z₂ hz₂, hη]
    rw [hst.im_eq z₁ hz₁, ← hst.timeJ, hτ] at hds
    unfold resOf
    rw [eg z₁ hz₁, eg z₂ hz₂, hm₁, hm₂]
    exact hds

/-- `h_J^{-0.2} ≤ 2 J^{-0.1}`. -/
lemma heightLength_rpow_le {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) :
    heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) ≤ 2 * J ^ (-0.1 : ℝ) := by
  have hJ2 : (2 : ℝ) ≤ J := hst.two_le
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ2
  have hη : η ≤ J ^ (-2 : ℝ) := hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have hh : J / 2 ≤ heightLength (1 - (sJ : ℝ)) η := by
    have := half_le_heightLength_timeOf hJ1 hst.eta_nonneg hη
    rwa [← hst.timeJ] at this
  have e1 := Real.rpow_le_rpow_of_nonpos (by linarith) hh (show -(0.2 : ℝ) ≤ 0 by norm_num)
  have e2 : (J / 2) ^ (-(0.2 : ℝ)) ≤ (J / 2) ^ (-0.1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e3 : (J / 2) ^ (-0.1 : ℝ) = J ^ (-0.1 : ℝ) / 2 ^ (-0.1 : ℝ) := Real.div_rpow (by linarith) (by norm_num) _
  have e4 : (1 / 2 : ℝ) ≤ 2 ^ (-0.1 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-1 : ℝ) ≤ -0.1 by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hJp : 0 ≤ J ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith) _
  have e5 : J ^ (-0.1 : ℝ) / 2 ^ (-0.1 : ℝ) ≤ 2 * J ^ (-0.1 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The equal-sign distance clause.** -/
theorem dist_same_clause (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ} {C : ℝ}
    (hC : cBig hy B qStar Cd ν₀ ≤ C) (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {s : ℝ≥0} (h1 : sJ ≤ s) (h2T : s ≤ T) :
    distSame (1 - (s : ℝ)) η (pairSame c H z₁ z₂ s) (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscOf z₂)) ≤
      cDist hy B * (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 * μ + C * J ^ (-0.1 : ℝ) := by
  have h2 : s ≤ sF := h2T.trans hTF
  have key := dist_same_le hy hst hM hTF hT hεR hβ hz₁ hz₂ h1 h2T
  have hi := init_same hy hst hM hI hz₁ hz₂
  have hposJ : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 (h1.trans h2))
  have hd0 : 0 ≤ distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ)
      (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) :=
    mul_nonneg (by linarith) (norm_nonneg _)
  have hμ : 0 ≤ μ := hd0.trans hi
  have hcC := contC_pos hy B
  have hcA := contC_add_one_le_cAll hy B
  have hb := bulkC_pos B
  have hK := geomK_pos
  have hr0 : 0 ≤ (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 := sq_nonneg _
  -- the coefficient of `μ`
  have hcD : contC hy B ≤ cDist hy B := by
    unfold cDist
    have : 1 ≤ 1 + (bulkC B)⁻¹ := by have : 0 < (bulkC B)⁻¹ := inv_pos.2 hb; linarith
    nlinarith
  have t1 : contC hy B * (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 *
      distSame (1 - (sJ : ℝ)) η (pairSame c H z₁ z₂ sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscOf z₂)) ≤
      cDist hy B * (heightLength (1 - (sJ : ℝ)) η / heightLength (1 - (s : ℝ)) η) ^ 2 * μ := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hcD hr0) hi hd0
    exact mul_nonneg (hcC.le.trans hcD) hr0
  -- the term `C_cont 2^{0.2} h_J^{-0.2}/(1 - 2^{-0.2}) ≤ C J^{-0.1}`
  have hh := heightLength_rpow_le hst
  have hJp : 0 ≤ J ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith [hst.two_le]) _
  have hgk : (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) /
      (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) = geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) := by
    unfold geomK
    ring
  have hbig : 4 * contC hy B * geomK ≤ C := by
    refine le_trans ?_ hC
    unfold cBig
    have h4 : 4 * contC hy B * geomK ≤ 4 * cAll hy B * (geomK + 1) := by nlinarith
    have : 0 ≤ 4 * cAll hy B * (geomK + 1) := by nlinarith
    have : 0 ≤ (bulkC B)⁻¹ := inv_nonneg.2 hb.le
    nlinarith
  have t2 : contC hy B * (1 * ((2 : ℝ) ^ (0.2 : ℝ) * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) /
      (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) ≤ C * J ^ (-0.1 : ℝ) := by
    rw [hgk]
    have hp : 0 ≤ heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) := by
      have := heightLength_pos' hposJ
      positivity
    calc contC hy B * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)))
        ≤ contC hy B * (geomK * (2 * J ^ (-0.1 : ℝ))) := by gcongr
      _ = (2 * contC hy B * geomK) * J ^ (-0.1 : ℝ) := by ring
      _ ≤ C * J ^ (-0.1 : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) hJp
  linarith

end QD.Propagation
