module

public import QD.Proofs.Propagation.ClauseOpp
public import QD.Proofs.Propagation.ClauseDist
public import QD.Lib.Transforms
public import QD.Lib.DistOppSelf

/-!
# Proposition 11.1, Step 1: the opposite-sign distances along a tracked path

Source: ("Taking `s_a = s_J`, compare also with the continuation of the reference by
Proposition 5.9"). With `(v_s, X_s)` the opposite pair at `s` and `(v_* 𝟙, K_s)` the reference:
`dist(X_s, K_s) ≤ dist(X_s, (v_J, 𝒴)) + dist((v_J, 𝒴), (v_* 𝟙, K_s))`, where `𝒴` is the continuation of `X_{s_J}` to `s`. The
first term is the opposite-sign continuation error from `s_J` (`QD.Propagation.cont_opp`); the second is at most
`C dist(X_{s_J}, K_{s_J})` by (A) of Proposition 5.9, since the reference continues to the reference (`M1ContinuationClaim`)
and
satisfies (5.19) (`WardPairClaim`). At an upper parameter `dist(X_{s_J}, K_{s_J}) ≤ μ` is item (iii) of Definition 10.2.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

open QD.Lib (distOpp_self)

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- `|Δ| ≥ η` for the opposite pair `(z₁, z̄₂)`, so `|Δ| + τ > 0` before `s_fin`. -/
lemma opp_pos (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {t : ℝ}
    (ht : t ≤ sF) : 0 < ‖specGap z₁ (conj z₂)‖ + (1 - t) := by
  have h1 : η ≤ ‖specGap z₁ (conj z₂)‖ := by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [specGap, re_div_two_I, Complex.sub_im, Complex.conj_im, hst.im_eq z₁ hz₁, hst.im_eq z₂ hz₂]
    ring
  have h2 := hst.pos_of_le ht
  linarith only [h1, h2]

/-- The opposite-sign data of Proposition 5.9 at the parameters of `U`, in the form used here: (A) for two data. -/
lemma opp_lip (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hpos : 0 < ‖specGap z₁ (conj z₂)‖ + (1 - s'))
    {v v' : Λ → ℂ} {X X' : Matrix Λ Λ ℂ}
    (hw : WardPair (walkMatrix c Λ) (1 - s) (specGap z₁ (conj z₂)) v X)
    (hw' : WardPair (walkMatrix c Λ) (1 - s) (specGap z₁ (conj z₂)) v' X')
    (hd : distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
      v X (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂)) (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂)) ≤
        ENNReal.ofReal (contR0 hy B))
    (hd' : distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
      v' X' (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂)) (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂)) ≤
        ENNReal.ofReal (contR0 hy B)) :
    distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s') (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
        v (continuation (walkMatrix c Λ) (s' - s) X) v' (continuation (walkMatrix c Λ) (s' - s) X') ≤
      ENNReal.ofReal (contC hy B) * distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂))
        (vStarPair (mscOf z₁) (mscLowOf z₂)) v X v' X' := by
  obtain ⟨-, -, hall⟩ := (hy.cont.1 B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec
  obtain ⟨hA, -⟩ := (hall Λ hst.isBox c hst.hc hst.hdeg 𝒢).1 z₁.re z₂.re η (hst.re z₁ hz₁) (hst.re z₂ hz₂)
    hst.eta_nonneg hst.eta_le_one
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl (hst.im_eq z₁ hz₁).symm
  have e₂ : (⟨z₂.re, -η⟩ : ℂ) = conj z₂ := Complex.ext rfl (by simp [hst.im_eq z₂ hz₂])
  have hm₁ := mscOf_eq (hst.im_eq z₁ hz₁)
  have hm₂ := mscLowOf_eq' (hst.im_eq z₂ hz₂)
  have hΔ : specGap z₁ (conj z₂) = specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩ := by rw [e₁, e₂]
  rw [hΔ] at hw hw' hd hd' hpos ⊢
  rw [hm₁, hm₂] at hd hd' ⊢
  exact (hA s s' hs0 hss hs1 hpos).2 v v' X X' hw hw' hd hd'

/-- The reference `(v_* 𝟙, K_t)` of the opposite pair: `λ - tS` is invertible and (5.19) holds (`WardPairClaim`). -/
lemma ref_opp (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U)
    (hz₂ : z₂ ∈ U) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ sF) :
    IsUnit (walkLambda (mscOf z₁) (mscLowOf z₂) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx (walkMatrix c Λ)) ∧
      WardPair (walkMatrix c Λ) (1 - t) (specGap z₁ (conj z₂)) (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂))
        (walkKernel (walkMatrix c Λ) t (mscOf z₁) (mscLowOf z₂)) := by
  have ht1 : t ≤ 1 := ht.trans hst.sF_le_one
  have hA := Standing.max_abs_lt_two (B := B)
  have hr : ∀ z ∈ U, -2 < z.re ∧ z.re < 2 := fun z hz => by
    have := hst.re_abs_le z hz
    exact ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩
  have hpos := opp_pos hst hz₁ hz₂ ht
  have e₁ : (⟨z₁.re, η⟩ : ℂ) = z₁ := Complex.ext rfl (hst.im_eq z₁ hz₁).symm
  have e₂ : (⟨z₂.re, -η⟩ : ℂ) = conj z₂ := Complex.ext rfl (by simp [hst.im_eq z₂ hz₂])
  have hm₁ := mscOf_eq (hst.im_eq z₁ hz₁)
  have hm₂ := mscLowOf_eq' (hst.im_eq z₂ hz₂)
  have hΔ : specGap z₁ (conj z₂) = specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩ := by rw [e₁, e₂]
  rw [hΔ] at hpos
  have h := (hward B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg t ht0 ht1).2 z₁.re z₂.re η (hr z₁ hz₁).1
    (hr z₁ hz₁).2 (hr z₂ hz₂).1 (hr z₂ hz₂).2 hst.eta_nonneg hst.eta_le_one hpos
  rw [hΔ, hm₁, hm₂]
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **The opposite-sign distance at `s`** along a tracked path, from the distance at `s_J`. -/
theorem dist_opp_le (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hTF : T ≤ sF) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {s : ℝ≥0} (h1 : sJ ≤ s) (h2T : s ≤ T) :
    distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
        (gapOpp c H z₁ z₂ s) (pairOpp c H z₁ z₂ s) (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂))
        (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂)) ≤
      ENNReal.ofReal (contC hy B) * ENNReal.ofReal (1 * ((2 : ℝ) ^ (0.2 : ℝ) *
          heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) +
        ENNReal.ofReal (contC hy B) * distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - sJ) (specGap z₁ (conj z₂))
          (vStarPair (mscOf z₁) (mscLowOf z₂)) (gapOpp c H z₁ z₂ sJ) (pairOpp c H z₁ z₂ sJ)
          (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂)) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂)) := by
  have hJs : (sJ : ℝ) ≤ s := NNReal.coe_le_coe.2 h1
  have h2 : s ≤ sF := h2T.trans hTF
  have hsF : (s : ℝ) ≤ sF := NNReal.coe_le_coe.2 h2
  have hJF : (sJ : ℝ) ≤ sF := hJs.trans hsF
  have hs1 : (s : ℝ) ≤ 1 := hsF.trans hst.sF_le_one
  -- the chain from `s_J` to `s`
  have hchain := (cont_opp hy hward hst hM hT (h1.trans h2T) hTF hεR hβ hz₁ hz₂ le_rfl hJs (NNReal.coe_le_coe.2 h2T)).2
  -- the reference continues to the reference
  have hrJ := ref_opp hward hst hz₁ hz₂ sJ.2 hJF
  have hrs := ref_opp hward hst hz₁ hz₂ s.2 hsF
  have href : continuation (walkMatrix c Λ) ((s : ℝ) - sJ) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂)) =
      walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂) :=
    ((hy.contClaim B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg).2.1 sJ s _ _ hrJ.1 hrs.1).2
  -- the data at `s_J`: the Ward identity and the distance below the radius
  obtain ⟨hH, -, g, _, eg, -, hcore, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h1.trans h2) (hT.1 sJ le_rfl (h1.trans h2T))
  have hb₁ := (hcore z₁ hz₁).1
  have hb₂ := (hcore z₂ hz₂).1
  have hd := hQ.2.2.2.2.1 z₁ hz₁ z₂ hz₂
  rw [eg z₁ hz₁] at hb₁ hd
  rw [eg z₂ hz₂] at hb₂ hd
  have hwJ : WardPair (walkMatrix c Λ) (1 - (sJ : ℝ)) (specGap z₁ (conj z₂)) (gapOpp c H z₁ z₂ sJ) (pairOpp c H z₁ z₂ sJ) := by
    simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe]
    exact ward_opp hward hst hM sJ.2 (hJF.trans hst.sF_le_one) hH hb₁ hb₂
  have hdJ : distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - (sJ : ℝ)) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂)) (gapOpp c H z₁ z₂ sJ) (pairOpp c H z₁ z₂ sJ)
      (fun _ => (vStarPair (mscOf z₁) (mscLowOf z₂))) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂)) ≤ ENNReal.ofReal (contR0 hy B) := by
    simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe]
    exact hd.trans (ENNReal.ofReal_le_ofReal hεR)
  have hzero : distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - (sJ : ℝ)) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂)) (fun _ => (vStarPair (mscOf z₁) (mscLowOf z₂))) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂))
      (fun _ => (vStarPair (mscOf z₁) (mscLowOf z₂))) (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂)) ≤ ENNReal.ofReal (contR0 hy B) := by
    rw [distOpp_self]
    exact bot_le
  have hLip := opp_lip hy hst hz₁ hz₂ sJ.2 hJs hs1 (opp_pos hst hz₁ hz₂ hsF) hwJ hrJ.2 hdJ hzero
  erw [href] at hLip
  have hτ : 0 ≤ 1 - (s : ℝ) + ‖(specGap z₁ (conj z₂))‖ := by linarith [norm_nonneg (specGap z₁ (conj z₂))]
  have htri := QD.Lib.distOpp_triangle (walkMatrix c Λ) (cellAverage 𝒢) _ (vStarPair (mscOf z₁) (mscLowOf z₂)) hτ (gapOpp c H z₁ z₂ s) (pairOpp c H z₁ z₂ s)
    (gapOpp c H z₁ z₂ sJ) (continuation (walkMatrix c Λ) ((s : ℝ) - sJ) (pairOpp c H z₁ z₂ sJ)) (fun _ => (vStarPair (mscOf z₁) (mscLowOf z₂)))
    (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂))
  exact htri.trans (add_le_add hchain hLip)

/-- `h(s_J) ≥ 1`. -/
lemma one_le_heightLength_sJ {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) :
    1 ≤ heightLength (1 - (sJ : ℝ)) η := by
  have hJ2 : (2 : ℝ) ≤ J := hst.two_le
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ2
  have hη : η ≤ J ^ (-2 : ℝ) :=
    hst.eta_le.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have h := half_le_heightLength_timeOf hJ1 hst.eta_nonneg hη
  rw [← hst.timeJ] at h
  linarith only [h, hJ2]

/-- `2 C_cont 2^{0.2}/(1 - 2^{-0.2}) ≤ C`. -/
lemma two_contC_geomK_le (hy : Hyps) (B : Base) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C) :
    2 * contC hy B * geomK ≤ C := by
  have h1 : contC hy B ≤ cAll hy B := by have := contC_add_one_le_cAll hy B; linarith
  have h0 := contC_pos hy B
  have hK := geomK_pos
  have hA := one_le_cAll hy B
  have hb : 1 ≤ 1 + (bulkC B)⁻¹ := by have : 0 < (bulkC B)⁻¹ := inv_pos.2 (bulkC_pos B); linarith
  have e1 : 2 * contC hy B * geomK ≤ 2 * cAll hy B * geomK := by
    have := mul_le_mul_of_nonneg_right h1 hK.le
    linarith
  have e2 : 2 * cAll hy B * geomK ≤ 4 * cAll hy B * (geomK + 1) := by nlinarith
  have e3 : 4 * cAll hy B * (geomK + 1) ≤ 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) :=
    le_mul_of_one_le_right (by positivity) hb
  have e4 : cBig hy B qStar Cd ν₀ = 7 + 4 * cAll hy B * (geomK + 1) * (1 + (bulkC B)⁻¹) := rfl
  linarith

/-- The geometric sum `1 · (2^{0.2} h^{-0.2})/(1 - 2^{-0.2}) = K h^{-0.2}`. -/
lemma geom_eq (h : ℝ) : 1 * ((2 : ℝ) ^ (0.2 : ℝ) * h ^ (-(0.2 : ℝ))) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ))) =
    geomK * h ^ (-(0.2 : ℝ)) := by
  unfold geomK
  ring

/-- Item (iii) of Definition 10.2 for the opposite pair at an upper parameter, with the canonical branches at
`s_J`. -/
lemma init_opp (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hη : 0 < η) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U)
    (hz₂ : z₂ ∈ U) :
    distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - sJ) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
        (gapOpp c H z₁ z₂ sJ) (pairOpp c H z₁ z₂ sJ) (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂))
        (walkKernel (walkMatrix c Λ) sJ (mscOf z₁) (mscLowOf z₂)) ≤ ENNReal.ofReal μ := by
  have hJpos : (0 : ℝ) < J := by linarith [hst.two_le]
  have hsJ1 : (sJ : ℝ) ≤ 1 := by
    rw [hst.timeJ, timeOf]
    have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJpos _
    linarith
  unfold initAt at hI
  rw [ite_eq_right hη.ne'] at hI
  obtain ⟨hH, -, gU, hsol, -, -, hd3, -⟩ := hI
  have hds := (hd3 z₁ hz₁ z₂ hz₂).1
  have eg : ∀ z ∈ U, branchOf (walkMatrix c Λ) (H sJ) sJ z = gU z := by
    intro z hz
    have h := hsol z hz
    rw [← hst.timeJ] at h
    exact branchOf_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH sJ.2 hsJ1 (Or.inl h)
  have hm₁ : mscOf z₁ = scStieltjes z₁ := by simp [mscOf, hst.im_eq z₁ hz₁, hη]
  have hm₂ : mscLowOf z₂ = scStieltjes (conj z₂) := by simp [mscLowOf, hst.im_eq z₂ hz₂, hη]
  rw [← hst.timeJ] at hds
  simp only [pairOpp, gapOpp, resOf, Real.toNNReal_coe]
  rw [eg z₁ hz₁, eg z₂ hz₂, hm₁, hm₂]
  exact hds

/-- **The opposite-sign distance clause at an upper parameter.** -/
theorem dist_opp_clause (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ))
    (hTF : T ≤ sF) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hη : 0 < η) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {s : ℝ≥0} (h1 : sJ ≤ s) (h2T : s ≤ T) :
    distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
        (gapOpp c H z₁ z₂ s) (pairOpp c H z₁ z₂ s) (fun _ => vStarPair (mscOf z₁) (mscLowOf z₂))
        (walkKernel (walkMatrix c Λ) s (mscOf z₁) (mscLowOf z₂)) ≤
      ENNReal.ofReal (cDist hy B * μ + C * J ^ (-0.1 : ℝ)) := by
  have h2 : s ≤ sF := h2T.trans hTF
  have key := dist_opp_le hy hward hst hM hTF hT hεR hβ hz₁ hz₂ h1 h2T
  have hi := init_opp hy hst hM hI hη hz₁ hz₂
  have hposJ : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 (h1.trans h2))
  have hμ : 0 ≤ μ := (mul_nonneg (by linarith) (norm_nonneg _)).trans (init_same hy hst hM hI hz₁ hz₂)
  have hcC := contC_pos hy B
  have hcD : contC hy B ≤ cDist hy B := by
    have h1 : contC hy B ≤ cAll hy B := by have := contC_add_one_le_cAll hy B; linarith
    have := one_le_cAll hy B
    have hb : 1 ≤ 1 + (bulkC B)⁻¹ := by have : 0 < (bulkC B)⁻¹ := inv_pos.2 (bulkC_pos B); linarith
    have e : cDist hy B = 4 * cAll hy B * (1 + (bulkC B)⁻¹) := rfl
    nlinarith
  have hh := heightLength_rpow_le hst
  have hp : 0 ≤ heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) := by
    have := heightLength_pos' hposJ
    positivity
  have hJp : 0 ≤ J ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith [hst.two_le]) _
  have hK := geomK_pos
  have h2K := two_contC_geomK_le hy B hC
  have t1 : contC hy B * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) ≤ C * J ^ (-0.1 : ℝ) := by
    calc contC hy B * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)))
        ≤ contC hy B * (geomK * (2 * J ^ (-0.1 : ℝ))) := by gcongr
      _ = (2 * contC hy B * geomK) * J ^ (-0.1 : ℝ) := by ring
      _ ≤ C * J ^ (-0.1 : ℝ) := mul_le_mul_of_nonneg_right h2K hJp
  have t2 : contC hy B * μ ≤ cDist hy B * μ := mul_le_mul_of_nonneg_right hcD hμ
  rw [geom_eq] at key
  refine key.trans ?_
  calc ENNReal.ofReal (contC hy B) * ENNReal.ofReal (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) +
        ENNReal.ofReal (contC hy B) * _
      ≤ ENNReal.ofReal (contC hy B) * ENNReal.ofReal (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) +
        ENNReal.ofReal (contC hy B) * ENNReal.ofReal μ := by gcongr
    _ = ENNReal.ofReal (contC hy B * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) + contC hy B * μ) := by
        rw [← ENNReal.ofReal_mul hcC.le, ← ENNReal.ofReal_mul hcC.le,
          ENNReal.ofReal_add (mul_nonneg hcC.le (mul_nonneg hK.le hp)) (mul_nonneg hcC.le hμ)]
    _ ≤ ENNReal.ofReal (cDist hy B * μ + C * J ^ (-0.1 : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The opposite-sign continuation error from `s_a`** along a tracked path, with the constant of the statement. -/
theorem cont_opp_clause (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hTF : T ≤ sF) (hT : Tracked c U η n J R R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) {sa s : ℝ≥0} (hsa1 : sJ ≤ sa) (hsa : sa ≤ s) (hs2T : s ≤ T) :
    IsUnit (1 - ((s - sa : ℝ) : ℂ) • (pairOpp c H z₁ z₂ sa * cplx (walkMatrix c Λ))) ∧
      distOpp (walkMatrix c Λ) (cellAverage 𝒢) (1 - s) (specGap z₁ (conj z₂)) (vStarPair (mscOf z₁) (mscLowOf z₂))
          (gapOpp c H z₁ z₂ s) (pairOpp c H z₁ z₂ s) (gapOpp c H z₁ z₂ sa)
          (continuation (walkMatrix c Λ) (s - sa) (pairOpp c H z₁ z₂ sa)) ≤
        ENNReal.ofReal (C * heightLength (1 - sa) η ^ (-0.1 : ℝ)) := by
  have hs2 : s ≤ sF := hs2T.trans hTF
  have key := cont_opp hy hward hst hM hT (hsa1.trans (hsa.trans hs2T)) hTF hεR hβ hz₁ hz₂
    (NNReal.coe_le_coe.2 hsa1) (NNReal.coe_le_coe.2 hsa) (NNReal.coe_le_coe.2 hs2T)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [geom_eq, ← ENNReal.ofReal_mul (contC_pos hy B).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh : 1 ≤ heightLength (1 - (sa : ℝ)) η :=
    (one_le_heightLength_sJ hst).trans (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 hsa1)
      (hst.pos_of_le (NNReal.coe_le_coe.2 (hsa.trans hs2))))
  have hp : heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) ≤ heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hpos : 0 ≤ heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := by positivity
  have hK := cont_le_cBig hy B qStar Cd ν₀
  have hK' : contC hy B * ((2 : ℝ) ^ (0.2 : ℝ) / (1 - (2 : ℝ) ^ (-(0.2 : ℝ)))) = contC hy B * geomK := rfl
  have h0 : 0 ≤ contC hy B * geomK := mul_nonneg (contC_pos hy B).le geomK_pos.le
  calc contC hy B * (geomK * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)))
      = (contC hy B * geomK) * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := by ring
    _ ≤ C * heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) := mul_le_mul (by linarith) hp hpos (by linarith)

end QD.Propagation
