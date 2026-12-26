module

public import QD.Proofs.Propagation.BadStartReal
public import QD.Proofs.Propagation.ClauseRms

/-!
# Proposition 11.1, Step 1: the data at a real energy along a tracked path

§5.6 ("For a real conjugate pair let `Δ = 0`, `v > 0` and let `X` have nonnegative entries and satisfy
(5.19), as for `v = Im g` and `X = X_s^+`"), read along a tracked path at `η = 0`, `U = [E]` (the hypotheses of
Corollary 5.12, Lemma 5.17, Lemma 5.14 and Proposition 5.9 (E)). The basic bounds of the stop give `Im g > 0`
(`Im G₀ ⪰ R⁻¹` at `s_J` and a block change at most `R⁻²/10`); `X = 𝒳(G, G^*)` is the real nonnegative matrix `realX G`
(`QD.Propagation.cplx_realX`); `WardPairClaim` at `(E, E)` with the conjugate solution `ḡ` (resolvent `G^*`,
`QD.Propagation.solves_conj`) is the Ward pair. The conditions of the stop at a real parameter give the transfer, `ε ≤ ε_d`
and `‖T - 1‖ ≤ ε_d/v_*(E)`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.RealTEq

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Under the basic bounds (with `R ≥ 1`) the trace field has positive imaginary part. -/
lemma im_pos_of_basicBounds (hM : 0 < M) {L R h : ℝ} (hR : 1 ≤ R) {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g₀ g : Λ → ℂ} (hg₀ : ∀ x, g₀ x = siteTrace G₀ x) (hg : ∀ x, g x = siteTrace G x)
    (hb : M4.BasicBounds n L R h G₀ G) (x : Λ) : 0 < (g x).im := by
  have h1 := (QD.Lib.SiteFacts.im_g_bounds hM hg₀ (fun y => ⟨(hb.2.2 y).1, (hb.2.2 y).2.1⟩) x).1
  have h2 : ‖g x - g₀ x‖ ≤ (R ^ 2)⁻¹ / 10 := by
    rw [hg x, hg₀ x]
    have e : siteTrace G x - siteTrace G₀ x = siteTrace (G - G₀) x := by
      simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    rw [e]
    exact (norm_siteTrace_le _ x).trans (hb.2.2 x).2.2
  have h3 : |(g x).im - (g₀ x).im| ≤ ‖g x - g₀ x‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have h4 : (R ^ 2)⁻¹ ≤ R⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have h5 : 0 < R⁻¹ := inv_pos.2 (by linarith only [hR])
  have h6 := neg_abs_le ((g x).im - (g₀ x).im)
  linarith only [h1, h2, h3, h4, h5, h6]

/-- **The data at a real energy** along a tracked path: `v = Im g > 0`, `X = 𝒳(G, G^*) = realX G` (real, nonnegative), and
the Ward pair (5.19) at `Δ = 0`. -/
theorem real_data (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {E : ℝ} (hU : U = [(E : ℂ)])
    {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T) :
    (∀ x, 0 < (branchOf (walkMatrix c Λ) (H s) s E x).im) ∧
      WardPair (walkMatrix c Λ) (1 - s) 0 (fun x => (((branchOf (walkMatrix c Λ) (H s) s E x).im : ℝ) : ℂ))
        (cplx (realX (resOf (walkMatrix c Λ) (H s) s E))) := by
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  obtain ⟨hH, -, g', g₀', eg, eg₀, hcore, hcore₀, hQ⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hb := hQ.1 (E : ℂ) hE
  have hsol := solves_of_branch (hcore (E : ℂ) hE).1
  have hsol₀ := solves_of_branch (hcore₀ (E : ℂ) hE).1
  rw [eg _ hE] at hb hsol
  rw [eg₀ _ hE] at hb hsol₀
  refine ⟨im_pos_of_basicBounds hM hst.one_le_R hsol₀.2 hsol.2 hb, ?_⟩
  have hs1 : (s : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 (h2.trans hTF)).trans hst.sF_le_one
  obtain ⟨hsolc, hGc⟩ := solves_conj hH hsol
  have hw := ((hward B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg s s.2 hs1).1 M hM (H s) hH E E _ _ hsol
    hsolc).1
  have e0 : specGap (E : ℂ) (E : ℂ) = 0 := by rw [specGap, sub_self, zero_div]
  rw [hGc, e0, traceGap_conj, ← cplx_realX] at hw
  exact hw

/-- **The conditions of the stop at a real energy** in the variables of §5: the transfer is defined, `ε ≤ ε_d` and
`‖T - 1‖ ≤ ε_d/v_*(E)`, with `T = 1 + diag(Im g/v_* - 𝟙)𝒬` and `v_*(E) ≥ C_bulk`. -/
theorem real_small (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T) (hεd : 0 ≤ εd) :
    let S := walkMatrix c Λ
    let v : Λ → ℂ := fun x => (((branchOf S (H s) s E x).im : ℝ) : ℂ)
    let X := cplx (realX (resOf S (H s) s E))
    let T := transformT (cellAverage 𝒢) (1 - s) 0 ((vStarReal E : ℝ) : ℂ) v
    bulkC B ≤ vStarReal E ∧ IsUnit (1 + ((1 - s : ℝ) : ℂ) • (X * (1 - cplx S))) ∧
      relError S (1 - s) T X ≤ ENNReal.ofReal εd ∧ matOpNorm (T - 1) ≤ εd / vStarReal E := by
  intro S v X T
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hEabs : |E| ≤ max |B.a| |B.b| := by simpa using hst.re_abs_le _ hE
  have hvS := bulkC_le_vStar hEabs
  have hb0 := bulkC_pos B
  have hs1 : (s : ℝ) < 1 := (NNReal.coe_le_coe.2 (h2.trans hTF)).trans_lt (hst.sF_lt_one h0)
  have hτ : (1 : ℝ) - s ≠ 0 := by linarith only [hs1]
  obtain ⟨-, -, g, g₀, eg, -, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hR := hQ.2.2.2.2.2.2.1 h0 (E : ℂ) hE
  unfold RealConds at hR
  rw [eg _ hE, Complex.ofReal_re, realT_eq] at hR
  obtain ⟨hd, -, hu, hrel⟩ := hR
  have hmo : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
  have hml : mscLowOf (E : ℂ) = conj (mscBoundary E) := by simp [mscLowOf]
  unfold distFromWalk at hd
  rw [hmo, hml, vStarPair, sub_conj_div, traceGap_conj] at hd
  have hD := (ofReal_le_of_distOpp_le hεd hd).1
  rw [← cplx_realX] at hu hrel
  refine ⟨hvS, hu, hrel, ?_⟩
  have hv0 : ((vStarReal E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith only [hvS, hb0])
  rw [QD.Lib.Moment.matOpNorm_eq_norm, transformT_sub_one _ hτ hv0, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by linarith only [hvS, hb0]), inv_mul_le_iff₀ (by linarith only [hvS, hb0])]
  have e : vStarReal E * (εd / vStarReal E) = εd := by
    have : vStarReal E ≠ 0 := by linarith only [hvS, hb0]
    field_simp
  rw [e]
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at hD
  exact hD

end QD.Propagation
