module

public import QD.Proofs.Propagation.ClauseRealChain
public import QD.Lib.InputchangeShared

/-!
# Proposition 11.1, Step 1: the clauses at a real parameter

  at a real parameter (`η = 0`, `U = [E]`), for `s ∈ [s_J, T]`:
* the relative error: `ε_s ≤ ε_J + C J^{-0.1}` (Corollary 5.12 along the marked times, `QD.Propagation.relErr_chain`);
* the distance: Lemma 5.17 at `s` ("For the real parameter use Lemma 5.17"), with `ε_s + ‖T_s - 1‖ ≤ ε_J + ‖T_J - 1‖ + C h_J^{-0.2}`
  and, at `s_J`, `ε_J ≤ μ`, `‖T_J - 1‖ ≤ μ/C_bulk` (the initial event);
* the continuation error from `s_a`: Proposition 5.9 (C) at `Δ = 0` plus Lemma 5.14 with (5.21)
  (`QD.Propagation.two_chain`), each at most `C h(s_a)^{-0.2}`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.RealTEq QD.Lib.GridTerm QD.Lib.InputchangeShared

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF T : ℝ≥0} {R' ε₂ εd μ : ℝ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **The data at `s_J`** (the initial event): `ε_J ≤ μ` and `‖T_J - 1‖ ≤ μ/C_bulk`. -/
theorem real_init (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJF : sJ ≤ sF) (h0 : η = 0) {E : ℝ}
    (hU : U = [(E : ℂ)]) :
    0 ≤ μ ∧
      relError (walkMatrix c Λ) (1 - (sJ : ℝ)) (transformT (cellAverage 𝒢) (1 - (sJ : ℝ)) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E sJ x : ℂ))) (cplx (xReal c H E sJ)) ≤ ENNReal.ofReal μ ∧
      ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢) (1 - (sJ : ℝ)) 0 ((vStarReal E : ℝ) : ℂ)
        (fun x => (vReal c H E sJ x : ℂ)) - 1)) ≤ ENNReal.ofReal (μ * (bulkC B)⁻¹) := by
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hposJ : 0 < 1 - (sJ : ℝ) + η := hst.pos_of_le (NNReal.coe_le_coe.2 hJF)
  have hμ : 0 ≤ μ := (mul_nonneg hposJ.le (norm_nonneg _)).trans (init_same hy hst hM hI hE hE)
  obtain ⟨-, hd⟩ := init_data hy hst hM hI
  obtain ⟨-, -, -, -, -, hre⟩ := hd _ hE
  obtain ⟨hrms, -, hrel⟩ := hre h0
  simp only [Complex.ofReal_re] at hrms hrel
  rw [realT_eq, ← cplx_realX] at hrel
  obtain ⟨-, -, hvS, -⟩ := real_energy hst hU
  have hb0 := bulkC_pos B
  have hτ : (0 : ℝ) < 1 - sJ := by
    have := hst.sF_lt_one h0
    have := NNReal.coe_le_coe.2 hJF
    linarith
  simp only [vReal, xReal, Real.toNNReal_coe]
  refine ⟨hμ, hrel, ENNReal.ofReal_le_ofReal ?_⟩
  have hv0 : ((vStarReal E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith only [hvS, hb0])
  rw [QD.Lib.Moment.matOpNorm_eq_norm, transformT_sub_one _ hτ.ne' hv0, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by linarith only [hvS, hb0])]
  have hA := norm_diagonal_mul_cellAverage_le 𝒢
    (fun x => (((branchOf (walkMatrix c Λ) (H sJ) sJ E x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ)) hμ
    fun Q hQ => boxMean_sub_im_le (hrms Q hQ)
  have hi : (vStarReal E)⁻¹ ≤ (bulkC B)⁻¹ := inv_anti₀ hb0 hvS
  calc (vStarReal E)⁻¹ * _ ≤ (bulkC B)⁻¹ * μ := mul_le_mul hi hA (norm_nonneg _) (inv_pos.2 hb0).le
    _ = μ * (bulkC B)⁻¹ := mul_comm _ _

/-- `C_chain K h_J^{-0.2} ≤ C J^{-0.1}`, and likewise with `C_chain + 1`. -/
lemma chain_le_cBig (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ cAll hy B) :
    a * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ))) ≤ C * J ^ (-0.1 : ℝ) := by
  have hK := geomK_pos
  have hh := heightLength_rpow_le hst
  have hh0 : 0 ≤ heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_heightLength_sJ hst)) _
  have hJ0 : 0 ≤ J ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith [hst.two_le]) _
  have h2 := two_cAll_geomK_le hy B hC
  calc a * (geomK * heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)))
      ≤ cAll hy B * (geomK * (2 * J ^ (-0.1 : ℝ))) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_left hh hK.le) (mul_nonneg hK.le hh0) (ha0.trans ha)
    _ = (2 * cAll hy B * geomK) * J ^ (-0.1 : ℝ) := by ring
    _ ≤ C * J ^ (-0.1 : ℝ) := mul_le_mul_of_nonneg_right h2 hJ0

/-- **The relative error at a real parameter** (Corollary 5.12): `ε_s ≤ ε_J + C J^{-0.1}`. -/
theorem real_relErr (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (hεd : εd ≤ εDist hy B qStar Cd) (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T) :
    relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E (branchOf (walkMatrix c Λ) (H s) s E))
        (twoRes (resOf (walkMatrix c Λ) (H s) s E) (resOf (walkMatrix c Λ) (H s) s E)ᴴ) ≤
      relError (walkMatrix c Λ) (1 - sJ) (realT (cellAverage 𝒢) sJ E (branchOf (walkMatrix c Λ) (H sJ) sJ E))
          (twoRes (resOf (walkMatrix c Λ) (H sJ) sJ E) (resOf (walkMatrix c Λ) (H sJ) sJ E)ᴴ) +
        ENNReal.ofReal (C * J ^ (-0.1 : ℝ)) := by
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hεd0 := tracked_εd_nonneg hy hst hM hTF hT hE (h1.trans h2)
  have hrc := relErr_chain hy hward hst hM hTF hT h0 hU hεd0 hεd le_rfl (NNReal.coe_le_coe.2 h1)
    (NNReal.coe_le_coe.2 h2)
  simp only [vReal, xReal, Real.toNNReal_coe] at hrc
  rw [realT_eq, realT_eq, ← cplx_realX, ← cplx_realX]
  refine hrc.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have := (cAll_real hy B).2.1
  exact chain_le_cBig hy hst hC (chainC_pos hy B).le (by linarith)

/-- **The distance at a real parameter** (Lemma 5.17). -/
theorem real_dist (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {q₀ : ℕ} {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C)
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H)
    (hεd : εd ≤ εDist hy B qStar Cd) (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T) :
    distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) s (E : ℂ) (conj (E : ℂ)) (mscOf (E : ℂ)) (mscLowOf (E : ℂ))
        (branchOf (walkMatrix c Λ) (H s) s E) (fun x => conj (branchOf (walkMatrix c Λ) (H s) s E x))
        (twoRes (resOf (walkMatrix c Λ) (H s) s E) (resOf (walkMatrix c Λ) (H s) s E)ᴴ) ≤
      ENNReal.ofReal (cDist hy B * μ + C * J ^ (-0.1 : ℝ)) := by
  have hJT : sJ ≤ T := h1.trans h2
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hεd0 := tracked_εd_nonneg hy hst hM hTF hT hE hJT
  obtain ⟨hμ, hrJ, hTJ⟩ := real_init hy hst hM hI (hJT.trans hTF) h0 hU
  obtain ⟨hv, hX, hw, hu, hrs, hts⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 (NNReal.coe_le_coe.2 h1)
    (NNReal.coe_le_coe.2 h2)
  obtain ⟨-, -, hvS, hEI⟩ := real_energy hst hU
  have hs1 : (s : ℝ) < 1 := (NNReal.coe_le_coe.2 (h2.trans hTF)).trans_lt (hst.sF_lt_one h0)
  have hex := ((hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.2.2 Λ hst.isBox c hst.hc
    hst.hdeg 𝒢 s s.2 hs1).2 E hEI (vReal c H E s) (xReal c H E s) hv hX
  dsimp only at hex
  have hd := hex hw hu (good_of_small hεd0 hεd hvS (cSmall_le_exitC0 hy B) hrs hts)
  have hrc := relErr_chain hy hward hst hM hTF hT h0 hU hεd0 hεd le_rfl (NNReal.coe_le_coe.2 h1)
    (NNReal.coe_le_coe.2 h2)
  have htc := T_chain hst hTF hT h0 hU le_rfl (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2)
  set h := heightLength (1 - (sJ : ℝ)) η ^ (-(0.2 : ℝ)) with hh
  have hK := geomK_pos
  have hh0 : 0 ≤ h := Real.rpow_nonneg (zero_le_one.trans (one_le_heightLength_sJ hst)) _
  have hb0 := bulkC_pos B
  have hb1 : 0 ≤ 1 + (bulkC B)⁻¹ := by positivity
  have hcc := chainC_pos hy B
  have hsum := add_le_add (hrc.trans (add_le_add hrJ le_rfl)) (htc.trans (add_le_add hTJ le_rfl))
  rw [← ENNReal.ofReal_add hμ (mul_nonneg hcc.le (mul_nonneg hK.le hh0)),
    ← ENNReal.ofReal_add (mul_nonneg hμ (inv_pos.2 hb0).le) (mul_nonneg hK.le hh0),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  have hmo : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
  have hml : mscLowOf (E : ℂ) = conj (mscBoundary E) := by simp [mscLowOf]
  unfold distFromWalk
  rw [hmo, hml, specGap_real, vStarPair, sub_conj_div, traceGap_conj, ← cplx_realX]
  simp only [vReal, xReal, Real.toNNReal_coe] at hd hsum
  refine (hd.trans (mul_le_mul_of_nonneg_left hsum zero_le)).trans ?_
  have hxc := (cAll_real hy B).1
  have hec := exitC_le_cAll hy B
  have hca := one_le_cAll hy B
  have hxp := exitC_pos hy B
  refine le_of_eq_of_le (ENNReal.ofReal_mul hxp.le).symm (ENNReal.ofReal_le_ofReal ?_)
  have e1 : exitC hy B * (μ * (1 + (bulkC B)⁻¹)) ≤ cDist hy B * μ := by
    have hP : 0 ≤ cAll hy B * (μ * (1 + (bulkC B)⁻¹)) := mul_nonneg (by linarith) (mul_nonneg hμ hb1)
    have := mul_le_mul_of_nonneg_right hec (mul_nonneg hμ hb1)
    have e : cDist hy B * μ = 4 * (cAll hy B * (μ * (1 + (bulkC B)⁻¹))) := by unfold cDist; ring
    linarith
  have e2 := chain_le_cBig hy hst hC (mul_nonneg hxp.le (by linarith)) hxc
  calc exitC hy B * (μ + chainC hy B * (geomK * h) + (μ * (bulkC B)⁻¹ + geomK * h))
      = exitC hy B * (μ * (1 + (bulkC B)⁻¹)) + exitC hy B * (chainC hy B + 1) * (geomK * h) := by ring
    _ ≤ cDist hy B * μ + C * J ^ (-0.1 : ℝ) := add_le_add e1 e2

/-- **The continuation error from `s_a` at a real parameter** (Proposition 5.9 (C) at `Δ = 0`, Lemma 5.14,
(5.21)). -/
theorem real_cont (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {C : ℝ} (hC : cBig hy B qStar Cd ν₀ ≤ C) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) (hεR : εd ≤ contR0 hy B)
    (hβ : ∀ k : ℕ, ((2 : ℝ) ^ k * heightLength (1 - (sJ : ℝ)) η) ^ (-(0.2 : ℝ)) + εd ≤ contR0 hy B)
    (hεd : εd ≤ εDist hy B qStar Cd) (h0 : η = 0) {E : ℝ} (hU : U = [(E : ℂ)]) {sa s : ℝ≥0} (hsa1 : sJ ≤ sa)
    (hsa : sa ≤ s) (hsT : s ≤ T) :
    let S := walkMatrix c Λ
    let Xo := twoRes (resOf S (H s) s E) (resOf S (H s) s E)ᴴ
    let Xoa := twoRes (resOf S (H sa) sa E) (resOf S (H sa) sa E)ᴴ
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xo * (1 - cplx S))) ∧
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xoa * (1 - cplx S))) ∧
      M7.contErrorReal S (cellAverage 𝒢) s sa (vStarPair (mscOf (E : ℂ)) (mscLowOf (E : ℂ)))
          (traceGap (branchOf S (H s) s E) fun x => conj (branchOf S (H s) s E x)) Xo
          (traceGap (branchOf S (H sa) sa E) fun x => conj (branchOf S (H sa) sa E x)) Xoa ≤
        ENNReal.ofReal (C * heightLength (1 - sa) η ^ (-0.1 : ℝ)) := by
  dsimp only
  have hE : (E : ℂ) ∈ U := by rw [hU]; exact List.mem_singleton_self _
  have hJT : sJ ≤ T := hsa1.trans (hsa.trans hsT)
  have hεd0 := tracked_εd_nonneg hy hst hM hTF hT hE hJT
  have hεd1 : εd ≤ 1 := hεd.trans ((εDist_le_small hy B qStar Cd).trans (by norm_num))
  have h1 : (sJ : ℝ) ≤ sa := NNReal.coe_le_coe.2 hsa1
  have h12 : (sa : ℝ) ≤ s := NNReal.coe_le_coe.2 hsa
  have h2 : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 hsT
  obtain ⟨-, -, -, hu, -, -⟩ := real_at hy hward hst hM hTF hT h0 hU hεd0 (h1.trans h12) h2
  obtain ⟨-, hUY, -⟩ := real_E hy hward hst hM hTF hT h0 hU hεd0 hεd1 h1 h12 h2
  have ko := (cont_opp hy hward hst hM hT hJT hTF hεR hβ hE hE h1 h12 h2).2
  have kt := two_chain hy hward hst hM hTF hT h0 hU hεd0 hεd h1 h12 h2
  simp only [vReal, xReal, Real.toNNReal_coe] at hu hUY kt
  simp only [pairOpp, gapOpp, Real.toNNReal_coe, specGap_real] at ko
  rw [geom_eq, ← ENNReal.ofReal_mul (contC_pos hy B).le] at ko
  simp only [← cplx_realX] at ko ⊢
  refine ⟨hu, hUY, ?_⟩
  unfold M7.contErrorReal M7.contErrorOpp
  rw [vStar_real] at ko ⊢
  rw [traceGap_conj, traceGap_conj] at ko ⊢
  have hh : 1 ≤ heightLength (1 - (sa : ℝ)) η :=
    (one_le_heightLength_sJ hst).trans (QD.Lib.DoublingScales.heightLength_le h1
      (hst.pos_of_le (NNReal.coe_le_coe.2 (hsa.trans (hsT.trans hTF)))))
  have hp : heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) ≤ heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hh0 : 0 ≤ heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hK := geomK_pos
  have hcc := contC_pos hy B
  have htc := twoC_pos hy B
  refine (add_le_add ko kt).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hcc.le (mul_nonneg hK.le hh0)) (mul_nonneg (by linarith) (mul_nonneg hK.le hh0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hca := (cAll_real hy B).2.2
  have h2c := two_cAll_geomK_le hy B hC
  have hA : 0 ≤ cAll hy B := by linarith
  calc contC hy B * (geomK * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ))) +
        (twoC hy B + 1) * (geomK * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)))
      = (contC hy B + twoC hy B + 1) * geomK * heightLength (1 - (sa : ℝ)) η ^ (-(0.2 : ℝ)) := by ring
    _ ≤ (2 * cAll hy B * geomK) * heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hK.le) hp hh0 (by positivity)
    _ ≤ C * heightLength (1 - (sa : ℝ)) η ^ (-0.1 : ℝ) :=
        mul_le_mul_of_nonneg_right h2c (Real.rpow_nonneg (by linarith) _)

end QD.Propagation
