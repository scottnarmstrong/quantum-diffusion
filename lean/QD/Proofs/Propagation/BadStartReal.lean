module

public import QD.Proofs.Propagation.BadStart
public import QD.Proofs.Propagation.Consts
public import QD.Statements.M1.WardPairClaim
public import QD.Lib.ModDirection
public import QD.Lib.Resolvent
public import QD.Lib.RealTEq
public import QD.Lib.InputchangeShared
public import QD.Lib.GridTerm

/-!
# Proposition 11.1: the initial event at a real parameter

Source: ("At a real parameter the distance to the reference is bounded by Lemma 5.17"). At a real
energy `E` the data of the initial event are `v = Im g > 0` (crude bounds), `X = 𝒳(G, G^*) ≥ 0` entrywise, the Ward pair of
`WardPairClaim` at `(E, Ē)` (the second solution is `ḡ`, with resolvent `G^*`), the invertible transfer and `ε(τ) ≤ μ`; the
transform satisfies `‖T - 1‖ ≤ μ/v_*(E)` by the cell root mean square. Lemma 5.17 then bounds the distance from the walk by
`C(1 + C_bulk⁻¹)μ ≤ ε_d`, and `T` is invertible.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.RealTEq QD.Lib.GridTerm QD.Lib.InputchangeShared

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

lemma specGap_real (E : ℝ) : specGap (E : ℂ) (conj (E : ℂ)) = 0 := by
  rw [Complex.conj_ofReal, specGap, sub_self, zero_div]

lemma shiftedArg_conj {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s E : ℝ)
    (g : Λ → ℂ) : shiftedArg H S s E (fun x => conj (g x)) = (shiftedArg H S s E g)ᴴ := by
  unfold shiftedArg
  have e : cplx S *ᵥ (fun x => conj (g x)) = star (cplx S *ᵥ g) := QD.Lib.cplx_mulVec_star S g
  rw [e, QD.Lib.orbDiag_star]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- At a real energy the conjugate trace field solves the equation, with resolvent `G^*`. -/
lemma solves_conj {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {g : Λ → ℂ} (h : SolvesShifted H S s (E : ℂ) g) :
    SolvesShifted H S s (E : ℂ) (fun x => conj (g x)) ∧
      shiftedResolvent H S s E (fun x => conj (g x)) = (shiftedResolvent H S s E g)ᴴ := by
  have hr : shiftedResolvent H S s E (fun x => conj (g x)) = (shiftedResolvent H S s E g)ᴴ := by
    unfold shiftedResolvent
    rw [shiftedArg_conj hH, Matrix.conjTranspose_nonsing_inv]
  refine ⟨⟨?_, fun x => ?_⟩, hr⟩
  · rw [shiftedArg_conj hH]
    exact (Matrix.isUnit_conjTranspose _).2 h.1
  · rw [hr]
    change conj (g x) = _
    rw [h.2 x]
    exact (congrFun (QD.Lib.siteTraces_conjTranspose (shiftedResolvent H S s E g)) x).symm

/-- `X = 𝒳(G, G^*)` is a real matrix. -/
noncomputable def realX (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℝ :=
  fun x y => (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2

lemma cplx_realX (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : cplx (realX G) = twoRes G Gᴴ := by
  ext x y
  rw [QD.Lib.Resolvent.twoRes_conjTranspose]
  rfl

lemma realX_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : 0 ≤ realX G x y := by
  unfold realX
  positivity

lemma exitC_le_cAll (hy : Hyps) (B : Base) : exitC hy B ≤ cAll hy B := by
  have h1 := contC_pos hy B
  have h2 := exitC_pos hy B
  have h3 := recC_pos hy B
  have h4 := twoC_pos hy B
  have h5 := chainC_pos hy B
  have e1 : (1 : ℝ) ≤ (contC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) * (chainC hy B + 1) := by
    have a1 : (1 : ℝ) ≤ (contC hy B + 1) * (recC hy B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have a2 : (1 : ℝ) ≤ (contC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) :=
      one_le_mul_of_one_le_of_one_le a1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le a2 (by linarith)
  have e : cAll hy B = (exitC hy B + 1) * ((contC hy B + 1) * (recC hy B + 1) * (twoC hy B + 1) * (chainC hy B + 1)) := by
    unfold cAll
    ring
  have e2 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ exitC hy B + 1) e1
  linarith

/-- `C_bulk ≤ v_*(E)` on the window. -/
lemma bulkC_le_vStar {E : ℝ} (hE : |E| ≤ max |B.a| |B.b|) : bulkC B ≤ vStarReal E := by
  have hA := sq_le_of_abs_le hE
  have h2 := Standing.max_abs_lt_two (B := B)
  have h0 : 0 ≤ max |B.a| |B.b| := (abs_nonneg _).trans (le_max_left _ _)
  set y := 4 - max |B.a| |B.b| ^ 2 with hy
  have hy0 : 0 < y := by nlinarith
  have hy4 : y ≤ 4 := by nlinarith
  have hs : √y ≤ √(4 - E ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : √y ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy4
  have hsq : √y * √y = y := Real.mul_self_sqrt hy0.le
  have hsp : 0 ≤ √y := Real.sqrt_nonneg y
  rw [vStarReal, QD.Lib.BranchRegularity.mscBoundary_im, bulkC]
  nlinarith

/-- The arithmetic of the constants: `μ(1 + C_bulk⁻¹) ≤ ε_d/8` and `ε_d ≤ c₀/4`. -/
lemma real_arith (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (hμ0 : μ ≤ mu0 hy B qStar Cd) :
    cAll hy B * (μ * (1 + (bulkC B)⁻¹)) ≤ εDist hy B qStar Cd / 8 ∧ εDist hy B qStar Cd ≤ exitC0 hy B / 4 := by
  have hk := cDist_mul_mu0_le hy B qStar Cd
  have hc := cDist_pos hy B
  have h1 : (cDist hy B + 1) * μ ≤ (cDist hy B + 1) * mu0 hy B qStar Cd := mul_le_mul_of_nonneg_left hμ0 (by linarith)
  have h2 : (cDist hy B + 1) * μ = 4 * (cAll hy B * (μ * (1 + (bulkC B)⁻¹))) + μ := by
    unfold cDist
    ring
  have h4 := εDist_le_cSmall hy B qStar Cd
  have h5 : cSmall hy B ≤ exitC0 hy B := min_le_left _ _
  constructor
  · linarith only [hk, h1, h2, hμ]
  · linarith only [h4, h5]

/-- **The real-parameter conditions at `s_J`** from the initial event (Lemma 5.17 and `WardPairClaim`): the distance from
the
walk is at most `ε_d` and at most `C_dist μ`. -/
theorem init_real_bound (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hJF : sJ ≤ sF) {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hμ0 : μ ≤ mu0 hy B qStar Cd)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U H) :
    η = 0 → ∀ z ∈ U,
      (distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
          (branchOf (walkMatrix c Λ) H sJ z) (fun x => conj (branchOf (walkMatrix c Λ) H sJ z x))
          (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z)ᴴ) ≤
          ENNReal.ofReal (εDist hy B qStar Cd) ∧
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
          (branchOf (walkMatrix c Λ) H sJ z) (fun x => conj (branchOf (walkMatrix c Λ) H sJ z x))
          (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z)ᴴ) ≤
          ENNReal.ofReal (cDist hy B * μ)) ∧
        IsUnit (realT (cellAverage 𝒢) sJ z.re (branchOf (walkMatrix c Λ) H sJ z)) := by
  intro h0 z hz
  obtain ⟨hH, hd⟩ := init_data hy hst hM hI
  obtain ⟨hb, hcr, -, -, -, hre⟩ := hd z hz
  obtain ⟨hrms, hunit, hrel⟩ := hre h0
  obtain ⟨E, hUE⟩ : ∃ E : ℝ, U = [(E : ℂ)] := by
    rcases hst.params with ⟨-, E, hUE⟩ | ⟨hη, -⟩
    · exact ⟨E, hUE⟩
    · exact absurd h0 hη.ne'
  have hzE : z = E := by
    rw [hUE, List.mem_singleton] at hz
    exact hz
  have hEI : E ∈ Set.Icc B.a B.b := by simpa [hzE] using hst.re z hz
  have hEabs : |E| ≤ max |B.a| |B.b| := by simpa [hzE] using hst.re_abs_le z hz
  subst hzE
  have hsJ1 : (sJ : ℝ) < 1 := (NNReal.coe_le_coe.2 hJF).trans_lt (hst.sF_lt_one h0)
  have hτ : (0 : ℝ) < 1 - sJ := by linarith only [hsJ1]
  simp only [Complex.ofReal_re] at hrms hunit hrel hb ⊢
  have hsol : SolvesShifted H (walkMatrix c Λ) sJ (E : ℂ) (branchOf (walkMatrix c Λ) H sJ E) := by
    rcases hb with h | ⟨-, h⟩
    · exact absurd h.1 (by simp)
    · exact h.2.1
  obtain ⟨hsolc, hGc⟩ := solves_conj hH hsol
  set S := walkMatrix c Λ with hS
  set g := branchOf S H sJ (E : ℂ) with hg
  set G := resOf S H sJ (E : ℂ) with hG
  have hGd : shiftedResolvent H S sJ E g = G := rfl
  rw [hGd] at hGc
  -- the data
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have hvpos : ∀ x, 0 < (g x).im := fun x =>
    lt_of_lt_of_le (inv_pos.2 hR) (QD.Lib.SiteFacts.im_g_bounds hM (trace_of_branch hb) hcr.2.1 x).1
  have hw := ((hward B.cstar B.hc0 B.hc1 Λ hst.isBox c hst.hc hst.hdeg sJ sJ.2 hsJ1.le).1 M hM H hH E E g _ hsol
    hsolc).1
  have e0 : specGap (E : ℂ) (E : ℂ) = 0 := by rw [specGap, sub_self, zero_div]
  rw [hGd, hGc, e0, traceGap_conj, ← cplx_realX] at hw
  rw [← cplx_realX] at hunit
  rw [realT_eq, ← cplx_realX] at hrel
  -- the transform
  have hvS : bulkC B ≤ vStarReal E := bulkC_le_vStar hEabs
  have hb0 := bulkC_pos B
  have hTn : ‖transformT (cellAverage 𝒢) (1 - sJ) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) - 1‖ ≤
      μ * (bulkC B)⁻¹ := by
    have hv0 : ((vStarReal E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith only [hvS, hb0])
    rw [transformT_sub_one _ hτ.ne' hv0, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hvS, hb0])]
    have hA := norm_diagonal_mul_cellAverage_le 𝒢 (fun x => (((g x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ)) hμ
      fun Q hQ => boxMean_sub_im_le (hrms Q hQ)
    have hi : (vStarReal E)⁻¹ ≤ (bulkC B)⁻¹ := inv_anti₀ hb0 hvS
    calc (vStarReal E)⁻¹ * _ ≤ (bulkC B)⁻¹ * μ := mul_le_mul hi hA (norm_nonneg _) (inv_pos.2 hb0).le
      _ = μ * (bulkC B)⁻¹ := mul_comm _ _
  obtain ⟨ha1, ha2⟩ := real_arith hy B qStar Cd hμ hμ0
  have hK0 : 0 ≤ μ * (1 + (bulkC B)⁻¹) := mul_nonneg hμ (by positivity)
  have hKc : μ * (1 + (bulkC B)⁻¹) ≤ cAll hy B * (μ * (1 + (bulkC B)⁻¹)) :=
    le_mul_of_one_le_left hK0 (one_le_cAll hy B)
  have hsum : relError S (1 - sJ) (transformT (cellAverage 𝒢) (1 - sJ) 0 ((vStarReal E : ℝ) : ℂ)
      (fun x => (((g x).im : ℝ) : ℂ))) (cplx (realX G)) + ENNReal.ofReal (matOpNorm (transformT (cellAverage 𝒢)
      (1 - sJ) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) - 1)) ≤
      ENNReal.ofReal (μ * (1 + (bulkC B)⁻¹)) := by
    rw [QD.Lib.Moment.matOpNorm_eq_norm, mul_one_add, ENNReal.ofReal_add hμ (by positivity)]
    exact add_le_add hrel (ENNReal.ofReal_le_ofReal hTn)
  have hex := ((hy.exit B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb).choose_spec.choose_spec.2.2 Λ hst.isBox c hst.hc
    hst.hdeg 𝒢 sJ sJ.2 hsJ1).2 E hEI (fun x => (g x).im) (realX G) hvpos (realX_nonneg G)
  dsimp only at hex
  have hd := hex hw hunit (hsum.trans (ENNReal.ofReal_le_ofReal (by
    have := exitC0_pos hy B
    change _ ≤ exitC0 hy B
    linarith only [ha1, ha2, hKc, this])))
  have hC := exitC_le_cAll hy B
  have hCp := exitC_pos hy B
  have hfin : ENNReal.ofReal (exitC hy B) * ENNReal.ofReal (μ * (1 + (bulkC B)⁻¹)) ≤
      ENNReal.ofReal (εDist hy B qStar Cd) := by
    rw [← ENNReal.ofReal_mul hCp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right hC hK0
    have := εDist_pos hy B qStar Cd
    linarith only [ha1, this, ‹exitC hy B * _ ≤ cAll hy B * _›]
  have hmo : mscOf (E : ℂ) = mscBoundary E := by simp [mscOf]
  have hml : mscLowOf (E : ℂ) = conj (mscBoundary E) := by simp [mscLowOf]
  have hfin' : ENNReal.ofReal (exitC hy B) * ENNReal.ofReal (μ * (1 + (bulkC B)⁻¹)) ≤
      ENNReal.ofReal (cDist hy B * μ) := by
    rw [← ENNReal.ofReal_mul hCp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right hC hK0
    have e : cDist hy B * μ = 4 * (cAll hy B * (μ * (1 + (bulkC B)⁻¹))) := by unfold cDist; ring
    have h2 : 0 ≤ cAll hy B * (μ * (1 + (bulkC B)⁻¹)) := le_trans hK0 hKc
    linarith only [h1, e, h2]
  constructor
  · unfold distFromWalk
    rw [hmo, hml, specGap_real, vStarPair, sub_conj_div, traceGap_conj, ← cplx_realX]
    have h := hd.trans (mul_le_mul_of_nonneg_left hsum zero_le)
    exact ⟨h.trans hfin, h.trans hfin'⟩
  · rw [realT_eq]
    refine QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hTn ?_
    have h1 := εDist_le_small hy B qStar Cd
    have h2 : μ * (bulkC B)⁻¹ ≤ μ * (1 + (bulkC B)⁻¹) := mul_le_mul_of_nonneg_left (by linarith only) hμ
    linarith only [h1, h2, hKc, ha1]

/-- **The real-parameter conditions at `s_J`**: the distance from the walk is at most `ε_d`, the transform is invertible. -/
theorem init_real (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) (hJF : sJ ≤ sF) {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hμ0 : μ ≤ mu0 hy B qStar Cd)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U H) :
    η = 0 → ∀ z ∈ U,
      distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) sJ z (conj z) (mscOf z) (mscLowOf z)
          (branchOf (walkMatrix c Λ) H sJ z) (fun x => conj (branchOf (walkMatrix c Λ) H sJ z x))
          (twoRes (resOf (walkMatrix c Λ) H sJ z) (resOf (walkMatrix c Λ) H sJ z)ᴴ) ≤
          ENNReal.ofReal (εDist hy B qStar Cd) ∧
        IsUnit (realT (cellAverage 𝒢) sJ z.re (branchOf (walkMatrix c Λ) H sJ z)) := fun h0 z hz =>
  ⟨(init_real_bound hy hward hst hM hJF hμ hμ0 hI h0 z hz).1.1, (init_real_bound hy hward hst hM hJF hμ hμ0 hI h0 z hz).2⟩

end QD.Propagation
