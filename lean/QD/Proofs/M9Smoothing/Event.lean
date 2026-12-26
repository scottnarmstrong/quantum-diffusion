module

public import QD.Proofs.M9Smoothing.Forms
public import QD.Proofs.M9Smoothing.Law
public import QD.Lib.SmoothFacts
public import QD.Lib.BranchSel

/-!
# The real event as a Borel set of inputs, and conjugation

The real event of Lemma 14.10(i) with the smallness of §14.6 (§14.8), read at the trace field on
the positive branch, which is unique (Proposition 5.1); it is a Borel set of inputs, and "Conjugating the Hermitian input
transposes
the shifted resolvent at fixed upper parameter, by uniqueness, and keeps its traces. It therefore transposes `X`, `𝓕` and `𝒞` and
preserves `T`" (proof of Lemma 14.12).
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.Smooth QD.Lib.RelNormForms QD.Lib.PairIncrement
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {J E : ℝ} {𝒢 : Finpartition Λ} {n : ℕ}
  {Cpoly Cfac ε : ℝ}

/-- The trace field on the positive branch, selected from the input. -/
noncomputable def gsel (S : Matrix Λ Λ ℝ) (J E : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  QD.Lib.BranchSel.branchSel S (timeOf J) (E : ℂ) H

/-- The real event of Lemma 14.10(i) with the smallness of §14.6, at the trace field `g`. -/
def Real₀ (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (n : ℕ) (Cpoly Cfac ε : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
  H.IsHermitian ∧ IsRangeOne H ∧ IsPositiveBranch H S (timeOf J) E g ∧
  matOpNorm H ≤ J ∧ matOpNorm G ≤ J ^ (3 : ℝ) ∧ (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly) ∧
  FactorBounds S (tauOf J) Cfac (realT (cellAverage 𝒢) (timeOf J) E g) (twoRes G Gᴴ) (twoRes G G) ∧
  (relNorm (realU S (cellAverage 𝒢) (timeOf J) E g) (realC S (cellAverage 𝒢) (timeOf J) E g G -
      realU S (cellAverage 𝒢) (timeOf J) E g)).toReal + matOpNorm (realT (cellAverage 𝒢) (timeOf J) E g - 1) ≤ ε ∧
  relNorm (realU S (cellAverage 𝒢) (timeOf J) E g) (realC S (cellAverage 𝒢) (timeOf J) E g G -
      realU S (cellAverage 𝒢) (timeOf J) E g) ≠ ⊤

/-- The real event of the input. -/
def Good (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (n : ℕ) (Cpoly Cfac ε : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  Real₀ S J E 𝒢 n Cpoly Cfac ε H (gsel S J E H)

/-- `T` of the input. -/
noncomputable def TofH (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix Λ Λ ℂ :=
  realT (cellAverage 𝒢) (timeOf J) E (gsel S J E H)

/-- `𝒞` of the input. -/
noncomputable def CofH (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix Λ Λ ℂ :=
  realC S (cellAverage 𝒢) (timeOf J) E (gsel S J E H)
    (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H))

/-- `𝒲` of the input. -/
noncomputable def WofH (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (b : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  smoothingW b (formP (TofH S J E 𝒢 H)) (CofH S J E 𝒢 H)

/-- `Ψ` of the input. -/
noncomputable def PsiofH (S : Matrix Λ Λ ℝ) (J E : ℝ) (𝒢 : Finpartition Λ) (b : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  smoothingPsi b (WofH S J E 𝒢 b H)

lemma timeOf_mem {J : ℝ} (hJ : 1 ≤ J) : 0 ≤ timeOf J ∧ timeOf J ≤ 1 := by
  have h1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have h2 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [timeOf]
  constructor <;> linarith

lemma isStabilityBranch_of {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E : ℝ} {g : Λ → ℂ}
    (h : IsPositiveBranch H S s E g) : M4.IsStabilityBranch H S s (E : ℂ) g :=
  Or.inr ⟨Complex.ofReal_im E, by rwa [Complex.ofReal_re]⟩

lemma isStabilityBranch_iff {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E : ℝ} {g : Λ → ℂ} :
    M4.IsStabilityBranch H S s (E : ℂ) g ↔ IsPositiveBranch H S s E g := by
  refine ⟨fun h => ?_, isStabilityBranch_of⟩
  rcases h with h | h
  · exact absurd h.1 (by simp)
  · simpa using h.2

/-- The standing assumptions under which the branch is unique. -/
structure Ctx (S : Matrix Λ Λ ℝ) (M : ℕ) (J : ℝ) : Prop where
  stab : QD.Stability.Stmt
  walk : ∃ cstar : ℝ, 0 < cstar ∧ cstar ≤ 1 / 12 ∧ IsBox Λ ∧ ∃ c : Cond, (∀ x j, cstar ≤ c x j) ∧
    (∀ x, c.degree x ≤ 1 / 2) ∧ S = walkMatrix c Λ
  orb : 0 < M
  large : 1 ≤ J

lemma gsel_eq (h : Ctx S M J) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {g : Λ → ℂ}
    (hg : IsPositiveBranch H S (timeOf J) E g) : gsel S J E H = g := by
  obtain ⟨cstar, hc0, hc1, hbox, c, hc, hdeg, rfl⟩ := h.walk
  exact QD.Lib.BranchSel.branchSel_eq h.stab hc0 hc1 hbox hc hdeg h.orb hH (timeOf_mem h.large).1
    (timeOf_mem h.large).2 (isStabilityBranch_of hg)

lemma good_of_real (h : Ctx S M J) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hg : Real₀ S J E 𝒢 n Cpoly Cfac ε H g) : Good S J E 𝒢 n Cpoly Cfac ε H ∧ gsel S J E H = g := by
  have e := gsel_eq h hg.1 hg.2.2.1
  exact ⟨by rw [Good, e]; exact hg, e⟩

/-- Measurability of `T`, `𝒫`, `𝒰` and `𝒞` along measurable inputs with a measurable trace field. -/
lemma measM_forms {α : Type*} [MeasurableSpace α] {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : MeasM H)
    {g : α → Λ → ℂ} (hg : Measurable g) :
    let T := fun a => realT (cellAverage 𝒢) (timeOf J) E (g a)
    let G := fun a => shiftedResolvent (H a) S (timeOf J) (E : ℂ) (g a)
    MeasM T ∧ MeasM (fun a => formP (T a)) ∧ MeasM (fun a => realU S (cellAverage 𝒢) (timeOf J) E (g a)) ∧
      MeasM fun a => realC S (cellAverage 𝒢) (timeOf J) E (g a) (G a) := by
  intro T G
  have mG : MeasM G := measM_shiftedResolvent (s := fun _ => timeOf J) S hHm measurable_const _ hg
  have mX : MeasM fun a => twoRes (G a) (G a)ᴴ := measM_twoRes mG mG.conjTranspose
  have mT : MeasM fun a => realT (cellAverage 𝒢) (timeOf J) E (g a) := by
    have mv : Measurable fun a => traceGap (g a) (fun x => conj (g a x)) := by
      refine Measurable.of_eval fun x => ?_
      exact (((measurable_pi_apply x).comp hg).sub
        (Complex.continuous_conj.measurable.comp ((measurable_pi_apply x).comp hg))).div_const _
    refine (measM_const _).add (MeasM.smul measurable_const (MeasM.mul (fun i j => ?_) (measM_const _)))
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact ((measurable_pi_apply i).comp mv).sub measurable_const
    · simp only [diagonal_apply_ne _ hij]
      exact measurable_const
  have mP : MeasM fun a => formP (realT (cellAverage 𝒢) (timeOf J) E (g a)) :=
    (measM_transpose mT).mul mT
  have mU : MeasM fun a => realU S (cellAverage 𝒢) (timeOf J) E (g a) :=
    mP.sub (MeasM.smul measurable_const ((mP.mul (MeasM.inv ((measM_const _).add
      (MeasM.smul measurable_const mP)))).mul mP))
  have mC : MeasM fun a => realC S (cellAverage 𝒢) (timeOf J) E (g a) (G a) := by
    have mM : MeasM fun a => 1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (G a) (G a)ᴴ * (1 - cplx S)) :=
      (measM_const _).add (MeasM.smul measurable_const (mX.mul (measM_const _)))
    have mF : MeasM fun a => transfer S (1 - timeOf J) (twoRes (G a) (G a)ᴴ) :=
      (measM_const _).sub (mM.inv.mul (MeasM.smul measurable_const mX))
    exact ((measM_transpose mT).mul mF).mul mT
  exact ⟨mT, mP, mU, mC⟩

/-- The real event is a Borel set of the coordinates. -/
lemma measurableSet_good (h : Ctx S M J) {α : Type*} [MeasurableSpace α] {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (hR : ∀ a, IsRangeOne (H a)) :
    MeasurableSet {a | Good S J E 𝒢 n Cpoly Cfac ε (H a)} ∧ Measurable (fun a => gsel S J E (H a)) := by
  have hHm' : Measurable H := Measurable.of_eval fun i => Measurable.of_eval fun j => hHm i j
  have hg : Measurable fun a => gsel S J E (H a) := by
    obtain ⟨cstar, hc0, hc1, hbox, c, hc, hdeg, rfl⟩ := h.walk
    exact QD.Lib.BranchSel.measurable_branchSel h.stab hc0 hc1 hbox hc hdeg h.orb (timeOf_mem h.large) hHm' hH
  refine ⟨?_, hg⟩
  have hbr : MeasurableSet {a | IsPositiveBranch (H a) S (timeOf J) E (gsel S J E (H a))} := by
    have e : {a | IsPositiveBranch (H a) S (timeOf J) E (gsel S J E (H a))} =
        H ⁻¹' {X | ∃ g, M4.IsStabilityBranch X S (timeOf J) (E : ℂ) g} := by
      ext a
      constructor
      · intro ha
        exact ⟨_, isStabilityBranch_of ha⟩
      · intro ha
        exact isStabilityBranch_iff.1 (QD.Lib.BranchSel.branchSel_spec ha)
    rw [e]
    exact hHm' (QD.Lib.BranchSel.measurableSet_exists_branch S _ _)
  set G := fun a => shiftedResolvent (H a) S (timeOf J) (E : ℂ) (gsel S J E (H a)) with hGdef
  have mG : MeasM G := measM_shiftedResolvent (s := fun _ => timeOf J) S hHm measurable_const _ hg
  have mX : MeasM fun a => twoRes (G a) (G a)ᴴ := measM_twoRes mG mG.conjTranspose
  have mXX : MeasM fun a => twoRes (G a) (G a) := measM_twoRes mG mG
  obtain ⟨mT, -, mU, mC⟩ := measM_forms (S := S) (J := J) (E := E) (𝒢 := 𝒢) hHm hg
  have mN : MeasM fun a => 1 + (tauOf J : ℂ) • (twoRes (G a) (G a)ᴴ * (1 - cplx S)) :=
    (measM_const _).add (MeasM.smul measurable_const (mX.mul (measM_const _)))
  have mN' : MeasM fun a => 1 - (tauOf J : ℂ) • (twoRes (G a) (G a) * cplx S) :=
    (measM_const _).sub (MeasM.smul measurable_const (mXX.mul (measM_const _)))
  have mrel := measurable_relNorm mU (mC.sub mU)
  have mnT := measurable_matOpNorm (mT.sub (measM_const 1))
  have mim : ∀ x, Measurable fun a => (gsel S J E (H a) x).im := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hg)
  unfold Good Real₀ FactorBounds TransferFactorBounds RepeatedFactorBounds
  simp only [hH, hR, true_and]
  refine hbr.inter ?_
  refine (measurableSet_le (measurable_matOpNorm hHm) measurable_const).inter ?_
  refine (measurableSet_le (measurable_matOpNorm mG) measurable_const).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · have e : {a | ∀ x, 0 < (gsel S J E (H a) x).im ∧ ((gsel S J E (H a) x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly} =
        ⋂ x, {a | 0 < (gsel S J E (H a) x).im} ∩ {a | ((gsel S J E (H a) x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly} := by
      ext a
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change MeasurableSet {a | ∀ x, 0 < (gsel S J E (H a) x).im ∧ ((gsel S J E (H a) x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly}
    rw [e]
    exact MeasurableSet.iInter fun x => (measurableSet_lt measurable_const (mim x)).inter
      (measurableSet_le (mim x).inv measurable_const)
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.inter ?_ ?_
    · refine (measurableSet_le (measurable_matOpNorm mT) measurable_const).inter ?_
      refine (measurableSet_le (measurable_matOpNorm (MeasM.smul measurable_const mX)) measurable_const).inter ?_
      exact (measurableSet_isUnit mN).inter (measurableSet_le (measurable_matOpNorm mN.inv) measurable_const)
    · refine (measurableSet_le (measurable_matOpNorm (MeasM.smul measurable_const mXX)) measurable_const).inter ?_
      exact (measurableSet_isUnit mN').inter (measurableSet_le (measurable_matOpNorm mN'.inv) measurable_const)
  refine (measurableSet_le (mrel.ennreal_toReal.add mnT) measurable_const).inter ?_
  exact (mrel (measurableSet_singleton ⊤)).compl

/-- The properties of `T` and `𝒞` on the real event. -/
lemma good_data (h : Ctx S M J) (hM1 : QD.M1Variational.Stmt) (hE : E ^ 2 < 4) (hε0 : 0 < ε) (hε14 : ε ≤ 1 / 14)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hg : Good S J E 𝒢 n Cpoly Cfac ε H) :
    IsData S J (7 * ε) (TofH S J E 𝒢 H) (CofH S J E 𝒢 H) ∧ IsRealM (TofH S J E 𝒢 H) ∧
      IsRealM (CofH S J E 𝒢 H) := by
  obtain ⟨cstar, hc0, hc1, hbox, c, hc, hdeg, rfl⟩ := h.walk
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos h.large
  have hvE : 0 < √(4 - E ^ 2) / 2 := div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
  obtain ⟨hHerm, -, hbr, -, -, -, hfac, hsmall, hfin⟩ := hg
  obtain ⟨hTr, hTn, hform, h1, h1t⟩ := realForms_facts hM1 hc0 hc1 hbox hc hdeg hJ0 hHerm hvE hbr 𝒢 hε0 hε14
    hfac.1.2.2.1 hsmall hfin
  have hTn' : ‖TofH (walkMatrix c Λ) J E 𝒢 H - 1‖ ≤ ε := by
    rw [Matrix.cstar_norm_def]
    exact hTn
  have hTreal : IsRealM (TofH (walkMatrix c Λ) J E 𝒢 H) := isRealM_iff.2 hTr
  refine ⟨⟨hTr, le_trans hTn' (by linarith), hform, h1, h1t⟩, hTreal, ?_⟩
  set G := shiftedResolvent H (walkMatrix c Λ) (timeOf J) (E : ℂ) (gsel (walkMatrix c Λ) J E H) with hG
  have hX : IsRealM (twoRes G Gᴴ) := isRealM_iff.2 fun x y => by
    rw [QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_im]
  have hL : IsRealM (1 - cplx (walkMatrix c Λ)) := isRealM_one.sub (isRealM_cplx _)
  have hF : IsRealM (transfer (walkMatrix c Λ) (1 - timeOf J) (twoRes G Gᴴ)) :=
    isRealM_one.sub (((isRealM_one.add ((hX.mul hL).smul _)).inv).mul (hX.smul _))
  exact (hTreal.transpose.mul hF).mul hTreal

/-- Conjugating the input transposes `𝒞` and `Ψ` and keeps the branch and `T`. -/
lemma good_transpose (h : Ctx S M J) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hg : Good S J E 𝒢 n Cpoly Cfac ε H) :
    TofH S J E 𝒢 Hᵀ = TofH S J E 𝒢 H ∧ CofH S J E 𝒢 Hᵀ = (CofH S J E 𝒢 H)ᵀ ∧
      ∀ b, PsiofH S J E 𝒢 b Hᵀ = (PsiofH S J E 𝒢 b H)ᵀ := by
  obtain ⟨cstar, hc0, hc1, hbox, c, hc, hdeg, hS⟩ := h.walk
  have hW : IsWalk S := hS ▸ isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  obtain ⟨hHerm, -, hbr, -, -, -, hfac, -, -⟩ := hg
  have e : gsel S J E Hᵀ = gsel S J E H := gsel_eq h hHerm.transpose (isPositiveBranch_transpose hbr)
  have hT : TofH S J E 𝒢 Hᵀ = TofH S J E 𝒢 H := by rw [TofH, TofH, e]
  have hN : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H))
      (shiftedResolvent H S (timeOf J) (E : ℂ) (gsel S J E H))ᴴ * (1 - cplx S))) := by
    have e2 : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
    rw [e2]
    exact hfac.1.2.2.1
  have hC : CofH S J E 𝒢 Hᵀ = (CofH S J E 𝒢 H)ᵀ := by
    unfold CofH realC
    rw [e, shiftedResolvent_transpose, twoRes_conj_transpose, (transfer_transpose (cplx_transpose hW) _ _ hN).2,
      ← comparison_transpose]
  refine ⟨hT, hC, fun b => ?_⟩
  unfold PsiofH WofH smoothingPsi
  rw [hT, hC, ← smoothingW_transpose, ← transpose_nonsing_inv, transpose_smul]

end QD.M9Smoothing
