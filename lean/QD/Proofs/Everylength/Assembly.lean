module

public import QD.Proofs.Everylength.Short
public import QD.Proofs.Everylength.Long
public import QD.Proofs.Everylength.Numerics
public import QD.Lib.HeightStart
public import QD.Lib.MatImPart
public import QD.Lib.ImaginaryTools
public import QD.Lib.Walk
public import QD.Lib.BranchRegularity.Limit

/-!
# Steps 1 and 2 of Proposition 12.4 on one path

-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.Everylength

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ}

lemma br_trace {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E η : ℝ} {g : Λ → ℂ} (hη : 0 ≤ η) (h : Br H S s E η g)
    (x : Λ) : g x = siteTrace (shiftedResolvent H S s ⟨E, η⟩ g) x := by
  unfold Br at h
  split_ifs at h with h0
  · exact h.2.1.2 x
  · obtain rfl : η = 0 := le_antisymm (le_of_not_gt h0) hη
    exact h.2.1.2 x

/-- The heights at the time `s_J`. -/
lemma heights {J η : ℝ} (hJ : 2 ≤ J) (hη : 0 ≤ η) (hηJ : η ≤ J ^ (-10 : ℝ)) :
    0 < 1 - timeOf J + η ∧ 1 ≤ heightLength (1 - timeOf J) η ∧ heightLength (1 - timeOf J) η ≤ J ∧
      J / 2 ≤ heightLength (1 - timeOf J) η := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h2 : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by
    rw [Real.rpow_neg hJ0.le, Real.rpow_two]
  have h4 : J ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [h2, one_div]
    exact inv_anti₀ (by norm_num) ((show (4 : ℝ) = 2 ^ 2 by norm_num) ▸ pow_le_pow_left₀ zero_le_two hJ 2)
  have h10 : η ≤ J ^ (-2 : ℝ) := hηJ.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have hτ : 1 - timeOf J = J ^ (-2 : ℝ) := one_sub_timeOf J
  have hτ0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hpos : 0 < 1 - timeOf J + η := by
    rw [hτ]
    linarith
  refine ⟨hpos, ?_, QD.Lib.heightLength_start_le hJ0 hη, ?_⟩
  · refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos ?_ (by norm_num)
    rw [hτ]
    linarith
  · have e : J / 2 = (4 * (J ^ 2)⁻¹) ^ (-(1 / 2) : ℝ) := by
      have h : (4 * (J ^ 2)⁻¹ : ℝ) = ((J / 2) ^ 2)⁻¹ := by
        field_simp
        ring
      rw [h, Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
    rw [e]
    refine Real.rpow_le_rpow_of_nonpos hpos ?_ (by norm_num)
    rw [hτ, ← h2]
    linarith

/-- The bounds of Proposition 10.3 and (10.3) for every branch solution give `Raw`. -/
lemma raw_of_bounds {Cpr q Cq C₂ c₁ C₁ s E η : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hb : let G := shiftedResolvent H S s ⟨E, η⟩ g
      let h := heightLength (1 - s) η
      (∀ x y, matOpNorm (block G x y) ≤ Cq * profile Cpr q h x.1 y.1) ∧
      (∀ x, ‖g x - mc E η‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
      distFromWalk S (cellAverage (M6.singletonGrid Λ)) s ⟨E, η⟩ (conj (⟨E, η⟩ : ℂ)) (mc E η) (conj (mc E η)) g
          (fun x => conj (g x)) (twoRes G Gᴴ) ≤ ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ)) ∧
      matOpNorm H ≤ C₂ ∧
      (∀ x y, (twoRes G Gᴴ x y).re ≤ C₂ * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ x y, ‖(twoRes G G - walkKernel S s (mc E η) (mc E η)) x y‖ ≤
        Cq * (M : ℝ) ^ (-0.5 : ℝ) * M6.sqProfile Cpr q h x.1 y.1) ∧
      (∀ i : Fin 3, displacementError (1 - s) η i (twoRes G Gᴴ) (walkKernel S s (mc E η) (conj (mc E η))) ≤
        (M : ℝ) ^ (-0.47 : ℝ)) ∧
      (η = 0 → IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        relError S (1 - s) (realT (cellAverage (M6.singletonGrid Λ)) s E g) (twoRes G Gᴴ) ≤
          ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))))
    (hd : ∀ x, (matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) - ((c₁ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((C₁ : ℝ) : ℂ) • 1 - matImPart (block (shiftedResolvent H S s ⟨E, η⟩ g) x x)).PosSemidef ∧
      matOpNorm (block (shiftedResolvent H S s ⟨E, η⟩ g) x x) ≤ C₁)
    (htr : ∀ x, g x = siteTrace (shiftedResolvent H S s ⟨E, η⟩ g) x) :
    Raw S Cpr q Cq C₂ c₁ C₁ s E η H g := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8⟩ := hb
  exact ⟨htr, h4, h1, h2, h3, h6, h7, h8, hd⟩

lemma rpow_small {bexp e a : ℝ} (hM : 1 ≤ M) (h : a ≤ e * bexp) :
    ((M : ℝ) ^ bexp) ^ (-e) ≤ (M : ℝ) ^ (-a) := by
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hM) ?_
  linarith

variable {bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ d e Cg c₀ Cm CN Cemp J μ E η : ℝ}

lemma fits_of_large (L : Large M bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ d e Cg c₀ Cm CN)
    (hν : 0 < ν₀) (hCpr : 1 ≤ Cpr) (hq : 4 ≤ q) (hCq : 0 < Cq) (hc₁ : 0 < c₁)
    (hemp : C₁ + 1 ≤ Cemp) (hemp' : 2 * c₁⁻¹ ≤ Cemp) (hJ : (M : ℝ) ^ bexp ≤ J) (hη : 0 ≤ η)
    (hηJ : η ≤ J ^ (-10 : ℝ)) (hμ : (M : ℝ) ^ (-0.48 : ℝ) ≤ μ) :
    Fits M Cpr q Cq C₂ c₁ C₁ (timeOf J) η ν₀ Cemp J μ := by
  have hJ2 : 2 ≤ J := L.L2.trans hJ
  have hJ0 : 0 < J := by linarith
  have hL0 : (0 : ℝ) ≤ (M : ℝ) ^ bexp := zero_le_two.trans L.L2
  have hM1 : 1 ≤ M := le_trans (by norm_num) L.M5
  have hci : 0 < c₁⁻¹ := inv_pos.2 hc₁
  obtain ⟨hpos, h1, h2, -⟩ := heights hJ2 hη hηJ
  have mono : ∀ {ν : ℝ}, 0 ≤ ν → ((M : ℝ) ^ bexp) ^ ν ≤ J ^ ν := fun hν => Real.rpow_le_rpow hL0 hJ hν
  have herr1 := L.err1.trans hμ
  have herr2 : 54 * (Cpr * q) ^ 2 * (Cq * (M : ℝ) ^ (-0.5 : ℝ)) ≤ μ :=
    (mul_assoc _ _ _).symm.le.trans (L.err2.trans hμ)
  have herr3 : (M : ℝ) ^ (-0.49 : ℝ) ≤ μ :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hM1) (by norm_num)).trans hμ
  exact ⟨by linarith, hν.le, hM1, hCpr, hq, hpos, h1, h2, hc₁, hCq.le, L.C2.trans (mono hν.le),
    L.Cq2.trans (mono (half_pos hν).le), by linarith, by linarith, by linarith,
    le_trans (by linarith) (L.big1.trans (mono hν.le)), le_trans (by linarith) (L.big2.trans (mono hν.le)),
    herr1, herr2, herr3, L.err4⟩

/-- A lower and an upper Loewner bound of the imaginary part under a perturbation of norm at most `δ`. -/
lemma loewner_perturb {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {c C δ : ℝ} (hδ : 0 < δ)
    (h : ‖B - A‖ ≤ δ) (h1 : (matImPart A - (c : ℂ) • 1).PosSemidef) (h2 : ((C : ℂ) • 1 - matImPart A).PosSemidef) :
    (matImPart B - (((c - δ : ℝ)) : ℂ) • 1).PosSemidef ∧ ((((C + δ : ℝ)) : ℂ) • 1 - matImPart B).PosSemidef := by
  set D := matImPart (B - A) with hD
  have hBA : matImPart B = matImPart A + D := by
    rw [hD]
    unfold matImPart
    rw [Matrix.conjTranspose_sub, ← smul_add]
    congr 1
    abel
  have hDn : ‖D‖ ≤ δ := (QD.Lib.MatImPart.norm_matImPart_le _).trans h
  have hDh : D.IsHermitian := QD.Lib.ImaginaryTools.isHermitian_matImPart _
  have hsa : (((δ⁻¹ : ℝ) : ℂ) • D).IsHermitian := by
    refine hDh.smul ?_
    exact Complex.conj_ofReal _
  have hnorm : ‖((δ⁻¹ : ℝ) : ℂ) • D‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), inv_mul_le_one₀ hδ]
    exact hDn
  obtain ⟨hp, hm⟩ := QD.Lib.Walk.posSemidef_one_add_sub hsa hnorm
  have hδ' : (0 : ℂ) ≤ (δ : ℂ) := Complex.zero_le_real.2 hδ.le
  have hcancel : (δ : ℂ) * ((δ⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hδ.ne', Complex.ofReal_one]
  have hp' := hp.smul hδ'
  have hm' := hm.smul hδ'
  rw [smul_add, smul_smul, hcancel, one_smul] at hp'
  rw [smul_sub, smul_smul, hcancel, one_smul] at hm'
  constructor
  · have e : matImPart B - (((c - δ : ℝ)) : ℂ) • 1 = (matImPart A - (c : ℂ) • 1) + ((δ : ℂ) • 1 + D) := by
      rw [hBA]
      push_cast
      module
    rw [e]
    exact h1.add hp'
  · have e : (((C + δ : ℝ)) : ℂ) • 1 - matImPart B = ((C : ℂ) • 1 - matImPart A) + ((δ : ℂ) • 1 - D) := by
      rw [hBA]
      push_cast
      module
    rw [e]
    exact h2.add hm'

/-- **Step 2** on one path: the data at `s_J` from those at `s_{L_0}` and the continuation (proof of
Proposition 12.4). -/
lemma pt_of_run {δ M₁ : ℝ → ℝ} {s₀ s : ℝ} {H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ g : Λ → ℂ}
    (L : Large M bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ d e Cg c₀ Cm CN) (hb : 1000 ≤ bexp) (hν : 0 < ν₀)
    (hν1 : ν₀ ≤ 1) (hCpr : 1 ≤ Cpr) (hq : 4 ≤ q) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hemp : C₁ + 1 ≤ Cemp) (hemp' : 2 * c₁⁻¹ ≤ Cemp) (hJ : (M : ℝ) ^ bexp ≤ J)
    (hfar : ((M : ℝ) ^ bexp) ^ (100 / ν₀) ≤ J) (hs : s = timeOf J) (hη : 0 ≤ η) (hηJ : η ≤ J ^ (-10 : ℝ))
    (hδ : (M : ℝ) ^ (-0.48 : ℝ) ≤ δ (1 / 6)) (hM₁ : M₁ (1 / 6) ≤ M)
    (R₀ : Raw S Cpr q Cq C₂ c₁ C₁ s₀ E η H₀ g₀) (hg : Br H S s E η g) (hnorm : matOpNorm H ≤ 27 * K)
    (R : Run S Cpr q ((M : ℝ) ^ bexp) s₀ s E η Cdist C ((M : ℝ) ^ (-0.48 : ℝ)) δ M₁ H₀ H g₀ g) :
    Pt S Cpr q ν₀ Cemp J ((M : ℝ) ^ (-0.475 : ℝ)) s E η H g := by
  set L₀ : ℝ := (M : ℝ) ^ bexp with hL₀
  have hM1 : 1 ≤ M := le_trans (by norm_num) L.M5
  have hL2 : 2 ≤ L₀ := L.L2
  have hL0 : 0 < L₀ := by linarith
  have hL1 : 1 ≤ L₀ := by linarith
  have hJ2 : 2 ≤ J := hL2.trans hJ
  have hJ0 : 0 < J := by linarith
  have hci : 0 < c₁⁻¹ := inv_pos.2 hc₁
  have hCemp : 0 < Cemp := by linarith
  have mono : ∀ {ν : ℝ}, 0 ≤ ν → L₀ ^ ν ≤ J ^ ν := fun hν => Real.rpow_le_rpow hL0.le hJ hν
  set δ₀ : ℝ := L₀ ^ (-(1 / 4 : ℝ)) with hδ₀
  have hδ0 : 0 < δ₀ := Real.rpow_pos_of_pos hL0 _
  have hδM : δ₀ ≤ (M : ℝ) ^ (-0.5 : ℝ) := rpow_small hM1 (by linarith)
  have hδc : δ₀ ≤ c₁ / 2 := hδM.trans L.half
  have hδ1 : δ₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h01 : L₀ ^ (-0.1 : ℝ) ≤ (M : ℝ) ^ (-0.49 : ℝ) := by
    have h := rpow_small (M := M) (bexp := bexp) (e := 0.1) (a := 0.49) hM1 (by linarith)
    rwa [← hL₀, show (-(0.1 : ℝ)) = -0.1 by norm_num, show (-(0.49 : ℝ)) = -0.49 by norm_num] at h
  have h4948 : (M : ℝ) ^ (-0.49 : ℝ) ≤ (M : ℝ) ^ (-0.48 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hM1) (by norm_num)
  have hdist : Cdist * (M : ℝ) ^ (-0.48 : ℝ) + C * L₀ ^ (-0.1 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ) := by
    refine le_trans ?_ L.l2
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h01.trans h4948) hC.le)
  obtain ⟨-, h1h, hhJ, hhalf⟩ := heights hJ2 hη hηJ
  rw [← hs] at h1h hhJ hhalf
  have hh40 : L₀ ^ (40 : ℝ) ≤ heightLength (1 - s) η := by
    have h100 : (100 : ℝ) ≤ 100 / ν₀ := (le_div_iff₀ hν).2 (by linarith)
    have h41 : L₀ ^ (41 : ℝ) ≤ J := (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans hfar
    have h2 : 2 * L₀ ^ (40 : ℝ) ≤ L₀ ^ (41 : ℝ) := by
      rw [show (41 : ℝ) = 40 + 1 by norm_num, Real.rpow_add_one hL0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL0.le _)
    linarith
  set G := shiftedResolvent H S s ⟨E, η⟩ g with hG
  set G₀ := shiftedResolvent H₀ S s₀ ⟨E, η⟩ g₀ with hG₀
  have hdiff : ∀ x, ‖block G x x - block G₀ x x‖ ≤ δ₀ := fun x => R.diff x x
  have hloew := fun x => loewner_perturb hδ0 (hdiff x) (R₀.diag x).1 (R₀.diag x).2.1
  have hinv : (J ^ ν₀)⁻¹ ≤ c₁ - δ₀ := by
    have h : (J ^ ν₀)⁻¹ ≤ c₁ / 2 := by
      refine inv_le_of_inv_le₀ (half_pos hc₁) ?_
      rw [inv_div, div_eq_mul_inv]
      exact L.big1.trans (mono hν.le)
    linarith
  have htr : ∀ x, ‖g x - mc E η‖ ≤ (M : ℝ) ^ (-0.475 : ℝ) := by
    intro x
    have h1 : g x - g₀ x = siteTrace (G - G₀) x := by
      rw [br_trace hη hg x, R₀.trval x, ← hG, ← hG₀]
      simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have h2 : ‖g x - g₀ x‖ ≤ δ₀ := by
      rw [h1]
      exact (QD.Lib.BranchRegularity.norm_siteTrace_le hM1 _ x).trans (R.diff x x)
    refine (norm_sub_le_norm_sub_add_norm_sub (g x) (g₀ x) (mc E η)).trans ?_
    refine (add_le_add (h2.trans hδM) (R₀.trace x)).trans (le_trans (le_of_eq ?_) L.l1)
    ring
  have hsmall := R.disp (1 / 6) (by norm_num) hδ hM₁ hh40
  refine ⟨?_, fun x => ⟨?_, ?_⟩, fun x y => (R.far hh40 x y).trans ?_, fun x => ?_, fun x => ?_, htr,
    R.opp.trans (ENNReal.ofReal_le_ofReal hdist), R.same.trans hdist, hsmall, fun h => ?_⟩
  · exact hnorm.trans (L.bigK.trans (mono hν.le))
  · exact posSemidef_sub_smul_mono (hloew x).1 hinv
  · exact posSemidef_smul_sub_mono (hloew x).2 (le_trans (by linarith) (L.big2.trans (mono hν.le)))
  · have h25 : L₀ ^ (25 : ℝ) ≤ J ^ (ν₀ / 2) := by
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hfar (half_pos hν).le)
      rw [← Real.rpow_mul hL0.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      rw [show 100 / ν₀ * (ν₀ / 2) = 50 by field_simp; norm_num]
      norm_num
    have hC0 : 0 < Cpr := one_pos.trans_le hCpr
    have hq0 : 0 < q := by linarith
    have hh0 : 0 < heightLength (1 - s) η := one_pos.trans_le h1h
    exact mul_le_mul h25 (profile_mono_length hC0 hq0 hh0 hhJ _ _) (profile_nonneg' hC0.le hq0.le hh0.le _ _)
      (Real.rpow_nonneg hJ0.le _)
  · have hn : ‖block G x x‖ ≤ ‖block G₀ x x‖ + δ₀ :=
      (norm_le_norm_add_norm_sub' _ (block G₀ x x)).trans (add_le_add le_rfl (hdiff x))
    have h0 : ‖block G₀ x x‖ ≤ C₁ := (R₀.diag x).2.2
    change ‖block G x x‖ ≤ Cemp
    linarith
  · refine inv_im_of_loewner hM1 (br_trace hη hg) (a := c₁ - δ₀) (b := C₁ + δ₀) ?_ (by linarith) hCemp x
      (hloew x).1 (hloew x).2
    have h : Cemp⁻¹ ≤ c₁ / 2 := by
      refine inv_le_of_inv_le₀ (half_pos hc₁) ?_
      rw [inv_div, div_eq_mul_inv]
      exact hemp'
    linarith
  · obtain ⟨hunit, hrel⟩ := R.rel h
    refine ⟨hunit, hrel.trans ((add_le_add (R₀.rel h).2 le_rfl).trans ?_)⟩
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hC.le (Real.rpow_nonneg hL0.le _))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ L.l3)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h01 hC.le)

end QD.Everylength
