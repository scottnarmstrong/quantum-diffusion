module

public import QD.Lib.Cplx
public import QD.Proofs.M6Relative.CentredCond
public import QD.Proofs.M6Relative.CentredCuts
public import QD.Proofs.M6Relative.GenericInv
public import QD.Proofs.M6Relative.GenericBoxes

/-!
# Lemma 10.7, Steps 1 and 3 for `C°_{τ'}` at one live time

"Indeed, `‖G‖ ≤ Ch² ≤ CM^{2b}`, and the matrices inverted after `G` in (10.12), (10.26) … and their inverses have
bounded norms." At a time `t ≤ s'` of the stopped path the basic conditions (inverse Jacobian `J` with `‖J‖ ≤ C`, closeness
`|g - m| ≤ ε`) and the distance `(1 - t + η)‖X⁺ - K_t‖ ≤ ε` of `matrixCond` give, deterministically:

* `circ_locHyps`: the hypotheses `CircLocHyps` of `circ_local` at a scale `Wt` (inverse constant `A = 8 + C`), once `‖G‖ ≤ Wt^K`
  and the band approximation are given (generic); `‖T‖ ≤ 2` from the closeness;
* `circ_scalar_ne`: `Δ + τ'v_* = η + τ' Im m ≠ 0` when `η + τ' > 0`;
* `circ_uncut`: the uncut entries of the `hco` of `circ_run` for any boxes, from the bounds of `realCond` at `len = h(t)`:
  variance `≤ (4β²(c⁻¹+64)A·h/M)²`, drift `≤ (4β²(c⁻¹+64+384A)A + 3β(c⁻¹+64)²A²)(h/M)²`, `A = 2K`, `β = 301 + c⁻¹`.

The grid is the singleton grid (`cellAverage = 1`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.Coeff QD.Lib.TimeBounds QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma specGap_conj_self (z : ℂ) : specGap z (conj z) = (z.im : ℂ) := by
  have h := QD.Lib.SpecGapConj.specGap_conj z.re z.im
  rwa [Complex.eta] at h

lemma pairStar_eq (z : ℂ) : pairStar z = ((mscOf z).im : ℂ) := by
  unfold pairStar
  exact vStarPair_conj _

/-- The semicircle value has positive imaginary part, and modulus at most one. -/
lemma mscOf_facts {z : ℂ} (hz : |z.re| < 2) (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) :
    ‖mscOf z‖ ≤ 1 ∧ 0 < (mscOf z).im := by
  obtain ⟨h1, -, h3⟩ := QD.Lib.ContinuationInverses.msc_facts hz le_rfl hη0 hη1 (m := mscOf z)
    (by rw [mscOf, Complex.eta])
  refine ⟨h1, lt_of_lt_of_le (Real.sqrt_pos.2 ?_) h3⟩
  exact div_pos (by nlinarith [abs_nonneg z.re]) (by norm_num)

/-- The scalar `Δ + τ'v_*` of `circ_local` is nonzero when `η + τ' > 0`. -/
lemma circ_scalar_ne {z : ℂ} (hz : |z.re| < 2) (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {s' : ℝ} (hs1 : s' ≤ 1)
    (hpos : 0 < z.im + (1 - s')) : specGap z (conj z) + ((1 - s' : ℝ) : ℂ) * pairStar z ≠ 0 := by
  obtain ⟨-, hm⟩ := mscOf_facts hz hη0 hη1
  rw [specGap_conj_self, pairStar_eq]
  have hp : 0 < z.im + (1 - s') * (mscOf z).im := by
    rcases hη0.lt_or_eq with h | h
    · have : 0 ≤ (1 - s') * (mscOf z).im := mul_nonneg (by linarith) hm.le
      linarith
    · have : 0 < 1 - s' := by linarith
      have := mul_pos this hm
      linarith
  intro h0
  have := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.zero_re] at this
  linarith

/-- **The hypotheses of `circ_local` at one time** from the inverse Jacobian, the closeness and the distance. -/
theorem circ_locHyps {cd : Cond} (hS : ‖cplx (walkMatrix cd Λ)‖ ≤ 1) {z : ℂ} (hz : |z.re| < 2) (hη0 : 0 ≤ z.im)
    (hη1 : z.im ≤ 1) {t s' ε C Wt K q bw : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (hpos : 0 < 1 - t + z.im)
    (hδH : (s' - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 256) (hεc : ε ≤ (mscOf z).im)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {J : Matrix Λ Λ ℂ}
    (hsol : ∀ x, g x = siteTrace (shiftedResolvent H' (walkMatrix cd Λ) t z g) x)
    (hclose : ∀ x, ‖g x - mscOf z‖ ≤ ε)
    (hJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (shiftedResolvent H' (walkMatrix cd Λ) t z g) * cplx (walkMatrix cd Λ))) * J = 1) (hJn : ‖J‖ ≤ C)
    (hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (shiftedResolvent H' (walkMatrix cd Λ) t z g)
      (shiftedResolvent H' (walkMatrix cd Λ) t z g)ᴴ - walkKernel (walkMatrix cd Λ) t (mscOf z) (conj (mscOf z))) ≤ ε)
    (hG : matOpNorm (shiftedResolvent H' (walkMatrix cd Λ) t z g) ≤ Wt ^ K)
    (hband : M3.HasBlockSumBandApprox bw (Wt ^ (-q)) (shiftedResolvent H' (walkMatrix cd Λ) t z g))
    (hW : 8 + C ≤ Wt ^ K) :
    CircLocHyps cd Λ (M6.singletonGrid Λ) Wt K (8 + C) q bw z t s' H' g := by
  set S := walkMatrix cd Λ with hSdef
  set G := shiftedResolvent H' S t z g with hGdef
  have hC : 0 ≤ C := (norm_nonneg _).trans hJn
  obtain ⟨hX, hK⟩ := circ_kernel hS hz hη0 hη1 ht hpos hdist
  set Hh : ℝ := (1 - t + z.im)⁻¹ with hHh
  have hH0 : 0 ≤ Hh := (inv_pos.2 hpos).le
  -- the Jacobian
  have hinv : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S))⁻¹ = J := Matrix.inv_eq_right_inv hJ
  have hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hJ)
  have hτX : (1 - t) * ‖twoRes G Gᴴ‖ ≤ 7 + C := by
    have h1 : ‖twoRes G Gᴴ‖ ≤ ε * Hh + Hh := by
      have := norm_add_le (twoRes G Gᴴ - walkKernel S t (mscOf z) (conj (mscOf z)))
        (walkKernel S t (mscOf z) (conj (mscOf z)))
      rw [sub_add_cancel] at this
      linarith
    have h2 : (1 - t) * Hh ≤ 1 := by
      rw [hHh, ← div_eq_mul_inv, div_le_one hpos]
      linarith
    have h3 : (1 - t) * ‖twoRes G Gᴴ‖ ≤ (1 - t) * (ε * Hh + Hh) := by
      rcases le_total 0 (1 - t) with h | h
      · exact mul_le_mul_of_nonneg_left h1 h
      · nlinarith [norm_nonneg (twoRes G Gᴴ)]
    nlinarith
  have hjac := normInv_jacobian hS (sub_nonneg.2 (hts.trans hs1)) G hU (by rw [hinv]; exact hJn.trans (by linarith))
    hτX (by linarith)
  rw [show (1 : ℝ) + (7 + C) = 8 + C by ring] at hjac
  -- the continuation
  obtain ⟨hR, hR'⟩ := normInv_cont hS (sub_nonneg.2 hts) hH0 hδH hK hX (hε.trans (by norm_num))
    (by linarith : (8 : ℝ) ≤ 8 + C) hW
  -- the transform
  obtain ⟨hm1, hm⟩ := mscOf_facts hz hη0 hη1
  have hQ : ‖cellAverage (M6.singletonGrid Λ)‖ ≤ 1 := by
    rw [cellAverage_singletonGrid]
    exact norm_one_le
  have hd := circ_diag_dist hsol hε0 hclose hQ
  have hv : (mscOf z).im ≤ (pairStar z).re := by rw [pairStar_eq, Complex.ofReal_re]
  have hv1 : ‖pairStar z‖ ≤ 1 := by
    rw [pairStar_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hm1
  have hΔ : 0 ≤ (specGap z (conj z)).re := by rw [specGap_conj_self, Complex.ofReal_re]; exact hη0
  obtain ⟨hκ, -⟩ := kappa_alpha_bounds (τ := 1 - s') (sub_nonneg.2 hs1) hm hΔ hv hv1
  obtain ⟨hT, -⟩ := norm_transformT_le hm hεc hκ hd
  exact ⟨hG, hband, hjac, hR, hR', hT.trans (by linarith)⟩

/-- `h^{3/2} ≤ 2h²` for `h ≥ 1/2`. -/
lemma rpow_three_halves_le {h : ℝ} (hh : 1 / 2 ≤ h) : h ^ (3 / 2 : ℝ) ≤ 2 * h ^ 2 := by
  have h0 : 0 < h := by linarith
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have : √h ≤ 2 * h := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  nlinarith

/-- **The uncut coefficient bounds of `C°_{τ'}` at one time** for every box, from the `realCond` bounds at `len = h`. -/
theorem circ_uncut {cd : Cond} {cstar : ℝ} (hcs : 0 < cstar) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {z : ℂ} (hz : |z.re| < 2) (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1)
    {t s' ε K₀ h : ℝ} (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' ≤ 1) (hpos : 0 < 1 - t + z.im)
    (hδH : (s' - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 256) (hεc : ε ≤ (mscOf z).im)
    (hK₀ : 1 ≤ K₀) (hh : h ^ 2 = (1 - t + z.im)⁻¹) (hh0 : 0 ≤ h) (hM : 1 ≤ M)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hsol : ∀ x, g x = siteTrace G x)
    (hclose : ∀ x, ‖g x - mscOf z‖ ≤ ε)
    (hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes G Gᴴ -
      walkKernel (walkMatrix cd Λ) t (mscOf z) (conj (mscOf z))) ≤ ε)
    (htr : ∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff (walkMatrix cd Λ) t G (direction (walkMatrix cd Λ) ι) x‖ ^ 2 ≤
      K₀ * h / (M : ℝ) ^ 2)
    (hvd : ∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift (walkMatrix cd Λ) t G r x‖ ≤ K₀ * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)
    (hN : ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise (walkMatrix cd Λ) t G Gᴴ ι else 0) ≤ K₀ * h ^ 3 / M)
    (hD : ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift (walkMatrix cd Λ) t G Gᴴ r‖ ≤ K₀ * h ^ 4 / (M : ℝ) ^ 2)
    {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) :
    let c := (mscOf z).im
    let N := M7.centredCircNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z)) (pairStar z)
      t s' G Gᴴ
    let R := M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap z (conj z))
      (pairStar z) t s' G Gᴴ
    familyVariance (fun ι => (Matrix.of (if box ι.root = b then Matrix.of.symm (N ι) else 0) : Matrix Λ Λ ℂ)) ≤
      (4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64) * (2 * K₀)) * (h / M)) ^ 2 ∧
    ‖(Matrix.of (∑ r ∈ Finset.univ.filter (fun r => box r = b), Matrix.of.symm (R r)) : Matrix Λ Λ ℂ)‖ ≤
      (4 * (301 + c⁻¹) ^ 2 * ((c⁻¹ + 64 + 384 * (2 * K₀)) * (2 * K₀)) +
        3 * (301 + c⁻¹) * ((c⁻¹ + 64) * (2 * K₀)) ^ 2) * (h / M) ^ 2 := by
  intro c N R
  set S := walkMatrix cd Λ with hSdef
  have hcnn : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := Lib.Walk.walkMatrix_nonneg hcnn hdeg
  have hSn : ‖cplx S‖ ≤ 1 :=
    Lib.Walk.norm_cplx_le_one_of_symm_stochastic S Lib.Walk.walkMatrix_symm hS0 Lib.Walk.walkMatrix_row_sum
  obtain ⟨hm1, hm⟩ := mscOf_facts hz hη0 hη1
  obtain ⟨hX, hK⟩ := circ_kernel hSn hz hη0 hη1 ht hpos hdist
  have hQ1 : cellAverage (M6.singletonGrid Λ) = cplx (1 : Matrix Λ Λ ℝ) := by
    rw [cellAverage_singletonGrid, Lib.Cplx.cplx_one]
  have hQ : ‖cplx (1 : Matrix Λ Λ ℝ)‖ ≤ 1 := by rw [Lib.Cplx.cplx_one]; exact norm_one_le
  have hd := circ_diag_dist hsol hε0 hclose hQ
  have hv : c ≤ (pairStar z).re := by rw [pairStar_eq, Complex.ofReal_re]
  have hv1 : ‖pairStar z‖ ≤ 1 := by
    rw [pairStar_eq, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hm1
  have hΔ : 0 ≤ (specGap z (conj z)).re := by rw [specGap_conj_self, Complex.ofReal_re]; exact hη0
  -- the scales
  have hH0 : 0 ≤ (1 - t + z.im)⁻¹ := (inv_pos.2 hpos).le
  have hτH : (1 - s') * (1 - t + z.im)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hh2 : 1 / 2 ≤ h ^ 2 := by
    rw [hh, one_div]
    exact inv_anti₀ hpos (by linarith)
  have hh1 : 1 / 2 ≤ h := by nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hu : 0 ≤ h / M := div_nonneg hh0 hMr.le
  have hA : 0 ≤ 2 * K₀ := by linarith
  have hK0 : 0 ≤ K₀ := by linarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have htr' : ∀ x, ∑ ι : CubeDirection Λ M, ‖traceCoeff S t G (direction S ι) x‖ ^ 2 ≤ (2 * K₀ * (h / M)) ^ 2 := by
    intro x
    have k : K₀ * h ≤ (2 * K₀ * h) ^ 2 := by nlinarith [mul_le_mul hK₀ hh1 (by norm_num) hK0]
    calc _ ≤ K₀ * h / (M : ℝ) ^ 2 := htr x
      _ ≤ (2 * K₀ * h) ^ 2 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = (2 * K₀ * (h / M)) ^ 2 := by field_simp
  have hvd' : ∀ x, ∑ r : Root Λ, ‖rootTraceDrift S t G r x‖ ≤ 2 * K₀ * (h / M) ^ 2 := by
    intro x
    have k : K₀ * h ^ (3 / 2 : ℝ) ≤ 2 * K₀ * h ^ 2 := by
      have := mul_le_mul_of_nonneg_left (rpow_three_halves_le hh1) hK0
      linarith
    calc _ ≤ K₀ * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 := hvd x
      _ ≤ 2 * K₀ * h ^ 2 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = 2 * K₀ * (h / M) ^ 2 := by field_simp
  have hN' : √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ Finset.univ.filter (fun r => box r = b) then pairNoise S t G Gᴴ ι else 0) ≤
      2 * K₀ * (1 - t + z.im)⁻¹ * (h / M) := by
    rw [← hh]
    have k : K₀ * h ^ 3 ≤ 2 * K₀ * h ^ 3 := by nlinarith [pow_nonneg hh0 3]
    calc _ ≤ K₀ * h ^ 3 / (M : ℝ) := hN _
      _ ≤ 2 * K₀ * h ^ 3 / (M : ℝ) := div_le_div_of_nonneg_right k hMr.le
      _ = 2 * K₀ * h ^ 2 * (h / M) := by ring
  have hD' : ‖∑ r ∈ Finset.univ.filter (fun r => box r = b), pairRootDrift S t G Gᴴ r‖ ≤
      2 * K₀ * (1 - t + z.im)⁻¹ * (h / M) ^ 2 := by
    rw [← hh]
    have k : K₀ * h ^ 4 ≤ 2 * K₀ * h ^ 4 := by nlinarith [pow_nonneg hh0 4]
    calc _ ≤ K₀ * h ^ 4 / (M : ℝ) ^ 2 := hD _
      _ ≤ 2 * K₀ * h ^ 4 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right k hM2.le
      _ = 2 * K₀ * h ^ 2 * (h / M) ^ 2 := by ring
  have hb := circ_box_scaled hS0 Lib.Walk.walkMatrix_symm hSn (Q₀ := 1) (fun x y => by
      rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun x => by simp [Matrix.one_apply]) hQ (by rw [Lib.Cplx.cplx_one, Matrix.transpose_one]) hts hs1 hH0 hδH hτH hε hm
    hεc hΔ hv hv1 hK hX hd hA hu htr' hvd' hN' hD'
  rw [← hQ1] at hb
  refine ⟨box_var_le box b hb.1, ?_⟩
  rw [box_drift_eq]
  exact hb.2

end QD.M6Relative
